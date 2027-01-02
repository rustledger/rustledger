//! The `rustledger-wasm` package (wasm-bindgen) through its raw exports.
//!
//! The shipped artifact is `rustledger_wasm_bg.wasm` plus a JS glue file. A
//! JavaScript host instantiates the module with the glue's imports and calls
//! the exports the way the glue's wrappers do: `passStringToWasm0` into the
//! module's allocator, the export with a return pointer, then
//! `takeFromExternrefTable0` on the result. This file plays both halves in
//! Rust, so the measured module is byte for byte the one `wasm-pack build
//! --release` produced, wasm-opt pass included.
//!
//! The glue is read, not assumed. Import names carry a hash and the
//! allocator exports are minified (`__wbindgen_export2`), so both are
//! recovered from the generated `rustledger_wasm.js`: each import is
//! recognized by its JS body (`new Object()`, `arg0[arg1] = arg2`, the cast
//! intrinsics' comments...), and the allocator and table-dealloc exports by
//! the calls the glue makes to them.
//!
//! JS values live in a small model (`Js`): strings, numbers, booleans,
//! `undefined`, and objects, arrays and errors in an arena, each handed to the
//! guest as an `externref` (`null` is the null `externref`, as in the JS API).
//! That is enough for what the measured exports do with JS: build their
//! result through `serde-wasm-bindgen`. The model is what lets the harness
//! check the result (`valid: true`, no errors, a non-empty `formatted`), so a
//! workload that stops measuring a clean run says so.
//!
//! Fails closed: an import whose body is not recognized is linked as a trap
//! naming it. A code change that makes a measured export call into JS in a
//! new way stops the workload with an error instead of being measured against
//! a stub that answers wrongly.

use crate::{BUDGET, Run, consumed, engine};
use anyhow::{Context, Result, anyhow, bail};
use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;
use wasmtime::{
    AsContext, AsContextMut, Caller, ExternRef, Linker, Memory, Module, Ref, Store, TypedFunc, Val,
};

/// A JS value. `None` (a null `externref`) is JS `null`.
#[derive(Clone, Debug)]
enum Js {
    Undefined,
    Bool(bool),
    Num(f64),
    // Only ever printed (in a trap's message): serialization writes it, and no
    // measured export reads one back.
    BigInt(#[allow(dead_code)] i128),
    Str(Arc<str>),
    /// An index into [`Host::objects`].
    Obj(usize),
}
type Jv = Option<Js>;

#[derive(Debug)]
enum Obj {
    Object(Vec<(String, Jv)>),
    Array(Vec<Jv>),
    Error(String),
    Date,
    DateTimeFormat,
}

/// What `Date.now()` / `new Date()` reads: 2026-01-01T00:00:00Z, in ms. The
/// component's WASI wall clock answers the same instant.
const NOW_MS: f64 = 1_767_225_600_000.0;

/// What an import does, recognized from its body in the glue.
#[derive(Clone, Debug)]
enum Import {
    CastF64,
    CastI64,
    CastU64,
    CastStr,
    NewObject,
    NewArray,
    NewError,
    NewDate,
    GetTime,
    NewDateTimeFormat,
    ResolvedOptions,
    ReflectGet,
    ErrorWithMessage,
    Throw,
    SetProperty,
    SetIndex,
    IsUndefined,
    IsNull,
    IsObject,
    IsString,
    IsFunction,
    BooleanGet,
    NumberGet,
    StringGet,
    /// `__wbindgen_init_externref_table`: the table slots it fills.
    InitTable(Vec<(u64, Jv)>),
    /// Not modeled: a trap if called.
    Unmodeled(String),
}

/// What the harness learned from the glue.
struct Glue {
    module: String,
    imports: HashMap<String, Import>,
    malloc: String,
    realloc: String,
    take_dealloc: String,
}

fn classify(body: &str) -> Import {
    let has = |s: &str| body.contains(s);
    if has("Cast intrinsic for `F64 -> Externref`") {
        Import::CastF64
    } else if has("Cast intrinsic for `I64 -> Externref`") {
        Import::CastI64
    } else if has("Cast intrinsic for `U64 -> Externref`") {
        Import::CastU64
    } else if has("Cast intrinsic for `Ref(String) -> Externref`") {
        Import::CastStr
    } else if has("= new Object();") {
        Import::NewObject
    } else if has("= new Array();") {
        Import::NewArray
    } else if has("= new Error();") {
        Import::NewError
    } else if has("= new Date();") {
        Import::NewDate
    } else if has("= arg0.getTime();") {
        Import::GetTime
    } else if has("= new Intl.DateTimeFormat(arg0, arg1);") {
        Import::NewDateTimeFormat
    } else if has("= arg0.resolvedOptions();") {
        Import::ResolvedOptions
    } else if has("= Reflect.get(arg0, arg1);") {
        Import::ReflectGet
    } else if has("throw new Error(getStringFromWasm0(arg0, arg1))") {
        Import::Throw
    } else if has("= Error(getStringFromWasm0(arg0, arg1));") {
        Import::ErrorWithMessage
    } else if has("arg0[arg1] = arg2;") {
        Import::SetProperty
    } else if has("arg0[arg1 >>> 0] = arg2;") {
        Import::SetIndex
    } else if has("= arg0 === undefined;") {
        Import::IsUndefined
    } else if has("= arg0 === null;") {
        Import::IsNull
    } else if has("typeof(val) === 'object' && val !== null") {
        Import::IsObject
    } else if has("= typeof(arg0) === 'string';") {
        Import::IsString
    } else if has("= typeof(arg0) === 'function';") {
        Import::IsFunction
    } else if has("typeof(v) === 'boolean' ? v : undefined") {
        Import::BooleanGet
    } else if has("typeof(obj) === 'number' ? obj : undefined") {
        Import::NumberGet
    } else if has("typeof(obj) === 'string' ? obj : undefined") {
        Import::StringGet
    } else if has("const table = wasm.__wbindgen_externrefs;") {
        let mut slots = Vec::new();
        for line in body.lines() {
            let Some(rest) = line.trim().strip_prefix("table.set(") else {
                continue;
            };
            let Some((idx, val)) = rest.trim_end_matches(");").split_once(", ") else {
                continue;
            };
            let Ok(idx) = idx.parse() else { continue };
            let v = match val {
                "undefined" => Some(Js::Undefined),
                "null" => None,
                "true" => Some(Js::Bool(true)),
                "false" => Some(Js::Bool(false)),
                other => return Import::Unmodeled(format!("table.set(.., {other})")),
            };
            slots.push((idx, v));
        }
        Import::InitTable(slots)
    } else {
        Import::Unmodeled(
            body.lines()
                .map(str::trim)
                .find(|l| !l.is_empty() && !l.contains(": function"))
                .unwrap_or("")
                .to_string(),
        )
    }
}

fn parse_glue(js: &str) -> Result<Glue> {
    let start = js
        .find("function __wbg_get_imports()")
        .context("no __wbg_get_imports in the glue")?;
    let section = &js[start..];
    let mut imports = HashMap::new();
    let mut current: Option<(String, String)> = None;
    let mut module = None;
    for line in section.lines().skip(1) {
        // `        __wbg_new_cd4348290afae586: function() {`
        let head = line
            .strip_prefix("        ")
            .filter(|l| !l.starts_with(' '))
            .and_then(|l| l.split_once(": function"));
        if let Some((name, _)) = head {
            if let Some((n, b)) = current.take() {
                imports.insert(n, classify(&b));
            }
            current = Some((name.to_string(), String::new()));
            continue;
        }
        if (line.starts_with("    };") || line.starts_with("    return {"))
            && let Some((n, b)) = current.take()
        {
            imports.insert(n, classify(&b));
        }
        // `        "./rustledger_wasm_bg.js": import0,`
        if let Some(m) = line
            .trim()
            .strip_prefix('"')
            .and_then(|l| l.strip_suffix("\": import0,"))
        {
            module = Some(m.to_string());
            break;
        }
        if let Some((_, b)) = current.as_mut() {
            b.push_str(line);
            b.push('\n');
        }
    }
    if imports.is_empty() {
        bail!("no imports recognized in the glue (did the wasm-bindgen output format change?)");
    }
    // `passStringToWasm0(source, wasm.__wbindgen_export, wasm.__wbindgen_export2)`
    let (malloc, realloc) = js
        .match_indices("passStringToWasm0(")
        .find_map(|(i, _)| {
            let call = &js[i..js[i..].find(')')? + i];
            let mut parts = call.split(", ").skip(1);
            let m = parts.next()?.strip_prefix("wasm.")?;
            let r = parts.next()?.strip_prefix("wasm.")?;
            Some((m.to_string(), r.to_string()))
        })
        .context("no passStringToWasm0 call in the glue")?;
    let take = js
        .find("function takeFromExternrefTable0(idx) {")
        .context("no takeFromExternrefTable0 in the glue")?;
    let take_dealloc = js[take..]
        .lines()
        .find_map(|l| {
            l.trim()
                .strip_prefix("wasm.")
                .and_then(|l| l.strip_suffix("(idx);"))
        })
        .context("no dealloc call in takeFromExternrefTable0")?
        .to_string();
    Ok(Glue {
        module: module.context("no import module name in the glue")?,
        imports,
        malloc,
        realloc,
        take_dealloc,
    })
}

struct Host {
    objects: Vec<Obj>,
    malloc: String,
    realloc: String,
}

impl Host {
    fn alloc(&mut self, o: Obj) -> Jv {
        self.objects.push(o);
        Some(Js::Obj(self.objects.len() - 1))
    }
}

fn read_val(ctx: impl AsContext<Data = Host>, v: &Val) -> Result<Jv> {
    match v {
        Val::ExternRef(None) => Ok(None),
        Val::ExternRef(Some(r)) => {
            let ctx = ctx.as_context();
            // Since wasmtime 52 a `Val`'s GC reference is a `MaybeRooted`.
            // Reading host data needs no root, so read through the unrooted
            // view (valid until the GC heap next changes, which it cannot
            // while `ctx` borrows the store).
            let data = r
                .to_unrooted(&ctx)?
                .data(&ctx)?
                .context("externref without host data")?;
            Ok(Some(
                data.downcast_ref::<Js>()
                    .context("externref of another type")?
                    .clone(),
            ))
        }
        other => bail!("expected an externref, got {other:?}"),
    }
}

fn make_val(ctx: impl AsContextMut<Data = Host>, v: Jv) -> Result<Val> {
    Ok(Val::ExternRef(match v {
        None => None,
        Some(js) => Some(ExternRef::new(ctx, js)?.into()),
    }))
}

fn memory(caller: &mut Caller<'_, Host>) -> Result<Memory> {
    caller
        .get_export("memory")
        .and_then(wasmtime::Extern::into_memory)
        .context("no memory export")
}

fn read_str(ctx: impl AsContext, mem: Memory, ptr: i32, len: i32) -> Result<String> {
    let data = mem.data(&ctx);
    let (p, l) = (ptr as u32 as usize, len as u32 as usize);
    let bytes = data
        .get(p..p + l)
        .ok_or_else(|| anyhow!("string out of bounds"))?;
    Ok(String::from_utf8_lossy(bytes).into_owned())
}

/// `passStringToWasm0(arg, malloc, realloc)` of the glue, step for step: the
/// allocation sizes are part of what the guest's allocator does, so they have
/// to be the ones a browser makes. `arg.length` is in UTF-16 code units.
fn pass_string(
    mut ctx: impl AsContextMut<Data = Host>,
    mem: Memory,
    malloc: &TypedFunc<(i32, i32), i32>,
    realloc: &TypedFunc<(i32, i32, i32, i32), i32>,
    s: &str,
) -> Result<(i32, i32)> {
    let len = s.encode_utf16().count() as i32;
    let mut ptr = malloc.call(&mut ctx, (len, 1))?;
    let offset = s.bytes().take_while(|b| *b <= 0x7f).count();
    mem.write(&mut ctx, ptr as u32 as usize, &s.as_bytes()[..offset])?;
    if offset as i32 == len {
        return Ok((ptr, len));
    }
    let rest = &s[offset..];
    let grown = offset as i32 + rest.encode_utf16().count() as i32 * 3;
    ptr = realloc.call(&mut ctx, (ptr, len, grown, 1))?;
    mem.write(&mut ctx, ptr as u32 as usize + offset, rest.as_bytes())?;
    let written = (offset + rest.len()) as i32;
    ptr = realloc.call(&mut ctx, (ptr, grown, written, 1))?;
    Ok((ptr, written))
}

fn guest_allocators(
    caller: &mut Caller<'_, Host>,
) -> Result<(
    TypedFunc<(i32, i32), i32>,
    TypedFunc<(i32, i32, i32, i32), i32>,
)> {
    let (m, r) = (caller.data().malloc.clone(), caller.data().realloc.clone());
    let get = |c: &mut Caller<'_, Host>, n: &str| {
        c.get_export(n)
            .and_then(wasmtime::Extern::into_func)
            .with_context(|| format!("no export {n}"))
    };
    let malloc = get(caller, &m)?.typed(&*caller)?;
    let realloc = get(caller, &r)?.typed(&*caller)?;
    Ok((malloc, realloc))
}

fn i32_arg(v: &Val) -> Result<i32> {
    v.i32().ok_or_else(|| anyhow!("expected an i32, got {v:?}"))
}

fn call_import(
    mut caller: Caller<'_, Host>,
    imp: &Import,
    name: &str,
    params: &[Val],
    results: &mut [Val],
) -> Result<()> {
    let ret = |results: &mut [Val], v: Val| -> Result<()> {
        *results.first_mut().context("import has no result")? = v;
        Ok(())
    };
    let bool_ret = |results: &mut [Val], b: bool| ret(results, Val::I32(i32::from(b)));
    match imp {
        Import::CastF64 => {
            let n = params[0].f64().context("f64")?;
            let v = make_val(&mut caller, Some(Js::Num(n)))?;
            ret(results, v)
        }
        Import::CastI64 => {
            let n = params[0].i64().context("i64")?;
            let v = make_val(&mut caller, Some(Js::BigInt(i128::from(n))))?;
            ret(results, v)
        }
        Import::CastU64 => {
            let n = params[0].i64().context("i64")? as u64;
            let v = make_val(&mut caller, Some(Js::BigInt(i128::from(n))))?;
            ret(results, v)
        }
        Import::CastStr | Import::ErrorWithMessage => {
            let mem = memory(&mut caller)?;
            let s = read_str(&caller, mem, i32_arg(&params[0])?, i32_arg(&params[1])?)?;
            let v = if matches!(imp, Import::CastStr) {
                Some(Js::Str(s.into()))
            } else {
                caller.data_mut().alloc(Obj::Error(s))
            };
            let v = make_val(&mut caller, v)?;
            ret(results, v)
        }
        Import::Throw => {
            let mem = memory(&mut caller)?;
            let s = read_str(&caller, mem, i32_arg(&params[0])?, i32_arg(&params[1])?)?;
            bail!("the module threw: {s}")
        }
        Import::NewObject
        | Import::NewArray
        | Import::NewError
        | Import::NewDate
        | Import::NewDateTimeFormat => {
            let o = match imp {
                Import::NewObject => Obj::Object(Vec::new()),
                Import::NewArray => Obj::Array(Vec::new()),
                Import::NewDate => Obj::Date,
                Import::NewDateTimeFormat => Obj::DateTimeFormat,
                _ => Obj::Error(String::new()),
            };
            let v = caller.data_mut().alloc(o);
            let v = make_val(&mut caller, v)?;
            ret(results, v)
        }
        Import::GetTime => match read_val(&caller, &params[0])? {
            Some(Js::Obj(i)) if matches!(caller.data().objects[i], Obj::Date) => {
                ret(results, Val::F64(NOW_MS.to_bits()))
            }
            v => bail!("getTime on {v:?}"),
        },
        Import::ResolvedOptions => match read_val(&caller, &params[0])? {
            // The browser's default time zone; UTC, so no host's leaks in.
            Some(Js::Obj(i)) if matches!(caller.data().objects[i], Obj::DateTimeFormat) => {
                let o = Obj::Object(vec![("timeZone".into(), Some(Js::Str("UTC".into())))]);
                let v = caller.data_mut().alloc(o);
                let v = make_val(&mut caller, v)?;
                ret(results, v)
            }
            v => bail!("resolvedOptions on {v:?}"),
        },
        Import::ReflectGet => {
            let target = read_val(&caller, &params[0])?;
            let key = match read_val(&caller, &params[1])? {
                Some(Js::Str(s)) => s.to_string(),
                k => bail!("Reflect.get key {k:?} is not modeled"),
            };
            let v = match target {
                Some(Js::Obj(i)) => match &caller.data().objects[i] {
                    Obj::Object(fields) => fields
                        .iter()
                        .find(|(k, _)| *k == key)
                        .map_or(Some(Js::Undefined), |(_, v)| v.clone()),
                    o => bail!("Reflect.get({o:?}, {key:?}) is not modeled"),
                },
                t => bail!("Reflect.get({t:?}, {key:?}) is not modeled"),
            };
            let v = make_val(&mut caller, v)?;
            ret(results, v)
        }
        Import::SetProperty => {
            let target = read_val(&caller, &params[0])?;
            let key = match read_val(&caller, &params[1])? {
                Some(Js::Str(s)) => s.to_string(),
                Some(Js::Num(n)) => n.to_string(),
                k => bail!("property key {k:?} is not modeled"),
            };
            let value = read_val(&caller, &params[2])?;
            match target {
                Some(Js::Obj(i)) => match &mut caller.data_mut().objects[i] {
                    Obj::Object(fields) => {
                        if let Some(f) = fields.iter_mut().find(|(k, _)| *k == key) {
                            f.1 = value;
                        } else {
                            fields.push((key, value));
                        }
                        Ok(())
                    }
                    o => bail!("setting property {key:?} on {o:?}"),
                },
                t => bail!("setting property {key:?} on {t:?}"),
            }
        }
        Import::SetIndex => {
            let target = read_val(&caller, &params[0])?;
            let idx = i32_arg(&params[1])? as u32 as usize;
            let value = read_val(&caller, &params[2])?;
            match target {
                Some(Js::Obj(i)) => match &mut caller.data_mut().objects[i] {
                    Obj::Array(items) => {
                        if items.len() <= idx {
                            items.resize(idx + 1, Some(Js::Undefined));
                        }
                        items[idx] = value;
                        Ok(())
                    }
                    o => bail!("setting index {idx} on {o:?}"),
                },
                t => bail!("setting index {idx} on {t:?}"),
            }
        }
        Import::IsUndefined
        | Import::IsNull
        | Import::IsObject
        | Import::IsString
        | Import::IsFunction => {
            let v = read_val(&caller, &params[0])?;
            let b = match imp {
                Import::IsUndefined => matches!(v, Some(Js::Undefined)),
                Import::IsNull => v.is_none(),
                Import::IsObject => matches!(v, Some(Js::Obj(_))),
                Import::IsString => matches!(v, Some(Js::Str(_))),
                _ => false,
            };
            bool_ret(results, b)
        }
        Import::BooleanGet => {
            let v = read_val(&caller, &params[0])?;
            let n = match v {
                Some(Js::Bool(b)) => i32::from(b),
                _ => 0x00FF_FFFF,
            };
            ret(results, Val::I32(n))
        }
        Import::NumberGet => {
            let retptr = i32_arg(&params[0])? as u32 as usize;
            let v = read_val(&caller, &params[1])?;
            let (n, some) = match v {
                Some(Js::Num(n)) => (n, 1i32),
                _ => (0.0, 0),
            };
            let mem = memory(&mut caller)?;
            mem.write(&mut caller, retptr + 8, &n.to_le_bytes())?;
            mem.write(&mut caller, retptr, &some.to_le_bytes())?;
            Ok(())
        }
        Import::StringGet => {
            let retptr = i32_arg(&params[0])? as u32 as usize;
            let v = read_val(&caller, &params[1])?;
            let mem = memory(&mut caller)?;
            let (ptr, len) = match v {
                Some(Js::Str(s)) => {
                    let (malloc, realloc) = guest_allocators(&mut caller)?;
                    pass_string(&mut caller, mem, &malloc, &realloc, &s)?
                }
                _ => (0, 0),
            };
            mem.write(&mut caller, retptr + 4, &len.to_le_bytes())?;
            mem.write(&mut caller, retptr, &ptr.to_le_bytes())?;
            Ok(())
        }
        Import::InitTable(slots) => {
            let table = caller
                .get_export("__wbindgen_externrefs")
                .and_then(wasmtime::Extern::into_table)
                .context("no __wbindgen_externrefs export")?;
            for (idx, v) in slots {
                let r = match make_val(&mut caller, v.clone())? {
                    Val::ExternRef(r) => r,
                    _ => unreachable!("make_val returns an externref"),
                };
                table.set(&mut caller, *idx, Ref::Extern(r))?;
            }
            Ok(())
        }
        Import::Unmodeled(what) => {
            bail!("the module called {name}, which this harness does not model (`{what}`)")
        }
    }
}

/// The exports the glue calls around an API function.
struct Exports {
    memory: Memory,
    malloc: TypedFunc<(i32, i32), i32>,
    realloc: TypedFunc<(i32, i32, i32, i32), i32>,
    stack: TypedFunc<i32, i32>,
    take_dealloc: TypedFunc<i32, ()>,
    table: wasmtime::Table,
}

/// A JS value read back out of the model, for the result check.
fn field<'a>(host: &'a Host, obj: &Jv, key: &str) -> Option<&'a Jv> {
    match obj {
        Some(Js::Obj(i)) => match &host.objects[*i] {
            Obj::Object(fields) => fields.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        },
        _ => None,
    }
}

fn array_len(host: &Host, v: Option<&Jv>) -> Option<usize> {
    match v {
        Some(Some(Js::Obj(i))) => match &host.objects[*i] {
            Obj::Array(items) => Some(items.len()),
            _ => None,
        },
        _ => None,
    }
}

fn first_error(host: &Host, errors: Option<&Jv>) -> String {
    if let Some(Some(Js::Obj(i))) = errors
        && let Obj::Array(items) = &host.objects[*i]
        && let Some(Some(Js::Str(m))) = items.first().and_then(|e| field(host, e, "message"))
    {
        return m.to_string();
    }
    String::new()
}

pub fn measure(
    pkg: &Path,
    op: &str,
    source: &str,
    query: Option<&str>,
    runs: usize,
) -> Result<Vec<Run>> {
    if !matches!(op, "validateSource" | "format" | "query") {
        bail!("unknown wasm op {op:?} (validateSource, format, query)");
    }
    if (op == "query") != query.is_some() {
        bail!("wasm op {op:?}: a BQL argument is required for query and only for query");
    }
    let wasm = pkg.join("rustledger_wasm_bg.wasm");
    let js = pkg.join("rustledger_wasm.js");
    let glue = parse_glue(
        &std::fs::read_to_string(&js).with_context(|| format!("reading {}", js.display()))?,
    )?;
    let engine = engine()?;
    let module = Module::from_file(&engine, &wasm)
        .map_err(anyhow::Error::from)
        .with_context(|| format!("compiling {}", wasm.display()))?;
    let mut linker = Linker::<Host>::new(&engine);
    for import in module.imports() {
        if import.module() != glue.module {
            bail!(
                "import from {:?}, the glue only provides {:?}",
                import.module(),
                glue.module
            );
        }
        let name = import.name().to_string();
        let ty = import
            .ty()
            .func()
            .with_context(|| format!("import {name} is not a function"))?
            .clone();
        let imp = glue
            .imports
            .get(&name)
            .cloned()
            .unwrap_or_else(|| Import::Unmodeled("not in the glue".into()));
        let n = name.clone();
        linker.func_new(&glue.module, &name, ty, move |caller, params, results| {
            call_import(caller, &imp, &n, params, results)
                .map_err(|e| wasmtime::Error::msg(format!("{e:#}")))
        })?;
    }
    (0..runs)
        .map(|_| run_once(&engine, &module, &linker, &glue, op, source, query))
        .collect()
}

fn run_once(
    engine: &wasmtime::Engine,
    module: &Module,
    linker: &Linker<Host>,
    glue: &Glue,
    op: &str,
    source: &str,
    query: Option<&str>,
) -> Result<Run> {
    let mut store = Store::new(
        engine,
        Host {
            objects: Vec::new(),
            malloc: glue.malloc.clone(),
            realloc: glue.realloc.clone(),
        },
    );
    store.set_fuel(BUDGET)?;
    let instance = linker.instantiate(&mut store, module)?;
    let func = |store: &mut Store<Host>, n: &str| {
        instance
            .get_func(&mut *store, n)
            .with_context(|| format!("no export {n}"))
    };
    let ex = Exports {
        memory: instance
            .get_memory(&mut store, "memory")
            .context("no memory export")?,
        malloc: func(&mut store, &glue.malloc)?.typed(&store)?,
        realloc: func(&mut store, &glue.realloc)?.typed(&store)?,
        stack: func(&mut store, "__wbindgen_add_to_stack_pointer")?.typed(&store)?,
        take_dealloc: func(&mut store, &glue.take_dealloc)?.typed(&store)?,
        table: instance
            .get_table(&mut store, "__wbindgen_externrefs")
            .context("no __wbindgen_externrefs export")?,
    };
    // `__wbg_finalize_init`: what every JS host runs once on load.
    func(&mut store, "__wbindgen_start")?
        .typed::<(), ()>(&store)?
        .call(&mut store, ())?;

    // The glue's wrapper (e.g. `export function validateSource(source)`).
    let retptr = ex.stack.call(&mut store, -16)?;
    let mut args = vec![Val::I32(retptr)];
    for s in std::iter::once(source).chain(query) {
        let (p, l) = pass_string(&mut store, ex.memory, &ex.malloc, &ex.realloc, s)?;
        args.extend([Val::I32(p), Val::I32(l)]);
    }
    func(&mut store, op)?.call(&mut store, &args, &mut [])?;
    let word = |k: usize| -> Result<i32> {
        let mut b = [0u8; 4];
        ex.memory
            .read(&store, retptr as u32 as usize + 4 * k, &mut b)?;
        Ok(i32::from_le_bytes(b))
    };
    let (r0, r1, r2) = (word(0)?, word(1)?, word(2)?);
    let take = |store: &mut Store<Host>, idx: i32| -> Result<Jv> {
        let v = match ex.table.get(&mut *store, u64::from(idx as u32)) {
            Some(Ref::Extern(r)) => r,
            other => bail!("externref table slot {idx}: {other:?}"),
        };
        let v = read_val(&*store, &Val::ExternRef(v))?;
        ex.take_dealloc.call(&mut *store, idx)?;
        Ok(v)
    };
    let thrown = r2 != 0;
    let value = take(&mut store, if thrown { r1 } else { r0 })?;
    ex.stack.call(&mut store, 16)?;
    let fuel = consumed(&store)?;

    let host = store.data();
    if thrown {
        let msg = match &value {
            Some(Js::Obj(i)) => match &host.objects[*i] {
                Obj::Error(m) => m.clone(),
                o => format!("{o:?}"),
            },
            v => format!("{v:?}"),
        };
        return Ok(Run {
            fuel,
            unexpected: Some(format!("{op} threw: {msg}")),
            detail: String::new(),
        });
    }
    let errors = field(host, &value, "errors");
    let n_errors = array_len(host, errors);
    let (bad, detail) = match op {
        "validateSource" => {
            let valid = matches!(field(host, &value, "valid"), Some(Some(Js::Bool(true))));
            (!valid, format!("valid={valid}"))
        }
        "format" => match field(host, &value, "formatted") {
            Some(Some(Js::Str(s))) => (s.is_empty(), format!("{} bytes formatted", s.len())),
            _ => (true, "no `formatted` string".into()),
        },
        _ => {
            let rows = array_len(host, field(host, &value, "rows")).unwrap_or(0);
            (rows == 0, format!("{rows} rows"))
        }
    };
    let unexpected = match n_errors {
        None => Some("no `errors` array in the result".into()),
        Some(n) if n > 0 => Some(format!(
            "{n} error(s), first: {}",
            first_error(host, errors)
        )),
        _ => bad.then(|| format!("unexpected result: {detail}")),
    };
    Ok(Run {
        fuel,
        unexpected,
        detail,
    })
}
