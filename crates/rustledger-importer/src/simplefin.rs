//! `SimpleFIN`: a saved `/accounts` response, read in either shape and
//! converted to a feed snapshot (#3397). **Experimental.**
//!
//! This parses a file; it never fetches. A `SimpleFIN` access URL embeds
//! credentials, so fetching stays with the `simplefin` CLI or `curl`.
//!
//! # Shapes
//!
//! Both shapes are recognized by their structure, never by name or
//! extension ([`detect`]):
//!
//! - **The raw Bridge response** to `GET /accounts`: one object with an
//!   `accounts` array, each account with `id`, `balance`, `balance-date`
//!   and a `transactions` array, timestamps as epoch seconds. Protocol v2 has
//!   `errlist`, `connections` and an account `conn_id`; v1 has `errors` and
//!   an `org` object.
//! - **The `simplefin` CLI layout**, as fetch scripts save it:
//!   - one `transactions_<account-id>.json` per account: the account's fields
//!     wrapped around its transactions, timestamps as ISO-8601 strings in UTC,
//!     no `available-balance`, and no errors (the CLI drops them);
//!   - `accounts.json` (`simplefin accounts --format json`): an array of
//!     accounts with empty `transactions`, which supplies
//!     `available-balance`;
//!   - a directory holding them.
//!
//! The CLI can write a literal line break inside a JSON string, which strict
//! JSON refuses. It is read as a space, and the file and line are reported
//! ([`SimplefinDocument::repairs`]); any other JSON error names the file,
//! line and column.
//!
//! # To a feed snapshot
//!
//! [`to_feed_snapshot`] maps the document onto the `feed` record
//! ([`crate::feed_record`]), which [`crate::feed_convert`] turns into
//! entries. Bridge encodes "a date with no time" as exactly `12:00:00`
//! UTC; such a timestamp becomes a [`Moment::Date`], taken as is in every
//! time zone. Any other timestamp is an instant (the public demo posts at
//! 04:00, 08:00 and 16:00 UTC).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use rust_decimal::Decimal;
use serde_json::{Map, Value};

use crate::feed_record::{
    AccountSourceKey, BalanceKind, FEED_KIND, FeedAccountRecord, FeedBalance, FeedSnapshot,
    FeedTransaction, FeedWindowRange, IdOrigin, Moment, Producer, RECORD_VERSION, RecordError,
    TransactionStatus,
};

/// The source name `SimpleFIN` records carry.
pub const SOURCE: &str = rustledger_ops::feed::SIMPLEFIN_SOURCE;

/// The `SimpleFIN` protocol version of a response.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProtocolVersion {
    /// v1: `errors`, an `org` per account.
    V1,
    /// v2: `errlist`, `connections`, a `conn_id` per account.
    V2,
}

impl std::fmt::Display for ProtocolVersion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::V1 => "v1",
            Self::V2 => "v2",
        })
    }
}

/// Which shape a `SimpleFIN` input has.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// The raw Bridge response to `GET /accounts`.
    Raw,
    /// One `simplefin` CLI per-account file.
    CliAccountFile,
    /// A `simplefin` CLI `accounts.json` (balances only).
    CliAccountsList,
    /// A directory in the CLI layout.
    CliDirectory {
        /// Whether it holds an `accounts.json`.
        accounts_json: bool,
        /// How many per-account files it holds.
        account_files: usize,
    },
}

/// What [`detect`] found.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Detected {
    /// The shape.
    pub shape: Shape,
    /// The protocol version.
    pub version: ProtocolVersion,
}

impl std::fmt::Display for Detected {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.shape {
            Shape::Raw => write!(f, "raw Bridge response, {}", self.version),
            Shape::CliAccountFile => write!(f, "CLI layout, {}, one account file", self.version),
            Shape::CliAccountsList => {
                write!(f, "CLI layout, {}, accounts.json only", self.version)
            }
            Shape::CliDirectory {
                accounts_json,
                account_files,
            } => write!(
                f,
                "CLI layout, {}, {account_files} account file(s){}",
                self.version,
                if accounts_json {
                    " and accounts.json"
                } else {
                    ", no accounts.json"
                }
            ),
        }
    }
}

/// An error the response reported (`errlist` in v2, `errors` in v1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimplefinError {
    /// The error code (v2), e.g. `con.auth`.
    pub code: Option<String>,
    /// The message.
    pub message: String,
    /// The connection it concerns (v2).
    pub conn_id: Option<String>,
    /// The account it concerns (v2).
    pub account_id: Option<String>,
}

/// As the feed record's error ([`RecordError`]'s `Display`), so the two
/// cannot drift.
impl std::fmt::Display for SimplefinError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        RecordError::from(self).fmt(f)
    }
}

impl From<&SimplefinError> for RecordError {
    fn from(e: &SimplefinError) -> Self {
        Self {
            code: e.code.clone(),
            message: e.message.clone(),
            connection: e.conn_id.clone(),
            account: e.account_id.clone(),
            // A `SimpleFIN` error is about a connection or an account; an
            // unreadable transaction fails the whole document instead.
            source: None,
        }
    }
}

/// A v2 connection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Connection {
    /// Its id.
    pub conn_id: String,
    /// Its name.
    pub name: Option<String>,
}

/// One `SimpleFIN` account.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimplefinAccount {
    /// The account id, matched exactly (it may contain spaces).
    pub id: String,
    /// Its name.
    pub name: Option<String>,
    /// Its connection (v2).
    pub conn_id: Option<String>,
    /// The currency as given: a code, `""`, or a custom-currency URL.
    pub currency: String,
    /// The booked balance.
    pub balance: Decimal,
    /// The available balance, when given.
    pub available_balance: Option<Decimal>,
    /// When the balances were true.
    pub balance_date: jiff::Timestamp,
    /// Its transactions, in file order.
    pub transactions: Vec<SimplefinTransaction>,
}

/// One `SimpleFIN` transaction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimplefinTransaction {
    /// Its id, unique within the account only.
    pub id: String,
    /// When it posted; `None` for `0`, `null` or absent (pending).
    pub posted: Option<jiff::Timestamp>,
    /// The amount; positive is money into the account.
    pub amount: Decimal,
    /// The description.
    pub description: String,
    /// The payee, when given and not empty.
    pub payee: Option<String>,
    /// The memo, when given and not empty.
    pub memo: Option<String>,
    /// When the customer acted, when given.
    pub transacted_at: Option<jiff::Timestamp>,
    /// `pending: true`.
    pub pending: bool,
}

/// A `SimpleFIN` input, read from any shape.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimplefinDocument {
    /// What was found.
    pub detected: Detected,
    /// Errors the response reported.
    pub errors: Vec<SimplefinError>,
    /// The response's `x-api-message` lines.
    pub messages: Vec<String>,
    /// v2 connections.
    pub connections: Vec<Connection>,
    /// The accounts, ordered by id, then connection.
    pub accounts: Vec<SimplefinAccount>,
    /// Where the input was invalid JSON that was read anyway: a line break
    /// inside a string, read as a space. One `file:line: …` note each.
    pub repairs: Vec<String>,
}

impl SimplefinDocument {
    /// How many transactions the document holds.
    #[must_use]
    pub fn transaction_count(&self) -> usize {
        self.accounts.iter().map(|a| a.transactions.len()).sum()
    }
}

/// Why a `SimpleFIN` input could not be read.
#[derive(Debug, thiserror::Error)]
pub enum SimplefinReadError {
    /// A file or directory could not be read.
    #[error("cannot read {path}: {source}")]
    Io {
        /// The path.
        path: String,
        /// The I/O error.
        source: std::io::Error,
    },
    /// The file is not JSON.
    #[error("{path}:{line}:{column}: invalid JSON: {message}")]
    Json {
        /// The file.
        path: String,
        /// The 1-based line.
        line: usize,
        /// The 1-based column.
        column: usize,
        /// What is wrong.
        message: String,
    },
    /// The input is not `SimpleFIN` in a shape this reads.
    #[error("{path}: not a SimpleFIN response: {message}")]
    NotSimplefin {
        /// The file or directory.
        path: String,
        /// Why.
        message: String,
    },
    /// The input is `SimpleFIN`, but a value in it is invalid.
    #[error("{path}: {message}")]
    Invalid {
        /// The file.
        path: String,
        /// What is wrong, naming the account and transaction.
        message: String,
    },
}

/// The name of a CLI layout's balances file.
pub const ACCOUNTS_JSON: &str = "accounts.json";

/// Whether `name` is a CLI layout per-account file name,
/// `transactions_<account-id>.json`.
fn is_account_file_name(name: &str) -> bool {
    name.starts_with("transactions_")
        && Path::new(name)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("json"))
}

/// The shape of `value`, if it is `SimpleFIN` (see the module docs).
#[must_use]
pub fn detect_value(value: &Value) -> Option<Detected> {
    match value {
        Value::Object(o) if o.contains_key("accounts") => {
            let accounts = o.get("accounts")?.as_array()?;
            let marked = ["errors", "errlist", "connections"]
                .iter()
                .any(|k| o.contains_key(*k));
            if accounts.is_empty() && !marked {
                return None;
            }
            // Inside an `accounts` array an account's `transactions` is
            // optional, as the spec has it (a balances-only response omits
            // it): the top-level key and each account's id and balances are
            // signal enough.
            if !accounts.iter().all(is_listed_account_object) {
                return None;
            }
            let v2 = o.contains_key("errlist")
                || o.contains_key("connections")
                || accounts.iter().any(|a| a.get("conn_id").is_some());
            Some(Detected {
                shape: Shape::Raw,
                version: if v2 {
                    ProtocolVersion::V2
                } else {
                    ProtocolVersion::V1
                },
            })
        }
        Value::Object(_) if is_account_object(value) => Some(Detected {
            shape: Shape::CliAccountFile,
            version: ProtocolVersion::V1,
        }),
        Value::Array(items) if !items.is_empty() && items.iter().all(is_account_object) => {
            Some(Detected {
                shape: Shape::CliAccountsList,
                version: ProtocolVersion::V1,
            })
        }
        _ => None,
    }
}

/// An account object: `id`, `balance`, `balance-date` and a
/// `transactions` array. A bare object or array (the CLI shapes) must have
/// the array, which guards against taking other JSON for `SimpleFIN`.
fn is_account_object(value: &Value) -> bool {
    is_listed_account_object(value) && value.get("transactions").is_some_and(Value::is_array)
}

/// An account object in a raw response's `accounts` array: `id`, `balance`
/// and `balance-date`; `transactions`, optional in the spec, must be an
/// array when given.
fn is_listed_account_object(value: &Value) -> bool {
    let Some(o) = value.as_object() else {
        return false;
    };
    o.get("id").is_some_and(Value::is_string)
        && o.contains_key("balance")
        && o.contains_key("balance-date")
        && o.get("transactions").is_none_or(Value::is_array)
}

/// Whether `path` is a `SimpleFIN` input, and in which shape.
///
/// It is one when it is a file that
/// [`detect_value`] recognizes, or a directory with an `accounts.json` or a
/// `transactions_*.json`. `None` when it is not, or cannot be read; reading
/// it ([`read_path`]) says why.
#[must_use]
pub fn detect(path: &Path) -> Option<Detected> {
    if path.is_dir() {
        let (accounts_json, files) = directory_files(path).ok()?;
        if accounts_json.is_none() && files.is_empty() {
            return None;
        }
        return Some(Detected {
            shape: Shape::CliDirectory {
                accounts_json: accounts_json.is_some(),
                account_files: files.len(),
            },
            version: ProtocolVersion::V1,
        });
    }
    let text = std::fs::read_to_string(path).ok()?;
    let (repaired, _) = repair_line_breaks(&text, "");
    let value: Value = serde_json::from_str(&repaired).ok()?;
    detect_value(&value)
}

/// The `accounts.json` and the sorted `transactions_*.json` files of a CLI
/// layout directory.
fn directory_files(dir: &Path) -> std::io::Result<(Option<PathBuf>, Vec<PathBuf>)> {
    let mut accounts_json = None;
    let mut files = Vec::new();
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if !path.is_file() {
            continue;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name == ACCOUNTS_JSON {
            accounts_json = Some(path);
        } else if is_account_file_name(name) {
            files.push(path);
        }
    }
    files.sort();
    Ok((accounts_json, files))
}

/// Read the `SimpleFIN` input at `path`: one file in any shape, or a CLI
/// layout directory.
///
/// # Errors
///
/// When a file cannot be read, is not JSON, is not `SimpleFIN`, or holds an
/// invalid value (each error names the file, and the account and
/// transaction where it can).
pub fn read_path(path: &Path) -> Result<SimplefinDocument, SimplefinReadError> {
    let shown = path.display().to_string();
    if !path.is_dir() {
        let text = std::fs::read_to_string(path).map_err(|source| SimplefinReadError::Io {
            path: shown.clone(),
            source,
        })?;
        return parse_str(&text, &shown);
    }
    let (accounts_json, files) =
        directory_files(path).map_err(|source| SimplefinReadError::Io {
            path: shown.clone(),
            source,
        })?;
    if accounts_json.is_none() && files.is_empty() {
        return Err(SimplefinReadError::NotSimplefin {
            path: shown,
            message: format!("the directory has no {ACCOUNTS_JSON} and no transactions_*.json"),
        });
    }
    let mut repairs = Vec::new();
    let mut per_file: BTreeMap<String, SimplefinAccount> = BTreeMap::new();
    for file in &files {
        let doc = read_file_expecting(file, Shape::CliAccountFile)?;
        repairs.extend(doc.repairs);
        for account in doc.accounts {
            if per_file.contains_key(&account.id) {
                return Err(SimplefinReadError::Invalid {
                    path: shown,
                    message: format!(
                        "account {:?} has more than one transactions file",
                        account.id
                    ),
                });
            }
            per_file.insert(account.id.clone(), account);
        }
    }
    if let Some(accounts_file) = &accounts_json {
        let doc = read_file_expecting(accounts_file, Shape::CliAccountsList)?;
        repairs.extend(doc.repairs);
        for listed in doc.accounts {
            match per_file.get_mut(&listed.id) {
                // The account's own file holds its transactions and balance;
                // `accounts.json` adds only what that file lacks.
                Some(account) => account.available_balance = listed.available_balance,
                None => {
                    per_file.insert(listed.id.clone(), listed);
                }
            }
        }
    }
    Ok(SimplefinDocument {
        detected: Detected {
            shape: Shape::CliDirectory {
                accounts_json: accounts_json.is_some(),
                account_files: files.len(),
            },
            version: ProtocolVersion::V1,
        },
        errors: Vec::new(),
        messages: Vec::new(),
        connections: Vec::new(),
        accounts: per_file.into_values().collect(),
        repairs,
    })
}

/// Read one file of a CLI layout directory, which must have `shape`.
fn read_file_expecting(path: &Path, shape: Shape) -> Result<SimplefinDocument, SimplefinReadError> {
    let shown = path.display().to_string();
    let text = std::fs::read_to_string(path).map_err(|source| SimplefinReadError::Io {
        path: shown.clone(),
        source,
    })?;
    let doc = parse_str(&text, &shown)?;
    if doc.detected.shape != shape {
        return Err(SimplefinReadError::NotSimplefin {
            path: shown,
            message: format!(
                "expected a {} in a CLI layout directory, found a {}",
                match shape {
                    Shape::CliAccountsList => "list of accounts",
                    _ => "single account",
                },
                doc.detected
            ),
        });
    }
    Ok(doc)
}

/// Parse one `SimpleFIN` document from `text`; `origin` names it in errors
/// and repair notes.
///
/// # Errors
///
/// As [`read_path`].
pub fn parse_str(text: &str, origin: &str) -> Result<SimplefinDocument, SimplefinReadError> {
    let (repaired, repairs) = repair_line_breaks(text, origin);
    let value: Value = serde_json::from_str(&repaired).map_err(|e| SimplefinReadError::Json {
        path: origin.to_string(),
        line: e.line(),
        column: e.column(),
        message: e.to_string(),
    })?;
    let detected = detect_value(&value).ok_or_else(|| SimplefinReadError::NotSimplefin {
        path: origin.to_string(),
        message: "expected an `accounts` response (each account with `id`, `balance` and \
                  `balance-date`), or an account object or an array of accounts (each also with \
                  `transactions`)"
            .into(),
    })?;
    let invalid = |message: String| SimplefinReadError::Invalid {
        path: origin.to_string(),
        message,
    };
    let mut doc = SimplefinDocument {
        detected,
        errors: Vec::new(),
        messages: Vec::new(),
        connections: Vec::new(),
        accounts: Vec::new(),
        repairs,
    };
    let account_values: Vec<&Value> = match (&value, detected.shape) {
        (Value::Object(o), Shape::Raw) => {
            doc.errors = read_errors(o).map_err(invalid)?;
            doc.messages = read_messages(o.get("x-api-message")).map_err(invalid)?;
            doc.connections = o
                .get("connections")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|c| {
                    Some(Connection {
                        conn_id: c.get("conn_id")?.as_str()?.to_string(),
                        name: c.get("name").and_then(Value::as_str).map(str::to_string),
                    })
                })
                .collect();
            o["accounts"].as_array().into_iter().flatten().collect()
        }
        (Value::Array(items), _) => items.iter().collect(),
        (single, _) => vec![single],
    };
    for account in account_values {
        doc.accounts.push(read_account(account).map_err(invalid)?);
    }
    // An account id is unique only within its connection (v2), so the same
    // id under two connections is two accounts.
    doc.accounts
        .sort_by(|a, b| a.id.cmp(&b.id).then_with(|| a.conn_id.cmp(&b.conn_id)));
    if let Some(w) = doc
        .accounts
        .windows(2)
        .find(|w| w[0].id == w[1].id && w[0].conn_id == w[1].conn_id)
    {
        return Err(invalid(match &w[0].conn_id {
            Some(c) => format!("account {:?} is listed twice in connection {c:?}", w[0].id),
            None => format!("account {:?} is listed twice", w[0].id),
        }));
    }
    Ok(doc)
}

/// `errlist` (v2), else `errors` (v1): objects or plain strings. v2
/// deprecates `errors`, and a server that still fills it alongside
/// `errlist` repeats the same errors there, so it is read only when
/// `errlist` is absent.
fn read_errors(o: &Map<String, Value>) -> Result<Vec<SimplefinError>, String> {
    let key = if o.contains_key("errlist") {
        "errlist"
    } else {
        "errors"
    };
    let Some(list) = o.get(key) else {
        return Ok(Vec::new());
    };
    let Some(list) = list.as_array() else {
        return Err(format!("`{key}` is not a list"));
    };
    Ok(list
        .iter()
        .map(|item| {
            let text = |k: &str| item.get(k).and_then(Value::as_str).map(clean_text);
            match item {
                Value::String(s) => SimplefinError {
                    code: None,
                    message: clean_text(s),
                    conn_id: None,
                    account_id: None,
                },
                Value::Object(_) => SimplefinError {
                    code: text("code"),
                    message: text("msg")
                        .or_else(|| text("message"))
                        .unwrap_or_else(|| clean_text(&item.to_string())),
                    conn_id: text("conn_id"),
                    account_id: text("account_id"),
                },
                other => SimplefinError {
                    code: None,
                    message: clean_text(&other.to_string()),
                    conn_id: None,
                    account_id: None,
                },
            }
        })
        .collect())
}

/// Text from the feed with every character that can change how a terminal
/// shows the text around it ([`rustledger_core::format::is_display_unsafe`]:
/// controls, bidirectional overrides, line separators) taken out, a
/// whitespace one as a space. Names, descriptions, payees, memos and the
/// response's error and API messages reach the terminal and the ledger, and
/// a bridge's text is untrusted.
fn clean_text(s: &str) -> String {
    if !s.chars().any(rustledger_core::format::is_display_unsafe) {
        return s.to_string();
    }
    s.chars()
        .filter_map(|c| match c {
            c if !rustledger_core::format::is_display_unsafe(c) => Some(c),
            c if c.is_whitespace() => Some(' '),
            _ => None,
        })
        .collect()
}

/// `x-api-message`: a string or a list of strings.
fn read_messages(value: Option<&Value>) -> Result<Vec<String>, String> {
    match value {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(Value::String(s)) => Ok(vec![clean_text(s)]),
        Some(Value::Array(items)) => Ok(items
            .iter()
            .map(|v| {
                v.as_str()
                    .map_or_else(|| clean_text(&v.to_string()), clean_text)
            })
            .collect()),
        Some(other) => Err(format!("`x-api-message` is {other}, not text")),
    }
}

fn read_account(value: &Value) -> Result<SimplefinAccount, String> {
    let id = value
        .get("id")
        .and_then(Value::as_str)
        .ok_or("an account has no string `id`")?
        .to_string();
    let at = |e: String| format!("account {id:?}: {e}");
    let text = |key: &str| -> Result<Option<String>, String> {
        match value.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(Value::String(s)) => Ok(Some(clean_text(s))),
            Some(other) => Err(format!("`{key}` is {other}, not a string")),
        }
    };
    let name = text("name").map_err(at)?;
    let conn_id = text("conn_id").map_err(at)?;
    // Absent is the same as empty: there is no currency, and the converter
    // must not invent one.
    let currency = text("currency").map_err(at)?.unwrap_or_default();
    let balance = decimal(value.get("balance"), "balance")
        .map_err(at)?
        .ok_or_else(|| at("`balance` is missing".into()))?;
    let available_balance =
        decimal(value.get("available-balance"), "available-balance").map_err(at)?;
    let balance_date = timestamp(value.get("balance-date"), "balance-date")
        .map_err(at)?
        .ok_or_else(|| at("`balance-date` is missing or 0".into()))?;
    let mut transactions = Vec::new();
    for txn in value
        .get("transactions")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        transactions.push(read_transaction(txn).map_err(at)?);
    }
    Ok(SimplefinAccount {
        id,
        name,
        conn_id,
        currency,
        balance,
        available_balance,
        balance_date,
        transactions,
    })
}

fn read_transaction(value: &Value) -> Result<SimplefinTransaction, String> {
    let id = match value.get("id") {
        Some(Value::String(s)) => s.clone(),
        Some(Value::Number(n)) => n.to_string(),
        _ => return Err("a transaction has no `id`".into()),
    };
    let at = |e: String| format!("transaction {id:?}: {e}");
    let text = |key: &str| -> Result<Option<String>, String> {
        match value.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(Value::String(s)) if clean_text(s).trim().is_empty() => Ok(None),
            Some(Value::String(s)) => Ok(Some(clean_text(s))),
            Some(other) => Err(format!("`{key}` is {other}, not a string")),
        }
    };
    let amount = decimal(value.get("amount"), "amount")
        .map_err(at)?
        .ok_or_else(|| at("`amount` is missing".into()))?;
    let pending = match value.get("pending") {
        None | Some(Value::Null) => false,
        Some(Value::Bool(b)) => *b,
        Some(other) => return Err(at(format!("`pending` is {other}, not true or false"))),
    };
    Ok(SimplefinTransaction {
        posted: timestamp(value.get("posted"), "posted").map_err(at)?,
        amount,
        description: text("description").map_err(at)?.unwrap_or_default(),
        payee: text("payee").map_err(at)?,
        memo: text("memo").map_err(at)?,
        transacted_at: timestamp(value.get("transacted_at"), "transacted_at").map_err(at)?,
        pending,
        id,
    })
}

/// A decimal-string field. A JSON number is refused: it would have gone
/// through a float, and the protocol sends strings.
fn decimal(value: Option<&Value>, key: &str) -> Result<Option<Decimal>, String> {
    match value {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) => s
            .trim()
            .parse::<Decimal>()
            .map(Some)
            .map_err(|e| format!("`{key}` {s:?} is not a decimal: {e}")),
        Some(other) => Err(format!("`{key}` is {other}, not a decimal string")),
    }
}

/// A timestamp: epoch seconds (raw shape) or an ISO-8601 string (CLI
/// layout). `0`, `null` and absent are `None`.
fn timestamp(value: Option<&Value>, key: &str) -> Result<Option<jiff::Timestamp>, String> {
    match value {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Number(n)) => {
            let secs = n
                .as_i64()
                .ok_or_else(|| format!("`{key}` {n} is not whole seconds"))?;
            if secs == 0 {
                return Ok(None);
            }
            jiff::Timestamp::from_second(secs)
                .map(Some)
                .map_err(|e| format!("`{key}` {n}: {e}"))
        }
        Some(Value::String(s)) if s.trim() == "0" || s.trim().is_empty() => Ok(None),
        Some(Value::String(s)) => s
            .trim()
            .parse::<jiff::Timestamp>()
            .map(Some)
            .map_err(|e| format!("`{key}` {s:?} is not a timestamp: {e}")),
        Some(other) => Err(format!("`{key}` is {other}, not a timestamp")),
    }
}

/// Replace each line break inside a JSON string with a space, noting the
/// file and line of each (the `simplefin` CLI writes them; strict JSON
/// refuses them). Text outside strings is untouched, so valid JSON comes
/// back unchanged.
fn repair_line_breaks(text: &str, origin: &str) -> (String, Vec<String>) {
    if !text.contains(['\n', '\r']) {
        return (text.to_string(), Vec::new());
    }
    let mut out = String::with_capacity(text.len());
    let mut repairs = Vec::new();
    let (mut in_string, mut escaped) = (false, false);
    let mut line = 1usize;
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\n' {
            line += 1;
        }
        if in_string {
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_string = false;
            } else if c == '\n' || c == '\r' {
                // `\r\n` is one break: one space, one note.
                let break_line = if c == '\r' { line } else { line - 1 };
                if c == '\r' && chars.peek() == Some(&'\n') {
                    chars.next();
                    line += 1;
                }
                repairs.push(format!(
                    "{origin}:{break_line}: a line break inside a JSON string was read as a space \
                     (the simplefin CLI writes these)"
                ));
                out.push(' ');
                continue;
            }
        } else if c == '"' {
            in_string = true;
        }
        out.push(c);
    }
    (out, repairs)
}

/// The noon convention: Bridge sends exactly `12:00:00` UTC for a date with
/// no time, so that timestamp is a [`Moment::Date`]; any other is an
/// instant.
#[must_use]
pub fn moment(ts: jiff::Timestamp) -> Moment {
    let utc = jiff::tz::TimeZone::UTC.to_datetime(ts);
    if utc.time() == jiff::civil::time(12, 0, 0, 0) {
        Moment::Date(utc.date())
    } else {
        Moment::Instant(ts)
    }
}

/// Convert a `SimpleFIN` document to a feed snapshot record.
///
/// `pending: true`, or a `posted` of `0`, is a pending transaction with no
/// posting moment. The window is the first and last posted moments actually
/// returned (Bridge filters on `transacted_at`, at day precision, so the
/// request's dates say nothing reliable, bridge-issues #19). The as-of
/// moment is the newest balance date. A currency that is not a commodity
/// (`""`, a custom-currency URL) is `None`, kept in `source_currency`.
#[must_use]
pub fn to_feed_snapshot(doc: &SimplefinDocument) -> FeedSnapshot {
    let mut first: Option<jiff::Timestamp> = None;
    let mut last: Option<jiff::Timestamp> = None;
    let mut accounts = Vec::new();
    for a in &doc.accounts {
        let valid = rustledger_parser::is_valid_currency(&a.currency);
        let mut balances = vec![FeedBalance {
            kind: BalanceKind::Booked,
            amount: a.balance,
            at: moment(a.balance_date),
        }];
        if let Some(available) = a.available_balance {
            balances.push(FeedBalance {
                kind: BalanceKind::Available,
                amount: available,
                at: moment(a.balance_date),
            });
        }
        let transactions = a
            .transactions
            .iter()
            .map(|t| {
                let posted = if t.pending { None } else { t.posted };
                if let Some(p) = posted {
                    first = Some(first.map_or(p, |f| f.min(p)));
                    last = Some(last.map_or(p, |l| l.max(p)));
                }
                FeedTransaction {
                    id: t.id.clone(),
                    id_origin: IdOrigin::Aggregator,
                    status: if posted.is_some() {
                        TransactionStatus::Booked
                    } else {
                        TransactionStatus::Pending
                    },
                    posted: posted.map(moment),
                    transacted: t.transacted_at.map(moment),
                    amount: t.amount,
                    description: t.description.clone(),
                    payee: t.payee.clone(),
                    memo: t.memo.clone(),
                }
            })
            .collect();
        accounts.push(FeedAccountRecord {
            key: AccountSourceKey {
                source: SOURCE.to_string(),
                connection: a.conn_id.clone(),
                account: a.id.clone(),
            },
            name: a.name.clone(),
            currency: valid.then(|| a.currency.clone()),
            source_currency: (!valid).then(|| a.currency.clone()),
            balances,
            transactions,
        });
    }
    FeedSnapshot {
        version: RECORD_VERSION.to_string(),
        kind: FEED_KIND.to_string(),
        producer: Producer {
            name: format!("rledger simplefin ({})", doc.detected),
            version: None,
        },
        window: first.zip(last).map(|(f, l)| FeedWindowRange {
            first_posted: moment(f),
            last_posted: moment(l),
        }),
        as_of: doc
            .accounts
            .iter()
            .map(|a| a.balance_date)
            .max()
            .map(moment),
        errors: doc.errors.iter().map(RecordError::from).collect(),
        messages: doc.messages.clone(),
        accounts,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn test_detect_value_shapes_and_versions() {
        let account = json!({"id": "ACT-1", "currency": "USD", "balance": "1.00",
            "balance-date": 1, "transactions": []});
        let raw_v1 = json!({"errors": [], "accounts": [account]});
        let raw_v2 = json!({"errlist": [], "accounts": [account], "connections": []});
        assert_eq!(
            detect_value(&raw_v1),
            Some(Detected {
                shape: Shape::Raw,
                version: ProtocolVersion::V1
            })
        );
        assert_eq!(detect_value(&raw_v2).unwrap().version, ProtocolVersion::V2);
        assert_eq!(detect_value(&account).unwrap().shape, Shape::CliAccountFile);
        assert_eq!(
            detect_value(&json!([account])).unwrap().shape,
            Shape::CliAccountsList
        );
        // Other JSON is not SimpleFIN.
        assert_eq!(detect_value(&json!({"accounts": []})), None);
        assert_eq!(detect_value(&json!({"id": "x", "transactions": []})), None);
        assert_eq!(detect_value(&json!([])), None);
        assert_eq!(
            detect_value(&json!({"version": "rustledger-record/0.1-draft"})),
            None
        );
    }

    #[test]
    fn test_parse_str_repairs_a_line_break_and_names_the_line() {
        let text = "{\n  \"id\": \"ACT-1\",\n  \"name\": \"Joint\nChecking\",\n  \"balance\": \"1.00\",\n  \"balance-date\": 1796947200,\n  \"transactions\": []\n}\n";
        let doc = parse_str(text, "t.json").unwrap();
        assert_eq!(doc.accounts[0].name.as_deref(), Some("Joint Checking"));
        assert_eq!(doc.repairs.len(), 1);
        assert!(
            doc.repairs[0].starts_with("t.json:3: a line break"),
            "{:?}",
            doc.repairs
        );
    }

    #[test]
    fn test_parse_str_json_error_names_line_and_column() {
        let err = parse_str("{\n  \"accounts\": [,]\n}", "bad.json").unwrap_err();
        assert!(err.to_string().starts_with("bad.json:2:"), "{err}");
    }

    #[test]
    fn test_parse_str_invalid_values_name_the_account_and_transaction() {
        let text = r#"{"errors": [], "accounts": [{"id": "ACT-1", "currency": "USD",
            "balance": "1.00", "balance-date": 1796947200,
            "transactions": [{"id": "T-9", "posted": 1, "amount": 4.5, "description": ""}]}]}"#;
        let err = parse_str(text, "r.json").unwrap_err().to_string();
        assert!(
            err.contains(
                "account \"ACT-1\": transaction \"T-9\": `amount` is 4.5, not a decimal string"
            ),
            "{err}"
        );
    }

    #[test]
    fn test_moment_noon_is_a_date() {
        // 2026-11-30T12:00:00Z
        let noon = jiff::Timestamp::from_second(1_796_040_000).unwrap();
        assert_eq!(moment(noon).to_string(), "2026-11-30");
        let four = jiff::Timestamp::from_second(1_796_097_600).unwrap();
        assert!(matches!(moment(four), Moment::Instant(_)));
    }

    #[test]
    fn test_to_feed_snapshot_pending_and_currency() {
        let text = r#"{"errlist": [{"code": "con.auth", "msg": "Authentication required",
              "conn_id": "CON-2"}],
            "x-api-message": ["hello"],
            "accounts": [{"id": "ACT-1", "currency": "", "balance": "1.00",
            "balance-date": 1796947200, "conn_id": "CON-1",
            "transactions": [
              {"id": "T-1", "posted": 0, "amount": "-1.00", "description": "hold",
               "transacted_at": 1796040000, "pending": true},
              {"id": "T-2", "posted": 1796040000, "amount": "-2.00", "description": "x"}]}]}"#;
        let snap = to_feed_snapshot(&parse_str(text, "r.json").unwrap());
        let account = &snap.accounts[0];
        assert_eq!(account.currency, None);
        assert_eq!(account.source_currency.as_deref(), Some(""));
        assert_eq!(account.transactions[0].status, TransactionStatus::Pending);
        assert_eq!(account.transactions[0].posted, None);
        assert_eq!(account.transactions[1].status, TransactionStatus::Booked);
        assert_eq!(snap.errors[0].connection.as_deref(), Some("CON-2"));
        assert_eq!(snap.messages, ["hello"]);
        let window = snap.window.unwrap();
        assert_eq!(window.first_posted.to_string(), "2026-11-30");
    }

    #[test]
    fn test_parse_str_same_account_id_under_two_connections() {
        // An account id is unique only within its connection (v2).
        let text = r#"{"errlist": [], "connections": [{"conn_id": "CON-A"}, {"conn_id": "CON-B"}],
            "accounts": [
              {"id": "1", "conn_id": "CON-B", "currency": "USD", "balance": "2.00",
               "balance-date": 1796947200, "transactions": []},
              {"id": "1", "conn_id": "CON-A", "currency": "USD", "balance": "1.00",
               "balance-date": 1796947200, "transactions": []}]}"#;
        let doc = parse_str(text, "r.json").unwrap();
        let keys: Vec<(&str, Option<&str>)> = doc
            .accounts
            .iter()
            .map(|a| (a.id.as_str(), a.conn_id.as_deref()))
            .collect();
        assert_eq!(keys, [("1", Some("CON-A")), ("1", Some("CON-B"))]);
        // Twice in one connection is still refused, naming it.
        let twice = text.replace(
            "\"conn_id\": \"CON-B\", \"currency\"",
            "\"conn_id\": \"CON-A\", \"currency\"",
        );
        let err = parse_str(&twice, "r.json").unwrap_err().to_string();
        assert!(
            err.contains("account \"1\" is listed twice in connection \"CON-A\""),
            "{err}"
        );
    }

    #[test]
    fn test_detect_value_account_without_transactions() {
        // `transactions` is optional on an account in a response.
        let balances_only = json!({"errors": [], "accounts": [
            {"id": "ACT-1", "currency": "USD", "balance": "1.00", "balance-date": 1_796_947_200}]});
        assert_eq!(detect_value(&balances_only).unwrap().shape, Shape::Raw);
        let doc = parse_str(&balances_only.to_string(), "r.json").unwrap();
        assert!(doc.accounts[0].transactions.is_empty());
        // A bare account object still needs it: other JSON is not taken.
        assert_eq!(
            detect_value(&json!({"id": "x", "balance": "1", "balance-date": 1})),
            None
        );
        // A `transactions` that is not a list is not an account.
        let bad = json!({"accounts": [{"id": "A", "balance": "1", "balance-date": 1,
            "transactions": 3}]});
        assert_eq!(detect_value(&bad), None);
    }

    #[test]
    fn test_read_errors_reads_errlist_and_not_the_deprecated_errors_too() {
        let both = json!({"errlist": [{"code": "con.auth", "msg": "Bank B needs reauth",
            "conn_id": "CON-B"}], "errors": ["Bank B needs reauth"]});
        let errors = read_errors(both.as_object().unwrap()).unwrap();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(
            errors[0].to_string(),
            "[con.auth] Bank B needs reauth (connection CON-B)"
        );
        // v1: only `errors`.
        let v1 = json!({"errors": ["down"]});
        assert_eq!(
            read_errors(v1.as_object().unwrap()).unwrap()[0].message,
            "down"
        );
    }

    #[test]
    fn test_parse_str_strips_control_characters_from_feed_text() {
        let text = r#"{"errlist": [{"code": "x", "msg": "\u001b]0;pwned\u0007cleared"}],
            "x-api-message": "\u001b[31mRED",
            "accounts": [{"id": "Z", "name": "\u001b[5mblink\u202e", "currency": "USD",
            "balance": "1.00", "balance-date": 1796947200, "transactions": [
              {"id": "T", "posted": 1796040000, "amount": "-1.00",
               "description": "A\tB\u009bC", "payee": "\u001b[2J", "memo": "m\u2028n"}]}]}"#;
        let doc = parse_str(text, "r.json").unwrap();
        assert_eq!(doc.accounts[0].name.as_deref(), Some("[5mblink"));
        let t = &doc.accounts[0].transactions[0];
        assert_eq!(t.description, "A BC");
        assert_eq!(t.payee.as_deref(), Some("[2J"));
        assert_eq!(t.memo.as_deref(), Some("m n"));
        assert_eq!(doc.errors[0].message, "]0;pwnedcleared");
        assert_eq!(doc.messages, ["[31mRED"]);
    }
}
