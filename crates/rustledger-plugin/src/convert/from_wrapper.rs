//! Conversion from plugin serialization types to core directives.

use rustledger_core::{
    Amount, Balance, Close, Commodity, CostSpec, Custom, Decimal, Document, Event,
    IncompleteAmount, MetaValue, NaiveDate, Note, Open, Pad, Posting, Price, PriceAnnotation,
    Query, Span, Spanned, Transaction,
};

use crate::types::{
    AmountData, BalanceData, CloseData, CommodityData, CostData, CustomData, DocumentData,
    EventData, MetaValueData, NoteData, OpenData, PadData, PostingData, PriceAnnotationData,
    PriceData, QueryData, TransactionData,
};

use super::ConversionError;

pub(super) fn data_to_transaction(
    data: &TransactionData,
    date: NaiveDate,
    stated_totals: bool,
) -> Result<Transaction, ConversionError> {
    let flag = match data.flag.as_str() {
        "*" => '*',
        "!" => '!',
        "P" => 'P',
        other => {
            // Reject empty AND multi-character flags rather than silently
            // truncating (e.g. "txn" -> 't') — symmetric with the span/cost
            // reject-don't-truncate discipline elsewhere in this module, and
            // with the core flag being a single `char`.
            let mut chars = other.chars();
            match (chars.next(), chars.next()) {
                (Some(c), None) => c,
                _ => return Err(ConversionError::InvalidFlag(other.to_string())),
            }
        }
    };

    let postings = data
        .postings
        .iter()
        .map(|p| data_to_spanned_posting(p, stated_totals))
        .collect::<Result<Vec<_>, _>>()?;

    let meta = data
        .metadata
        .iter()
        .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
        .collect();

    Ok(Transaction {
        date,
        flag,
        payee: data.payee.as_ref().map(|p| p.as_str().into()),
        narration: data.narration.as_str().into(),
        extras: rustledger_core::TransactionExtras::from_parts(
            data.tags.iter().map(|t| t.as_str().into()).collect(),
            data.links.iter().map(|l| l.as_str().into()).collect(),
            Default::default(),
        ),
        meta,
        postings,
    })
}

pub(super) fn data_to_posting(
    data: &PostingData,
    stated_totals: bool,
) -> Result<Posting, ConversionError> {
    let units = data
        .units
        .as_ref()
        .map(data_to_incomplete_amount)
        .transpose()?;
    // Thread the parsed units into the cost bridge so PerUnitFromTotal
    // can validate the per_unit/total/units consistency invariant. A
    // plugin that mutates one half without the other gets caught at
    // the boundary instead of silently corrupting inventory state.
    let units_number = units.as_ref().and_then(IncompleteAmount::number);
    let cost = data
        .cost
        .as_ref()
        .map(|c| data_to_cost(c, units_number, stated_totals))
        .transpose()?;
    let price = data
        .price
        .as_ref()
        .map(data_to_price_annotation)
        .transpose()?;
    let flag = data.flag.as_ref().and_then(|s| s.chars().next());

    let meta = data
        .metadata
        .iter()
        .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
        .collect();

    Ok(Posting {
        account: data.account.clone().into(),
        units,
        cost: cost.map(Box::new),
        price: price.map(Box::new),
        flag,
        meta,
        comments: rustledger_core::PostingComments::new(),
        booking: Default::default(),
        solved: rustledger_core::SolvedNumbers::NONE,
    })
}

/// Convert plugin wire-format data into a [`Spanned<Posting>`], preserving
/// the source span the host attached on input. Postings the plugin
/// synthesized (with `data.span == None`) round-trip as
/// [`Spanned::synthesized`].
pub(super) fn data_to_spanned_posting(
    data: &PostingData,
    stated_totals: bool,
) -> Result<Spanned<Posting>, ConversionError> {
    let posting = data_to_posting(data, stated_totals)?;
    match data.span {
        Some(s) => {
            // A span holds offsets up to `Span::MAX_OFFSET` (4 GiB, the
            // longest source the parser reads). A plugin can return any
            // `u64`; surface a clear error for one past that rather than
            // panicking or truncating to a wrong span.
            let span = usize::try_from(s.start)
                .ok()
                .zip(usize::try_from(s.end).ok())
                .and_then(|(start, end)| Span::try_new(start, end))
                .ok_or_else(|| {
                    ConversionError::SpanOverflow(format!(
                        "PostingData.span ({}..{}) is past the largest source offset ({})",
                        s.start,
                        s.end,
                        Span::MAX_OFFSET
                    ))
                })?;
            Ok(Spanned::new(posting, span).with_file_id(s.file_id as usize))
        }
        None => Ok(Spanned::synthesized(posting)),
    }
}

pub(super) fn data_to_incomplete_amount(
    data: &AmountData,
) -> Result<IncompleteAmount, ConversionError> {
    if data.number.is_empty() && !data.currency.is_empty() {
        Ok(IncompleteAmount::CurrencyOnly(data.currency.clone().into()))
    } else if !data.number.is_empty() && data.currency.is_empty() {
        let number = Decimal::from_str_exact(&data.number)
            .map_err(|_| ConversionError::InvalidNumber(data.number.clone()))?;
        Ok(IncompleteAmount::NumberOnly(number))
    } else {
        let amount = data_to_amount(data)?;
        Ok(IncompleteAmount::Complete(amount))
    }
}

pub(super) fn data_to_amount(data: &AmountData) -> Result<Amount, ConversionError> {
    let number = Decimal::from_str_exact(&data.number)
        .map_err(|_| ConversionError::InvalidNumber(data.number.clone()))?;
    Ok(Amount::new(number, &data.currency))
}

/// `stated_totals` is the ledger's `use_total_cost_lot_matching`: only then
/// is a `PerUnitFromTotal` whose total is the one the author stated accepted
/// (`BookedCost::try_new_for`); otherwise the check is `try_new`'s, strict.
pub(super) fn data_to_cost(
    data: &CostData,
    units_number: Option<Decimal>,
    stated_totals: bool,
) -> Result<CostSpec, ConversionError> {
    use crate::types::CostNumberData;
    let parse = |s: &String| {
        Decimal::from_str_exact(s).map_err(|_| ConversionError::InvalidNumber(s.clone()))
    };
    let number = match &data.number {
        Some(CostNumberData::PerUnit { value: s }) => {
            Some(rustledger_core::CostNumber::PerUnit { value: parse(s)? })
        }
        Some(CostNumberData::Total { value: s }) => {
            Some(rustledger_core::CostNumber::Total { value: parse(s)? })
        }
        Some(CostNumberData::Compound { per_unit, total }) => {
            Some(rustledger_core::CostNumber::Compound {
                per_unit: parse(per_unit)?,
                total: parse(total)?,
            })
        }
        Some(CostNumberData::PerUnitFromTotal { per_unit, total }) => {
            let per_unit_d = parse(per_unit)?;
            let total_d = parse(total)?;
            // `PerUnitFromTotal` is the post-booking shape by
            // definition — a posting with it must already have units
            // (the booker put them there). A plugin that emits this
            // variant without units is malformed; reject with a typed
            // error that distinguishes "missing" from "inconsistent"
            // so plugin authors get an actionable diagnostic. The
            // booker does NOT re-validate plugin-supplied
            // `PerUnitFromTotal` later — pattern matches read
            // `b.per_unit` / `b.total` without checking consistency
            // (review B-3.2 / B-4.2).
            let units = units_number.ok_or(ConversionError::PerUnitFromTotalMissingUnits {
                per_unit: per_unit_d,
                total: total_d,
            })?;
            // Strict unless the ledger sets `use_total_cost_lot_matching`: a
            // total-only sale booked under it keeps its lot's per-unit cost
            // beside the total as written (beancount#1055), and must
            // round-trip there.
            let booked = rustledger_core::BookedCost::try_new_for(
                per_unit_d,
                total_d,
                units,
                stated_totals,
            )?;
            Some(rustledger_core::CostNumber::PerUnitFromTotal(booked))
        }
        None => None,
    };

    let date = data
        .date
        .as_ref()
        .map(|s| s.parse::<NaiveDate>())
        .transpose()
        .map_err(|_| ConversionError::InvalidDate(data.date.clone().unwrap_or_default()))?;

    Ok(CostSpec {
        number,
        currency: data.currency.as_ref().map(|c| c.clone().into()),
        date,
        label: data.label.clone(),
        merge: data.merge,
    })
}

pub(super) fn data_to_price_annotation(
    data: &PriceAnnotationData,
) -> Result<PriceAnnotation, ConversionError> {
    if let Some(amount_data) = &data.amount {
        let amount = data_to_amount(amount_data)?;
        if data.is_total {
            Ok(PriceAnnotation::total(amount))
        } else {
            Ok(PriceAnnotation::unit(amount))
        }
    } else if data.number.is_some() || data.currency.is_some() {
        // Incomplete price
        let incomplete = if let (Some(num_str), Some(cur)) = (&data.number, &data.currency) {
            let number = Decimal::from_str_exact(num_str)
                .map_err(|_| ConversionError::InvalidNumber(num_str.clone()))?;
            IncompleteAmount::Complete(Amount::new(number, cur))
        } else if let Some(num_str) = &data.number {
            let number = Decimal::from_str_exact(num_str)
                .map_err(|_| ConversionError::InvalidNumber(num_str.clone()))?;
            IncompleteAmount::NumberOnly(number)
        } else if let Some(cur) = &data.currency {
            IncompleteAmount::CurrencyOnly(cur.clone().into())
        } else {
            unreachable!()
        };
        if data.is_total {
            Ok(PriceAnnotation::total_incomplete(incomplete))
        } else {
            Ok(PriceAnnotation::unit_incomplete(incomplete))
        }
    } else {
        // Empty price
        if data.is_total {
            Ok(PriceAnnotation::total_empty())
        } else {
            Ok(PriceAnnotation::unit_empty())
        }
    }
}

pub(super) fn data_to_meta_value(data: &MetaValueData) -> MetaValue {
    match data {
        MetaValueData::String(s) => MetaValue::String(s.clone()),
        MetaValueData::Number(s) => {
            if let Ok(n) = Decimal::from_str_exact(s) {
                MetaValue::Number(n)
            } else {
                MetaValue::String(s.clone())
            }
        }
        MetaValueData::Date(s) => {
            if let Ok(d) = s.parse::<NaiveDate>() {
                MetaValue::Date(d)
            } else {
                MetaValue::String(s.clone())
            }
        }
        // Bridge from String-typed wire format into the host's typed
        // newtypes. `From<&str>` wraps the string in a fresh `Arc<str>`
        // (it does NOT consult an interner). Cross-file/cross-plugin
        // canonicalization to a single `Arc<str>` per string happens
        // later in `rustledger_loader::dedup::reintern_directives`,
        // which walks meta payloads via `intern_meta`.
        MetaValueData::Account(s) => MetaValue::Account(s.as_str().into()),
        MetaValueData::Currency(s) => MetaValue::Currency(s.as_str().into()),
        MetaValueData::Tag(s) => MetaValue::Tag(s.as_str().into()),
        MetaValueData::Link(s) => MetaValue::Link(s.as_str().into()),
        MetaValueData::Amount(a) => {
            if let Ok(amount) = data_to_amount(a) {
                MetaValue::Amount(amount)
            } else {
                MetaValue::String(format!("{} {}", a.number, a.currency))
            }
        }
        MetaValueData::Bool(b) => MetaValue::Bool(*b),
    }
}

pub(super) fn data_to_balance(
    data: &BalanceData,
    date: NaiveDate,
) -> Result<Balance, ConversionError> {
    let amount = data_to_amount(&data.amount)?;
    let tolerance = data
        .tolerance
        .as_ref()
        .map(|s| Decimal::from_str_exact(s))
        .transpose()
        .map_err(|_| ConversionError::InvalidNumber(data.tolerance.clone().unwrap_or_default()))?;

    let meta: rustledger_core::MetaMap = data
        .metadata
        .iter()
        .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
        .collect();
    let mut balance = Balance::new(date, data.account.clone(), amount).with_meta(meta);
    balance.set_tolerance(tolerance);
    Ok(balance)
}

pub(super) fn data_to_open(data: &OpenData, date: NaiveDate) -> Open {
    Open {
        date,
        account: data.account.clone().into(),
        currencies: data.currencies.iter().map(|c| c.clone().into()).collect(),
        booking: data.booking.as_deref().map(Into::into),
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    }
}

pub(super) fn data_to_close(data: &CloseData, date: NaiveDate) -> Close {
    Close {
        date,
        account: data.account.clone().into(),
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    }
}

pub(super) fn data_to_commodity(data: &CommodityData, date: NaiveDate) -> Commodity {
    Commodity {
        date,
        currency: data.currency.clone().into(),
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    }
}

pub(super) fn data_to_pad(data: &PadData, date: NaiveDate) -> Pad {
    Pad {
        date,
        account: data.account.clone().into(),
        source_account: data.source_account.clone().into(),
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    }
}

pub(super) fn data_to_event(data: &EventData, date: NaiveDate) -> Event {
    Event {
        date,
        event_type: data.event_type.clone(),
        value: data.value.clone(),
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    }
}

pub(super) fn data_to_note(data: &NoteData, date: NaiveDate) -> Note {
    Note {
        date,
        account: data.account.clone().into(),
        comment: data.comment.clone(),
        // Carried since ABI version 2 (#2573); before it a note lost its
        // tags (a `pushtag` block's included) in any plugin.
        tags: data.tags.iter().map(|t| t.as_str().into()).collect(),
        links: data.links.iter().map(|l| l.as_str().into()).collect(),
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    }
}

pub(super) fn data_to_document(data: &DocumentData, date: NaiveDate) -> Document {
    Document {
        date,
        account: data.account.clone().into(),
        path: data.path.clone(),
        tags: data.tags.iter().map(|t| t.as_str().into()).collect(),
        links: data.links.iter().map(|l| l.as_str().into()).collect(),
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    }
}

pub(super) fn data_to_price(data: &PriceData, date: NaiveDate) -> Result<Price, ConversionError> {
    let amount = data_to_amount(&data.amount)?;
    Ok(Price {
        date,
        currency: data.currency.clone().into(),
        amount,
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    })
}

pub(super) fn data_to_query(data: &QueryData, date: NaiveDate) -> Query {
    Query {
        date,
        name: data.name.clone(),
        query: data.query.clone(),
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    }
}

pub(super) fn data_to_custom(data: &CustomData, date: NaiveDate) -> Custom {
    Custom {
        date,
        custom_type: data.custom_type.clone(),
        values: data.values.iter().map(data_to_meta_value).collect(),
        meta: data
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), data_to_meta_value(v)))
            .collect(),
    }
}
