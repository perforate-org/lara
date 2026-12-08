//! Reopening a store: reading back what the header and the node table hold.
//!
//! Trusted, not proved: that a memory a store wrote holds what its proofs say (the tokens of the
//! store's parts, and every part well formed), as nothing in the memory records the proofs. What
//! is checked here is cheap: the header's fields agree with each other and with the memory's
//! size ([`check`]), and every page the node table lists is a minted page, so a memory that holds
//! something else is refused rather than read out of bounds. Kani proves [`check`] total: no
//! header makes it panic or overflow, and what it accepts only reads inside the memory.

use super::Store;
use super::bytes::Bytes;
use super::header::{FIELDS, Header, MAGIC, PAGE, field};
use super::nodes::{FANOUT, MAX_NODES, Nodes, PER_PAGE};
use super::pages::{MAX_PAGES, PageId, Pages};
use super::slabs::{SLAB_CLASSES, Slabs};
use crate::error::OpenError;
use alloc::vec::Vec;
use lara_graph::Memory;

/// The header's fields, as stored.
type Fields = [u64; 21];

const _: () = assert!(FIELDS == 21);

/// Field `field` of `fields`.
fn get(fields: &Fields, field: u64) -> u64 {
    usize::try_from(field)
        .ok()
        .and_then(|i| fields.get(i))
        .copied()
        .unwrap_or(u64::MAX)
}

/// What [`check`] accepts: the root page and how many table and node pages it lists.
#[derive(Debug)]
struct Checked {
    minted: u64,
    root: u32,
    tables: u64,
    node_pages: u64,
}

/// Whether header fields `fields` describe a store in a memory of `len` bytes.
fn check(fields: &Fields, len: u64) -> Result<Checked, OpenError> {
    let minted = get(fields, field::MINTED);
    let pages_ok = (2..=MAX_PAGES).contains(&minted)
        && minted.checked_mul(PAGE).is_some_and(|bytes| bytes <= len)
        && get(fields, field::FREE_COUNT) < minted
        && get(fields, field::FREE_HEAD) < minted;
    if !pages_ok {
        return Err(OpenError::Corrupt);
    }
    // Below `minted * PAGE`: no overflow from here on.
    let end = minted * PAGE;
    let in_bytes = |offset: u64| offset == 0 || (PAGE..end).contains(&offset);
    let slabs_ok = (0..u64::from(SLAB_CLASSES)).all(|c| {
        in_bytes(get(fields, field::SLAB_HEADS + c)) && in_bytes(get(fields, field::SLAB_BUMPS + c))
    });
    let nodes = get(fields, field::NODES);
    let root = get(fields, field::NODE_ROOT);
    if !slabs_ok || !(1..minted).contains(&root) || nodes > MAX_NODES {
        return Err(OpenError::Corrupt);
    }
    let node_pages = nodes.div_ceil(PER_PAGE);
    let root = u32::try_from(root).map_err(|_| OpenError::Corrupt)?;
    Ok(Checked {
        minted,
        root,
        tables: node_pages.div_ceil(FANOUT),
        node_pages,
    })
}

/// Reads the store `memory` holds.
pub(super) fn open<M: Memory>(memory: M) -> Result<Store<M>, OpenError> {
    let bytes = Bytes::new(memory);
    let len = bytes.len();
    if len < PAGE || bytes.peek_u64(0) != MAGIC {
        return Err(OpenError::NotAGraph);
    }
    let mut fields: Fields = [0; 21];
    for (at, value) in (8..).step_by(8).zip(fields.iter_mut()) {
        *value = bytes.peek_u64(at);
    }
    let checked = check(&fields, len)?;
    // A page the table lists: minted, and not the header.
    let listed = |at: u64| {
        let page = bytes.peek_u32(at);
        (1..checked.minted)
            .contains(&u64::from(page))
            .then_some(PageId::new(page))
            .ok_or(OpenError::Corrupt)
    };
    let root_at = u64::from(checked.root) * PAGE;
    let tables = (0..checked.tables)
        .map(|t| listed(root_at + 4 * t))
        .collect::<Result<Vec<_>, _>>()?;
    let mut pages = Vec::new();
    for (t, table) in tables.iter().enumerate() {
        let first = widen(t) * FANOUT;
        let entries = checked.node_pages.saturating_sub(first).min(FANOUT);
        for k in 0..entries {
            pages.push(listed(table.offset() + 4 * k)?);
        }
    }
    let heads = core::array::from_fn(|c| get(&fields, field::SLAB_HEADS.saturating_add(widen(c))));
    let bumps = core::array::from_fn(|c| get(&fields, field::SLAB_BUMPS.saturating_add(widen(c))));
    Ok(Store {
        header: Header::adopt(),
        pages: Pages::adopt(
            checked.minted,
            len / PAGE,
            get(&fields, field::FREE_HEAD),
            get(&fields, field::FREE_COUNT),
        ),
        slabs: Slabs::adopt(heads, bumps),
        nodes: Nodes::adopt(
            get(&fields, field::NODES),
            PageId::new(checked.root),
            tables,
            pages,
        ),
        bytes,
    })
}

/// A small index as a `u64`.
fn widen(c: usize) -> u64 {
    u64::try_from(c).unwrap_or(u64::MAX)
}

#[cfg(kani)]
mod proofs {
    use super::*;

    /// No header makes [`check`] panic or overflow, and what it accepts lists table pages
    /// within the root page and node pages within the table pages.
    #[kani::proof]
    fn check_is_total_and_bounded() {
        let fields: Fields = kani::any();
        let len: u64 = kani::any();
        if let Ok(checked) = check(&fields, len) {
            assert!(checked.tables <= FANOUT);
            assert!(checked.node_pages <= checked.tables * FANOUT);
            assert!(u64::from(checked.root) < checked.minted);
            assert!(checked.minted * PAGE <= len);
        }
    }
}
