//! The cheap checks [`Store::open`](super::Store::open) makes before it reads a memory back.
//!
//! [`check`] refuses a memory whose header fields contradict each other or the memory's size, or
//! whose page lists that opening reads (the label table's pages, the node tables and the node
//! pages they list) name a page the store never made. It promises nothing to the proofs, which
//! rest on `open`'s precondition instead: it is there for unproved callers, so that a memory
//! holding something else is refused rather than read out of bounds. It checks only what opening
//! reads: what a later read of a damaged graph reaches is `open`'s precondition, or
//! [`Store::open_checked`](super::Store::open_checked)'s to check. Kani proves [`check_fields`]
//! total: no header makes it panic or overflow, and what it accepts only reads inside the memory.

use super::bytes::Bytes;
use super::header::{FIELDS, GRAPH_AREA, LABEL_LIST, LABEL_LIST_LEN, PAGE, field};
use super::nodes::{FANOUT, MAX_NODES, PER_PAGE};
use super::pages::MAX_PAGES;
use super::slabs::SLAB_CLASSES;
use crate::error::OpenError;
use crate::store::memory::Memory;
use alloc::vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The header's fields, as stored.
type Fields = [u64; 39];

const _: () = assert!(FIELDS == 39);

/// Field `field` of `fields`.
fn get(fields: &Fields, field: u64) -> u64 {
    usize::try_from(field)
        .ok()
        .and_then(|i| fields.get(i))
        .copied()
        .unwrap_or(u64::MAX)
}

/// What [`check_fields`] accepts: the root page and how many table and node pages it lists.
#[derive(Debug)]
struct Checked {
    minted: u64,
    root: u32,
    tables: u64,
    node_pages: u64,
}

/// Whether header fields `fields` describe a store in a memory of `len` bytes.
fn check_fields(fields: &Fields, len: u64) -> Result<Checked, OpenError> {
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
    // The roots of what the graph holds aside: 0, or the offset of a page.
    let aside =
        |at: u64| at == 0 || ((1..minted).contains(&(at / PAGE)) && at.is_multiple_of(PAGE));
    let asides = [field::ASIDE_ROOT, field::COLUMN_ROOT];
    if !slabs_ok
        || !asides.iter().all(|&f| aside(get(fields, f)))
        || !(1..minted).contains(&root)
        || nodes > MAX_NODES
    {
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

/// Refuses `bytes` when the header's fields contradict each other or the memory's size.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(super) fn check<M: Memory>(bytes: &Bytes<M>) -> Result<(), OpenError> {
    let len = bytes.len();
    if len < PAGE {
        return Err(OpenError::NotAGraph);
    }
    let mut raw = [0; 8 * 39];
    bytes.peek(8, &mut raw);
    let mut fields: Fields = [0; 39];
    for (value, word) in fields.iter_mut().zip(raw.as_chunks::<8>().0) {
        *value = u64::from_le_bytes(*word);
    }
    let checked = check_fields(&fields, len)?;
    check_lists(bytes, &checked)
}

/// The bytes of a node table page's list: [`FANOUT`] page ids.
const TABLE_BYTES: usize = 4096;

const _: () = assert!(FANOUT * 4 == PAGE && TABLE_BYTES == 4096);

/// The page ids (`u32`) that `words` spell.
fn page_ids(words: &[u8]) -> impl Iterator<Item = u64> + '_ {
    words
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u64::from(u32::from_le_bytes(*word)))
}

/// Refuses `bytes` when a page list that opening reads names a page `checked` says the store
/// never made: the label table's, which may list 0 for a page not taken, and the node tables
/// and node pages, which list none.
fn check_lists<M: Memory>(bytes: &Bytes<M>, checked: &Checked) -> Result<(), OpenError> {
    let made = |id: u64| (1..checked.minted).contains(&id);
    let mut labels = [0; LABEL_LIST_LEN];
    bytes.peek(GRAPH_AREA + LABEL_LIST, &mut labels);
    if !page_ids(&labels).all(|id| id == 0 || made(id)) {
        return Err(OpenError::Corrupt);
    }
    // A table page's worth of ids, read at once.
    let mut list = vec![0; TABLE_BYTES];
    let tables = list
        .get_mut(..usize::try_from(4 * checked.tables).map_err(|_| OpenError::Corrupt)?)
        .ok_or(OpenError::Corrupt)?;
    bytes.peek(u64::from(checked.root) * PAGE, tables);
    let tables: vec::Vec<u64> = page_ids(tables).collect();
    let mut left = checked.node_pages;
    for table in tables {
        if !made(table) {
            return Err(OpenError::Corrupt);
        }
        let count = left.min(FANOUT);
        left = left.saturating_sub(count);
        let pages = list
            .get_mut(..usize::try_from(4 * count).map_err(|_| OpenError::Corrupt)?)
            .ok_or(OpenError::Corrupt)?;
        bytes.peek(table * PAGE, pages);
        if !page_ids(pages).all(made) {
            return Err(OpenError::Corrupt);
        }
    }
    Ok(())
}

#[cfg(kani)]
mod proofs {
    use super::*;

    /// No header makes [`check_fields`] panic or overflow, and what it accepts lists table pages
    /// within the root page and node pages within the table pages.
    #[kani::proof]
    fn check_is_total_and_bounded() {
        let fields: Fields = kani::any();
        let len: u64 = kani::any();
        if let Ok(checked) = check_fields(&fields, len) {
            assert!(checked.tables <= FANOUT);
            assert!(checked.node_pages <= checked.tables * FANOUT);
            assert!(u64::from(checked.root) < checked.minted);
            assert!(checked.minted * PAGE <= len);
        }
    }
}
