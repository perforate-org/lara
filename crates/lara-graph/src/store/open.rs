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
use super::header::{FIELDS, GRAPH_AREA, GRAPH_ROOTS, LABEL_LIST, LABEL_LIST_LEN, PAGE, field};
use super::nodes::{FANOUT, MAX_NODES, PER_PAGE, ROOT_FANOUT, ROOTS};
use super::pages::MAX_PAGES;
use super::slabs::SLAB_CLASSES;
use crate::error::OpenError;
use crate::store::memory::Memory;
use alloc::vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The header's fields, as stored.
type Fields = [u64; 84];

/// [`FIELDS`] as a length.
const FIELDS_LEN: usize = 84;

/// [`ROOTS`] as a length.
const ROOTS_LEN: usize = 32;

const _: () = assert!(FIELDS == 84 && ROOTS == 32);

/// Field `field` of `fields`.
fn get(fields: &Fields, field: u64) -> u64 {
    usize::try_from(field)
        .ok()
        .and_then(|i| fields.get(i))
        .copied()
        .unwrap_or(u64::MAX)
}

/// What [`check_fields`] accepts: the root pages, the first `root_pages` of `roots`, and how many
/// table and node pages they list.
#[derive(Debug)]
struct Checked {
    minted: u64,
    roots: [u64; ROOTS_LEN],
    root_pages: u64,
    tables: u64,
    node_pages: u64,
}

/// Whether header fields `fields` describe a store in a memory of `len` bytes.
fn check_fields(fields: &Fields, len: u64) -> Result<Checked, OpenError> {
    let minted = get(fields, field::MINTED);
    let pages_ok = (1..=MAX_PAGES).contains(&minted)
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
        let pages = get(fields, field::SLAB_PAGES + c);
        in_bytes(get(fields, field::SLAB_HEADS + c))
            && in_bytes(get(fields, field::SLAB_BUMPS + c))
            && in_bytes(pages)
            && pages.is_multiple_of(PAGE)
    });
    let nodes = get(fields, field::NODES);
    if !slabs_ok || nodes > MAX_NODES || !counts_ok(fields, nodes) {
        return Err(OpenError::Corrupt);
    }
    let node_pages = nodes.div_ceil(PER_PAGE);
    let tables = node_pages.div_ceil(FANOUT);
    let root_pages = tables.div_ceil(ROOT_FANOUT);
    if root_pages > ROOTS {
        return Err(OpenError::Corrupt);
    }
    Ok(Checked {
        minted,
        roots: roots(fields, root_pages, minted)?,
        root_pages,
        tables,
        node_pages,
    })
}

/// Whether the counts `fields` keep of the graph's `nodes` nodes and of its edges can hold: the
/// mark that says whether they hold is 0 or 1, and where it is 0 no more nodes are deleting or
/// deleted than there are, and no more undirected self-loops than undirected ends. The graph
/// takes a count it reads as true, so one that cannot be would make its live node count
/// underflow.
fn counts_ok(fields: &Fields, nodes: u64) -> bool {
    match get(fields, field::STALE) {
        0 => {
            get(fields, field::DELETING)
                .checked_add(get(fields, field::DELETED))
                .is_some_and(|gone| gone <= nodes)
                && get(fields, field::LOOPS) <= get(fields, field::ENDS)
        }
        1 => true,
        _ => false,
    }
}

/// The first `count` root pages that `fields` name, 0 past them; an error when one is not a page
/// below `minted` that the store made.
fn roots(fields: &Fields, count: u64, minted: u64) -> Result<[u64; ROOTS_LEN], OpenError> {
    let mut roots = [0; ROOTS_LEN];
    for (r, root) in (0..count).zip(roots.iter_mut()) {
        *root = get(fields, field::NODE_ROOTS + r);
        if !(1..minted).contains(root) {
            return Err(OpenError::Corrupt);
        }
    }
    Ok(roots)
}

/// Refuses `bytes`, a page or more, when the header's fields contradict each other or the
/// memory's size.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(super) fn check<M: Memory>(bytes: &Bytes<M>) -> Result<(), OpenError> {
    let len = bytes.len();
    let mut raw = [0; 8 * FIELDS_LEN];
    bytes.peek(8, &mut raw);
    let mut fields: Fields = [0; FIELDS_LEN];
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
/// never made: the graph's roots, each 0 or the offset of a page, the label table's, which may
/// list 0 for a page not taken, and the node tables and node pages, which list none.
fn check_lists<M: Memory>(bytes: &Bytes<M>, checked: &Checked) -> Result<(), OpenError> {
    let made = |id: u64| (1..checked.minted).contains(&id);
    let mut roots = [0; 16];
    bytes.peek(GRAPH_ROOTS, &mut roots);
    let aside = |word: &[u8; 8]| {
        let at = u64::from_le_bytes(*word);
        at == 0 || (made(at / PAGE) && at.is_multiple_of(PAGE))
    };
    if !roots.as_chunks::<8>().0.iter().all(aside) {
        return Err(OpenError::Corrupt);
    }
    let mut labels = [0; LABEL_LIST_LEN];
    bytes.peek(GRAPH_AREA + LABEL_LIST, &mut labels);
    if !page_ids(&labels).all(|id| id == 0 || made(id)) {
        return Err(OpenError::Corrupt);
    }
    // A table page's worth of ids, read at once.
    let mut list = vec![0; TABLE_BYTES];
    let mut tables = vec::Vec::new();
    let mut left = checked.tables;
    for &root in checked
        .roots
        .iter()
        .take(usize::try_from(checked.root_pages).map_err(|_| OpenError::Corrupt)?)
    {
        let count = left.min(ROOT_FANOUT);
        left = left.saturating_sub(count);
        let ids = list
            .get_mut(..usize::try_from(4 * count).map_err(|_| OpenError::Corrupt)?)
            .ok_or(OpenError::Corrupt)?;
        bytes.peek(root * PAGE, ids);
        tables.extend(page_ids(ids));
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    const MINTED: u64 = 40;

    /// The fields of a store of `MINTED` pages with no node and nothing freed, which
    /// [`check_fields`] accepts.
    fn empty() -> Fields {
        let mut fields = [0; FIELDS_LEN];
        fields[0] = MINTED;
        fields
    }

    fn with(changes: &[(u64, u64)]) -> Result<Checked, OpenError> {
        let mut fields = empty();
        for &(f, value) in changes {
            fields[usize::try_from(f).unwrap()] = value;
        }
        check_fields(&fields, MINTED * PAGE)
    }

    fn refused(changes: &[(u64, u64)]) -> bool {
        matches!(with(changes), Err(OpenError::Corrupt))
    }

    #[test]
    fn the_free_list_lies_below_the_pages_made() {
        assert!(with(&[]).is_ok());
        assert!(
            with(&[
                (field::FREE_COUNT, MINTED - 1),
                (field::FREE_HEAD, MINTED - 1)
            ])
            .is_ok()
        );
        assert!(refused(&[(field::FREE_COUNT, MINTED)]));
        assert!(refused(&[(field::FREE_HEAD, MINTED)]));
        assert!(check_fields(&empty(), MINTED * PAGE - 1).is_err());
    }

    #[test]
    fn each_slab_class_keeps_its_offsets_in_the_pages_made() {
        for class in [1, u64::from(SLAB_CLASSES) - 1] {
            for f in [field::SLAB_HEADS, field::SLAB_BUMPS, field::SLAB_PAGES] {
                assert!(with(&[(f + class, PAGE)]).is_ok());
                assert!(refused(&[(f + class, 8)]), "field {f} of class {class}");
                assert!(refused(&[(f + class, MINTED * PAGE)]));
            }
            assert!(refused(&[(field::SLAB_PAGES + class, PAGE + 16)]));
            assert!(with(&[(field::SLAB_HEADS + class, PAGE + 16)]).is_ok());
        }
    }

    #[test]
    fn as_many_root_pages_as_there_are_roots_are_read() {
        let per_root = PER_PAGE * FANOUT * ROOT_FANOUT;
        let roots: vec::Vec<(u64, u64)> =
            (0..ROOTS).map(|r| (field::NODE_ROOTS + r, 1 + r)).collect();
        let full = [&roots[..], &[(field::NODES, ROOTS * per_root)]].concat();
        let checked = with(&full).unwrap();
        assert_eq!(checked.root_pages, ROOTS);
        let past = [&roots[..], &[(field::NODES, ROOTS * per_root + 1)]].concat();
        assert!(refused(&past));
        assert!(refused(&[(field::NODES, 1)]), "a node needs a root page");
        assert!(with(&[(field::NODES, 1), (field::NODE_ROOTS, 1)]).is_ok());
        assert!(refused(&[(field::NODES, MAX_NODES + 1)]));
    }

    #[test]
    fn counts_that_cannot_hold_are_refused() {
        assert!(refused(&[(field::DELETING, 1)]));
        assert!(refused(&[(field::LOOPS, 1)]));
        assert!(with(&[(field::LOOPS, 1), (field::ENDS, 1)]).is_ok());
        assert!(with(&[(field::DELETING, 1), (field::STALE, 1)]).is_ok());
        assert!(refused(&[(field::STALE, 2)]));
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    /// No header makes [`check_fields`] panic or overflow, and what it accepts lists table pages
    /// within the root pages and node pages within the table pages.
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_is_total_and_bounded() {
        let fields: Fields = kani::any();
        let len: u64 = kani::any();
        if let Ok(checked) = check_fields(&fields, len) {
            assert!(checked.root_pages <= ROOTS);
            assert!(checked.tables <= checked.root_pages * ROOT_FANOUT);
            assert!(checked.node_pages <= checked.tables * FANOUT);
            assert!(checked.roots.iter().all(|&root| root < checked.minted));
            assert!(checked.minted * PAGE <= len);
        }
    }
}
