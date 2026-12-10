//! The cheap checks [`Store::open`](super::Store::open) makes before it reads a memory back.
//!
//! [`check`] refuses a memory whose header fields contradict each other or the memory's size. It
//! promises nothing to the proofs, which rest on `open`'s precondition instead: it is there for
//! unproved callers, so that a memory holding something else is refused rather than read out of
//! bounds. Kani proves [`check_fields`] total: no header makes it panic or overflow, and what it
//! accepts only reads inside the memory.

use super::bytes::Bytes;
use super::header::{FIELDS, PAGE, field};
use super::nodes::{FANOUT, MAX_NODES, PER_PAGE};
use super::pages::MAX_PAGES;
use super::slabs::SLAB_CLASSES;
use crate::error::OpenError;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The header's fields, as stored.
type Fields = [u64; 27];

const _: () = assert!(FIELDS == 27);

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
#[cfg_attr(
    not(kani),
    expect(dead_code, reason = "the Kani proof reads what was accepted")
)]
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
    let aside = get(fields, field::ASIDE_ROOT);
    let aside_ok =
        aside == 0 || ((1..minted).contains(&(aside / PAGE)) && aside.is_multiple_of(PAGE));
    if !slabs_ok || !aside_ok || !(1..minted).contains(&root) || nodes > MAX_NODES {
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
    let mut fields: Fields = [0; 27];
    for (at, value) in (8..).step_by(8).zip(fields.iter_mut()) {
        *value = bytes.peek_u64(at);
    }
    check_fields(&fields, len).map(|_| ())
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
