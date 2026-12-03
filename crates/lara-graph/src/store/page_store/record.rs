//! Directory records: one per page. The only place that knows their wire layout; sentinel
//! values exist only here.
//!
//! # Record layout
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! Kind: 1 free, 2 chunk, 3 whole  ↕ 1 byte
//! ----------------------------------------
//! Class id (chunk)                ↕ 1 byte
//! ----------------------------------------
//! Extents in use (chunk)          ↕ 2 bytes
//! ----------------------------------------
//! Previous page (chunk)           ↕ 4 bytes
//! ----------------------------------------
//! Next page (free, chunk)         ↕ 4 bytes
//! ----------------------------------------
//! Slots (chunk)                   ↕ 16 bytes      (a bitmap; for the 16 B class a slab's free
//!                                                  list head, then its bump index)
//! ----------------------------------------
//! Pool (chunk): 0 edges, 1 lists  ↕ 1 byte
//! ----------------------------------------
//! Reserved space                  ↕ 3 bytes
//! ----------------------------------------
//! ```

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::{ByteClass, PageId, Slots};
use crate::store::corrupt::corrupt;

/// Which partial lists a chunk page is on: label bucket lists and node label sets keep their
/// extents on pages of their own, so that the lists of nodes added together share pages, as they
/// did in a store of their own (`labels_1024_batched` read 8 % more pages with them mixed in).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Pool {
    /// Label buckets: edges, values, headers and target indexes.
    Edges,
    /// Label bucket lists, node label sets, the label postings and the width table.
    Lists,
}

impl Pool {
    /// How many pools there are.
    pub(super) const COUNT: u64 = 2;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pool {
    /// The pool's byte in a record, and its place among the partial list heads.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (if self == Pool::Edges { 0u8 } else { 1u8 }),
    ))]
    pub(super) const fn id(self) -> u8 {
        match self {
            Self::Edges => 0,
            Self::Lists => 1,
        }
    }
}

impl Pool {
    fn from_id(id: u8) -> Self {
        match id {
            0 => Self::Edges,
            1 => Self::Lists,
            _ => corrupt("chunk pool"),
        }
    }
}

/// What a page is used for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum PageRecord {
    /// On the free list.
    Free { next: Option<PageId> },
    /// Split into extents of one class, for one pool; `slots` says which are free. While it has
    /// both used and free slots it is on its pool's partial list of the class (`prev`, `next`).
    Chunk {
        class: ByteClass,
        pool: Pool,
        used: u16,
        prev: Option<PageId>,
        next: Option<PageId>,
        slots: Slots,
    },
    /// One whole-page extent.
    Whole,
}

const NONE: u32 = u32::MAX;
const KIND_FREE: u8 = 1;
const KIND_CHUNK: u8 = 2;
const KIND_WHOLE: u8 = 3;

pub(super) fn encode_link(link: Option<PageId>) -> [u8; 4] {
    link.map_or(NONE, PageId::get).to_le_bytes()
}

pub(super) fn decode_link(bytes: [u8; 4]) -> Option<PageId> {
    let raw = u32::from_le_bytes(bytes);
    (raw != NONE).then_some(PageId::new(raw))
}

impl PageRecord {
    // As the module's Record layout diagram shows.
    pub(super) fn encode(self) -> [u8; 32] {
        let (kind, class, pool, used, prev, next, bitmap) = match self {
            Self::Free { next } => (KIND_FREE, 0, 0, 0, None, next, 0),
            Self::Chunk {
                class,
                pool,
                used,
                prev,
                next,
                slots,
            } => (
                KIND_CHUNK,
                class.id(),
                pool.id(),
                used,
                prev,
                next,
                slots.encode(),
            ),
            Self::Whole => (KIND_WHOLE, 0, 0, 0, None, None, 0),
        };
        // Laid out by hand: chaining the parts as iterators cost about 1,500 instructions a record
        // on the IC, a fifth of an insert into a hub (`hub_insert_1024`).
        let [u0, u1] = used.to_le_bytes();
        let [p0, p1, p2, p3] = encode_link(prev);
        let [n0, n1, n2, n3] = encode_link(next);
        let [
            b0,
            b1,
            b2,
            b3,
            b4,
            b5,
            b6,
            b7,
            b8,
            b9,
            b10,
            b11,
            b12,
            b13,
            b14,
            b15,
        ] = bitmap.to_le_bytes();
        [
            kind, class, u0, u1, p0, p1, p2, p3, n0, n1, n2, n3, b0, b1, b2, b3, b4, b5, b6, b7,
            b8, b9, b10, b11, b12, b13, b14, b15, pool, 0, 0, 0,
        ]
    }

    pub(super) fn decode(bytes: [u8; 32]) -> Self {
        let [
            kind,
            class,
            u0,
            u1,
            p0,
            p1,
            p2,
            p3,
            n0,
            n1,
            n2,
            n3,
            ..,
            pool,
            _,
            _,
            _,
        ] = bytes;
        let next = decode_link([n0, n1, n2, n3]);
        match kind {
            KIND_FREE => Self::Free { next },
            KIND_WHOLE => Self::Whole,
            KIND_CHUNK => {
                let class = ByteClass::from_id(class)
                    .filter(|c| !c.is_page())
                    .unwrap_or_else(|| corrupt("chunk class"));
                // Bytes 12 to 27; a sub-array pattern would do, but Kani cannot check one.
                let bitmap = bytes
                    .get(12..28)
                    .and_then(|b| <[u8; 16]>::try_from(b).ok())
                    .unwrap_or_else(|| corrupt("record slots"));
                Self::Chunk {
                    class,
                    pool: Pool::from_id(pool),
                    used: u16::from_le_bytes([u0, u1]),
                    prev: decode_link([p0, p1, p2, p3]),
                    next,
                    slots: Slots::decode(class, u128::from_le_bytes(bitmap)),
                }
            }
            _ => corrupt("page record kind"),
        }
    }
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// Any page id an extent can name survives a link's encoding.
    #[kani::proof]
    fn links_round_trip() {
        let raw: u32 = kani::any();
        kani::assume(raw < crate::store::page_store::MAX_PAGES);
        let link = Some(PageId::new(raw));
        assert_eq!(decode_link(encode_link(link)), link);
        assert_eq!(decode_link(encode_link(None)), None);
    }

    /// A link the allocator may write: none, or a page an extent can name.
    fn any_link() -> Option<PageId> {
        let raw: u32 = kani::any();
        kani::assume(raw < crate::store::page_store::MAX_PAGES);
        kani::any::<bool>().then_some(PageId::new(raw))
    }

    /// Any record the allocator may write reads back as written: what its proofs take of
    /// [`super::super::allocator::Directory`]'s record calls. Its page ids are below
    /// `MAX_PAGES`, its class is a chunk class, and a slab's free list head lies below its bump,
    /// at most 256 (`allocator::model::slab_chain`).
    #[kani::proof]
    fn records_round_trip() {
        let record = match kani::any::<u8>() % 3 {
            0 => PageRecord::Free { next: any_link() },
            1 => PageRecord::Whole,
            _ => {
                let class = ByteClass(kani::any());
                kani::assume(class.0 < ByteClass::PAGE.0);
                let slots = if class.is_slab() {
                    let bump: u16 = kani::any();
                    let head: u16 = kani::any();
                    kani::assume(bump <= 256 && head < bump);
                    Slots::Slab {
                        head: kani::any::<bool>().then_some(head),
                        bump,
                    }
                } else {
                    Slots::Bitmap(kani::any())
                };
                PageRecord::Chunk {
                    class,
                    pool: if kani::any() {
                        Pool::Edges
                    } else {
                        Pool::Lists
                    },
                    used: kani::any(),
                    prev: any_link(),
                    next: any_link(),
                    slots,
                }
            }
        };
        assert_eq!(PageRecord::decode(record.encode()), record);
    }
}
