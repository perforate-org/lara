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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pool {
    /// How many pools there are.
    pub(super) const COUNT: u64 = 2;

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

// What the proofs take of a record's encoding: decoding gives a canonical record, and a canonical
// record reads back as written (checked by Kani, `proofs`).
#[cfg(verus_keep_ghost)]
verus! {

/// A page id an encoding can hold: not the sentinel for none.
pub(in crate::store::page_store) open spec fn id_canon(p: PageId) -> bool {
    p.0 != 0xFFFF_FFFFu32
}

pub(in crate::store::page_store) open spec fn link_canon(x: Option<PageId>) -> bool {
    match x {
        Some(p) => id_canon(p),
        None => true,
    }
}

/// Slots an encoding can hold: a slab for the 16-byte class alone, its bump at most 256 and its
/// head not the sentinel.
pub(in crate::store::page_store) open spec fn slots_canon(class: ByteClass, slots: Slots) -> bool {
    match slots {
        Slots::Bitmap(_) => class.spec_id() != 0,
        Slots::Slab { head, bump } => class.spec_id() == 0 && bump <= 256 && head != Some(0xFFFFu16),
    }
}

/// A record an encoding can hold.
pub(in crate::store::page_store) open spec fn record_canon(r: PageRecord) -> bool {
    match r {
        PageRecord::Free { next } => link_canon(next),
        PageRecord::Whole => true,
        PageRecord::Chunk { class, prev, next, slots, .. } => {
            &&& class.spec_id() < 13
            &&& link_canon(prev)
            &&& link_canon(next)
            &&& slots_canon(class, slots)
        },
    }
}

/// What a link's four bytes decode to ([`decode_link`] defines it).
pub(in crate::store::page_store) uninterp spec fn link_of(bytes: Seq<u8>) -> Option<PageId>;

/// What a record's 32 bytes decode to ([`PageRecord::decode`] defines it).
pub(in crate::store::page_store) uninterp spec fn record_of(bytes: Seq<u8>) -> PageRecord;

/// A chunk record's link set in place: its 32 bytes with the four at `at` ([`PREV_AT`] or
/// [`NEXT_AT`]) replaced by `data` read back as the record with that link alone set to what
/// `data` decodes to. Trusted, checked by Kani (`links_set_in_place`).
#[verifier::external_body]
pub(in crate::store::page_store) proof fn lemma_link_in_place(bytes: Seq<u8>, at: int, data: Seq<u8>)
    requires
        bytes.len() == 32,
        data.len() == 4,
        at == PREV_AT || at == NEXT_AT,
        record_of(bytes) is Chunk,
    ensures
        record_of(Seq::new(32, |i: int| if at <= i < at + 4 { data[i - at] } else { bytes[i] }))
            == match record_of(bytes) {
                PageRecord::Chunk { class, pool, used, prev, next, slots } => if at == PREV_AT {
                    PageRecord::Chunk { class, pool, used, prev: link_of(data), next, slots }
                } else {
                    PageRecord::Chunk { class, pool, used, prev, next: link_of(data), slots }
                },
                r => r,
            },
{
}

} // verus!

const NONE: u32 = u32::MAX;

/// Where a record's previous page link starts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const PREV_AT: u64 = 4;
/// Where a record's next page link starts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const NEXT_AT: u64 = 8;
const KIND_FREE: u8 = 1;
const KIND_CHUNK: u8 = 2;
const KIND_WHOLE: u8 = 3;

/// Trusted, checked by Kani (`links_round_trip`).
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        link_canon(link),
    ensures
        link_of(r@) == link,
))]
pub(super) fn encode_link(link: Option<PageId>) -> [u8; 4] {
    link.map_or(NONE, PageId::get).to_le_bytes()
}

/// Trusted, checked by Kani (`links_round_trip`).
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == link_of(bytes@),
        link_canon(r),
))]
pub(super) fn decode_link(bytes: [u8; 4]) -> Option<PageId> {
    let raw = u32::from_le_bytes(bytes);
    (raw != NONE).then_some(PageId::new(raw))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PageRecord {
    /// As the module's Record layout diagram shows. Trusted, checked by Kani
    /// (`records_round_trip`).
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            record_canon(self),
        ensures
            record_of(r@) == self,
    ))]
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
        // Laid out as four little-endian words: chaining the parts as iterators cost about 1,500
        // instructions a record on the IC, and byte by byte about 100 natively.
        let bitmap = u128::to_le_bytes(bitmap);
        let low = u64::from(kind)
            | u64::from(class) << 8
            | u64::from(used) << 16
            | u64::from(u32::from_le_bytes(encode_link(prev))) << 32;
        let mut out = [0; 32];
        let (head, rest) = out.split_at_mut(8);
        head.copy_from_slice(&low.to_le_bytes());
        let (links, rest) = rest.split_at_mut(4);
        links.copy_from_slice(&encode_link(next));
        let (slots, tail) = rest.split_at_mut(16);
        slots.copy_from_slice(&bitmap);
        tail.copy_from_slice(&u32::from(pool).to_le_bytes());
        out
    }

    /// Trusted, checked by Kani (`records_decode_canonically`).
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == record_of(bytes@),
            record_canon(r),
    ))]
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

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`): what the Verus proofs
/// take of the encodings (`directory`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// Any page id but the sentinel survives a link's encoding, as does none, and no bytes
    /// decode to the sentinel.
    #[kani::proof]
    fn links_round_trip() {
        let link = any_link();
        assert_eq!(decode_link(encode_link(link)), link);
        assert_ne!(decode_link(kani::any()), Some(PageId::new(NONE)));
    }

    /// A link an encoding can hold.
    fn any_link() -> Option<PageId> {
        let raw: u32 = kani::any();
        kani::assume(raw != NONE);
        kani::any::<bool>().then_some(PageId::new(raw))
    }

    /// Whether an encoding can hold `record`: `record_canon`.
    fn canonical(record: PageRecord) -> bool {
        let link = |l: Option<PageId>| l != Some(PageId::new(NONE));
        match record {
            PageRecord::Free { next } => link(next),
            PageRecord::Whole => true,
            PageRecord::Chunk {
                class,
                prev,
                next,
                slots,
                ..
            } => {
                class.id() < ByteClass::PAGE_ID
                    && link(prev)
                    && link(next)
                    && match slots {
                        Slots::Bitmap(_) => !class.is_slab(),
                        Slots::Slab { head, bump } => {
                            class.is_slab() && bump <= 256 && head != Some(u16::MAX)
                        }
                    }
            }
        }
    }

    /// Every record an encoding can hold reads back as written.
    #[kani::proof]
    fn records_round_trip() {
        let record = match kani::any::<u8>() % 3 {
            0 => PageRecord::Free { next: any_link() },
            1 => PageRecord::Whole,
            _ => {
                let Some(class) = ByteClass::from_id(kani::any()) else {
                    return;
                };
                let slots = if kani::any() {
                    Slots::Bitmap(kani::any())
                } else {
                    Slots::Slab {
                        head: kani::any(),
                        bump: kani::any(),
                    }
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
        kani::assume(canonical(record));
        assert_eq!(PageRecord::decode(record.encode()), record);
    }

    /// A chunk record's link written in place, its other bytes kept, reads back as the record
    /// with that link alone changed (`lemma_link_in_place`).
    #[kani::proof]
    fn links_set_in_place() {
        let bytes: [u8; 32] = kani::any();
        let [kind, class, .., pool, _, _, _] = bytes;
        kani::assume(kind == KIND_CHUNK && class < ByteClass::PAGE_ID && pool <= 1);
        let data: [u8; 4] = kani::any();
        let prev_link = kani::any::<bool>();
        let at = if prev_link { PREV_AT } else { NEXT_AT };
        let mut set = bytes;
        for (i, byte) in set.iter_mut().enumerate() {
            let i = i as u64;
            if (at..at + 4).contains(&i) {
                *byte = data[(i - at) as usize];
            }
        }
        let PageRecord::Chunk {
            class,
            pool,
            used,
            prev,
            next,
            slots,
        } = PageRecord::decode(bytes)
        else {
            panic!("a chunk record");
        };
        let link = decode_link(data);
        let (prev, next) = if prev_link {
            (link, next)
        } else {
            (prev, link)
        };
        assert_eq!(
            PageRecord::decode(set),
            PageRecord::Chunk {
                class,
                pool,
                used,
                prev,
                next,
                slots,
            }
        );
    }

    /// Bytes that decode at all decode to a record an encoding can hold.
    #[kani::proof]
    fn records_decode_canonically() {
        let bytes: [u8; 32] = kani::any();
        let [kind, class, .., pool, _, _, _] = bytes;
        kani::assume(kind == KIND_FREE || kind == KIND_WHOLE || kind == KIND_CHUNK);
        kani::assume(kind != KIND_CHUNK || (class < ByteClass::PAGE_ID && pool <= 1));
        assert!(canonical(PageRecord::decode(bytes)));
    }
}
