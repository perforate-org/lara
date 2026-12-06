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

/// A chunk page's record but for its kind and class, which its reader knows: what allocating and
/// releasing an extent read and write. Reading it decodes the 27 bytes from [`STATE_AT`] alone,
/// and writing it leaves the kind and class bytes be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct ChunkState {
    pub(super) pool: Pool,
    pub(super) used: u16,
    pub(super) prev: Option<PageId>,
    pub(super) next: Option<PageId>,
    pub(super) slots: Slots,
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

/// The chunk record of `class` with state `s`.
pub(in crate::store::page_store) open spec fn state_record(class: ByteClass, s: ChunkState) -> PageRecord {
    PageRecord::Chunk { class, pool: s.pool, used: s.used, prev: s.prev, next: s.next, slots: s.slots }
}

/// Chunk record `r` with its state set to `s`, its class kept.
pub(in crate::store::page_store) open spec fn restated(r: PageRecord, s: ChunkState) -> PageRecord {
    match r {
        PageRecord::Chunk { class, .. } => state_record(class, s),
        _ => r,
    }
}

/// A state an encoding can hold, for a chunk page of `class`.
pub(in crate::store::page_store) open spec fn state_canon(class: ByteClass, s: ChunkState) -> bool {
    record_canon(state_record(class, s))
}

/// What [`ChunkState::encode`] writes ([`ChunkState::encode`] defines it).
pub(in crate::store::page_store) uninterp spec fn state_bytes(s: ChunkState) -> Seq<u8>;

/// A chunk record's state written in place: its 32 bytes with the 27 from [`STATE_AT`] replaced
/// by `data`, state `s`'s bytes, read back as the record with that state, its class kept.
/// Trusted, checked by Kani (`states_set_in_place`).
#[verifier::external_body]
pub(in crate::store::page_store) proof fn lemma_state_in_place(bytes: Seq<u8>, s: ChunkState, data: Seq<u8>)
    requires
        bytes.len() == 32,
        data.len() == 27,
        data == state_bytes(s),
        record_of(bytes) matches PageRecord::Chunk { class, .. } && state_canon(class, s),
    ensures
        record_of(Seq::new(32, |i: int| if STATE_AT <= i < STATE_AT + 27 { data[i - STATE_AT] } else { bytes[i] }))
            == restated(record_of(bytes), s),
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
/// Where a chunk record's state ([`ChunkState`]) starts: its use count.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const STATE_AT: u64 = 2;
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ChunkState {
    /// The state a record holds if it is a chunk page of `class`, read without the checks a
    /// whole record's decoding makes: allocating and releasing read one each. Trusted, checked by
    /// Kani (`states_decode_as_records`).
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            class.spec_id() < 13,
        ensures
            r matches Some(s) ==> record_of(bytes@) == state_record(class, s) && state_canon(class, s),
    ))]
    #[inline]
    pub(super) fn decode(bytes: [u8; 32], class: ByteClass) -> Option<Self> {
        let [
            kind,
            id,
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
            s0,
            s1,
            s2,
            s3,
            s4,
            s5,
            s6,
            s7,
            s8,
            s9,
            s10,
            s11,
            s12,
            s13,
            s14,
            s15,
            pool,
            _,
            _,
            _,
        ] = bytes;
        let pool = match pool {
            0 => Pool::Edges,
            1 => Pool::Lists,
            _ => return None,
        };
        if kind != KIND_CHUNK || id != class.id() {
            return None;
        }
        let raw = u128::from_le_bytes([
            s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
        ]);
        Some(Self {
            pool,
            used: u16::from_le_bytes([u0, u1]),
            prev: decode_link([p0, p1, p2, p3]),
            next: decode_link([n0, n1, n2, n3]),
            slots: Slots::decode(class, raw),
        })
    }

    /// The 27 bytes from [`STATE_AT`] of a chunk record with this state: its use count, links,
    /// slots and pool. Trusted, checked by Kani (`states_set_in_place`).
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == state_bytes(self),
    ))]
    #[inline]
    pub(super) fn encode(self) -> [u8; 27] {
        let mut out = [0; 27];
        let (used, rest) = out.split_at_mut(2);
        used.copy_from_slice(&self.used.to_le_bytes());
        let (prev, rest) = rest.split_at_mut(4);
        prev.copy_from_slice(&encode_link(self.prev));
        let (next, rest) = rest.split_at_mut(4);
        next.copy_from_slice(&encode_link(self.next));
        let (slots, tail) = rest.split_at_mut(16);
        slots.copy_from_slice(&self.slots.encode().to_le_bytes());
        tail.copy_from_slice(&[self.pool.id()]);
        out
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

    /// A state read from a record is that record's, an encoding can hold it, and it is read
    /// from every chunk record of the class.
    #[kani::proof]
    fn states_decode_as_records() {
        let bytes: [u8; 32] = kani::any();
        let Some(class) = ByteClass::from_id(kani::any()).filter(|c| !c.is_page()) else {
            return;
        };
        let [kind, id, .., pool, _, _, _] = bytes;
        match ChunkState::decode(bytes, class) {
            Some(state) => {
                let record = PageRecord::Chunk {
                    class,
                    pool: state.pool,
                    used: state.used,
                    prev: state.prev,
                    next: state.next,
                    slots: state.slots,
                };
                assert_eq!(PageRecord::decode(bytes), record);
                assert!(canonical(record));
            }
            None => assert!(kind != KIND_CHUNK || id != class.id() || pool > 1),
        }
    }

    /// A chunk record's state written in place, its kind and class kept, reads back as the
    /// record with that state (`lemma_state_in_place`).
    #[kani::proof]
    fn states_set_in_place() {
        let bytes: [u8; 32] = kani::any();
        let [kind, id, .., pool, _, _, _] = bytes;
        kani::assume(kind == KIND_CHUNK && id < ByteClass::PAGE_ID && pool <= 1);
        let PageRecord::Chunk { class, .. } = PageRecord::decode(bytes) else {
            panic!("a chunk record");
        };
        let slots = if kani::any() {
            Slots::Bitmap(kani::any())
        } else {
            Slots::Slab {
                head: kani::any(),
                bump: kani::any(),
            }
        };
        let state = ChunkState {
            pool: if kani::any() {
                Pool::Edges
            } else {
                Pool::Lists
            },
            used: kani::any(),
            prev: any_link(),
            next: any_link(),
            slots,
        };
        let record = PageRecord::Chunk {
            class,
            pool: state.pool,
            used: state.used,
            prev: state.prev,
            next: state.next,
            slots: state.slots,
        };
        kani::assume(canonical(record));
        let data = state.encode();
        let mut set = bytes;
        for (i, byte) in set.iter_mut().enumerate() {
            let i = i as u64;
            if (STATE_AT..STATE_AT + 27).contains(&i) {
                *byte = data[(i - STATE_AT) as usize];
            }
        }
        assert_eq!(PageRecord::decode(set), record);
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
