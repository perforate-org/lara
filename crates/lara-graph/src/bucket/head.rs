//! A head's bytes.
//!
//! Three bytes name the bucket: the label (two bytes), then the direction (bits 0 and 1), the
//! tier (bits 2 and 3; an inline bucket's names the bytes of its targets too, two or four) and,
//! in bits 4 to 7, an inline bucket's count (at most ten), for an array the bytes of its targets
//! (0: two, 1: four), or for a hub the kind of place its directory lies in (at most 6:
//! [`super::seat`]). [`Head::decode`] takes bytes with any other bit set for no head: they are left
//! for a later layout to use, such as targets of three bytes, which this one then refuses rather
//! than misreads. The rest is the tier's:
//!
//! - inline: the targets and values, 20 bytes in a full slot, 8 in a compact one;
//! - array: the count (two bytes), the class (one) and the extent's offset in 16-byte units
//!   (five);
//! - hub: the count (four bytes) and where the directory lies (four, [`super::seat`]).

#[cfg(verus_keep_ghost)]
use super::Held;
#[cfg(verus_keep_ghost)]
use super::seat::{hub_fits, lemma_seat, lemma_seat_read, room_code, spot_spec};
use super::seat::{seat, seat_of};
use super::{Head, Tier};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::{Direction, Key, Label, Width};
use crate::store::Class;
use crate::store::ids::Ids;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{
    fits, lemma_u64, lemma_u64_byte, u16_bytes, u16_of, u32_bytes, u32_of, u64_bytes, u64_of,
    window,
};
#[cfg(verus_keep_ghost)]
use crate::store::{SLAB_CLASSES, written};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes of a full slot: a record or list entry with one head.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const FULL: usize = 23;

/// Bytes of a compact slot: one of a record's two heads.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const COMPACT: usize = 11;

/// [`COMPACT`] as a byte.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const COMPACT_U8: u8 = 11;

/// [`FULL`] as a byte.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FULL_U8: u8 = 23;

/// Bytes before a head's tier: label, direction, tier and inline count.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const NAME: usize = 3;

/// [`NAME`] as an offset's part.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const NAME_LEN: u64 = 3;

/// An inline head with four-byte targets: one edge or more, so that zeros are no head.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const INLINE_LONG: u8 = 0;
/// An inline head with two-byte targets, or with no edges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const INLINE: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ARRAY: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const HUB: u8 = 3;

/// An array's code for the width of its targets, in its head's flags.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == wide_of(ids),
))]
#[inline]
const fn wide_code(ids: Ids) -> u8 {
    match ids {
        Ids::Short => 0,
        Ids::Long => 1,
    }
}

/// The width of an array's targets that `code` names ([`wide_code`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        code <= 1 ==> wide_of(r) == code,
))]
#[inline]
const fn ids_of(code: u8) -> Ids {
    if code == 0 { Ids::Short } else { Ids::Long }
}

/// The tier an inline head of `ids` names in its flags, whose upper bits then count its edges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == inline_of(ids),
))]
#[inline]
const fn inline_code(ids: Ids) -> u8 {
    match ids {
        Ids::Short => INLINE,
        Ids::Long => INLINE_LONG,
    }
}

/// The room a head has.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Slot {
    /// [`FULL`] bytes.
    Full,
    /// [`COMPACT`] bytes.
    Compact,
    /// As many bytes as it says, from [`NAME`] to [`FULL`]: an entry of a packed list, as large as
    /// its head needs.
    Fit(u8),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slot {
    /// The slot's bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == self.size(),
    ))]
    pub(crate) fn len(self) -> usize {
        match self {
            Self::Full => FULL,
            Self::Compact => COMPACT,
            Self::Fit(size) => usize::from(size),
        }
    }

    /// Bytes for an inline bucket's targets and values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r as int == self.room(),
    ))]
    pub(crate) fn data(self) -> usize {
        self.len() - NAME
    }

    /// How many edges an inline bucket holds here with values of `width`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            width <= 32,
        ensures
            r as int == self.room() / (ids.size() + width),
    ))]
    #[expect(
        clippy::manual_unwrap_or_default,
        reason = "Verus has no specification of `Result::unwrap_or_default`"
    )]
    pub(crate) fn cap(self, ids: Ids, width: usize) -> u8 {
        match u8::try_from(self.data() / (ids.len() + width)) {
            Ok(cap) => cap,
            Err(_) => 0,
        }
    }

    /// Where an inline bucket's values start: after the room for its targets.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            width <= 32,
        ensures
            r as int == self.values_at(width as int, ids),
    ))]
    pub(crate) fn cap_bytes(self, ids: Ids, width: usize) -> usize {
        let cap = self.data() / (ids.len() + width);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(0 <= cap <= 20) by (nonlinear_arith)
                requires cap == self.room() / (ids.size() + width), self.room() <= 20, self.room() >= 0, ids.size() >= 2, width >= 0;
        }
        ids.span(cap)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Slot {
    /// The slot's bytes.
    pub(crate) open spec fn size(self) -> int {
        match self {
            Slot::Full => 23,
            Slot::Compact => 11,
            Slot::Fit(size) => size as int,
        }
    }

    /// The slot holds a head's name and at most a full slot's bytes.
    pub(crate) open spec fn wf(self) -> bool {
        3 <= self.size() <= 23
    }

    /// Bytes for an inline bucket's targets and values.
    pub(crate) open spec fn room(self) -> int {
        self.size() - 3
    }

    /// Where an inline bucket's values start with values of `width`: after the room for its
    /// targets, `ids` wide each.
    pub(crate) open spec fn values_at(self, width: int, ids: Ids) -> int {
        ids.off(self.room() / (ids.size() + width))
    }

    /// `count` edges with values of `width` fit the slot's room: their targets lie before
    /// [`Self::values_at`], and their values after it, within the room.
    pub(crate) proof fn lemma_room(self, count: int, width: int, ids: Ids)
        requires
            0 <= count,
            0 <= width <= 32,
            count * (ids.size() + width) <= self.room(),
        ensures
            ids.off(count) <= self.values_at(width, ids),
            self.values_at(width, ids) + count * width <= self.room(),
            0 <= count * width,
    {
        let z = ids.size();
        let f = self.room() / (z + width);
        ids.lemma_off(count);
        ids.lemma_off(f);
        assert(count <= f) by (nonlinear_arith)
            requires
                count * (z + width) <= self.room(),
                f == self.room() / (z + width),
                z >= 2,
                0 <= width,
                0 <= count;
        assert(f * (z + width) <= self.room()) by (nonlinear_arith)
            requires
                f == self.room() / (z + width),
                z >= 2,
                0 <= width,
                self.room() >= 0;
        assert(z * f + count * width <= f * (z + width) && 0 <= count * width) by (nonlinear_arith)
            requires
                0 <= count <= f,
                0 <= width;
    }

    /// Fewer edges, or narrower ones, take no more room.
    pub(crate) proof fn lemma_less(self, count: int, more: int, width: int, ids: Ids, wide: Ids)
        requires
            0 <= count <= more,
            0 <= width,
            ids.size() <= wide.size(),
            more * (wide.size() + width) <= self.room(),
        ensures
            count * (ids.size() + width) <= self.room(),
    {
        let (a, b) = (ids.size(), wide.size());
        assert(count * (a + width) <= more * (b + width)) by (nonlinear_arith)
            requires 0 <= count <= more, 0 <= a <= b, 0 <= width;
    }
}

/// A head's flags byte: the direction's bits, the tier's code and an inline bucket's count.
spec fn flag_bits(direction: u8, tier: u8, count: u8) -> u8 {
    direction | tier << 2 | count << 4
}

/// The flags of direction bits (0 to 2), a tier code (0 to 3) and a count below 16 give each
/// back.
proof fn lemma_flag_bits()
    ensures
        forall|d: u8, t: u8, c: u8|
            d <= 2 && t <= 3 && c < 16 ==> {
                &&& #[trigger] flag_bits(d, t, c) & 3 == d
                &&& (flag_bits(d, t, c) >> 2) & 3 == t
                &&& flag_bits(d, t, c) >> 4 == c
            },
{
    assert forall|d: u8, t: u8, c: u8| d <= 2 && t <= 3 && c < 16 implies {
        &&& #[trigger] flag_bits(d, t, c) & 3 == d
        &&& (flag_bits(d, t, c) >> 2) & 3 == t
        &&& flag_bits(d, t, c) >> 4 == c
    } by {
        assert(d <= 2 && t <= 3 && c < 16 ==> {
            &&& (d | t << 2 | c << 4) & 3 == d
            &&& ((d | t << 2 | c << 4) >> 2) & 3 == t
            &&& (d | t << 2 | c << 4) >> 4 == c
        }) by (bit_vector);
    }
}

/// Any flags byte is the flags of its own parts.
proof fn lemma_flags_split(f: u8)
    ensures
        f == flag_bits(f & 3, (f >> 2) & 3, f >> 4),
{
    assert(f == (f & 3) | ((f >> 2) & 3) << 2 | (f >> 4) << 4) by (bit_vector);
}

/// [`wide_code`]'s code.
spec fn wide_of(ids: Ids) -> u8 {
    if ids is Short { 0 } else { 1 }
}

/// [`inline_code`]'s code.
spec fn inline_of(ids: Ids) -> u8 {
    if ids is Short { INLINE } else { INLINE_LONG }
}

/// The tier's code in a head's flags.
spec fn code_of(tier: Tier) -> u8 {
    match tier {
        Tier::Inline { ids, .. } => inline_of(ids),
        Tier::Array { .. } => ARRAY,
        Tier::Hub { .. } => HUB,
    }
}

/// An inline bucket's count, as its head's flags record it; for an array, how wide its targets
/// are ([`wide_code`]); for a hub, its directory's room code ([`room_code`]).
spec fn count_of(tier: Tier) -> u8 {
    match tier {
        Tier::Inline { count, .. } => count,
        Tier::Array { ids, .. } => wide_of(ids),
        Tier::Hub { directory, .. } => room_code(directory),
    }
}

/// Whether `bytes` name a head of `key`: its label and direction.
pub(crate) open spec fn names_of(bytes: Seq<u8>, key: Key) -> bool {
    &&& fits(bytes, 0, 2)
    &&& u16_of(window(bytes, 0, 2)) == key.label_of().number()
    &&& bytes.len() > 2
    &&& bytes[2] & 3 == key.direction_of().bit_of()
}

impl Head {
    /// The head's key.
    pub(crate) closed spec fn spec_key(self) -> Key {
        self.key
    }

    /// The head's flags byte.
    spec fn flags(self) -> u8 {
        flag_bits(self.key.direction_of().bit_of(), code_of(self.tier), count_of(self.tier))
    }

    /// Whether `bytes` hold the head in `slot`: what [`Head::encode`] writes and
    /// [`Head::decode`] reads.
    pub(crate) closed spec fn written(self, slot: Slot, bytes: Seq<u8>) -> bool {
        &&& bytes.len() >= slot.size()
        &&& bytes.subrange(0, 2) == u16_bytes(self.key.label_of().number())
        &&& bytes[2] == self.flags()
        &&& match self.tier {
            Tier::Inline { data, .. } => bytes.subrange(3, slot.size()) == data@.take(slot.room()),
            Tier::Array { count, class, at, .. } => {
                &&& bytes.subrange(3, 5) == u16_bytes(count)
                &&& bytes[5] as int == class.id()
                &&& bytes.subrange(6, 11) == u64_bytes(at / 16).take(5)
            },
            Tier::Hub { count, directory } => {
                &&& bytes.subrange(3, 7) == u32_bytes(count)
                &&& bytes.subrange(7, 11) == u32_bytes(spot_spec(directory))
            },
        }
    }

    /// Whether the head is one `slot` holds: an inline count and data that fit, an array's
    /// class and 16-byte aligned offset below 2^44, a hub's directory in a place a head can
    /// name ([`hub_fits`]).
    pub(crate) closed spec fn fits(self, slot: Slot) -> bool {
        &&& NAME <= slot.size() <= FULL
        &&& match self.tier {
            Tier::Inline { count, ids, data } => {
                &&& count as int <= ids.fit(slot.room())
                &&& count == 0 ==> ids is Short
                &&& forall|i: int| slot.room() <= i < 20 ==> data[i] == 0
            },
            Tier::Array { class, at, .. } => {
                &&& COMPACT <= slot.size()
                &&& class.valid()
                &&& at % 16 == 0
                &&& at / 16 < 0x100_0000_0000
            },
            Tier::Hub { directory, .. } => {
                &&& COMPACT <= slot.size()
                &&& hub_fits(directory)
            },
        }
    }

    /// A head that fits `slot` and is written in `bytes` is of `key` exactly when `bytes` name
    /// it.
    pub(crate) proof fn lemma_names(self, slot: Slot, bytes: Seq<u8>, key: Key)
        requires
            self.fits(slot),
            self.written(slot, bytes),
        ensures
            names_of(bytes, key) <==> self.spec_key() == key,
    {
        lemma_flag_bits();
        le::lemma_u16();
        let n = self.key.label_of().number();
        assert(u16_bytes(n).len() == 2);
        assert(window(bytes, 0, 2) == bytes.subrange(0, 2));
        Label::lemma_numbered(self.key.label_of(), key.label_of());
        Key::lemma_named(self.key, key);
        assert(count_of(self.tier) < 32);
        if names_of(bytes, key) {
            assert(self.key.direction_of().bit_of() == key.direction_of().bit_of());
        }
    }

    /// Whether a head is written in some bytes depends only on the slot's first bytes of them.
    pub(crate) proof fn lemma_prefix(self, slot: Slot, bytes: Seq<u8>, other: Seq<u8>)
        requires
            slot.wf(),
            self.least() <= slot.size(),
            bytes.len() >= slot.size(),
            other.len() >= slot.size(),
            bytes.subrange(0, slot.size()) == other.subrange(0, slot.size()),
        ensures
            self.written(slot, bytes) == self.written(slot, other),
    {
        let n = slot.size();
        assert forall|a: int, b: int| 0 <= a <= b <= n implies #[trigger] bytes.subrange(a, b) == other.subrange(a, b) by {
            assert(bytes.subrange(a, b) =~= bytes.subrange(0, n).subrange(a, b));
            assert(other.subrange(a, b) =~= other.subrange(0, n).subrange(a, b));
        }
        assert(bytes[2] == bytes.subrange(0, n)[2]);
        assert(other[2] == other.subrange(0, n)[2]);
        if n > 5 {
            assert(bytes[5] == bytes.subrange(0, n)[5]);
            assert(other[5] == other.subrange(0, n)[5]);
        }
    }

    /// The head is an array's, `was` but for its count.
    pub(in crate::bucket) open spec fn recounts(self, was: Self) -> bool {
        &&& self.spec_key() == was.spec_key()
        &&& self.tier matches Tier::Array { class, at, ids, .. }
            && was.tier matches Tier::Array { class: c, at: a, ids: i, .. } && class == c && at == a && ids == i
    }

    /// The bytes of an array's head, with another count written over its own, are the head with
    /// that count.
    pub(in crate::bucket) proof fn lemma_recounted(self, was: Self, slot: Slot, bytes: Seq<u8>, after: Seq<u8>)
        requires
            11 <= slot.size() == bytes.len(),
            self.recounts(was),
            was.written(slot, bytes),
            self.tier matches Tier::Array { count, .. } && after == written(bytes, NAME as int, u16_bytes(count)),
        ensures
            self.written(slot, after),
            after.len() == slot.size(),
    {
        assert(after.subrange(0, 2) =~= bytes.subrange(0, 2));
        assert(after.subrange(6, 11) =~= bytes.subrange(6, 11));
        assert(after[2] == bytes[2] && after[5] == bytes[5]);
        if let Tier::Array { count, .. } = self.tier {
            assert(after.subrange(3, 5) =~= u16_bytes(count));
        }
    }

    /// Two heads that fit `slot` and are written in the same bytes are the same head.
    pub(crate) proof fn lemma_unique(a: Self, b: Self, slot: Slot, bytes: Seq<u8>)
        requires
            a.fits(slot),
            a.written(slot, bytes),
            b.fits(slot),
            b.written(slot, bytes),
        ensures
            a == b,
    {
        lemma_flag_bits();
        le::lemma_u16();
        le::lemma_u32();
        lemma_u64();
        le::lemma_u40();
        let (na, nb) = (a.key.label_of().number(), b.key.label_of().number());
        assert(u16_bytes(na).len() == 2 && u16_bytes(nb).len() == 2);
        Label::lemma_numbered(a.key.label_of(), b.key.label_of());
        Key::lemma_named(a.key, b.key);
        match (a.tier, b.tier) {
            (Tier::Inline { data: x, .. }, Tier::Inline { data: y, .. }) => {
                assert forall|i: int| 0 <= i < 20 implies x@[i] == y@[i] by {
                    if i < slot.room() {
                        assert(x@.take(slot.room())[i] == y@.take(slot.room())[i]);
                    }
                }
                assert(x =~= y);
            },
            (
                Tier::Array { count: m, class: x, at: p, .. },
                Tier::Array { count: n, class: y, at: q, .. },
            ) => {
                assert(u16_bytes(m).len() == 2 && u16_bytes(n).len() == 2);
                Class::lemma_numbered(x, y);
                lemma_u40_take(p / 16);
                lemma_u40_take(q / 16);
                assert(p / 16 == q / 16);
            },
            (
                Tier::Hub { count: m, directory: p },
                Tier::Hub { count: n, directory: q },
            ) => {
                assert(u32_bytes(m).len() == 4 && u32_bytes(n).len() == 4);
                assert(u32_bytes(spot_spec(p)).len() == 4 && u32_bytes(spot_spec(q)).len() == 4);
                assert(spot_spec(p) == spot_spec(q));
                lemma_seat(p);
                lemma_seat(q);
            },
            _ => {},
        }
    }
}

impl Head {
    /// The fewest bytes a slot of the head has: an array's or a hub's need a compact slot's.
    pub(crate) closed spec fn least(self) -> int {
        if self.tier is Inline { 3 } else { 11 }
    }

    /// Whether an inline bucket's edges, with values of `width`, fit `slot`'s room.
    pub(crate) closed spec fn laid(self, slot: Slot, width: Width) -> bool {
        match self.tier {
            Tier::Inline { count, ids, .. } => count * (ids.size() + width.size()) <= slot.room(),
            _ => true,
        }
    }

    /// What the head holds in `slot`, with values of `width`.
    pub(crate) closed spec fn held(self, slot: Slot, width: Width) -> Held {
        match self.tier {
            Tier::Inline { count, ids, data } => {
                let values = slot.values_at(width.size() as int, ids);
                Held::Inline {
                    key: self.key,
                    ids,
                    targets: ids.all(data@.subrange(0, ids.off(count as int))),
                    values: data@.subrange(values, values + count * width.size()),
                }
            },
            _ => Held::Other { head: self },
        }
    }

    /// A head not laid out for a compact slot is an inline one with edges.
    pub(crate) proof fn lemma_uncompact(self, width: Width)
        ensures
            self.laid(Slot::Compact, width) || self.is_inline() && self.count_spec() >= 1,
    {
        self.lemma_count_tier();
        if let Tier::Inline { count, ids, .. } = self.tier {
            assert(count == 0 ==> count * (ids.size() + width.size()) == 0) by (nonlinear_arith);
        }
    }

    /// Slots of one size hold a head alike, whatever each is called.
    pub(crate) proof fn lemma_sized(self, slot: Slot, other: Slot, bytes: Seq<u8>)
        requires
            slot.size() == other.size(),
        ensures
            self.fits(slot) == self.fits(other),
            self.written(slot, bytes) == self.written(other, bytes),
            forall|w: Width| #[trigger] self.laid(slot, w) == self.laid(other, w),
            forall|w: Width| #[trigger] self.held(slot, w) == self.held(other, w),
    {
    }

    /// A head laid out for a compact slot is laid out for a full one.
    pub(crate) proof fn lemma_widens(self, width: Width)
        requires
            self.laid(Slot::Compact, width),
        ensures
            self.laid(Slot::Full, width),
    {
    }

    /// A head laid out for a slot that is one holds at most ten edges: their targets take at
    /// most a full slot's room.
    pub(crate) proof fn lemma_few(self, slot: Slot, width: Width)
        requires
            self.laid(slot, width),
            slot.wf(),
        ensures
            2 * self.held(slot, width).edges(width.size() as int).len() <= 20,
    {
        if let Tier::Inline { count, ids, data } = self.tier {
            let (c, w) = (count as int, width.size() as int);
            let z = ids.size();
            ids.lemma_off(c);
            assert(z * c <= 20) by (nonlinear_arith)
                requires
                    c * (z + w) <= slot.room(),
                    slot.room() <= 20,
                    0 <= w,
                    0 <= c;
            assert(data@.subrange(0, ids.off(c)).len() == ids.off(c));
        }
    }

    /// A head laid out for a slot is laid out for a full one.
    pub(crate) proof fn lemma_widens_from(self, slot: Slot, width: Width)
        requires
            slot.wf(),
            self.laid(slot, width),
        ensures
            self.laid(Slot::Full, width),
    {
    }

    /// The head is an empty bucket's.
    pub(crate) closed spec fn blank(self) -> bool {
                &&& self.tier matches Tier::Inline { count, ids, data } && count == 0 && ids is Short
            && forall|i: int| 0 <= i < 20 ==> data@[i] == 0
    }

    /// The empty bucket of a key has one head.
    pub(crate) proof fn lemma_blank_one(self, other: Self)
        requires
            self.blank(),
            other.blank(),
            self.spec_key() == other.spec_key(),
        ensures
            self == other,
    {
        if let Tier::Inline { data: a, .. } = self.tier {
            if let Tier::Inline { data: b, .. } = other.tier {
                assert(a@ =~= b@);
                assert(a == b);
            }
        }
    }

    /// An empty bucket's head fits and is laid out in any slot, and holds nothing.
    pub(crate) proof fn lemma_blank(self, slot: Slot, width: Width)
        requires
            slot.wf(),
            self.blank(),
        ensures
            self.fits(slot),
            self.laid(slot, width),
            self.held(slot, width) == Held::empty(self.spec_key()),
            self.is_inline(),
            self.holds_inline(0),
    {
        self.lemma_empty(slot, width);
    }

    /// An empty bucket's head is inline and counts no edges.
    pub(in crate::bucket) proof fn lemma_blank_inline(self)
        requires
            self.blank(),
        ensures
            self.tier matches Tier::Inline { count, ids, .. } && count == 0 && ids is Short,
    {
    }

    /// The empty head of `key` fits and is laid out in any slot, and holds nothing.
    pub(in crate::bucket) proof fn lemma_empty(self, slot: Slot, width: Width)
        requires
            slot.wf(),
            self.tier matches Tier::Inline { count, ids, data } && count == 0 && ids is Short
                && forall|i: int| 0 <= i < 20 ==> data@[i] == 0,
        ensures
            self.fits(slot),
            self.laid(slot, width),
            self.held(slot, width) == Held::empty(self.key),
    {
        let values = slot.values_at(width.size() as int, Ids::Short);
        assert(0 <= values <= slot.room()) by (nonlinear_arith)
            requires values == 2 * (slot.room() / (2 + width.size())), slot.room() >= 0, width.size() >= 0;
        if let Tier::Inline { data, .. } = self.tier {
            assert(Ids::Short.all(data@.subrange(0, 0)) =~= Seq::<u32>::empty());
            assert(data@.subrange(values, values) =~= Seq::<u8>::empty());
        }
    }

    /// What moving a head from a slot of `from` to one of `to`, in both of which it is laid out,
    /// needs: room in both for an inline head's edges. Any other head moves as it is.
    pub(in crate::bucket) proof fn lemma_moves(self, from: Slot, to: Slot, width: Width)
        requires
            to.wf(),
            self.least() <= to.size(),
            self.fits(from),
            self.laid(from, width),
            self.laid(to, width),
        ensures
            from.wf(),
            self.spec_key() == self.key,
            self.tier matches Tier::Inline { count, ids, .. } ==> {
                &&& count * (ids.size() + width.size()) <= from.room()
                &&& count * (ids.size() + width.size()) <= to.room()
            },
            !(self.tier is Inline) ==> self.fits(to) && self.held(to, width) == self.held(from, width),
    {
    }

    /// An inline head whose data `relaid` moved from `from` to `to` holds the same, fits `to`
    /// and is laid out there.
    pub(in crate::bucket) proof fn lemma_moved(self, was: Self, from: Slot, to: Slot, width: Width)
        requires
            width.size() <= MAX_WIDTH,
            to.wf(),
            was.fits(from),
            was.laid(from, width),
            was.laid(to, width),
            self.key == was.key,
            was.tier matches Tier::Inline { count, ids, data } && self.tier matches Tier::Inline { count: c, ids: i, data: d }
                && c == count && i == ids && moved_data(data@, count as int, (from, ids), d@, (to, ids), width.size() as int),
        ensures
            self.spec_key() == was.spec_key(),
            self.fits(to),
            self.laid(to, width),
            self.held(to, width) == was.held(from, width),
    {
        if let (Tier::Inline { count, ids, data }, Tier::Inline { data: d, .. }) = (was.tier, self.tier) {
            to.lemma_room(count as int, width.size() as int, ids);
            ids.lemma_off(count as int);
        }
    }
}

impl Head {
    /// Heads holding the same are of one key, both inline or neither, and the same head unless
    /// inline.
    pub(in crate::bucket) proof fn lemma_held_same(self, other: Self, slots: (Slot, Slot), widths: (Width, Width))
        requires
            self.held(slots.0, widths.0) == other.held(slots.1, widths.1),
        ensures
            self.spec_key() == other.spec_key(),
            (self.tier is Inline) == (other.tier is Inline),
            !(self.tier is Inline) ==> self == other,
    {
    }

    /// Heads holding the same are of one key.
    pub(crate) proof fn lemma_held_key(self, other: Self, slots: (Slot, Slot), widths: (Width, Width))
        requires
            self.held(slots.0, widths.0) == other.held(slots.1, widths.1),
        ensures
            self.spec_key() == other.spec_key(),
    {
        self.lemma_held_same(other, slots, widths);
    }

    /// A head that is not inline holds itself.
    pub(in crate::bucket) proof fn lemma_held_other(self, slot: Slot, width: Width)
        requires
            !(self.tier is Inline),
        ensures
            self.held(slot, width) == (Held::Other { head: self }),
    {
    }

    /// What an inline head is: of its key; fitting `slot` and laid out there exactly when its
    /// count and data are; holding its data's targets and values.
    pub(in crate::bucket) proof fn lemma_inline(self, slot: Slot, width: Width)
        requires
            slot.wf(),
            self.tier is Inline,
        ensures
            self.spec_key() == self.key,
            self.tier matches Tier::Inline { count, ids, data } && {
                let values = slot.values_at(width.size() as int, ids);
                &&& self.fits(slot) <==> {
                                        &&& count as int <= ids.fit(slot.room())
                    &&& count == 0 ==> ids is Short
                    &&& forall|i: int| slot.room() <= i < 20 ==> data[i] == 0
                }
                &&& self.laid(slot, width) <==> count * (ids.size() + width.size()) <= slot.room()
                &&& self.held(slot, width) == Held::Inline {
                    key: self.key,
                    ids,
                    targets: ids.all(data@.subrange(0, ids.off(count as int))),
                    values: data@.subrange(values, values + count * width.size()),
                }
            },
    {
    }
}

impl Head {
    /// What an array's head is: of its key; fitting a slot when its class is valid and its offset
    /// 16-byte aligned below 2^44; laid out in any slot, and holding itself.
    pub(in crate::bucket) proof fn lemma_array(self, slot: Slot, width: Width)
        requires
            slot.wf(),
            11 <= slot.size(),
            self.tier is Array,
        ensures
            self.spec_key() == self.key,
            self.tier matches Tier::Array { class, at, .. } && (self.fits(slot) <==> {
                                &&& class.valid()
                &&& at % 16 == 0
                &&& at / 16 < 0x100_0000_0000
            }),
            self.laid(slot, width),
            self.held(slot, width) == (Held::Other { head: self }),
    {
    }

    /// What a hub's head is: of its key; fitting a slot when a head can name its directory;
    /// laid out in any slot, and holding itself.
    pub(in crate::bucket) proof fn lemma_hub(self, slot: Slot)
        requires
            slot.wf(),
            11 <= slot.size(),
            self.tier is Hub,
        ensures
            self.spec_key() == self.key,
            self.tier matches Tier::Hub { directory, .. } && (self.fits(slot) <==> hub_fits(directory)),
            forall|width: Width| #[trigger] self.laid(slot, width),
            forall|width: Width| #[trigger] self.held(slot, width) == (Held::Other { head: self }),
    {
    }
}

/// What any head written in `bytes` says about them: the checks [`Head::decode`] makes pass.
proof fn lemma_held(slot: Slot, bytes: Seq<u8>)
    ensures
        (exists|h: Head| h.fits(slot) && h.written(slot, bytes)) ==> {
            &&& bytes[2] & 3 != 3
            &&& (bytes[2] >> 2) & 3 == INLINE ==> bytes[2] >> 4 <= slot.room() / 2
            &&& (bytes[2] >> 2) & 3 == INLINE_LONG ==> bytes[2] >> 4 != 0 && bytes[2] >> 4 <= slot.room() / 4
            &&& (bytes[2] >> 2) & 3 == ARRAY ==> bytes[2] >> 4 <= 1
            &&& (bytes[2] >> 2) & 3 == HUB ==> bytes[2] >> 4 <= 6
            &&& (bytes[2] >> 2) & 3 == ARRAY ==> bytes[5] <= SLAB_CLASSES
        },
{
    if exists|h: Head| h.fits(slot) && h.written(slot, bytes) {
        let h = choose|h: Head| h.fits(slot) && h.written(slot, bytes);
        lemma_flag_bits();
        le::lemma_u16();
        assert(u16_bytes(h.key.label_of().number()).len() == 2);
        assert(h.flags() == flag_bits(h.key.direction_of().bit_of(), code_of(h.tier), count_of(h.tier)));
        if let Tier::Array { class, .. } = h.tier {
            class.lemma_valid();
        }
        if let Tier::Hub { directory, .. } = h.tier {
            lemma_seat(directory);
        }
    }
}

/// The hub's count and spot that `bytes` spell are what they spell.
proof fn lemma_hub_read(bytes: Seq<u8>)
    requires
        bytes.len() >= 11,
    ensures
        u32_bytes(u32_of(bytes.subrange(3, 7))) == bytes.subrange(3, 7),
        u32_bytes(u32_of(bytes.subrange(7, 11))) == bytes.subrange(7, 11),
{
    le::lemma_u32();
    assert(bytes.subrange(3, 7).len() == 4 && bytes.subrange(7, 11).len() == 4);
}

/// A number below 2^40 is the one its first five bytes, then three zeros, spell.
proof fn lemma_u40_take(x: u64)
    requires
        x < 0x100_0000_0000,
    ensures
        u64_of(u64_bytes(x).take(5) + seq![0u8, 0, 0]) == x,
{
    lemma_u64();
    le::lemma_u40();
    assert(u64_bytes(x).take(5) + seq![0u8, 0, 0] =~= u64_bytes(x)) by {
        assert(u64_bytes(x) =~= u64_bytes(x).take(5) + u64_bytes(x).skip(5));
    }
}

/// A head fits only a slot that holds its name and no more than a full slot, and a compact one's
/// bytes unless it is inline.
pub(crate) broadcast proof fn lemma_fitted(h: Head, slot: Slot)
    ensures
        #[trigger] h.fits(slot) ==> slot.wf() && h.least() <= slot.size(),
{
}

/// A head takes at least a name's bytes and at most a compact slot's.
pub(crate) proof fn lemma_least_small(h: Head)
    ensures
        NAME <= h.least() <= Slot::Compact.size(),
{
    lemma_least(h);
}

/// The fewest bytes a slot of a head has.
pub(in crate::bucket) broadcast proof fn lemma_least(h: Head)
    ensures
        #[trigger] h.least() == if h.tier is Inline { 3int } else { 11 },
{
}

/// A blank head holds nothing, in any slot and of any width.
pub(crate) broadcast proof fn lemma_blank_held(h: Head, slot: Slot, width: Width)
    requires
        h.blank(),
        slot.wf(),
    ensures
        #[trigger] h.held(slot, width) == Held::empty(h.spec_key()),
{
    h.lemma_blank(slot, width);
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Head {
    /// The head's key.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_key(),
    ))]
    pub(crate) const fn key(&self) -> Key {
        self.key
    }

    /// An empty bucket of `key`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spec_key() == key,
            r.blank(),
    ))]
    pub(crate) const fn empty(key: Key) -> Self {
        #[cfg(verus_keep_ghost)]
        let _label = key.label();
        let head = Self {
            key,
            tier: Tier::Inline {
                count: 0,
                ids: Ids::Short,
                data: [0; 20],
            },
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(head.blank());
        }
        head
    }

    /// Whether the head is laid out for `slot` with values of `width`: an inline head's edges fit
    /// the slot's room.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
        ensures
            r == self.laid(slot, width),
    ))]
    pub(crate) fn laid_in(&self, slot: Slot, width: Width) -> bool {
        match self.tier {
            Tier::Inline { count, ids, .. } => {
                let stride = ids.len() + width.len();
                let count = usize::from(count);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(count * stride <= 255 * (4 + MAX_WIDTH)) by (nonlinear_arith)
                        requires count <= 255, stride <= 4 + MAX_WIDTH;
                }
                slot.len() >= NAME && count * stride <= slot.len() - NAME
            }
            Tier::Array { .. } | Tier::Hub { .. } => true,
        }
    }

    /// The bytes of a packed entry for the head with room for `more` inline edges past those it
    /// holds: inline edges while they take no more than an array's or a hub's head would, else
    /// that head. A wider entry would hold a few edges more, but each one put in or taken out
    /// would lay the list anew.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
        ensures
            3 <= r <= 23,
            r >= self.least(),
            r < 11 ==> self.takes_more(width, (more.0 as int, more.1), r as int),
            !self.is_inline() ==> r == 11,
            self.laid(Slot::Full, width) ==> self.laid(Slot::Fit(r), width),
    ))]
    pub(crate) fn fit(&self, width: Width, more: (u8, Ids)) -> u8 {
        let (held, ids) = match self.tier {
            Tier::Inline { count, ids, .. } => (usize::from(count), ids),
            Tier::Array { .. } | Tier::Hub { .. } => return COMPACT_U8,
        };
        let wide = ids.or(more.1);
        let stride = wide.len() + width.len();
        let most = usize::from(Slot::Compact.cap(wide, width.len()));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(held * (ids.size() + width.size()) <= 255 * 36) by (nonlinear_arith)
                requires held <= 255, ids.size() + width.size() <= 36;
        }
        let holds = held * (ids.len() + width.len());
        let want = held + usize::from(more.0);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(most * stride <= 8) by (nonlinear_arith)
                requires most == 8usize / stride, stride >= 2;
        }
        let size = if want <= most {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(want * stride <= most * stride) by (nonlinear_arith)
                    requires want <= most, stride >= 2;
                assert(holds <= want * stride) by (nonlinear_arith)
                    requires holds == held * (ids.size() + width.size()), held <= want, ids.size() + width.size() <= stride;
            }
            NAME + want * stride
        } else if NAME + holds > FULL {
            FULL
        } else if NAME + holds > COMPACT {
            NAME + holds
        } else {
            COMPACT
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if self.laid(Slot::Full, width) {
                assert(holds <= 20);
                assert(holds + 3 <= size);
                assert(size <= 23);
            }
        }
        match u8::try_from(size) {
            Ok(size) => size,
            Err(_) => FULL_U8,
        }
    }

    /// Whether the head fits a compact slot with values of `width`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
        ensures
            r == self.laid(Slot::Compact, width),
    ))]
    pub(in crate::bucket) fn compacts(&self, width: Width) -> bool {
        match self.tier {
            Tier::Inline { count, ids, .. } => {
                let stride = ids.len() + width.len();
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(count * stride <= 255 * 36) by (nonlinear_arith)
                        requires count <= 255, stride <= 36;
                }
                usize::from(count) * stride <= Slot::Compact.data()
            }
            Tier::Array { .. } | Tier::Hub { .. } => true,
        }
    }

    /// An empty bucket's head's first three bytes: its label, direction and tier. The rest of
    /// its bytes, in any slot, are zeros.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.blank(),
        ensures
            forall|slot: Slot, bytes: Seq<u8>| slot.wf() && bytes.len() >= slot.size() && bytes.subrange(0, 3) == r@
                && (forall|i: int| 3 <= i < slot.size() ==> bytes[i] == 0) ==> #[trigger] self.written(slot, bytes),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no specification of `u16::to_le_bytes`; each cast keeps the 8 bits masked"
    )]
    pub(crate) fn blank_name(&self) -> [u8; 3] {
        let id = self.key.label().id();
        let name = [
            (id & 0xff) as u8,
            ((id >> 8) & 0xff) as u8,
            self.key.direction().bit() | INLINE << 2,
        ];
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_flag_bits();
            let d = self.key.direction_of().bit_of();
            assert(d | INLINE << 2 == flag_bits(d, INLINE, 0)) by {
                assert(d | 1u8 << 2 == d | 1u8 << 2 | 0u8 << 4) by (bit_vector);
            }
            assert forall|slot: Slot, bytes: Seq<u8>| slot.wf() && bytes.len() >= slot.size() && bytes.subrange(0, 3) == name@
                && (forall|i: int| 3 <= i < slot.size() ==> bytes[i] == 0) implies #[trigger] self.written(slot, bytes) by {
                assert(bytes[0] == name@[0] && bytes[1] == name@[1] && bytes[2] == name@[2]);
                assert(bytes.subrange(0, 2) =~= u16_bytes(self.key.label_of().number()));
                if let Tier::Inline { data, .. } = self.tier {
                    assert(bytes.subrange(3, slot.size()) =~= data@.take(slot.room()));
                }
            }
        }
        name
    }

    /// Writes the head into `out` ([`FULL`] bytes) for `slot`, returning its length.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            slot.wf(),
            self.least() <= slot.size(),
            old(out)@.len() == FULL,
        ensures
            r as int == slot.size(),
            final(out)@.len() == FULL,
            self.written(slot, final(out)@),
    ))]
    pub(crate) fn encode(&self, slot: Slot, out: &mut [u8]) -> usize {
        let (tier, inline) = match self.tier {
            Tier::Inline { count, ids, data } => {
                // Of a known length, as in `decode`: a packed entry takes all the data too, and
                // its writer keeps only the entry's bytes.
                match slot {
                    Slot::Full | Slot::Fit(_) => le::put(out, NAME, &data),
                    Slot::Compact => le::put(out, NAME, le::slice(&data, 0, 8)),
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(out@.subrange(3, slot.size()) =~= data@.take(slot.room()));
                }
                (inline_code(ids), count)
            }
            Tier::Array {
                count,
                class,
                at,
                ids,
            } => {
                le::put_u16(out, NAME, count);
                le::put(out, NAME + 2, &[class.index()]);
                le::put(out, NAME + 3, le::slice(&le::u64_to(at / 16), 0, 5));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(out@.subrange(3, 5) =~= u16_bytes(count));
                    assert(out@.subrange(6, 11) =~= u64_bytes(at / 16).take(5));
                }
                (ARRAY, wide_code(ids))
            }
            Tier::Hub { count, directory } => {
                le::put_u32(out, NAME, count);
                let (room, unit) = seat_of(directory);
                le::put_u32(out, NAME + 4, unit);
                #[cfg(verus_keep_ghost)]
                proof! {
                    le::lemma_u32();
                    assert(u32_bytes(count).len() == 4);
                    assert(u32_bytes(spot_spec(directory)).len() == 4);
                    assert(out@.subrange(3, 7) =~= u32_bytes(count));
                    assert(out@.subrange(7, 11) =~= u32_bytes(spot_spec(directory)));
                }
                (HUB, room)
            }
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost tiered = out@;
        }
        le::put_u16(out, 0, self.key.label().id());
        le::put(
            out,
            2,
            &[self.key.direction().bit() | tier << 2 | inline << 4],
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            le::lemma_u16();
            assert(out@.subrange(0, 2) =~= u16_bytes(self.key.label_of().number()));
            match self.tier {
                Tier::Inline { .. } => {
                    assert(out@.subrange(3, slot.size()) =~= tiered.subrange(3, slot.size()));
                },
                Tier::Array { .. } => {
                    assert(out@.subrange(3, 5) =~= tiered.subrange(3, 5));
                    assert(out@.subrange(6, 11) =~= tiered.subrange(6, 11));
                },
                Tier::Hub { .. } => {
                    assert(out@.subrange(3, 7) =~= tiered.subrange(3, 7));
                    assert(out@.subrange(7, 11) =~= tiered.subrange(7, 11));
                },
            }
        }
        slot.len()
    }

    /// Whether `bytes` hold a head of `key`: a check before decoding the head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == names_of(bytes@, key),
    ))]
    pub(crate) fn names(bytes: &[u8], key: Key) -> bool {
        le::u16_at(bytes, 0) == key.label().id()
            && match bytes.get(2) {
                Some(flags) => *flags & 3 == key.direction().bit(),
                None => false,
            }
    }

    /// The head in `bytes` (at least the slot's length) for `slot`, if they hold one: the head
    /// written there, when it fits.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            slot.wf(),
            bytes.len() >= slot.size(),
        ensures
            r matches Some(h) ==> h.fits(slot) && h.written(slot, bytes@),
            (exists|h: Head| h.fits(slot) && h.written(slot, bytes@)) ==> r is Some,
    ))]
    pub(crate) fn decode(slot: Slot, bytes: &[u8]) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_flag_bits();
            le::lemma_u16();
            le::lemma_u32();
            lemma_u64();
            le::lemma_u40();
            lemma_held(slot, bytes@);
        }
        let label = Label::new(le::u16_at(bytes, 0));
        let flags = *bytes.get(2)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_flags_split(flags);
        }
        let key = Key::new(label, Direction::of_bit(flags)?);
        let tier = match (flags >> 2) & 3 {
            INLINE => {
                let count = flags >> 4;
                if usize::from(count) * 2 > slot.data() {
                    return None;
                }
                let data = inline_data(slot, bytes);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(data@.take(slot.room()) =~= bytes@.subrange(3, slot.size()));
                }
                Tier::Inline {
                    count,
                    ids: Ids::Short,
                    data,
                }
            }
            INLINE_LONG => {
                let count = flags >> 4;
                if count == 0 || usize::from(count) * 4 > slot.data() {
                    return None;
                }
                let data = inline_data(slot, bytes);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(data@.take(slot.room()) =~= bytes@.subrange(3, slot.size()));
                }
                Tier::Inline {
                    count,
                    ids: Ids::Long,
                    data,
                }
            }
            ARRAY if flags >> 4 <= 1 && slot.len() >= COMPACT => {
                let count = le::u16_at(bytes, NAME);
                let class = Class::of(*bytes.get(NAME + 2)?)?;
                let unit = le::u40_at(bytes, NAME + 3);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(flags >> 4 <= 1);
                    let s = bytes@.subrange(6, 11) + seq![0u8, 0, 0];
                    assert(bytes@.subrange(3, 5).len() == 2);
                    assert(u16_bytes(u16_of(bytes@.subrange(3, 5))) == bytes@.subrange(3, 5));
                    assert(window(bytes@, 6, 5) =~= bytes@.subrange(6, 11));
                    assert(s.len() == 8 && s[5] == 0 && s[6] == 0 && s[7] == 0);
                    assert(u64_bytes(u64_of(s)) == s);
                    assert(u64_bytes(unit).take(5) =~= bytes@.subrange(6, 11));
                }
                Tier::Array {
                    count,
                    class,
                    at: unit * 16,
                    ids: ids_of(flags >> 4),
                }
            }
            HUB if flags >> 4 <= 6 && slot.len() >= COMPACT => {
                let count = le::u32_at(bytes, NAME);
                let unit = le::u32_at(bytes, NAME + 4);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_hub_read(bytes@);
                    lemma_seat_read((flags >> 4) as int, unit as int);
                }
                Tier::Hub {
                    count,
                    directory: seat(flags >> 4, unit),
                }
            }
            _ => return None,
        };
        Some(Self { key, tier })
    }
}

/// The inline data a head in `slot` holds in `bytes`: the slot's room of them, the rest cleared.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        NAME <= slot.size() <= FULL,
        bytes.len() >= slot.size(),
    ensures
        forall|i: int| 0 <= i < 20 ==> #[trigger] r@[i] == if i < slot.room() { bytes@[3 + i] } else { 0u8 },
))]
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "part of a decode; out of line, its call and the copy of its result cost more than it does (IC reads)"
)]
fn inline_data(slot: Slot, bytes: &[u8]) -> [u8; 20] {
    // A copy of a known length is a few loads and stores; one of a computed length is
    // a bulk copy, which the IC charges far more for.
    let from = le::slice(bytes, NAME, slot.data());
    match (slot, from) {
        (
            Slot::Full,
            &[
                a0,
                a1,
                a2,
                a3,
                a4,
                a5,
                a6,
                a7,
                a8,
                a9,
                a10,
                a11,
                a12,
                a13,
                a14,
                a15,
                a16,
                a17,
                a18,
                a19,
            ],
        ) => [
            a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19,
        ],
        (Slot::Compact, &[a0, a1, a2, a3, a4, a5, a6, a7]) => [
            a0, a1, a2, a3, a4, a5, a6, a7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        // A packed entry's reader hands a full slot's bytes: read them, a known length, and
        // clear those past the entry.
        (Slot::Fit(_), _) => {
            if let Some(
                &[
                    a0,
                    a1,
                    a2,
                    a3,
                    a4,
                    a5,
                    a6,
                    a7,
                    a8,
                    a9,
                    a10,
                    a11,
                    a12,
                    a13,
                    a14,
                    a15,
                    a16,
                    a17,
                    a18,
                    a19,
                ],
            ) = bytes.get(NAME..FULL)
            {
                le::kept(
                    [
                        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                        a17, a18, a19,
                    ],
                    slot.data(),
                )
            } else {
                let mut data = [0; 20];
                le::put(&mut data, 0, from);
                data
            }
        }
        _ => [0; 20],
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// `out`, for the slot and width of targets in `to`, holds the `count` edges that `data` holds for those
/// in `from`, with values of `width`, and nothing else.
pub(in crate::bucket) open spec fn moved_data(data: Seq<u8>, count: int, from: (Slot, Ids), out: Seq<u8>, to: (Slot, Ids), width: int) -> bool {
    let (old, new) = (from.0.values_at(width, from.1), to.0.values_at(width, to.1));
    &&& out.len() == 20
    &&& to.1.all(out.subrange(0, to.1.off(count))) == from.1.all(data.subrange(0, from.1.off(count)))
    &&& out.subrange(new, new + count * width) == data.subrange(old, old + count * width)
    &&& forall|i: int| 0 <= i < 20 && !(i < to.1.off(count)) && !(new <= i < new + count * width)
        ==> #[trigger] out[i] == 0
}

impl Head {
    /// The head holds its edges itself, with room for `more` past them (how many, and how wide
    /// their targets are) in a slot of `size` bytes, values of `width`.
    pub(crate) closed spec fn takes_more(self, width: Width, more: (int, Ids), size: int) -> bool {
        self.tier matches Tier::Inline { count, ids, .. }
            && (count + more.0) * (ids.or_spec(more.1).size() + width.size()) <= size - 3
    }

    /// A head holding what one that takes `more` edges inline holds takes them too.
    pub(crate) proof fn lemma_takes_same(self, other: Self, slots: (Slot, Slot), width: Width, more: (int, Ids), size: int)
        requires
            self.fits(slots.0),
            other.fits(slots.1),
            self.held(slots.0, width) == other.held(slots.1, width),
            self.takes_more(width, more, size),
        ensures
            other.takes_more(width, more, size),
    {
        if let (Tier::Inline { count: a, ids, data: x }, Tier::Inline { count: b, data: y, .. }) = (self.tier, other.tier) {
            assert(ids.all(x@.subrange(0, ids.off(a as int))).len() == ids.all(y@.subrange(0, ids.off(b as int))).len());
        }
    }

    /// What a check of a head that fits `slot` and is laid out for `width` sees: an array's
    /// class and offset, an inline head's targets in its data.
    pub(in crate::bucket) proof fn lemma_checked(self, slot: Slot, width: Width)
        requires
            self.fits(slot),
            self.laid(slot, width),
        ensures
            self.tier matches Tier::Array { class, at, .. } ==> class.valid() && at % 16 == 0,
            self.tier matches Tier::Inline { count, ids, data } ==> {
                &&& ids.off(count as int) <= 20
                &&& self.held(slot, width).edges(width.size() as int).len() == count
                &&& forall|k: int| 0 <= k < count ==> #[trigger] self.held(slot, width).edges(width.size() as int)[k].0
                    == ids.all(data@)[k]
            },
    {
        if let Tier::Inline { count, ids, data } = self.tier {
            ids.lemma_part(data@, 0, count as int);
        }
    }

    /// A head laid out for a slot is laid out for a full one.
    pub(crate) proof fn lemma_laid_full(self, slot: Slot, width: Width)
        requires
            self.laid(slot, width),
            slot.size() <= FULL,
        ensures
            self.laid(Slot::Full, width),
    {
    }

    /// What a head that fits `slot` writes is all in the first `slot.size()` of its bytes.
    pub(crate) proof fn lemma_written_take(self, slot: Slot, bytes: Seq<u8>, kept: Seq<u8>)
        requires
            self.fits(slot),
            self.written(slot, bytes),
            kept.len() >= slot.size(),
            kept.take(slot.size()) == bytes.take(slot.size()),
        ensures
            self.written(slot, kept),
    {
        let n = slot.size();
        assert forall|x: int, y: int| 0 <= x <= y <= n implies #[trigger] kept.subrange(x, y) == bytes.subrange(x, y) by {
            assert(kept.subrange(x, y) =~= kept.take(n).subrange(x, y));
            assert(bytes.subrange(x, y) =~= bytes.take(n).subrange(x, y));
        }
        assert(kept[2] == kept.take(n)[2]);
        assert(bytes[2] == bytes.take(n)[2]);
        assert(kept.subrange(0, 2) == bytes.subrange(0, 2));
        assert(kept.subrange(3, n) == bytes.subrange(3, n));
        if n >= 11 {
            assert(kept.subrange(3, 5) == bytes.subrange(3, 5));
            assert(kept.subrange(6, 11) == bytes.subrange(6, 11));
            assert(kept.subrange(3, 7) == bytes.subrange(3, 7));
            assert(kept.subrange(7, 11) == bytes.subrange(7, 11));
            assert(kept[5] == kept.take(n)[5]);
            assert(bytes[5] == bytes.take(n)[5]);
        }
    }

    /// What [`Head::takes_more`] says.
    pub(in crate::bucket) proof fn lemma_takes_more(self, width: Width, more: (int, Ids), size: int)
        ensures
            self.takes_more(width, more, size)
                <==> (self.tier matches Tier::Inline { count, ids, .. }
                    && (count + more.0) * (ids.or_spec(more.1).size() + width.size()) <= size - 3),
    {
    }

    /// Room for `more` edges inline is room for fewer whose targets are no wider, and for no more
    /// than ten.
    pub(crate) proof fn lemma_takes_fewer(self, width: Width, more: (int, Ids), fewer: (int, Ids), size: int)
        requires
            self.takes_more(width, more, size),
            0 <= fewer.0 <= more.0,
            more.1 is Long || fewer.1 is Short,
            size <= 23,
        ensures
            self.takes_more(width, fewer, size),
            more.0 <= 10,
    {
        if let Tier::Inline { count, ids, .. } = self.tier {
            let w = width.size() as int;
            let (a, b) = (ids.or_spec(fewer.1).size(), ids.or_spec(more.1).size());
            let (n, m) = (count + fewer.0, count + more.0);
            assert(n * (a + w) <= m * (b + w)) by (nonlinear_arith)
                requires 0 <= n <= m, 0 <= a <= b, 0 <= w;
            assert(more.0 * 2 <= m * (b + w)) by (nonlinear_arith)
                requires 0 <= more.0 <= m, 0 <= w, 2 <= b;
        }
    }

    /// A blank head takes the edges that fit the slot.
    pub(crate) proof fn lemma_blank_takes(self, width: Width, more: (int, Ids), size: int)
        requires
            self.blank(),
            more.0 * (more.1.size() + width.size()) <= size - 3,
        ensures
            self.takes_more(width, more, size),
    {
    }

    /// Once it took one of the edges it had room for, a head has room for the others.
    pub(in crate::bucket) proof fn lemma_took_one(self, was: Self, width: Width, target: u32)
        requires
            was.tier matches Tier::Inline { count: n, .. } && self.tier matches Tier::Inline { count, .. } && count == n + 1,
            self.ids_spec() == was.ids_spec().or_spec(Ids::holding_spec(target)),
        ensures
            forall|more: int, ids: Ids, size: int| ids.holds(target) && was.takes_more(width, (more + 1, ids), size)
                ==> #[trigger] self.takes_more(width, (more, ids), size),
    {
        self.lemma_count_tier();
        was.lemma_count_tier();
    }

    /// Room for edges whose targets are `coming` wide, is room for them as wide as the head's and
    /// `coming` both need.
    pub(crate) proof fn lemma_takes_coming(self, width: Width, coming: Ids, wide: Ids)
        requires
            self.is_inline() ==> wide == self.ids_spec().or_spec(coming),
        ensures
            forall|more: int, size: int| #[trigger] self.takes_more(width, (more, wide), size)
                ==> self.takes_more(width, (more, coming), size),
    {
    }

    /// Room for `more` edges in a slot of some bytes is room for them in a larger one.
    pub(crate) proof fn lemma_takes_more_in(self, width: Width, more: (int, Ids), size: int, larger: int)
        requires
            self.takes_more(width, more, size),
            size <= larger,
        ensures
            self.takes_more(width, more, larger),
    {
    }

    /// The flags byte of a head written in some bytes spells its direction, tier and inline
    /// count.
    proof fn lemma_flags(self, slot: Slot)
        requires
            self.fits(slot),
        ensures
            self.flags() & 3 == self.key.direction_of().bit_of(),
            (self.flags() >> 2) & 3 == code_of(self.tier),
            self.flags() >> 4 == count_of(self.tier),
            self.flags() & 3 != 3,
    {
        lemma_flag_bits();
        assert(count_of(self.tier) < 16);
        assert(flag_bits(self.key.direction_of().bit_of(), code_of(self.tier), count_of(self.tier)) & 3
            == self.key.direction_of().bit_of());
    }

    /// An inline head written in `bytes` has its data there after its name.
    pub(in crate::bucket) proof fn lemma_inline_written(self, slot: Slot, bytes: Seq<u8>)
        requires
            self.written(slot, bytes),
            self.fits(slot),
            self.tier is Inline,
        ensures
            bytes.len() >= slot.size(),
            self.tier matches Tier::Inline { data, .. } && forall|i: int| 0 <= i < slot.room() ==> #[trigger] bytes[3 + i] == data@[i],
    {
        if let Tier::Inline { data, .. } = self.tier {
            assert forall|i: int| 0 <= i < slot.room() implies #[trigger] bytes[3 + i] == data@[i] by {
                assert(bytes.subrange(3, slot.size())[i] == bytes[3 + i]);
                assert(data@.take(slot.room())[i] == data@[i]);
            }
        }
    }

    /// Target `k` of an inline head written in `bytes` is the word after its name.
    pub(crate) proof fn lemma_inline_target(self, slot: Slot, width: Width, bytes: Seq<u8>, k: int)
        requires
            self.fits(slot),
            self.written(slot, bytes),
            self.is_inline(),
            0 <= k < self.count_spec(),
        ensures
            NAME + self.ids_spec().off(k) + self.ids_spec().size() <= slot.size(),
            fits(bytes, NAME + self.ids_spec().off(k), self.ids_spec().size()),
            self.ids_spec().word(window(bytes, NAME + self.ids_spec().off(k), self.ids_spec().size())) == self.held(slot, width).edges(width.size() as int)[k].0,
    {
        if let Tier::Inline { count, ids, data } = self.tier {
            let (at, z) = (ids.off(k), ids.size());
            let t = data@.subrange(0, ids.off(count as int));
            assert(bytes.subrange(3, slot.size()) == data@.take(slot.room()));
            assert(window(bytes, NAME + at, z) =~= t.subrange(at, at + z)) by {
                assert forall|j: int| 0 <= j < z implies #[trigger] window(bytes, NAME + at, z)[j] == t.subrange(at, at + z)[j] by {
                    assert(bytes.subrange(3, slot.size())[at + j] == bytes[3 + at + j]);
                }
            }
        }
    }

    /// How wide the targets of an inline or array head are.
    pub(crate) closed spec fn ids_spec(self) -> Ids {
        match self.tier {
            Tier::Inline { ids, .. } | Tier::Array { ids, .. } => ids,
            Tier::Hub { .. } => Ids::Long,
        }
    }

    /// How many edges the head says its bucket holds.
    pub(crate) closed spec fn count_spec(self) -> u32 {
        match self.tier {
            Tier::Inline { count, .. } => count as u32,
            Tier::Array { count, .. } => count as u32,
            Tier::Hub { count, .. } => count,
        }
    }

    /// Whether the head is an array's, of `count` edges whose targets begin at `at.0`, `at.1` wide.
    pub(crate) closed spec fn arrays(self, at: (u64, Ids), count: u16) -> bool {
        self.tier matches Tier::Array { count: c, at: a, ids, .. } && c == count && (a, ids) == at
    }

    /// An array's head says where and how many.
    pub(in crate::bucket) proof fn lemma_arrays(self, at: (u64, Ids), count: u16)
        requires
            self.arrays(at, count),
        ensures
            self.tier matches Tier::Array { count: c, at: a, ids, .. } && c == count && a == at.0 && ids == at.1,
    {
    }

    /// What a head counts, by its tier.
    pub(in crate::bucket) proof fn lemma_count_tier(self)
        ensures
            match self.tier {
                Tier::Inline { count, ids, .. } => self.count_spec() == count as u32 && self.ids_spec() == ids,
                Tier::Array { count, ids, .. } => self.count_spec() == count as u32 && self.ids_spec() == ids,
                Tier::Hub { count, .. } => self.count_spec() == count && self.ids_spec() is Long,
            },
    {
    }

    /// An inline head that fits its slot holds as many edges as it counts.
    pub(in crate::bucket) proof fn lemma_count(self, slot: Slot, width: Width)
        requires
            self.fits(slot),
            self.tier is Inline,
        ensures
            self.held(slot, width).edges(width.size() as int).len() == self.count_spec(),
    {
    }
}

} // verus!

#[cfg(kani)]
mod proofs {
    use super::*;

    /// Decoding any bytes never panics, and what decodes encodes back to the same bytes (in a
    /// full slot) and decodes to the same head.
    #[kani::proof]
    #[kani::unwind(24)]
    fn decode_is_total_and_round_trips() {
        let bytes: [u8; FULL] = kani::any();
        let slot = if kani::any() {
            Slot::Full
        } else {
            Slot::Compact
        };
        if let Some(head) = Head::decode(slot, &bytes) {
            let mut out = [0; FULL];
            let len = head.encode(slot, &mut out);
            assert_eq!(len, slot.len());
            assert_eq!(Head::decode(slot, &out), Some(head));
        }
    }
}

/// How many edges the head whose bytes begin `bytes` holds, read from its bytes alone, with no
/// head in hand: any head written there holds as many.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bytes@.len() >= NAME + 4,
    ensures
        forall|head: Head, slot: Slot| head.fits(slot) && #[trigger] head.written(slot, bytes@)
            ==> r == head.count_spec(),
))]
pub(crate) fn peek_count(bytes: &[u8]) -> u32 {
    let Some(&flags) = bytes.get(2) else {
        return 0;
    };
    let code = (flags >> 2) & 3;
    let count = if code <= INLINE {
        u32::from(flags >> 4)
    } else if code == ARRAY {
        u32::from(le::u16_at(bytes, NAME))
    } else {
        le::u32_at(bytes, NAME)
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        le::lemma_u16();
        le::lemma_u32();
        assert forall|head: Head, slot: Slot| head.fits(slot) && #[trigger] head.written(slot, bytes@)
            implies count == head.count_spec() by {
            head.lemma_flags(slot);
            head.lemma_count_tier();
            if let Tier::Array { count: c, .. } = head.tier {
                assert(window(bytes@, 3, 2) == bytes@.subrange(3, 5));
                assert(u16_bytes(c).len() == 2);
                assert(u16_of(u16_bytes(c)) == c);
            }
            if let Tier::Hub { count: c, .. } = head.tier {
                assert(window(bytes@, 3, 4) == bytes@.subrange(3, 7));
                assert(u32_bytes(c).len() == 4);
                assert(u32_of(u32_bytes(c)) == c);
            }
        }
    }
    count
}

/// Whether the head whose bytes begin `bytes` is a bucket's that holds no edges, and nothing out
/// of its head, read as [`peek_count`] does.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bytes@.len() >= NAME,
    ensures
        r ==> forall|head: Head, slot: Slot| head.fits(slot) && #[trigger] head.written(slot, bytes@)
            ==> head.count_spec() == 0,
))]
pub(crate) fn peek_bare(bytes: &[u8]) -> bool {
    let Some(&flags) = bytes.get(2) else {
        return false;
    };
    let bare = (flags >> 2) & 3 == INLINE && flags >> 4 == 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|head: Head, slot: Slot| bare && head.fits(slot) && #[trigger] head.written(slot, bytes@)
            implies head.count_spec() == 0 by {
            head.lemma_flags(slot);
            head.lemma_count_tier();
        }
    }
    bare
}

/// How many edges the head whose bytes begin `bytes`, of `size`, holds within, if it is inline:
/// their targets follow its name, as wide each as it says.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(head): Ghost<Head>, Ghost(slot): Ghost<Slot>
    requires
        head.fits(slot),
        head.written(slot, bytes@),
        slot.size() == size,
    ensures
        r is Some <==> head.is_inline(),
        r matches Some((count, ids)) ==> {
            &&& count == head.count_spec()
            &&& ids == head.ids_spec()
            &&& NAME + ids.off(count as int) <= size
        },
))]
pub(crate) fn peek_inline(bytes: &[u8; FULL], size: u8) -> Option<(usize, Ids)> {
    #[cfg(verus_keep_ghost)]
    proof! {
        head.lemma_flags(slot);
        head.lemma_count_tier();
    }
    let flags = bytes[2];
    let code = (flags >> 2) & 3;
    let count = usize::from(flags >> 4);
    let ids = if code == INLINE {
        Ids::Short
    } else {
        Ids::Long
    };
    if code <= INLINE && NAME + ids.span(count) <= usize::from(size) {
        Some((count, ids))
    } else {
        None
    }
}

/// Where the targets of the array the head whose bytes begin `bytes` names begin, and how many
/// edges it holds, if it is an array's: read from its bytes alone, without decoding it.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(head): Ghost<Head>, Ghost(slot): Ghost<Slot>
    requires
        head.fits(slot),
        head.written(slot, bytes@),
    ensures
        r matches Some((at, count)) ==> head.arrays(at, count),
))]
pub(crate) fn peek_array(bytes: &[u8]) -> Option<((u64, Ids), u16)> {
    #[cfg(verus_keep_ghost)]
    proof! {
        head.lemma_flags(slot);
        le::lemma_u16();
        lemma_u64();
        le::lemma_u40();
    }
    let &flags = bytes.get(2)?;
    if (flags >> 2) & 3 != ARRAY {
        return None;
    }
    let count = le::u16_at(bytes, NAME);
    let unit = le::u40_at(bytes, NAME + 3);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(head.tier is Array);
        if let Tier::Array { count: c, at: a, .. } = head.tier {
            assert(window(bytes@, 3, 2) =~= bytes@.subrange(3, 5));
            assert(u16_bytes(c).len() == 2);
            assert(u16_of(u16_bytes(c)) == c);
            assert(window(bytes@, 6, 5) =~= bytes@.subrange(6, 11));
            lemma_u40_take(a / 16);
            assert(unit == a / 16);
        }
    }
    Some(((unit * 16, ids_of(flags >> 4)), count))
}

/// The key of the head whose bytes begin `bytes`, read from its bytes alone, with no head in
/// hand: any head written there names it, and none is if it reads no key.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        forall|head: Head, slot: Slot| head.fits(slot) && #[trigger] head.written(slot, bytes@)
            ==> r == Some(head.spec_key()),
))]
pub(crate) fn key_in(bytes: &[u8]) -> Option<Key> {
    let &flags = bytes.get(2)?;
    let Some(direction) = Direction::of_bit(flags) else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|head: Head, slot: Slot| head.fits(slot) && #[trigger] head.written(slot, bytes@)
                implies false by {
                head.lemma_flags(slot);
            }
        }
        return None;
    };
    let key = Key::new(Label::new(le::u16_at(bytes, 0)), direction);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|head: Head, slot: Slot| head.fits(slot) && #[trigger] head.written(slot, bytes@)
            implies Some(key) == Some(head.spec_key()) by {
            head.lemma_flags(slot);
            head.lemma_names(slot, bytes@, key);
        }
    }
    Some(key)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bucket::BODY;
    use crate::store::PAGE;

    fn key(label: u16, direction: Direction) -> Key {
        Key::new(Label::new(label), direction)
    }

    #[test]
    fn every_tier_round_trips_in_both_slots() {
        let heads = [
            Head {
                key: key(7, Direction::Incoming),
                tier: Tier::Inline {
                    count: 2,
                    ids: Ids::Long,
                    data: [3; 20],
                },
            },
            Head {
                key: key(2047, Direction::Outgoing),
                tier: Tier::Array {
                    count: 256,
                    class: Class::page(),
                    at: 0xFFFF_FFFF * PAGE,
                    ids: Ids::Long,
                },
            },
            Head {
                key: key(2047, Direction::Outgoing),
                tier: Tier::Array {
                    count: 512,
                    class: Class::page(),
                    at: 0xFFFF_FFFF * PAGE,
                    ids: Ids::Short,
                },
            },
            Head {
                key: key(0, Direction::Incoming),
                tier: Tier::Hub {
                    count: u32::MAX,
                    directory: 0xFFFF_FFFF * PAGE,
                },
            },
            Head {
                key: key(1, Direction::Outgoing),
                tier: Tier::Hub {
                    count: 4,
                    directory: 0xFFFF_FFFF * PAGE + BODY,
                },
            },
            Head {
                key: key(1, Direction::Outgoing),
                tier: Tier::Hub {
                    count: 9,
                    directory: 0xFFFF_FFFF * 128 + 5,
                },
            },
            Head {
                key: key(1, Direction::Incoming),
                tier: Tier::Hub {
                    count: 100,
                    directory: 0xFFFF_FFFF * 2048 + 1,
                },
            },
            Head {
                key: key(1, Direction::Incoming),
                tier: Tier::Hub {
                    count: 30,
                    directory: 3 * PAGE + 512 + 3,
                },
            },
        ];
        for slot in [Slot::Full, Slot::Compact] {
            for head in heads {
                let mut out = [0; FULL];
                let len = head.encode(slot, &mut out);
                let decoded = Head::decode(slot, le::slice(&out, 0, len));
                let want = match head.tier {
                    Tier::Inline { count, ids, data } => {
                        let mut kept = [0; 20];
                        le::put(&mut kept, 0, le::slice(&data, 0, slot.data()));
                        Head {
                            tier: Tier::Inline {
                                count,
                                ids,
                                data: kept,
                            },
                            ..head
                        }
                    }
                    Tier::Array { .. } | Tier::Hub { .. } => head,
                };
                assert_eq!(decoded, Some(want));
            }
        }
    }
}
