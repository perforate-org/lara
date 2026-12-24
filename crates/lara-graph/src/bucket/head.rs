//! A head's bytes.
//!
//! Three bytes name the bucket: the label (two bytes), then the direction (bits 0 and 1), the
//! tier (bits 2 and 3) and an inline bucket's count, or for a hub the kind of place its
//! directory lies in (bits 4 to 7, at most 6: [`super::seat`]). An inline bucket holds at most
//! five edges, so bit 7 is 0 in every head written: it is left for one more bit of the label,
//! should labels outgrow a `u16`. An array's bits 4 to 7 are 0 too, and [`Head::decode`] takes
//! bytes with one set for no head: they are left for a later layout to use, which this one then
//! refuses rather than misreads. The rest is the tier's:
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
#[cfg(verus_keep_ghost)]
use crate::store::SLAB_CLASSES;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{
    fits, lemma_u64, lemma_u64_byte, u16_bytes, u16_of, u32_bytes, u32_of, u64_bytes, u64_of,
    window,
};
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
const INLINE: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ARRAY: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const HUB: u8 = 3;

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
            r as int == self.room() / (4 + width),
    ))]
    #[expect(
        clippy::manual_unwrap_or_default,
        reason = "Verus has no specification of `Result::unwrap_or_default`"
    )]
    pub(crate) fn cap(self, width: usize) -> u8 {
        match u8::try_from(self.data() / (4 + width)) {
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
            r as int == self.values_at(width as int),
    ))]
    pub(crate) fn cap_bytes(self, width: usize) -> usize {
        self.data() / (4 + width) * 4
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
    /// targets.
    pub(crate) open spec fn values_at(self, width: int) -> int {
        self.room() / (4 + width) * 4
    }

    /// `count` edges with values of `width` fit the slot's room: their targets lie before
    /// [`Self::values_at`], and their values after it, within the room.
    pub(crate) proof fn lemma_room(self, count: int, width: int)
        requires
            0 <= count,
            0 <= width <= 32,
            count * (4 + width) <= self.room(),
        ensures
            4 * count <= self.values_at(width),
            self.values_at(width) + count * width <= self.room(),
    {
        let f = self.room() / (4 + width);
        assert(count <= f) by (nonlinear_arith)
            requires
                count * (4 + width) <= self.room(),
                f == self.room() / (4 + width),
                0 <= width,
                0 <= count;
        assert(f * (4 + width) <= self.room()) by (nonlinear_arith)
            requires
                f == self.room() / (4 + width),
                0 <= width,
                self.room() >= 0;
        assert(4 * f + count * width <= f * (4 + width)) by (nonlinear_arith)
            requires
                count <= f,
                0 <= width;
    }
}

/// A head's flags byte: the direction's bits, the tier's code and an inline bucket's count.
spec fn flag_bits(direction: u8, tier: u8, count: u8) -> u8 {
    direction | tier << 2 | count << 4
}

/// The flags of direction bits (0 to 2), a tier code (1 to 3) and a count below 16 give each
/// back.
proof fn lemma_flag_bits()
    ensures
        forall|d: u8, t: u8, c: u8|
            d <= 2 && 1 <= t <= 3 && c < 16 ==> {
                &&& #[trigger] flag_bits(d, t, c) & 3 == d
                &&& (flag_bits(d, t, c) >> 2) & 3 == t
                &&& flag_bits(d, t, c) >> 4 == c
            },
{
    assert forall|d: u8, t: u8, c: u8| d <= 2 && 1 <= t <= 3 && c < 16 implies {
        &&& #[trigger] flag_bits(d, t, c) & 3 == d
        &&& (flag_bits(d, t, c) >> 2) & 3 == t
        &&& flag_bits(d, t, c) >> 4 == c
    } by {
        assert(d <= 2 && 1 <= t <= 3 && c < 16 ==> {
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

/// The tier's code in a head's flags.
spec fn code_of(tier: Tier) -> u8 {
    match tier {
        Tier::Inline { .. } => INLINE,
        Tier::Array { .. } => ARRAY,
        Tier::Hub { .. } => HUB,
    }
}

/// An inline bucket's count, as its head's flags record it; for a hub, its directory's room
/// code ([`room_code`]); 0 otherwise.
spec fn count_of(tier: Tier) -> u8 {
    match tier {
        Tier::Inline { count, .. } => count,
        Tier::Hub { directory, .. } => room_code(directory),
        _ => 0,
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
            Tier::Array { count, class, at } => {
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
            Tier::Inline { count, data } => {
                &&& count as int <= slot.room() / 4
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
                Tier::Array { count: m, class: x, at: p },
                Tier::Array { count: n, class: y, at: q },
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
            Tier::Inline { count, .. } => count * (4 + width.size()) <= slot.room(),
            _ => true,
        }
    }

    /// What the head holds in `slot`, with values of `width`.
    pub(crate) closed spec fn held(self, slot: Slot, width: Width) -> Held {
        match self.tier {
            Tier::Inline { count, data } => {
                let values = slot.values_at(width.size() as int);
                Held::Inline {
                    key: self.key,
                    targets: data@.subrange(0, 4 * count),
                    values: data@.subrange(values, values + count * width.size()),
                }
            },
            _ => Held::Other { head: self },
        }
    }

    /// A head laid out for a compact slot is laid out for a full one.
    pub(crate) proof fn lemma_widens(self, width: Width)
        requires
            self.laid(Slot::Compact, width),
        ensures
            self.laid(Slot::Full, width),
    {
    }

    /// A head laid out for a slot that is one holds at most five edges: their targets take at
    /// most a full slot's room.
    pub(crate) proof fn lemma_few(self, slot: Slot, width: Width)
        requires
            self.laid(slot, width),
            slot.wf(),
        ensures
            4 * self.held(slot, width).edges(width.size() as int).len() <= 20,
    {
        if let Tier::Inline { count, data } = self.tier {
            let (c, w) = (count as int, width.size() as int);
            assert(4 * c <= 20) by (nonlinear_arith)
                requires
                    c * (4 + w) <= slot.room(),
                    slot.room() <= 20,
                    0 <= w,
                    0 <= c;
            assert(data@.subrange(0, 4 * c).len() == 4 * c);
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
                &&& self.tier matches Tier::Inline { count, data } && count == 0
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
            self.tier matches Tier::Inline { count, .. } && count == 0,
    {
    }

    /// The empty head of `key` fits and is laid out in any slot, and holds nothing.
    pub(in crate::bucket) proof fn lemma_empty(self, slot: Slot, width: Width)
        requires
            slot.wf(),
            self.tier matches Tier::Inline { count, data } && count == 0
                && forall|i: int| 0 <= i < 20 ==> data@[i] == 0,
        ensures
            self.fits(slot),
            self.laid(slot, width),
            self.held(slot, width) == Held::empty(self.key),
    {
        let values = slot.values_at(width.size() as int);
        assert(0 <= values <= slot.room()) by (nonlinear_arith)
            requires values == slot.room() / (4 + width.size()) * 4, slot.room() >= 0, width.size() >= 0;
        if let Tier::Inline { data, .. } = self.tier {
            assert(data@.subrange(0, 0) =~= Seq::<u8>::empty());
            assert(data@.subrange(values, values) =~= Seq::<u8>::empty());
        }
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
            was.tier matches Tier::Inline { count, data } && self.tier matches Tier::Inline { count: c, data: d }
                && c == count && moved_data(data@, count as int, from, d@, to, width.size() as int),
        ensures
            self.fits(to),
            self.laid(to, width),
            self.held(to, width) == was.held(from, width),
    {
        if let (Tier::Inline { count, data }, Tier::Inline { data: d, .. }) = (was.tier, self.tier) {
            to.lemma_room(count as int, width.size() as int);
            assert(count as int <= to.room() / 4);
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
            self.tier matches Tier::Inline { count, data } && {
                let values = slot.values_at(width.size() as int);
                &&& self.fits(slot) <==> {
                                        &&& count as int <= slot.room() / 4
                    &&& forall|i: int| slot.room() <= i < 20 ==> data[i] == 0
                }
                &&& self.laid(slot, width) <==> count * (4 + width.size()) <= slot.room()
                &&& self.held(slot, width) == Held::Inline {
                    key: self.key,
                    targets: data@.subrange(0, 4 * count),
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
            &&& (bytes[2] >> 2) & 3 != 0
            &&& (bytes[2] >> 2) & 3 == INLINE ==> bytes[2] >> 4 <= slot.room() / 4
            &&& (bytes[2] >> 2) & 3 == ARRAY ==> bytes[2] >> 4 == 0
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
            Tier::Inline { count, .. } => {
                let stride = width.stride();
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
    /// holds: inline edges while a full slot would take them, else an array's or a hub's head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
        ensures
            3 <= r <= 23,
            r >= self.least(),
            r < 11 ==> self.takes_more(width, more as int, r as int),
            !self.is_inline() ==> r == 11,
            self.laid(Slot::Full, width) ==> self.laid(Slot::Fit(r), width),
    ))]
    pub(crate) fn fit(&self, width: Width, more: u8) -> u8 {
        let stride = width.stride();
        let most = usize::from(Slot::Full.cap(width.len()));
        let held = match self.tier {
            Tier::Inline { count, .. } => usize::from(count),
            Tier::Array { .. } | Tier::Hub { .. } => return COMPACT_U8,
        };
        let want = held + usize::from(more);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(most * stride <= 20) by (nonlinear_arith)
                requires most == 20usize / stride, stride >= 4;
            assert(held <= most ==> held * stride <= most * stride) by (nonlinear_arith)
                requires stride >= 4;
            assert(held * stride <= 20 ==> held <= most) by (nonlinear_arith)
                requires most == 20usize / stride, stride >= 4;
            assert(Slot::Full.room() == 20);
        }
        let size = if held > most {
            FULL
        } else if want <= most {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(want * stride <= most * stride) by (nonlinear_arith)
                    requires want <= most, stride >= 4;
                assert(held * stride <= want * stride) by (nonlinear_arith)
                    requires held <= want, stride >= 4;
            }
            NAME + want * stride
        } else if NAME + held * stride > COMPACT {
            NAME + held * stride
        } else {
            COMPACT
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if self.laid(Slot::Full, width) {
                assert(held * stride <= 20);
                assert(held * stride + 3 <= size);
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
            Tier::Inline { count, .. } => {
                let stride = width.stride();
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

    /// The head moved from a slot of `from` room to one of `to`: inline values move to the end of
    /// the targets' new room.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
            to.wf(),
            self.least() <= to.size(),
            self.fits(from),
            self.laid(from, width),
            self.laid(to, width),
        ensures
            r.spec_key() == self.spec_key(),
            r.fits(to),
            r.laid(to, width),
            r.held(to, width) == self.held(from, width),
    ))]
    pub(crate) fn moved(self, from: Slot, to: Slot, width: Width) -> Self {
        match self.tier {
            Tier::Inline { count, data } => {
                let data = relaid(&data, count, from, to, width.len());
                let head = Self {
                    key: self.key,
                    tier: Tier::Inline { count, data },
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    head.lemma_moved(self, from, to, width);
                }
                head
            }
            Tier::Array { .. } | Tier::Hub { .. } => self,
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
            Tier::Inline { count, data } => {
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
                (INLINE, count)
            }
            Tier::Array { count, class, at } => {
                le::put_u16(out, NAME, count);
                le::put(out, NAME + 2, &[class.index()]);
                le::put(out, NAME + 3, le::slice(&le::u64_to(at / 16), 0, 5));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(out@.subrange(3, 5) =~= u16_bytes(count));
                    assert(out@.subrange(6, 11) =~= u64_bytes(at / 16).take(5));
                }
                (ARRAY, 0)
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
                if count > slot.cap(0) {
                    return None;
                }
                let data = inline_data(slot, bytes);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(data@.take(slot.room()) =~= bytes@.subrange(3, slot.size()));
                }
                Tier::Inline { count, data }
            }
            ARRAY if flags >> 4 == 0 && slot.len() >= COMPACT => {
                let count = le::u16_at(bytes, NAME);
                let class = Class::of(*bytes.get(NAME + 2)?)?;
                let unit = le::u40_at(bytes, NAME + 3);
                #[cfg(verus_keep_ghost)]
                proof! {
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
                kept(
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

/// `x`'s first `n` bytes, least significant first, the rest cleared.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        forall|k: int| 0 <= k < 8 ==> #[trigger] ((r >> (8 * k) as u64) & 0xff)
            == if k < n { (x >> (8 * k) as u64) & 0xff } else { 0 },
))]
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "a mask and an and; out of line, the call costs more than they do"
)]
#[expect(clippy::as_conversions, reason = "a count of bytes below 8 widens")]
const fn low_bytes(x: u64, n: usize) -> u64 {
    let mask = if n >= 8 {
        u64::MAX
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let t = n as u64;
            assert(t < 8 ==> 1u64 << (8 * t) >= 1) by (bit_vector);
        }
        (1u64 << (8 * n as u64)) - 1
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_low_bytes(x, mask, if n >= 8 { 8 } else { n as u64 });
    }
    x & mask
}

/// `raw`'s first `room` bytes, the rest cleared: masked a word at a time.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        forall|i: int| 0 <= i < 20 ==> #[trigger] r@[i] == if i < room { raw@[i] } else { 0u8 },
))]
#[expect(
    clippy::implicit_saturating_sub,
    reason = "Verus has no specification of `usize::saturating_sub`"
)]
fn kept(raw: [u8; 20], room: usize) -> [u8; 20] {
    let [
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
    ] = raw;
    let (s0, s1, s2) = (
        [a0, a1, a2, a3, a4, a5, a6, a7],
        [a8, a9, a10, a11, a12, a13, a14, a15],
        [a16, a17, a18, a19, 0, 0, 0, 0],
    );
    let n1 = if room > 8 { room - 8 } else { 0 };
    let n2 = if room > 16 { room - 16 } else { 0 };
    let (w0, w1, w2) = (le::u64_from(s0), le::u64_from(s1), le::u64_from(s2));
    let (x0, x1, x2) = (low_bytes(w0, room), low_bytes(w1, n1), low_bytes(w2, n2));
    let [b0, b1, b2, b3, b4, b5, b6, b7] = le::u64_to(x0);
    let [b8, b9, b10, b11, b12, b13, b14, b15] = le::u64_to(x1);
    let [b16, b17, b18, b19, _, _, _, _] = le::u64_to(x2);
    let r = [
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    ];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_words_kept(raw@, r@, (s0@, s1@, s2@), (x0, x1, x2), room as int);
    }
    r
}

/// Inline `data` holding `count` edges laid out for slot `from`, laid out for slot `to`: the
/// targets stay, the values move to the end of the targets' new room.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        from.wf(),
        to.wf(),
        width <= 32,
        count * (4 + width) <= from.room(),
        count * (4 + width) <= to.room(),
    ensures
        moved_data(data@, count as int, from, r@, to, width as int),
))]
fn relaid(data: &[u8; 20], count: u8, from: Slot, to: Slot, width: usize) -> [u8; 20] {
    let n = usize::from(count);
    #[cfg(verus_keep_ghost)]
    proof! {
        from.lemma_room(n as int, width as int);
        to.lemma_room(n as int, width as int);
        assert(n * width <= 20) by (nonlinear_arith)
            requires n * (4 + width) <= 20, width <= 32;
    }
    let mut out = [0; 20];
    le::put(&mut out, 0, le::slice(data, 0, n * 4));
    let (old, new) = (from.cap_bytes(width), to.cap_bytes(width));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost targets = out@;
    }
    le::put(&mut out, new, le::slice(data, old, n * width));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(out@.subrange(0, 4 * n as int) =~= data@.subrange(0, 4 * n as int)) by {
            assert forall|i: int| 0 <= i < 4 * n implies out@[i] == data@[i] by {
                assert(out@[i] == targets[i]);
            }
        }
        assert(out@.subrange(new as int, new + n * width) =~= data@.subrange(old as int, old + n * width));
        assert forall|i: int| 0 <= i < 20 && !(i < 4 * n) && !(new <= i < new + n * width) implies out@[i] == 0 by {
            assert(out@[i] == targets[i]);
        }
    }
    out
}

#[cfg(verus_keep_ghost)]
verus! {

/// Byte `k` of `x` masked by `mask`, its first `n` bytes, is byte `k` of `x` below `n`, else 0.
proof fn lemma_low_bytes(x: u64, mask: u64, n: u64)
    requires
        n <= 8,
        mask == if n >= 8 { 0xffff_ffff_ffff_ffffu64 } else { ((1u64 << (8 * n)) - 1) as u64 },
    ensures
        forall|k: int| 0 <= k < 8 ==> #[trigger] (((x & mask) >> (8 * k) as u64) & 0xff)
            == if k < n { (x >> (8 * k) as u64) & 0xff } else { 0 },
{
    if n == 0 {
        assert(1u64 << 0u64 == 0x1u64) by (bit_vector);
        assert((8 * n) as u64 == 0u64);
        assert(mask == 0x0u64);
        assert(((x & 0x0u64) >> 0u64) & 0xff == 0 && ((x & 0x0u64) >> 8u64) & 0xff == 0 && ((x & 0x0u64) >> 16u64) & 0xff == 0 && ((x & 0x0u64) >> 24u64) & 0xff == 0 && ((x & 0x0u64) >> 32u64) & 0xff == 0 && ((x & 0x0u64) >> 40u64) & 0xff == 0 && ((x & 0x0u64) >> 48u64) & 0xff == 0 && ((x & 0x0u64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 1 {
        assert(1u64 << 8u64 == 0x100u64) by (bit_vector);
        assert((8 * n) as u64 == 8u64);
        assert(mask == 0xffu64);
        assert(((x & 0xffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffu64) >> 8u64) & 0xff == 0 && ((x & 0xffu64) >> 16u64) & 0xff == 0 && ((x & 0xffu64) >> 24u64) & 0xff == 0 && ((x & 0xffu64) >> 32u64) & 0xff == 0 && ((x & 0xffu64) >> 40u64) & 0xff == 0 && ((x & 0xffu64) >> 48u64) & 0xff == 0 && ((x & 0xffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 2 {
        assert(1u64 << 16u64 == 0x10000u64) by (bit_vector);
        assert((8 * n) as u64 == 16u64);
        assert(mask == 0xffffu64);
        assert(((x & 0xffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffu64) >> 16u64) & 0xff == 0 && ((x & 0xffffu64) >> 24u64) & 0xff == 0 && ((x & 0xffffu64) >> 32u64) & 0xff == 0 && ((x & 0xffffu64) >> 40u64) & 0xff == 0 && ((x & 0xffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 3 {
        assert(1u64 << 24u64 == 0x1000000u64) by (bit_vector);
        assert((8 * n) as u64 == 24u64);
        assert(mask == 0xffffffu64);
        assert(((x & 0xffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffu64) >> 24u64) & 0xff == 0 && ((x & 0xffffffu64) >> 32u64) & 0xff == 0 && ((x & 0xffffffu64) >> 40u64) & 0xff == 0 && ((x & 0xffffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 4 {
        assert(1u64 << 32u64 == 0x100000000u64) by (bit_vector);
        assert((8 * n) as u64 == 32u64);
        assert(mask == 0xffffffffu64);
        assert(((x & 0xffffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffffffffu64) >> 32u64) & 0xff == 0 && ((x & 0xffffffffu64) >> 40u64) & 0xff == 0 && ((x & 0xffffffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 5 {
        assert(1u64 << 40u64 == 0x10000000000u64) by (bit_vector);
        assert((8 * n) as u64 == 40u64);
        assert(mask == 0xffffffffffu64);
        assert(((x & 0xffffffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffffffffffu64) >> 32u64) & 0xff == (x >> 32u64) & 0xff && ((x & 0xffffffffffu64) >> 40u64) & 0xff == 0 && ((x & 0xffffffffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 6 {
        assert(1u64 << 48u64 == 0x1000000000000u64) by (bit_vector);
        assert((8 * n) as u64 == 48u64);
        assert(mask == 0xffffffffffffu64);
        assert(((x & 0xffffffffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffffffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffffffffffffu64) >> 32u64) & 0xff == (x >> 32u64) & 0xff && ((x & 0xffffffffffffu64) >> 40u64) & 0xff == (x >> 40u64) & 0xff && ((x & 0xffffffffffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffffffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 7 {
        assert(1u64 << 56u64 == 0x100000000000000u64) by (bit_vector);
        assert((8 * n) as u64 == 56u64);
        assert(mask == 0xffffffffffffffu64);
        assert(((x & 0xffffffffffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffffffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffffffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffffffffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffffffffffffffu64) >> 32u64) & 0xff == (x >> 32u64) & 0xff && ((x & 0xffffffffffffffu64) >> 40u64) & 0xff == (x >> 40u64) & 0xff && ((x & 0xffffffffffffffu64) >> 48u64) & 0xff == (x >> 48u64) & 0xff && ((x & 0xffffffffffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 8 {
        assert(mask == 0xffff_ffff_ffff_ffffu64);
        assert(((x & 0xffff_ffff_ffff_ffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 32u64) & 0xff == (x >> 32u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 40u64) & 0xff == (x >> 40u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 48u64) & 0xff == (x >> 48u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 56u64) & 0xff == (x >> 56u64) & 0xff) by (bit_vector);
    }
    assert forall|k: int| 0 <= k < 8 implies #[trigger] (((x & mask) >> (8 * k) as u64) & 0xff)
        == if k < n { (x >> (8 * k) as u64) & 0xff } else { 0 } by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7);
    }
}

/// Twenty bytes from three words: each of `raw`'s words (the third padded) masked to its share
/// of `room` and spelled back into `r` keep `raw`'s first `room` bytes and clear the rest.
proof fn lemma_words_kept(raw: Seq<u8>, r: Seq<u8>, s: (Seq<u8>, Seq<u8>, Seq<u8>), x: (u64, u64, u64), room: int)
    requires
        raw.len() == 20,
        r.len() == 20,
        s.0.len() == 8 && s.1.len() == 8 && s.2.len() == 8,
        forall|k: int| 0 <= k < 8 ==> #[trigger] s.0[k] == raw[k],
        forall|k: int| 0 <= k < 8 ==> #[trigger] s.1[k] == raw[8 + k],
        forall|k: int| 0 <= k < 4 ==> #[trigger] s.2[k] == raw[16 + k],
        forall|k: int| 0 <= k < 8 ==> #[trigger] ((x.0 >> (8 * k) as u64) & 0xff)
            == if k < room { (u64_of(s.0) >> (8 * k) as u64) & 0xff } else { 0 },
        forall|k: int| 0 <= k < 8 ==> #[trigger] ((x.1 >> (8 * k) as u64) & 0xff)
            == if k < room - 8 { (u64_of(s.1) >> (8 * k) as u64) & 0xff } else { 0 },
        forall|k: int| 0 <= k < 8 ==> #[trigger] ((x.2 >> (8 * k) as u64) & 0xff)
            == if k < room - 16 { (u64_of(s.2) >> (8 * k) as u64) & 0xff } else { 0 },
        forall|k: int| 0 <= k < 8 ==> r[k] == #[trigger] u64_bytes(x.0)[k],
        forall|k: int| 0 <= k < 8 ==> r[8 + k] == #[trigger] u64_bytes(x.1)[k],
        forall|k: int| 0 <= k < 4 ==> r[16 + k] == #[trigger] u64_bytes(x.2)[k],
    ensures
        forall|i: int| 0 <= i < 20 ==> #[trigger] r[i] == if i < room { raw[i] } else { 0u8 },
{
    lemma_u64();
    lemma_u64_byte(s.0);
    lemma_u64_byte(s.1);
    lemma_u64_byte(s.2);
    lemma_u64_byte(u64_bytes(x.0));
    lemma_u64_byte(u64_bytes(x.1));
    lemma_u64_byte(u64_bytes(x.2));
    assert forall|i: int| 0 <= i < 20 implies #[trigger] r[i] == if i < room { raw[i] } else { 0u8 } by {
        if i < 8 {
            assert(r[i] == u64_bytes(x.0)[i]);
            assert(s.0[i] == raw[i]);
        } else if i < 16 {
            let k = i - 8;
            assert(r[8 + k] == u64_bytes(x.1)[k]);
            assert(s.1[k] == raw[8 + k]);
        } else {
            let k = i - 16;
            assert(r[16 + k] == u64_bytes(x.2)[k]);
            assert(s.2[k] == raw[16 + k]);
        }
    }
}


/// `out`, for slot `to`, holds the `count` edges that `data` holds for slot `from`, with values of
/// `width`, and nothing else.
pub(in crate::bucket) open spec fn moved_data(data: Seq<u8>, count: int, from: Slot, out: Seq<u8>, to: Slot, width: int) -> bool {
    &&& out.len() == 20
    &&& out.subrange(0, 4 * count) == data.subrange(0, 4 * count)
    &&& out.subrange(to.values_at(width), to.values_at(width) + count * width)
        == data.subrange(from.values_at(width), from.values_at(width) + count * width)
    &&& forall|i: int| 0 <= i < 20 && !(i < 4 * count) && !(to.values_at(width) <= i < to.values_at(width) + count * width)
        ==> #[trigger] out[i] == 0
}

impl Head {
    /// The head holds its edges itself, with room for `more` past them in a slot of `size`
    /// bytes, values of `width`.
    pub(crate) closed spec fn takes_more(self, width: Width, more: int, size: int) -> bool {
        self.tier matches Tier::Inline { count, .. } && (count + more) * (4 + width.size()) <= size - 3
    }

    /// A head holding what one that takes `more` edges inline holds takes them too.
    pub(crate) proof fn lemma_takes_same(self, other: Self, slots: (Slot, Slot), width: Width, more: int, size: int)
        requires
            self.fits(slots.0),
            other.fits(slots.1),
            self.held(slots.0, width) == other.held(slots.1, width),
            self.takes_more(width, more, size),
        ensures
            other.takes_more(width, more, size),
    {
        if let (Tier::Inline { count: a, data: x }, Tier::Inline { count: b, data: y }) = (self.tier, other.tier) {
            assert(x@.subrange(0, 4 * a).len() == y@.subrange(0, 4 * b).len());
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
            self.tier matches Tier::Inline { count, data } ==> {
                &&& 4 * count <= 20
                &&& self.held(slot, width).edges(width.size() as int).len() == count
                &&& forall|k: int| 0 <= k < count ==> #[trigger] self.held(slot, width).edges(width.size() as int)[k].0
                    == u32_of(data@.subrange(4 * k, 4 * k + 4))
            },
    {
        if let Tier::Inline { count, data } = self.tier {
            let targets = data@.subrange(0, 4 * count as int);
            assert forall|k: int| 0 <= k < count implies #[trigger] targets.subrange(4 * k, 4 * k + 4)
                =~= data@.subrange(4 * k, 4 * k + 4) by {}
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
    pub(in crate::bucket) proof fn lemma_takes_more(self, width: Width, more: int, size: int)
        ensures
            self.takes_more(width, more, size)
                <==> (self.tier matches Tier::Inline { count, .. } && (count + more) * (4 + width.size()) <= size - 3),
    {
    }

    /// Room for `more` edges inline is room for fewer, and for no more than five.
    pub(crate) proof fn lemma_takes_fewer(self, width: Width, more: int, fewer: int, size: int)
        requires
            self.takes_more(width, more, size),
            0 <= fewer <= more,
            size <= 23,
        ensures
            self.takes_more(width, fewer, size),
            more <= 5,
    {
        if let Tier::Inline { count, .. } = self.tier {
            let w = width.size() as int;
            assert((count + fewer) * (4 + w) <= (count + more) * (4 + w)) by (nonlinear_arith)
                requires 0 <= fewer <= more, 0 <= w, 0 <= count;
            assert(more * 4 <= (count + more) * (4 + w)) by (nonlinear_arith)
                requires 0 <= more, 0 <= w, 0 <= count;
        }
    }

    /// Room for `more` edges in a slot of some bytes is room for them in a larger one.
    pub(crate) proof fn lemma_takes_more_in(self, width: Width, more: int, size: int, larger: int)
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
            NAME + 4 * k + 4 <= slot.size(),
            fits(bytes, NAME + 4 * k, 4),
            u32_of(window(bytes, NAME + 4 * k, 4)) == self.held(slot, width).edges(width.size() as int)[k].0,
    {
        if let Tier::Inline { count, data } = self.tier {
            assert(4 * k + 4 <= 4 * count);
            assert(4 * count <= slot.room());
            let t = data@.subrange(0, 4 * count);
            assert(bytes.subrange(3, slot.size()) == data@.take(slot.room()));
            assert(window(bytes, NAME + 4 * k, 4) =~= t.subrange(4 * k, 4 * k + 4)) by {
                assert forall|j: int| 0 <= j < 4 implies #[trigger] window(bytes, NAME + 4 * k, 4)[j] == t.subrange(4 * k, 4 * k + 4)[j] by {
                    assert(bytes.subrange(3, slot.size())[4 * k + j] == bytes[3 + 4 * k + j]);
                }
            }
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

    /// Whether the head is an array's, of `count` edges whose targets begin at `at`.
    pub(crate) closed spec fn arrays(self, at: u64, count: u16) -> bool {
        self.tier matches Tier::Array { count: c, at: a, .. } && c == count && a == at
    }

    /// An array's head says where and how many.
    pub(in crate::bucket) proof fn lemma_arrays(self, at: u64, count: u16)
        requires
            self.arrays(at, count),
        ensures
            self.tier matches Tier::Array { count: c, at: a, .. } && c == count && a == at,
    {
    }

    /// What a head counts, by its tier.
    pub(in crate::bucket) proof fn lemma_count_tier(self)
        ensures
            match self.tier {
                Tier::Inline { count, .. } => self.count_spec() == count as u32,
                Tier::Array { count, .. } => self.count_spec() == count as u32,
                Tier::Hub { count, .. } => self.count_spec() == count,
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
    let count = if code == INLINE {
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
                assert(u16_of(u16_bytes(c)) == c);
            }
            if let Tier::Hub { count: c, .. } = head.tier {
                assert(window(bytes@, 3, 4) == bytes@.subrange(3, 7));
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
/// their targets follow its name, a word each.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(head): Ghost<Head>, Ghost(slot): Ghost<Slot>
    requires
        head.fits(slot),
        head.written(slot, bytes@),
        slot.size() == size,
    ensures
        r is Some <==> head.is_inline(),
        r matches Some(count) ==> count == head.count_spec() && NAME + 4 * count <= size,
))]
pub(crate) fn peek_inline(bytes: &[u8; FULL], size: u8) -> Option<usize> {
    #[cfg(verus_keep_ghost)]
    proof! {
        head.lemma_flags(slot);
        head.lemma_count_tier();
    }
    let flags = bytes[2];
    let count = usize::from(flags >> 4);
    if (flags >> 2) & 3 == INLINE && NAME + 4 * count <= usize::from(size) {
        Some(count)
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
pub(crate) fn peek_array(bytes: &[u8]) -> Option<(u64, u16)> {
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
            assert(u16_of(u16_bytes(c)) == c);
            assert(window(bytes@, 6, 5) =~= bytes@.subrange(6, 11));
            lemma_u40_take(a / 16);
            assert(unit == a / 16);
        }
    }
    Some((unit * 16, count))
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
                    data: [3; 20],
                },
            },
            Head {
                key: key(2047, Direction::Outgoing),
                tier: Tier::Array {
                    count: 256,
                    class: Class::page(),
                    at: 0xFFFF_FFFF * PAGE,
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
                    Tier::Inline { count, data } => {
                        let mut kept = [0; 20];
                        le::put(&mut kept, 0, le::slice(&data, 0, slot.data()));
                        Head {
                            tier: Tier::Inline { count, data: kept },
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
