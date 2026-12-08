//! A head's bytes.
//!
//! Three bytes name the bucket: the label (two bytes), then the direction (bit 0), the tier (bits
//! 1 and 2) and an inline bucket's count (bits 3 to 7). The rest is the tier's:
//!
//! - inline: the targets and values, 20 bytes in a full slot, 8 in a compact one;
//! - array: the count (two bytes), the class (one) and the extent's offset in 16-byte units
//!   (five);
//! - hub: the count (four bytes) and the directory's page (four).

#[cfg(verus_keep_ghost)]
use super::page_spec;
use super::{Head, Tier, page_of};
#[cfg(verus_keep_ghost)]
use crate::edge::LABELS;
use crate::edge::{Direction, Key, Label};
use crate::le;
#[cfg(verus_keep_ghost)]
use crate::le::{fits, u16_bytes, u16_of, u32_bytes, u32_of, u64_bytes, u64_of, window};
use crate::store::{Class, PAGE};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes of a full slot: a record or list entry with one head.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const FULL: usize = 23;

/// Bytes of a compact slot: one of a record's two heads.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const COMPACT: usize = 11;

/// Bytes before a head's tier: label, direction, tier and inline count.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const NAME: usize = 3;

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
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slot {
    /// The slot's bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == self.size(),
    ))]
    pub(crate) const fn len(self) -> usize {
        match self {
            Self::Full => FULL,
            Self::Compact => COMPACT,
        }
    }

    /// Bytes for an inline bucket's targets and values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == self.room(),
    ))]
    pub(crate) const fn data(self) -> usize {
        self.len() - NAME
    }

    /// How many edges an inline bucket holds here with values of `width`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width <= 16,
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
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            width <= 16,
    ))]
    pub(crate) const fn cap_bytes(self, width: usize) -> usize {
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
        }
    }

    /// Bytes for an inline bucket's targets and values.
    pub(crate) open spec fn room(self) -> int {
        self.size() - 3
    }
}

/// A head's flags byte: the direction's bit, the tier's code and an inline bucket's count.
spec fn flag_bits(direction: u8, tier: u8, count: u8) -> u8 {
    direction | tier << 1 | count << 3
}

/// The flags of a direction bit, a tier code (1 to 3) and a count below 32 give each back.
proof fn lemma_flag_bits()
    ensures
        forall|d: u8, t: u8, c: u8|
            d <= 1 && 1 <= t <= 3 && c < 32 ==> {
                &&& #[trigger] flag_bits(d, t, c) & 1 == d
                &&& (flag_bits(d, t, c) >> 1) & 3 == t
                &&& flag_bits(d, t, c) >> 3 == c
            },
{
    assert forall|d: u8, t: u8, c: u8| d <= 1 && 1 <= t <= 3 && c < 32 implies {
        &&& #[trigger] flag_bits(d, t, c) & 1 == d
        &&& (flag_bits(d, t, c) >> 1) & 3 == t
        &&& flag_bits(d, t, c) >> 3 == c
    } by {
        assert(d <= 1 && 1 <= t <= 3 && c < 32 ==> {
            &&& (d | t << 1 | c << 3) & 1 == d
            &&& ((d | t << 1 | c << 3) >> 1) & 3 == t
            &&& (d | t << 1 | c << 3) >> 3 == c
        }) by (bit_vector);
    }
}

/// Any flags byte is the flags of its own parts.
proof fn lemma_flags_split(f: u8)
    ensures
        f == flag_bits(f & 1, (f >> 1) & 3, f >> 3),
{
    assert(f == (f & 1) | ((f >> 1) & 3) << 1 | (f >> 3) << 3) by (bit_vector);
}

/// The tier's code in a head's flags.
spec fn code_of(tier: Tier) -> u8 {
    match tier {
        Tier::Inline { .. } => INLINE,
        Tier::Array { .. } => ARRAY,
        Tier::Hub { .. } => HUB,
    }
}

/// An inline bucket's count, as its head's flags record it; 0 for the other tiers.
spec fn count_of(tier: Tier) -> u8 {
    match tier {
        Tier::Inline { count, .. } => count,
        _ => 0,
    }
}

/// Whether `bytes` name a head of `key`: its label and direction.
pub(crate) open spec fn names_of(bytes: Seq<u8>, key: Key) -> bool {
    &&& fits(bytes, 0, 2)
    &&& u16_of(window(bytes, 0, 2)) == key.label_of().number()
    &&& bytes.len() > 2
    &&& bytes[2] & 1 == key.direction_of().bit_of()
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
                &&& bytes.subrange(7, 11) == u32_bytes(page_spec(directory))
            },
        }
    }

    /// Whether the head is one `slot` holds: a label below [`LABELS`], an inline count and data
    /// that fit, an array's class and 16-byte aligned offset below 2^44, a hub's page-aligned
    /// directory below 2^32 pages.
    pub(crate) closed spec fn fits(self, slot: Slot) -> bool {
        &&& self.key.label_of().number() < LABELS
        &&& match self.tier {
            Tier::Inline { count, data } => {
                &&& count as int <= slot.room() / 4
                &&& forall|i: int| slot.room() <= i < 20 ==> data[i] == 0
            },
            Tier::Array { class, at, .. } => {
                &&& class.valid()
                &&& at % 16 == 0
                &&& at / 16 < 0x100_0000_0000
            },
            Tier::Hub { directory, .. } => {
                &&& directory % PAGE == 0
                &&& directory / PAGE <= u32::MAX as u64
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
        le::lemma_u64();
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
                assert(u32_bytes(page_spec(p)).len() == 4 && u32_bytes(page_spec(q)).len() == 4);
                assert(page_spec(p) == page_spec(q));
            },
            _ => {},
        }
    }
}

/// What any head written in `bytes` says about them: the checks [`Head::decode`] makes pass.
proof fn lemma_held(slot: Slot, bytes: Seq<u8>)
    ensures
        (exists|h: Head| h.fits(slot) && h.written(slot, bytes)) ==> {
            &&& u16_of(bytes.subrange(0, 2)) < LABELS
            &&& (bytes[2] >> 1) & 3 != 0
            &&& (bytes[2] >> 1) & 3 == INLINE ==> bytes[2] >> 3 <= slot.room() / 4
            &&& (bytes[2] >> 1) & 3 != INLINE ==> bytes[2] >> 3 == 0
            &&& (bytes[2] >> 1) & 3 == ARRAY ==> bytes[5] <= 8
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
    }
}

/// A number below 2^40 is the one its first five bytes, then three zeros, spell.
proof fn lemma_u40_take(x: u64)
    requires
        x < 0x100_0000_0000,
    ensures
        u64_of(u64_bytes(x).take(5) + seq![0u8, 0, 0]) == x,
{
    le::lemma_u64();
    le::lemma_u40();
    assert(u64_bytes(x).take(5) + seq![0u8, 0, 0] =~= u64_bytes(x)) by {
        assert(u64_bytes(x) =~= u64_bytes(x).take(5) + u64_bytes(x).skip(5));
    }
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

    /// Writes the head into `out` (at least [`FULL`] bytes) for `slot`, returning its length.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == slot.size(),
            self.written(slot, final(out)@),
    ))]
    pub(crate) fn encode(&self, slot: Slot, out: &mut [u8; FULL]) -> usize {
        let (tier, inline) = match self.tier {
            Tier::Inline { count, data } => {
                le::put(out, NAME, le::slice(&data, 0, slot.data()));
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
                le::put_u32(out, NAME + 4, page_of(directory));
                #[cfg(verus_keep_ghost)]
                proof! {
                    le::lemma_u32();
                    assert(u32_bytes(count).len() == 4);
                    assert(u32_bytes(page_spec(directory)).len() == 4);
                    assert(out@.subrange(3, 7) =~= u32_bytes(count));
                    assert(out@.subrange(7, 11) =~= u32_bytes(page_spec(directory)));
                }
                (HUB, 0)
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
            &[self.key.direction().bit() | tier << 1 | inline << 3],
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
                Some(flags) => *flags & 1 == key.direction().bit(),
                None => false,
            }
    }

    /// The head in `bytes` (at least the slot's length) for `slot`, if they hold one: the head
    /// written there, when it fits.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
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
            le::lemma_u64();
            le::lemma_u40();
            lemma_held(slot, bytes@);
        }
        let label = Label::new(le::u16_at(bytes, 0))?;
        let flags = *bytes.get(2)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_flags_split(flags);
        }
        let key = Key::new(label, Direction::of_bit(flags));
        let tier = match (flags >> 1) & 3 {
            INLINE => {
                let count = flags >> 3;
                if count > slot.cap(0) {
                    return None;
                }
                let mut data = [0; 20];
                le::put(&mut data, 0, le::slice(bytes, NAME, slot.data()));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(data@.take(slot.room()) =~= bytes@.subrange(3, slot.size()));
                }
                Tier::Inline { count, data }
            }
            ARRAY if flags >> 3 == 0 => {
                let count = le::u16_at(bytes, NAME);
                let class = Class::of(*bytes.get(NAME + 2)?)?;
                let mut unit = [0; 8];
                le::put(&mut unit, 0, le::slice(bytes, NAME + 3, 5));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(bytes@.subrange(3, 5).len() == 2);
                    assert(u16_bytes(u16_of(bytes@.subrange(3, 5))) == bytes@.subrange(3, 5));
                    assert(unit@ =~= bytes@.subrange(6, 11) + seq![0u8, 0, 0]);
                    assert(u64_bytes(u64_of(unit@)) == unit@);
                    assert(u64_bytes(u64_of(unit@)).take(5) =~= bytes@.subrange(6, 11));
                }
                Tier::Array {
                    count,
                    class,
                    at: le::u64_from(unit) * 16,
                }
            }
            HUB if flags >> 3 == 0 => {
                let count = le::u32_at(bytes, NAME);
                let page = le::u32_at(bytes, NAME + 4);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(bytes@.subrange(3, 7).len() == 4 && bytes@.subrange(7, 11).len() == 4);
                    assert(u32_bytes(u32_of(bytes@.subrange(3, 7))) == bytes@.subrange(3, 7));
                    assert(u32_bytes(u32_of(bytes@.subrange(7, 11))) == bytes@.subrange(7, 11));
                }
                Tier::Hub {
                    count,
                    directory: u64::from(page) * PAGE,
                }
            }
            _ => return None,
        };
        Some(Self { key, tier })
    }
}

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

#[cfg(test)]
mod tests {
    use super::*;

    fn key(label: u16, direction: Direction) -> Key {
        Key::new(Label::new(label).unwrap(), direction)
    }

    #[test]
    fn every_tier_round_trips_in_both_slots() {
        let heads = [
            Head {
                key: key(7, Direction::In),
                tier: Tier::Inline {
                    count: 2,
                    data: [3; 20],
                },
            },
            Head {
                key: key(2047, Direction::Out),
                tier: Tier::Array {
                    count: 256,
                    class: Class::PAGE,
                    at: 0xFFFF_FFFF * PAGE,
                },
            },
            Head {
                key: key(0, Direction::In),
                tier: Tier::Hub {
                    count: u32::MAX,
                    directory: 0xFFFF_FFFF * PAGE,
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
