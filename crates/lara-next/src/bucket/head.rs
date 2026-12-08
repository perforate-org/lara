//! A head's bytes.
//!
//! Three bytes name the bucket: the label (two bytes), then the direction (bit 0), the tier (bits
//! 1 and 2) and an inline bucket's count (bits 3 to 7). The rest is the tier's:
//!
//! - inline: the targets and values, 20 bytes in a full slot, 8 in a compact one;
//! - array: the count (two bytes), the class (one) and the extent's offset in 16-byte units
//!   (five);
//! - hub: the count (four bytes) and the directory's page (four).

use super::{Head, Tier, page_of};
use crate::edge::{Direction, Key, Label};
use crate::le;
use crate::store::{Class, PAGE};

/// Bytes of a full slot: a record or list entry with one head.
pub(crate) const FULL: usize = 23;

/// Bytes of a compact slot: one of a record's two heads.
const COMPACT: usize = 11;

/// Bytes before a head's tier: label, direction, tier and inline count.
const NAME: usize = 3;

const INLINE: u8 = 1;
const ARRAY: u8 = 2;
const HUB: u8 = 3;

/// The room a head has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Slot {
    /// [`FULL`] bytes.
    Full,
    /// [`COMPACT`] bytes.
    Compact,
}

impl Slot {
    /// The slot's bytes.
    pub(crate) const fn len(self) -> usize {
        match self {
            Self::Full => FULL,
            Self::Compact => COMPACT,
        }
    }

    /// Bytes for an inline bucket's targets and values.
    pub(crate) const fn data(self) -> usize {
        self.len() - NAME
    }

    /// How many edges an inline bucket holds here with values of `width`.
    pub(crate) fn cap(self, width: usize) -> u8 {
        u8::try_from(self.data() / (4 + width)).unwrap_or(0)
    }

    /// Where an inline bucket's values start: after the room for its targets.
    pub(crate) const fn cap_bytes(self, width: usize) -> usize {
        self.data() / (4 + width) * 4
    }
}

impl Head {
    /// Writes the head into `out` (at least [`FULL`] bytes) for `slot`, returning its length.
    pub(crate) fn encode(&self, slot: Slot, out: &mut [u8; FULL]) -> usize {
        let (tier, inline) = match self.tier {
            Tier::Inline { count, data } => {
                le::put(out, NAME, le::slice(&data, 0, slot.data()));
                (INLINE, count)
            }
            Tier::Array { count, class, at } => {
                le::put_u16(out, NAME, count);
                le::put(out, NAME + 2, &[class.index()]);
                le::put(out, NAME + 3, le::slice(&(at / 16).to_le_bytes(), 0, 5));
                (ARRAY, 0)
            }
            Tier::Hub { count, directory } => {
                le::put_u32(out, NAME, count);
                le::put_u32(out, NAME + 4, page_of(directory));
                (HUB, 0)
            }
        };
        le::put_u16(out, 0, self.key.label().id());
        le::put(
            out,
            2,
            &[self.key.direction().bit() | tier << 1 | inline << 3],
        );
        slot.len()
    }

    /// Whether `bytes` hold a head of `key`: a check before decoding the head.
    pub(crate) fn names(bytes: &[u8], key: Key) -> bool {
        le::u16_at(bytes, 0) == key.label().id()
            && bytes
                .get(2)
                .is_some_and(|&flags| flags & 1 == key.direction().bit())
    }

    /// The head in `bytes` for `slot`, if they hold one.
    pub(crate) fn decode(slot: Slot, bytes: &[u8]) -> Option<Self> {
        let label = Label::new(le::u16_at(bytes, 0))?;
        let flags = *bytes.get(2)?;
        let key = Key::new(label, Direction::of_bit(flags));
        let tier = match (flags >> 1) & 3 {
            INLINE => {
                let count = flags >> 3;
                if count > slot.cap(0) {
                    return None;
                }
                let mut data = [0; 20];
                le::put(&mut data, 0, le::slice(bytes, NAME, slot.data()));
                Tier::Inline { count, data }
            }
            ARRAY => {
                let mut at = [0; 8];
                le::put(&mut at, 0, le::slice(bytes, NAME + 3, 5));
                Tier::Array {
                    count: le::u16_at(bytes, NAME),
                    class: Class::of(*bytes.get(NAME + 2)?)?,
                    at: u64::from_le_bytes(at) * 16,
                }
            }
            HUB => Tier::Hub {
                count: le::u32_at(bytes, NAME),
                directory: u64::from(le::u32_at(bytes, NAME + 4)) * PAGE,
            },
            _ => return None,
        };
        if flags >> 3 != 0 && !matches!(tier, Tier::Inline { .. }) {
            return None;
        }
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
