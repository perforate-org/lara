//! A list entry's descriptor as the entry holds it.

use crate::bucket::descriptor::LISTED_BYTES;
use crate::bucket::stored::Stored;

/// A listed bucket's stored form, decoded only when asked for: a walk that wants only the keys
/// does not decode descriptors.
#[derive(Clone, Copy)]
pub(crate) struct Listed(Held);

/// What [`Listed`] holds: a listed descriptor's bytes, or a packed bucket already decoded.
#[derive(Clone, Copy)]
#[repr(u8)]
enum Held {
    Bytes([u8; LISTED_BYTES]),
    Stored(Stored),
}

impl Listed {
    pub(super) const fn bytes(bytes: [u8; LISTED_BYTES]) -> Self {
        Self(Held::Bytes(bytes))
    }

    pub(crate) const fn held(stored: Stored) -> Self {
        Self(Held::Stored(stored))
    }

    #[inline]
    pub(crate) fn stored(self) -> Stored {
        match self.0 {
            Held::Bytes(bytes) => Stored::decode(bytes),
            Held::Stored(stored) => stored,
        }
    }

    /// The listed descriptor's bytes, direction bits included, where the entry lists them: the
    /// page store's entry, or the record's listed one; `None` for a packed bucket.
    #[inline]
    pub(crate) const fn listed_bytes(self) -> Option<[u8; LISTED_BYTES]> {
        match self.0 {
            Held::Bytes(bytes) => Some(bytes),
            Held::Stored(_) => None,
        }
    }
}

/// Listed descriptors are equal when they decode alike, whatever form holds them.
impl PartialEq for Listed {
    fn eq(&self, other: &Self) -> bool {
        self.stored() == other.stored()
    }
}

impl Eq for Listed {}

impl core::fmt::Debug for Listed {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.stored().fmt(f)
    }
}
