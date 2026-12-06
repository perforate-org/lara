//! A list entry's descriptor as the entry holds it, and a walk over encoded entries that gives
//! each key's.

use super::mixed_entry::is_mixed;
use super::{ENTRY_BYTES, key_of, listed_of};
use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::{Descriptor, LISTED_BYTES, Mixed};
use crate::bucket::stored::Stored;
use core::ops::ControlFlow;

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

    /// A mixed key's view, as a lookup or a walk gives it.
    pub(crate) const fn mixed(view: Mixed) -> Self {
        Self::held(Stored::Plain(Descriptor::Mixed(view)))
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

/// Every entry but a mixed one among `count` encoded entries in `bytes` from `at`, in order,
/// until `f` breaks.
pub(super) fn for_each_unmixed<B>(
    bytes: &[u8],
    at: usize,
    count: usize,
    f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
) -> Option<B> {
    let entries = bytes.get(at..)?.get(..count * ENTRY_BYTES)?;
    let (entries, _) = entries.as_chunks::<ENTRY_BYTES>();
    for entry in entries.iter().filter(|entry| !is_mixed(entry)) {
        if let ControlFlow::Break(value) = f(key_of(entry), Listed::bytes(listed_of(entry))) {
            return Some(value);
        }
    }
    None
}
