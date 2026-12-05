//! Where a run's bytes are: an extent of its own, or a part of its node's block.
//!
//! A node's block is its flat label bucket list's extent with some of its small runs after the
//! entries (`label_bucket_list::block`), so that a lookup finds the list and the run in one
//! read's neighbourhood. A [`Space`] reads the same way wherever it is: only writes ask, through
//! [`Space::owned`], whether the store holds it as an extent of its own.

use super::{ByteClass, Extent, PageId, PageStore};
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::units::ByteOffset;

/// The unit of a space inside a block: its start and length are multiples of it.
pub(crate) const SPACE_UNIT: u32 = 16;

/// A run's bytes: `len` bytes from `start` in `page`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Space {
    page: PageId,
    start: u16,
    /// Bytes over [`SPACE_UNIT`], less one: 16 to 4096 bytes.
    units: u8,
    home: Home,
}

/// What holds a space.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Home {
    /// An extent of its own, which the store allocated and releases.
    Own,
    /// Its node's block, which the store knows only as a whole.
    Block,
}

impl Space {
    /// The bytes of `extent`, which the space owns.
    pub(crate) fn own(extent: Extent) -> Self {
        Self {
            page: extent.page,
            start: extent.start,
            units: units_of(extent.len()),
            home: Home::Own,
        }
    }

    /// `len` bytes from `start` in `page`, inside a block. Both are multiples of [`SPACE_UNIT`].
    pub(crate) fn in_block(page: PageId, start: u16, len: u32) -> Self {
        if !u32::from(start).is_multiple_of(SPACE_UNIT) {
            corrupt("a space off its unit");
        }
        Self {
            page,
            start,
            units: units_of(len),
            home: Home::Block,
        }
    }

    /// The space `start` units into `page`, `units + 1` units long, inside a block: what a list
    /// entry encodes, so it decodes without checks.
    pub(crate) fn from_units(page: PageId, start: u8, units: u8) -> Self {
        Self {
            page,
            // At most 255 × 16, below a page.
            start: u16::from(start) * 16,
            units,
            home: Home::Block,
        }
    }

    /// Where the space starts in the memory: the same sum for either home.
    #[inline]
    pub(crate) fn offset(self) -> ByteOffset {
        ByteOffset::new(self.page.offset().get() + u64::from(self.start))
    }

    /// Bytes the space holds.
    #[inline]
    pub(crate) fn len(self) -> u32 {
        (u32::from(self.units) + 1) * SPACE_UNIT
    }

    pub(crate) const fn page(self) -> PageId {
        self.page
    }

    /// Where the space starts in its page.
    pub(crate) const fn start(self) -> u16 {
        self.start
    }

    pub(crate) const fn home(self) -> Home {
        self.home
    }

    /// The extent the space owns; none inside a block.
    pub(crate) fn owned(self) -> Option<Extent> {
        match self.home {
            Home::Own => {
                let class = ByteClass::for_bytes(self.len())
                    .filter(|class| class.bytes() == self.len())
                    .unwrap_or_else(|| corrupt("an owned space off its class"));
                let index = u32::from(self.start) / class.bytes();
                Some(Extent::at(
                    self.page,
                    u16::try_from(index).unwrap_or_else(|_| corrupt("space index")),
                    class,
                ))
            }
            Home::Block => None,
        }
    }
}

/// [`Space::units`] of `len` bytes, a multiple of [`SPACE_UNIT`] from 16 to 4096.
fn units_of(len: u32) -> u8 {
    if len == 0 || !len.is_multiple_of(SPACE_UNIT) {
        corrupt("a space off its unit");
    }
    u8::try_from(len / SPACE_UNIT - 1).unwrap_or_else(|_| corrupt("a space past a page"))
}

impl<M: Memory> PageStore<M> {
    /// Releases the extent `space` owns; a space inside a block goes with its block.
    pub(crate) fn release_space(&mut self, space: Space) {
        if let Some(extent) = space.owned() {
            self.release(extent);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_owned_space_gives_its_extent_back() {
        for bytes in [16, 48, 96, 768, 4096] {
            let class = ByteClass::for_bytes(bytes).unwrap();
            let extent = Extent::new(PageId::new(5), class.per_page() - 1, class);
            let space = Space::own(extent);
            assert_eq!(space.owned(), Some(extent));
            assert_eq!(
                (space.offset(), space.len()),
                (extent.offset(), extent.len())
            );
        }
    }

    #[test]
    fn a_space_in_a_block_owns_nothing() {
        let space = Space::in_block(PageId::new(2), 4080, 16);
        assert_eq!(space.owned(), None);
        assert_eq!(space.len(), 16);
        assert_eq!(space.offset().get(), PageId::new(2).offset().get() + 4080);
    }
}
