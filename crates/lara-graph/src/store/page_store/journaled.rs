//! A write journaled from start to end: whichever way it leaves, early on an error included,
//! its store is settled.

use super::PageStore;
use super::journal::Settle;
use crate::store::memory::Memory;
use core::ops::{Deref, DerefMut};

/// What holds a page store: a [`Journaled`] journals that store.
pub(crate) trait HoldsPages {
    /// The store's memory.
    type Memory: Memory;

    /// The store.
    fn page_store(&mut self) -> &mut PageStore<Self::Memory>;
}

/// `T`, its page store noting every allocation until this is dropped, which gives them all back
/// unless [`Self::keep`] was called, so that the store holds what it did at [`Self::open`].
pub(crate) struct Journaled<'a, T: HoldsPages> {
    owner: &'a mut T,
    settle: Settle,
}

impl<'a, T: HoldsPages> Journaled<'a, T> {
    /// Starts noting `owner`'s allocations.
    pub(crate) fn open(owner: &'a mut T) -> Self {
        owner.page_store().journal();
        Self {
            owner,
            settle: Settle::GiveBack,
        }
    }

    /// Keeps what was allocated since [`Self::open`].
    pub(crate) fn keep(mut self) {
        self.settle = Settle::Keep;
    }
}

impl<T: HoldsPages> Deref for Journaled<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.owner
    }
}

impl<T: HoldsPages> DerefMut for Journaled<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        self.owner
    }
}

impl<T: HoldsPages> Drop for Journaled<'_, T> {
    fn drop(&mut self) {
        self.owner.page_store().settle(self.settle);
    }
}
