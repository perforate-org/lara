//! A growable memory in the heap.

use super::{GrowFailed, Lend, Memory, PAGE_SIZE, Prefetch, bytes};
use alloc::rc::Rc;
use alloc::vec::Vec;
use core::cell::RefCell;
use core::mem::MaybeUninit;

/// A heap-backed [`Memory`] for tests, benchmarks and in-process use. Clones share the bytes, as
/// ic-stable-structures' `VectorMemory` does, so a graph can be reopened from a clone.
#[derive(Clone, Debug, Default)]
pub struct VecMemory(Rc<Heap>);

#[derive(Debug, Default)]
struct Heap {
    bytes: RefCell<Vec<u8>>,
    /// Pages past which growth fails (tests of out-of-memory paths).
    #[cfg(test)]
    cap: core::cell::Cell<Option<u64>>,
}

impl VecMemory {
    /// An empty memory of zero pages.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// A memory of `bytes`, whole pages.
    pub(super) fn of(bytes: Vec<u8>) -> Self {
        let heap = Heap::default();
        heap.bytes.replace(bytes);
        Self(Rc::new(heap))
    }

    /// The bytes, taken without a copy when no clone shares them.
    pub(super) fn into_bytes(self) -> Vec<u8> {
        Rc::try_unwrap(self.0).map_or_else(
            |shared| shared.bytes.borrow().clone(),
            |heap| heap.bytes.into_inner(),
        )
    }

    /// Makes growth past `pages` fail.
    #[cfg(test)]
    pub(crate) fn cap(&self, pages: u64) {
        self.0.cap.set(Some(pages));
    }

    #[cfg(test)]
    fn allows(&self, total: u64) -> bool {
        self.0.cap.get().is_none_or(|cap| total <= cap)
    }

    #[cfg(not(test))]
    #[expect(clippy::unused_self, reason = "only tests cap growth")]
    const fn allows(&self, _total: u64) -> bool {
        true
    }
}

impl Memory for VecMemory {
    fn size(&self) -> u64 {
        bytes::pages(&self.0.bytes.borrow())
    }

    fn grow(&self, pages: u64) -> Result<u64, GrowFailed> {
        let previous = self.size();
        let failed = GrowFailed::new(previous, pages);
        let new_len = previous
            .checked_add(pages)
            .filter(|&total| self.allows(total))
            .and_then(|total| total.checked_mul(PAGE_SIZE))
            .and_then(|bytes| usize::try_from(bytes).ok())
            .ok_or(failed)?;
        self.0.bytes.borrow_mut().resize(new_len, 0);
        Ok(previous)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        bytes::read(&self.0.bytes.borrow(), offset, buf);
    }

    fn read_uninit<'b>(&self, offset: u64, buf: &'b mut [MaybeUninit<u8>]) -> &'b mut [u8] {
        bytes::read_uninit(&self.0.bytes.borrow(), offset, buf)
    }

    fn write(&self, offset: u64, buf: &[u8]) {
        bytes::write(&mut self.0.bytes.borrow_mut(), offset, buf);
    }

    const LEND: Lend = Lend::Borrowed;

    fn lend<R>(&self, offset: u64, len: usize, f: impl FnOnce(&[u8]) -> R) -> R {
        f(bytes::window(&self.0.bytes.borrow(), offset, len))
    }

    const PREFETCH: Prefetch = bytes::PREFETCH;

    fn prefetch(&self, offset: u64) {
        bytes::prefetch(&self.0.bytes.borrow(), offset);
    }

    fn prefetch_lines(&self, offset: u64, lines: u32) {
        bytes::prefetch_lines(&self.0.bytes.borrow(), offset, lines);
    }
}
