//! A memory's bytes frozen, to be read from several threads at once.

use super::{GrowFailed, Lend, Memory, Prefetch, VecMemory, bytes};
use crate::store::corrupt::corrupt;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::mem::MaybeUninit;

/// The bytes of a memory of a [`FrozenGraph`](crate::FrozenGraph): shared, never written, and so
/// read from any number of threads at once. Reads lend the bytes in place, with no lock: a lock
/// taken on each read kept four threads from reading even twice as fast as one.
///
/// Only freezing a graph makes one, and nothing writes a frozen graph, which offers only reads.
#[derive(Clone, Debug)]
pub struct FrozenMemory(Arc<Vec<u8>>);

impl FrozenMemory {
    /// A frozen copy of `memory`'s bytes.
    pub(crate) fn copy_of<M: Memory>(memory: &M) -> Self {
        let len = memory.size().saturating_mul(super::PAGE_SIZE);
        let mut bytes = alloc::vec![0; usize::try_from(len).unwrap_or(0)];
        memory.read(0, &mut bytes);
        Self(Arc::new(bytes))
    }

    /// `memory`'s bytes, frozen without a copy when no clone shares them.
    pub(crate) fn of(memory: VecMemory) -> Self {
        Self(Arc::new(memory.into_bytes()))
    }

    /// A memory that can be written again, with the bytes: taken without a copy when no other
    /// frozen graph shares them.
    pub(crate) fn thaw(self) -> VecMemory {
        VecMemory::of(Arc::unwrap_or_clone(self.0))
    }
}

impl Memory for FrozenMemory {
    fn size(&self) -> u64 {
        bytes::pages(&self.0)
    }

    /// Never grows.
    fn grow(&self, pages: u64) -> Result<u64, GrowFailed> {
        Err(GrowFailed::new(self.size(), pages))
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        bytes::read(&self.0, offset, buf);
    }

    fn read_uninit<'b>(&self, offset: u64, buf: &'b mut [MaybeUninit<u8>]) -> &'b mut [u8] {
        bytes::read_uninit(&self.0, offset, buf)
    }

    /// Unreachable: a frozen graph writes nothing.
    fn write(&self, _offset: u64, _buf: &[u8]) {
        corrupt("a write to a frozen graph");
    }

    const LEND: Lend = Lend::Borrowed;

    fn lend<R>(&self, offset: u64, len: usize, f: impl FnOnce(&[u8]) -> R) -> R {
        f(bytes::window(&self.0, offset, len))
    }

    const PREFETCH: Prefetch = bytes::PREFETCH;

    fn prefetch(&self, offset: u64) {
        bytes::prefetch(&self.0, offset);
    }

    fn prefetch_lines(&self, offset: u64, lines: u32) {
        bytes::prefetch_lines(&self.0, offset, lines);
    }
}
