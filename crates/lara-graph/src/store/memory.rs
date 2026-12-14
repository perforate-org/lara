//! The memory a graph lives in: the [`Memory`] trait every backend implements, and the default
//! backend, [`HeapMemory`].

use crate::error::GrowFailed;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(all(feature = "std", not(verus_keep_ghost)))]
mod snapshot;

#[cfg(all(feature = "std", any(unix, windows), not(verus_keep_ghost)))]
mod file;
#[cfg(all(feature = "std", any(unix, windows), not(verus_keep_ghost)))]
pub use file::FileMemory;
#[cfg(all(feature = "mmap", not(verus_keep_ghost)))]
mod mapped;
#[cfg(all(feature = "mmap", not(verus_keep_ghost)))]
pub use mapped::MmapMemory;

/// A memory whose bytes live in a file, which [`Self::flush`] makes durable:
/// [`crate::Graph::flush`] calls it.
#[cfg(all(feature = "std", not(verus_keep_ghost)))]
pub trait Durable: Memory {
    /// Syncs the bytes written to the file's device.
    ///
    /// # Errors
    ///
    /// The first read or write that failed since the file was opened, after which the memory
    /// does not hold what was written, and the errors of syncing.
    fn flush(&self) -> std::io::Result<()>;
}

/// Bytes per page; [`Memory::grow`] counts in pages.
pub const PAGE_SIZE: u64 = 65_536;

/// A growable, byte-addressed backend, the one place a graph's bytes live.
///
/// A graph owns its memory, so writes and growth take `&mut self`. The proofs trust exactly this
/// contract: [`Self::size`] counts whole pages, [`Self::grow`] adds pages of zeros or changes
/// nothing, [`Self::read`] gives back the bytes last written at an offset and [`Self::write`]
/// changes only the bytes it is given. With the `ic-stable-structures` feature, every memory of
/// that crate is one. A memory that holds its bytes in one place may also lend them, which
/// [`Self::slice`] does by the same contract as [`Self::read`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait Memory {
    /// Current size in pages of [`PAGE_SIZE`] bytes.
    fn size(&self) -> u64;

    /// Grows by `pages` pages, which read as zeros, and returns the previous size in pages.
    ///
    /// # Errors
    ///
    /// [`GrowFailed`] when the backend cannot provide the pages; the size is then unchanged.
    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed>;

    /// Copies `buf.len()` bytes starting at `offset` into `buf`. The range lies within the current
    /// size.
    fn read(&self, offset: u64, buf: &mut [u8]);

    /// Copies `buf` to `offset`. The range lies within the current size.
    fn write(&mut self, offset: u64, buf: &[u8]);

    /// The `len` bytes at `offset` where they lie, for a memory that holds its bytes in one
    /// place, so that a read skips the copy; `None`, the default, has the reader copy them with
    /// [`Self::read`]. The range lies within the current size.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn slice(&self, _offset: u64, _len: usize) -> Option<&[u8]> {
        None
    }

    /// Hints that the bytes at `offset` will be read soon, so that a read of many nodes can
    /// start the fetches of several before it waits on the first, and says whether it did.
    /// Reads nothing, checks nothing and never fails; the default hints nothing.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn prefetch(&self, _offset: u64) -> Prefetch {
        Prefetch::Ignored
    }
}

/// Whether a memory's [`Memory::prefetch`] hinted: a read of many nodes takes them in stages,
/// each hinting the next one's reads, only when it does, since staging alone costs instructions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Prefetch {
    /// The bytes' cache line is on its way.
    Hinted,
    /// The memory hints nothing.
    Ignored,
}

/// Hints the cache line of `bytes` at `offset`, on x86-64 and 64-bit Arm; nothing elsewhere.
/// An offset past the end is no error: a prefetch never faults.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
fn prefetch_in(bytes: &[u8], offset: u64) -> Prefetch {
    #[cfg(target_arch = "x86_64")]
    {
        use core::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
        let at = usize::try_from(offset).unwrap_or(usize::MAX);
        let line = bytes.as_ptr().wrapping_add(at).cast::<i8>();
        #[expect(unsafe_code, reason = "a prefetch hint, which reads nothing")]
        // SAFETY: a prefetch is a hint: it never faults and never reads into the program, so any
        // address is sound.
        unsafe {
            _mm_prefetch::<_MM_HINT_T0>(line);
        }
        Prefetch::Hinted
    }
    #[cfg(target_arch = "aarch64")]
    {
        let at = usize::try_from(offset).unwrap_or(usize::MAX);
        let line = bytes.as_ptr().wrapping_add(at);
        #[expect(unsafe_code, reason = "a prefetch hint, which reads nothing")]
        // SAFETY: `prfm` is a hint: it never faults and never reads into the program, so any
        // address is sound; it writes no register and no memory, and leaves the flags alone.
        unsafe {
            core::arch::asm!(
                "prfm pldl1keep, [{line}]",
                line = in(reg) line,
                options(nostack, readonly, preserves_flags),
            );
        }
        Prefetch::Hinted
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        let _hint = (bytes, offset);
        Prefetch::Ignored
    }
}

/// The default memory: bytes on the heap. A clone copies them.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[derive(Debug, PartialEq, Eq)]
pub struct HeapMemory {
    bytes: Vec<u8>,
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl Clone for HeapMemory {
    fn clone(&self) -> Self {
        Self {
            bytes: self.bytes.clone(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl Default for HeapMemory {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HeapMemory {
    /// An empty memory of zero pages.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[must_use]
    pub const fn new() -> Self {
        Self { bytes: Vec::new() }
    }

    /// The bytes, whole pages.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The `len` bytes at `offset`, or `None` past the memory's end.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn window(&self, offset: u64, len: usize) -> Option<&[u8]> {
        let start = usize::try_from(offset).ok()?;
        self.bytes.get(start..start.checked_add(len)?)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Memory for HeapMemory {
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn size(&self) -> u64 {
        u64::try_from(self.bytes.len()).unwrap_or(u64::MAX) / PAGE_SIZE
    }

    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        let previous = self.size();
        let len = previous
            .checked_add(pages)
            .and_then(|total| total.checked_mul(PAGE_SIZE))
            .and_then(|bytes| usize::try_from(bytes).ok())
            .ok_or(GrowFailed::new(previous, pages))?;
        self.bytes.resize(len, 0);
        Ok(previous)
    }

    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn read(&self, offset: u64, buf: &mut [u8]) {
        if let Some(source) = self.window(offset, buf.len()) {
            buf.copy_from_slice(source);
        }
    }

    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn slice(&self, offset: u64, len: usize) -> Option<&[u8]> {
        self.window(offset, len)
    }

    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn prefetch(&self, offset: u64) -> Prefetch {
        prefetch_in(&self.bytes, offset)
    }

    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn write(&mut self, offset: u64, buf: &[u8]) {
        let target = usize::try_from(offset)
            .ok()
            .and_then(|start| self.bytes.get_mut(start..start.checked_add(buf.len())?));
        if let Some(target) = target {
            target.copy_from_slice(buf);
        }
    }
}

/// Every ic-stable-structures memory is a lara-graph memory: `DefaultMemoryImpl`, a `VirtualMemory`
/// from a `MemoryManager`, a `RestrictedMemory`, a `VectorMemory`. Its `grow` reports failure as
/// −1, which becomes [`GrowFailed`].
#[cfg(feature = "ic-stable-structures")]
impl<M: ic_stable_structures::Memory> Memory for M {
    fn size(&self) -> u64 {
        ic_stable_structures::Memory::size(self)
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        let previous = ic_stable_structures::Memory::grow(self, pages);
        u64::try_from(previous)
            .map_err(|_| GrowFailed::new(ic_stable_structures::Memory::size(self), pages))
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        ic_stable_structures::Memory::read(self, offset, buf);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        ic_stable_structures::Memory::write(self, offset, buf);
    }
}
