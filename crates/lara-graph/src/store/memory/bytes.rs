//! Reads and writes of a memory held as bytes in the heap: what [`VecMemory`](super::VecMemory)
//! and [`FrozenMemory`](super::FrozenMemory) share.

use super::{LINE_BYTES, Prefetch, assume_init};
use core::mem::MaybeUninit;

/// Copies `buf.len()` bytes of `bytes` at `offset` into `buf`.
pub(super) fn read(bytes: &[u8], offset: u64, buf: &mut [u8]) {
    buf.copy_from_slice(window(bytes, offset, buf.len()));
}

/// [`read`] into a buffer that need not be initialized: zeroing it first, as the default does,
/// cost a one-hop read about 16 instructions of 460 (a `memset` call per bucket read).
#[expect(unsafe_code, reason = "a copy that initializes every byte of `buf`")]
pub(super) fn read_uninit<'b>(
    bytes: &[u8],
    offset: u64,
    buf: &'b mut [MaybeUninit<u8>],
) -> &'b mut [u8] {
    let source = window(bytes, offset, buf.len());
    // SAFETY: `source` and `buf` are `buf.len()` bytes and do not overlap (`buf` is not the
    // memory's own storage, which is borrowed here); the copy writes every byte of `buf`.
    unsafe {
        core::ptr::copy_nonoverlapping(source.as_ptr(), buf.as_mut_ptr().cast::<u8>(), buf.len());
        assume_init(buf)
    }
}

/// Copies `buf` into `bytes` at `offset`.
pub(super) fn write(bytes: &mut [u8], offset: u64, buf: &[u8]) {
    let target = byte_window(offset, buf.len()).and_then(|range| bytes.get_mut(range));
    let target = target.unwrap_or_else(|| out_of_bounds(offset, buf.len()));
    target.copy_from_slice(buf);
}

/// The `len` bytes of `bytes` at `offset`, lent in place: copying a bucket's slots out first
/// cost a one-hop read about 30 instructions of 390 (the copy and the buffer it lands in).
pub(super) fn window(bytes: &[u8], offset: u64, len: usize) -> &[u8] {
    let source = byte_window(offset, len).and_then(|range| bytes.get(range));
    // `Memory::read` requires an in-bounds range; violating it is a caller bug.
    source.unwrap_or_else(|| out_of_bounds(offset, len))
}

/// What prefetching heap bytes does: a cache-line prefetch on x86-64, nothing elsewhere.
pub(super) const PREFETCH: Prefetch = if cfg!(target_arch = "x86_64") {
    Prefetch::Hinted
} else {
    Prefetch::Ignored
};

/// Prefetches the cache line of `bytes` at `offset` on x86-64; nothing elsewhere. An offset past
/// the end is no error: a prefetch never faults.
pub(super) fn prefetch(bytes: &[u8], offset: u64) {
    #[cfg(target_arch = "x86_64")]
    {
        use core::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
        let at = usize::try_from(offset).unwrap_or(usize::MAX);
        let line = bytes.as_ptr().wrapping_add(at).cast::<i8>();
        #[expect(unsafe_code, reason = "a prefetch hint, which reads nothing")]
        // SAFETY: a prefetch is a hint: it never faults and never reads into the program, so
        // any address is sound.
        unsafe {
            _mm_prefetch::<_MM_HINT_T0>(line);
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = (bytes, offset);
}

/// Prefetches the `lines` cache lines of `bytes` from `offset` on x86-64; nothing elsewhere. An
/// offset past the end is no error: a prefetch never faults.
pub(super) fn prefetch_lines(bytes: &[u8], offset: u64, lines: u32) {
    #[cfg(target_arch = "x86_64")]
    {
        use core::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
        let at = usize::try_from(offset).unwrap_or(usize::MAX);
        let first = bytes.as_ptr().wrapping_add(at);
        for line in 0..lines {
            let step = usize::try_from(u64::from(line) * LINE_BYTES).unwrap_or(usize::MAX);
            let line = first.wrapping_add(step).cast::<i8>();
            #[expect(unsafe_code, reason = "a prefetch hint, which reads nothing")]
            // SAFETY: a prefetch is a hint: it never faults and never reads into the program, so
            // any address is sound.
            unsafe {
                _mm_prefetch::<_MM_HINT_T0>(line);
            }
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = (bytes, offset, lines);
}

/// The pages `bytes` hold.
pub(super) fn pages(bytes: &[u8]) -> u64 {
    u64::try_from(bytes.len()).unwrap_or(u64::MAX) / super::PAGE_SIZE
}

fn byte_window(offset: u64, len: usize) -> Option<core::ops::Range<usize>> {
    let start = usize::try_from(offset).ok()?;
    Some(start..start.checked_add(len)?)
}

#[cold]
fn out_of_bounds(offset: u64, len: usize) -> ! {
    panic!("memory access out of bounds: {len} bytes at offset {offset}")
}
