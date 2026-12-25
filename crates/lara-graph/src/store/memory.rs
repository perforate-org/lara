//! The memory a graph lives in: the [`Memory`] trait every backend implements, and the default
//! backend, [`HeapMemory`].

use crate::error::GrowFailed;
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
mod cow;
#[cfg(not(verus_keep_ghost))]
pub use cow::CowMemory;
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PAGE_SIZE: u64 = 65_536;

/// [`PAGE_SIZE`] as a length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PAGE_BYTES: usize = 65_536;
const _: () = assert!(PAGE_BYTES == 1 << 16 && PAGE_SIZE == 1 << 16);

#[cfg(verus_keep_ghost)]
verus! {

/// The bytes a heap memory holds: its whole pages.
spec fn heap_held(bytes: Seq<u8>) -> Seq<u8> {
    bytes.take(bytes.len() - bytes.len() % (PAGE_SIZE as nat))
}

impl View for HeapMemory {
    type V = Seq<u8>;

    /// The whole pages of the bytes.
    closed spec fn view(&self) -> Seq<u8> {
        heap_held(self.bytes@)
    }
}

} // verus!

/// What the proofs see of a [`Memory`]: in verification builds, its bytes, as a
/// [`vstd::view::View`]; in others, nothing.
mod held {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg(verus_keep_ghost)]
    verus! {

    /// The bytes the memory holds, to the proofs.
    pub trait Held: View<V = Seq<u8>> {}

    impl<T: View<V = Seq<u8>>> Held for T {}

    } // verus!

    /// Nothing, outside verification builds.
    #[cfg(not(verus_keep_ghost))]
    pub trait Held {}

    #[cfg(not(verus_keep_ghost))]
    impl<T: ?Sized> Held for T {}
}

/// A growable, byte-addressed backend, the one place a graph's bytes live.
///
/// A graph owns its memory, so writes and growth take `&mut self`. The proofs trust exactly this
/// contract: [`Self::size`] counts whole pages, [`Self::grow`] adds pages of zeros or changes
/// nothing, [`Self::read`] gives back the bytes last written at an offset and [`Self::write`]
/// changes only the bytes it is given. With the `ic-stable-structures` feature, every memory of
/// that crate is one. A memory that holds its bytes in one place may also lend them, which
/// [`Self::slice`] does by the same contract as [`Self::read`], and copy them where they lie
/// ([`Self::copy_within`]).
///
/// Verification builds write the contract on each method, over the memory's bytes as a `View`,
/// and prove that [`HeapMemory`] keeps it. The store's proofs rest on nothing else, so a memory
/// that keeps this contract keeps every proved property of the graph.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait Memory: held::Held {
    /// Current size in pages of [`PAGE_SIZE`] bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r * PAGE_SIZE == self@.len(),
            self@.len() <= u64::MAX,
    ))]
    fn size(&self) -> u64;

    /// Grows by `pages` pages, which read as zeros, and returns the previous size in pages.
    ///
    /// # Errors
    ///
    /// [`GrowFailed`] when the backend cannot provide the pages; the size is then unchanged.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(previous) ==> previous * PAGE_SIZE == old(self)@.len()
                && final(self)@ == old(self)@ + Seq::new((pages * PAGE_SIZE) as nat, |_i: int| 0u8),
            r is Err ==> final(self)@ == old(self)@,
    ))]
    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed>;

    /// Copies `buf.len()` bytes starting at `offset` into `buf`. The range lies within the current
    /// size.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            offset + old(buf)@.len() <= self@.len(),
        ensures
            final(buf)@ == self@.subrange(offset as int, offset + old(buf)@.len()),
    ))]
    fn read(&self, offset: u64, buf: &mut [u8]);

    /// Copies `buf` to `offset`. The range lies within the current size.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            offset + buf@.len() <= old(self)@.len(),
        ensures
            final(self)@ == old(self)@.take(offset as int) + buf@ + old(self)@.skip(offset + buf@.len()),
    ))]
    fn write(&mut self, offset: u64, buf: &[u8]);

    /// The `len` bytes at `offset` where they lie, for a memory that holds its bytes in one
    /// place, so that a read skips the copy; `None`, the default, has the reader copy them with
    /// [`Self::read`]. The range lies within the current size.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            _offset + _len <= self@.len(),
        ensures
            r matches Some(bytes) ==> bytes@ == self@.subrange(_offset as int, _offset + _len),
    ))]
    fn slice(&self, _offset: u64, _len: usize) -> Option<&[u8]> {
        None
    }

    /// Copies the `len` bytes at `from` to `to`, a range they may overlap, where they lie, for a
    /// memory that holds its bytes in one place, and says whether it did. When it did not, as by
    /// default, nothing changed, and the caller copies them with [`Self::read`] and
    /// [`Self::write`]. Both ranges lie within the current size.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            _from + _len <= old(self)@.len(),
            _to + _len <= old(self)@.len(),
        ensures
            r ==> final(self)@ == old(self)@.take(_to as int) + old(self)@.subrange(_from as int, _from + _len)
                + old(self)@.skip(_to + _len),
            !r ==> final(self)@ == old(self)@,
    ))]
    fn copy_within(&mut self, _from: u64, _to: u64, _len: usize) -> bool {
        false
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
///
/// A [`Memory`] that holds its bytes in slices hints with it ([`Memory::prefetch`]), and needs
/// no `unsafe` of its own.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[must_use]
pub fn prefetch_in(bytes: &[u8], offset: u64) -> Prefetch {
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

/// Copies the `len` bytes of `bytes` at `from` to `to`, and says whether both ranges lie within
/// it; when they do not, nothing changed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (from + len <= old(bytes)@.len() && to + len <= old(bytes)@.len()),
        final(bytes)@ == if r {
            old(bytes)@.take(to as int) + old(bytes)@.subrange(from as int, from + len) + old(bytes)@.skip(to + len)
        } else {
            old(bytes)@
        },
))]
fn copy_in(bytes: &mut [u8], from: u64, to: u64, len: usize) -> bool {
    // Asked first, it also tells the proof that an offset past `usize` is past the end.
    let size = bytes.len();
    let (Ok(from), Ok(to)) = (usize::try_from(from), usize::try_from(to)) else {
        return false;
    };
    if len > size || from > size - len || to > size - len {
        return false;
    }
    move_in(bytes, from, to, len);
    true
}

/// Copies the `len` bytes of `bytes` at `from` to `to`. Taken on trust, as vstd says nothing of
/// `copy_within`; Kani checks it (`bytes_move_where_they_lie`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        from + len <= old(bytes)@.len(),
        to + len <= old(bytes)@.len(),
    ensures
        final(bytes)@ == old(bytes)@.take(to as int) + old(bytes)@.subrange(from as int, from + len) + old(bytes)@.skip(to + len),
))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
fn move_in(bytes: &mut [u8], from: usize, to: usize, len: usize) {
    bytes.copy_within(from..from + len, to);
}

/// The default memory: bytes on the heap. A clone copies them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == Seq::<u8>::empty(),
    ))]
    #[must_use]
    pub const fn new() -> Self {
        Self { bytes: Vec::new() }
    }

    /// A memory of one page of zeros.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == Seq::new(PAGE_SIZE as nat, |_i: int| 0u8),
    ))]
    pub(crate) fn one_page() -> Self {
        let bytes = vec![0; PAGE_BYTES];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(heap_held(bytes@) =~= bytes@);
            assert(bytes@ =~= Seq::new(PAGE_SIZE as nat, |_i: int| 0u8));
        }
        Self { bytes }
    }

    /// The bytes, whole pages.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The `len` bytes at `offset`, or `None` past the memory's end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(w) ==> w@ == self.bytes@.subrange(offset as int, offset + len),
            offset + len <= self.bytes@.len() ==> r is Some,
    ))]
    fn window(&self, offset: u64, len: usize) -> Option<&[u8]> {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.bytes.len() == self.bytes@.len());
        }
        let start = usize::try_from(offset).ok()?;
        let end = start.checked_add(len)?;
        self.bytes.get(start..end)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Memory for HeapMemory {
    fn size(&self) -> u64 {
        let Ok(len) = u64::try_from(self.bytes.len()) else {
            return u64::MAX / PAGE_SIZE;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(len as int, PAGE_SIZE as int);
        }
        len / PAGE_SIZE
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        let previous = self.size();
        let Some(total) = previous.checked_add(pages) else {
            return Err(GrowFailed::new(previous, pages));
        };
        let Some(bytes) = total.checked_mul(PAGE_SIZE) else {
            return Err(GrowFailed::new(previous, pages));
        };
        let Ok(len) = usize::try_from(bytes) else {
            return Err(GrowFailed::new(previous, pages));
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.bytes@;
            assert(previous * PAGE_SIZE <= total * PAGE_SIZE) by (nonlinear_arith)
                requires previous <= total;
        }
        // Drop any bytes past the whole pages first, so that what follows them is zeros.
        let whole = self.bytes.len() - self.bytes.len() % PAGE_BYTES;
        self.bytes.truncate(whole);
        self.bytes.resize(len, 0);
        #[cfg(verus_keep_ghost)]
        proof! {
            let added = Seq::new((pages * PAGE_SIZE) as nat, |_i: int| 0u8);
            assert(pages * PAGE_SIZE == total * PAGE_SIZE - previous * PAGE_SIZE) by (nonlinear_arith)
                requires total == previous + pages;
            assert(self.bytes@ =~= before.take(previous * PAGE_SIZE) + added);
            assert(self.bytes@.len() % (PAGE_SIZE as nat) == 0) by (nonlinear_arith)
                requires self.bytes@.len() == total * PAGE_SIZE;
            assert(heap_held(self.bytes@) =~= self.bytes@);
        }
        Ok(previous)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        if let Some(source) = self.window(offset, buf.len()) {
            buf.copy_from_slice(source);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self@.subrange(offset as int, offset + old(buf)@.len())
                =~= self.bytes@.subrange(offset as int, offset + old(buf)@.len()));
        }
    }

    fn slice(&self, offset: u64, len: usize) -> Option<&[u8]> {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self@.subrange(offset as int, offset + len)
                =~= self.bytes@.subrange(offset as int, offset + len));
        }
        self.window(offset, len)
    }

    fn copy_within(&mut self, from: u64, to: u64, len: usize) -> bool {
        let copied = copy_in(self.bytes.as_mut_slice(), from, to, len);
        #[cfg(verus_keep_ghost)]
        proof! {
            let (was, now) = (old(self)@, self@);
            if copied {
                assert(now =~= was.take(to as int) + was.subrange(from as int, from + len) + was.skip(to + len));
            } else {
                assert(now =~= was);
            }
        }
        copied
    }

    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn prefetch(&self, offset: u64) -> Prefetch {
        prefetch_in(&self.bytes, offset)
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.bytes.len() == self.bytes@.len());
        }
        let Ok(start) = usize::try_from(offset) else {
            return;
        };
        let Some(end) = start.checked_add(buf.len()) else {
            return;
        };
        if let Some(target) = self.bytes.get_mut(start..end) {
            target.copy_from_slice(buf);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self@ =~= old(self)@.take(offset as int) + buf@ + old(self)@.skip(offset + buf@.len()));
        }
    }
}

#[cfg(kani)]
mod proofs {
    use super::move_in;

    /// [`move_in`] does what Verus takes on trust, for every two ranges of up to 8 bytes.
    #[kani::proof]
    #[kani::unwind(10)]
    fn bytes_move_where_they_lie() {
        let before: [u8; 8] = kani::any();
        let len: usize = kani::any_where(|n| *n <= before.len());
        let from: usize = kani::any_where(|n| *n <= before.len() - len);
        let to: usize = kani::any_where(|n| *n <= before.len() - len);
        let mut after = before;
        move_in(&mut after, from, to, len);
        // Bound: constant: 8 bytes.
        for (i, byte) in after.iter().enumerate() {
            let source = if i >= to && i - to < len {
                from + (i - to)
            } else {
                i
            };
            assert_eq!(*byte, before[source]);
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

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    /// A hint past the end, or of no bytes at all, is one like any other.
    #[test]
    fn a_hint_reaches_for_no_byte() {
        let hints = cfg!(any(target_arch = "x86_64", target_arch = "aarch64"));
        for (bytes, offset) in [(&[1_u8, 2][..], 1), (&[1], 1 << 40), (&[], u64::MAX)] {
            let hinted = prefetch_in(bytes, offset) == Prefetch::Hinted;
            assert_eq!(hinted, hints, "at {offset}");
        }
    }

    proptest! {
        /// A heap memory grows by whole pages of zeros and holds what was written where it was.
        #[test]
        fn grows_by_whole_pages_and_holds_what_was_written(
            grows in proptest::collection::vec(0_u64..3, 1..5),
            writes in proptest::collection::vec((any::<u16>(), any::<u8>()), 0..20),
        ) {
            let mut memory = HeapMemory::default();
            let mut pages = 0;
            for grow in grows {
                prop_assert_eq!(memory.grow(grow).unwrap(), pages);
                pages += grow;
                prop_assert_eq!(memory.size(), pages);
                prop_assert_eq!(u64::try_from(memory.as_bytes().len()).unwrap(), pages * PAGE_SIZE);
            }
            let mut model = vec![0_u8; usize::try_from(pages * PAGE_SIZE).unwrap()];
            for (at, byte) in writes {
                let at = u64::from(at) * 3;
                memory.write(at, &[byte; 3]);
                if let Some(held) = model.get_mut(usize::try_from(at).unwrap()..).and_then(|m| m.get_mut(..3)) {
                    held.fill(byte);
                }
            }
            prop_assert_eq!(memory.as_bytes(), model.as_slice());
            prop_assert_eq!(memory.slice(0, model.len()), Some(model.as_slice()));
            prop_assert_eq!(memory.slice(1, model.len()), None);
        }

        /// Copying bytes where they lie does what reading and writing them does, however the
        /// ranges overlap, and past the end changes nothing.
        #[test]
        fn copies_where_the_bytes_lie(
            from in 0_u64..300,
            to in 0_u64..300,
            len in 0_usize..300,
            past in any::<bool>(),
        ) {
            let bytes: Vec<u8> = (0..PAGE_SIZE).map(|i| u8::try_from(i % 251).unwrap()).collect();
            let mut memory = HeapMemory::one_page();
            memory.write(0, &bytes);
            let mut model = memory.clone();
            let to = if past { to + PAGE_SIZE } else { to };
            prop_assert_eq!(memory.copy_within(from, to, len), !past || (to == PAGE_SIZE && len == 0));
            if !past {
                let mut held = vec![0; len];
                model.read(from, &mut held);
                model.write(to, &held);
            }
            prop_assert_eq!(memory, model);
        }
    }
}
