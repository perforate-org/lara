//! The memory a measured graph lives in, which counts its reads and writes.

use std::cell::{Cell, RefCell};

use lara_graph::memory::{GrowFailed, Memory, Prefetch};

/// What the memory counts; the index is what `count` takes.
#[derive(Clone, Copy, Debug)]
pub enum Count {
    Reads,
    BytesRead,
    Writes,
    BytesWritten,
}

impl Count {
    pub const ALL: [Self; 4] = [
        Self::Reads,
        Self::BytesRead,
        Self::Writes,
        Self::BytesWritten,
    ];

    #[must_use]
    pub fn code(self) -> u32 {
        self as u32
    }
}

thread_local! {
    static COUNTS: [Cell<u64>; 4] = const { [const { Cell::new(0) }; 4] };
}

fn tally(calls: Count, bytes: Count, len: usize) {
    COUNTS.with(|counts| {
        let calls = &counts[calls as usize];
        calls.set(calls.get() + 1);
        let bytes = &counts[bytes as usize];
        bytes.set(bytes.get() + len as u64);
    });
}

/// The bytes of a Wasm page.
const PAGE: usize = 1 << 16;

/// The memory's size once full: enough for the largest graph the binary asks for.
const ROOM: usize = 64 << 20;

thread_local! {
    /// The memory's bytes, one graph's at a time. They are in no allocation, so that a new
    /// instance of the module starts with them zero and spends nothing on it.
    static BYTES: RefCell<[u8; ROOM]> = const { RefCell::new([0; ROOM]) };
}

/// A memory that copies on every read and has nothing to prefetch, as a canister's stable memory.
/// All its bytes are there from the start, so that growing it costs the operations nothing.
pub(crate) struct Counted {
    pages: u64,
}

impl Counted {
    /// The memory, empty. An instance of the module has just one.
    pub(crate) fn new() -> Self {
        Self { pages: 0 }
    }
}

fn index(offset: u64) -> usize {
    usize::try_from(offset).expect("an offset within the memory")
}

impl Memory for Counted {
    fn size(&self) -> u64 {
        self.pages
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        let old = self.pages;
        if old + pages > (ROOM / PAGE) as u64 {
            return Err(GrowFailed::new(old, pages));
        }
        self.pages += pages;
        Ok(old)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        tally(Count::Reads, Count::BytesRead, buf.len());
        let at = index(offset);
        BYTES.with_borrow(|bytes| buf.copy_from_slice(&bytes[at..at + buf.len()]));
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        tally(Count::Writes, Count::BytesWritten, buf.len());
        let at = index(offset);
        BYTES.with_borrow_mut(|bytes| bytes[at..at + buf.len()].copy_from_slice(buf));
    }

    fn slice(&self, _offset: u64, _len: usize) -> Option<&[u8]> {
        None
    }

    fn prefetch(&self, _offset: u64) -> Prefetch {
        Prefetch::Ignored
    }
}

/// What the memory has counted so far.
#[unsafe(no_mangle)]
pub extern "C" fn count(of: u32) -> u64 {
    COUNTS.with(|counts| counts[of as usize].get())
}
