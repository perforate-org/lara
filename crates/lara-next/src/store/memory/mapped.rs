//! A memory that maps a file: reads and writes are copies to and from the mapping, and the
//! system writes the pages back to the file.

use super::file::copied;
use super::{Durable, Memory, PAGE_SIZE};
use crate::error::GrowFailed;
use core::cell::OnceCell;
use memmap2::MmapMut;
use std::fs::{File, OpenOptions};
use std::io;
use std::path::Path;

/// A memory that maps a file into the address space.
///
/// Reads and writes copy to and from the mapping, with no system call, and the system writes
/// changed pages back to the file; [`Durable::sync`] waits for that. Growing the memory unmaps
/// the file, extends it and maps it again. A failure to map it again is kept, as
/// [`super::FileMemory`] keeps a failed write: reads then give zeros and [`Durable::sync`] reports
/// it.
///
/// Not crash-safe: the system writes pages back in no order, so a crash can leave part of a
/// change. A graph that must survive crashes is kept on the heap and saved as a snapshot
/// ([`crate::Graph::save`]).
#[derive(Debug)]
pub struct MmapMemory {
    file: File,
    pages: u64,
    map: Option<MmapMut>,
    failure: OnceCell<io::Error>,
}

impl MmapMemory {
    /// The memory the file at `path` holds, created empty when there is none.
    ///
    /// # Safety
    ///
    /// While the memory lives, nothing else may change or truncate the file: no other process,
    /// handle or mapping. The memory's reads would then see bytes change under them, which the
    /// mapping makes undefined behaviour.
    ///
    /// # Errors
    ///
    /// The errors of opening, creating or mapping the file, and [`io::ErrorKind::InvalidData`]
    /// when its length is not whole pages.
    #[expect(
        unsafe_code,
        reason = "mapping a file is sound only if no one else changes it"
    )]
    pub unsafe fn open(path: impl AsRef<Path>) -> io::Result<Self> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(path)?;
        let len = file.metadata()?.len();
        if len % PAGE_SIZE != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "a memory is whole pages of 65536 bytes",
            ));
        }
        let map = map(&file, len)?;
        Ok(Self {
            file,
            pages: len / PAGE_SIZE,
            map,
            failure: OnceCell::new(),
        })
    }

    /// The first failure to map the file again, if there was one: the memory then does not hold
    /// what was written.
    #[must_use]
    pub fn failure(&self) -> Option<&io::Error> {
        self.failure.get()
    }

    /// The mapped bytes, empty when the file is.
    fn bytes(&self) -> &[u8] {
        self.map.as_deref().unwrap_or_default()
    }
}

/// Maps the first `len` bytes of `file`, or nothing when `len` is zero.
#[expect(
    unsafe_code,
    reason = "the caller of MmapMemory::open promised that no one else changes the file"
)]
fn map(file: &File, len: u64) -> io::Result<Option<MmapMut>> {
    if len == 0 {
        return Ok(None);
    }
    let len = usize::try_from(len).map_err(|_| io::Error::from(io::ErrorKind::OutOfMemory))?;
    // SAFETY: `MmapMemory::open`'s contract: nothing else changes or truncates the file while the
    // memory, which owns the mapping, lives.
    unsafe { memmap2::MmapOptions::new().len(len).map_mut(file) }.map(Some)
}

impl Durable for MmapMemory {
    fn sync(&self) -> io::Result<()> {
        if let Some(failure) = self.failure.get() {
            return Err(copied(failure));
        }
        if let Some(map) = &self.map {
            map.flush()?;
        }
        self.file.sync_all()
    }
}

impl Memory for MmapMemory {
    fn size(&self) -> u64 {
        self.pages
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        let previous = self.pages;
        let failed = GrowFailed::new(previous, pages);
        let total = previous.checked_add(pages).ok_or(failed)?;
        let len = total.checked_mul(PAGE_SIZE).ok_or(failed)?;
        // Unmapped first: Windows cannot resize a mapped file.
        self.map = None;
        let grown = self.file.set_len(len);
        let size = if grown.is_ok() { total } else { previous };
        match map(&self.file, size.saturating_mul(PAGE_SIZE)) {
            Ok(map) => self.map = map,
            Err(error) => {
                let _first = self.failure.set(error);
            }
        }
        grown.map_err(|_| failed)?;
        self.pages = total;
        Ok(previous)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        let source = usize::try_from(offset)
            .ok()
            .and_then(|start| self.bytes().get(start..start.checked_add(buf.len())?));
        match source {
            Some(source) => buf.copy_from_slice(source),
            None => buf.fill(0),
        }
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        let target = self.map.as_deref_mut().and_then(|bytes| {
            let start = usize::try_from(offset).ok()?;
            bytes.get_mut(start..start.checked_add(buf.len())?)
        });
        if let Some(target) = target {
            target.copy_from_slice(buf);
        }
    }
}
