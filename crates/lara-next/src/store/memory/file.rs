//! A memory that is a file: every read and write goes to the file, in place.
//!
//! Writes reach the file as the graph makes them, so a crash in the middle of a change can leave
//! the file holding part of it: a file memory is not crash-safe. A graph that must survive
//! crashes is kept on the heap and saved as a snapshot ([`super::HeapMemory::save`]).

use super::{Memory, PAGE_SIZE};
use crate::error::GrowFailed;
use core::cell::OnceCell;
use std::fs::{File, OpenOptions};
use std::io;
use std::path::Path;

/// A memory that is a file, read and written in place.
///
/// The [`Memory`] trait's reads and writes cannot fail, but a file's can. The first failure is
/// kept: a read that fails gives zeros, a write that fails is lost, and from then on the graph's
/// contents are not what it wrote. [`Self::sync`] reports that failure, and so does
/// [`crate::Graph::flush`]; a graph whose file failed is to be dropped, not trusted.
///
/// Not crash-safe: writes reach the file as the graph makes them, so a crash in the middle of a
/// change can leave part of it. A graph that must survive crashes is kept on the heap and saved
/// as a snapshot ([`crate::Graph::save`]).
#[derive(Debug)]
pub struct FileMemory {
    file: File,
    pages: u64,
    failure: OnceCell<io::Error>,
}

impl FileMemory {
    /// The memory the file at `path` holds, created empty when there is none: the memory
    /// [`crate::Graph::init`] takes, formatting it when it is empty.
    ///
    /// # Errors
    ///
    /// The errors of opening or creating the file, and [`io::ErrorKind::InvalidData`] when its
    /// length is not whole pages.
    pub fn open(path: impl AsRef<Path>) -> io::Result<Self> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(path)?;
        Self::from_file(file)
    }

    /// The memory `file` holds; it must be open to read and to write.
    ///
    /// # Errors
    ///
    /// The errors of reading the file's length, and [`io::ErrorKind::InvalidData`] when it is
    /// not whole pages.
    pub fn from_file(file: File) -> io::Result<Self> {
        let len = file.metadata()?.len();
        if len % PAGE_SIZE != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "a memory is whole pages of 65536 bytes",
            ));
        }
        Ok(Self {
            file,
            pages: len / PAGE_SIZE,
            failure: OnceCell::new(),
        })
    }

    /// Syncs the file to its device.
    ///
    /// # Errors
    ///
    /// The first read or write that failed since the file was opened, and the errors of syncing.
    pub fn sync(&self) -> io::Result<()> {
        if let Some(failure) = self.failure.get() {
            return Err(io::Error::new(
                failure.kind(),
                alloc::string::ToString::to_string(failure),
            ));
        }
        self.file.sync_all()
    }

    /// The first read or write that failed, if one did: the graph's contents are then not what
    /// it wrote.
    #[must_use]
    pub fn failure(&self) -> Option<&io::Error> {
        self.failure.get()
    }

    /// The file.
    #[must_use]
    pub fn into_file(self) -> File {
        self.file
    }

    /// Keeps `error` if it is the first failure.
    fn fail(&self, error: io::Error) {
        let _first = self.failure.set(error);
    }
}

impl Memory for FileMemory {
    fn size(&self) -> u64 {
        self.pages
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        let previous = self.pages;
        let failed = GrowFailed::new(previous, pages);
        let total = previous.checked_add(pages).ok_or(failed)?;
        let len = total.checked_mul(PAGE_SIZE).ok_or(failed)?;
        self.file.set_len(len).map_err(|_| failed)?;
        self.pages = total;
        Ok(previous)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        if let Err(error) = read_at(&self.file, offset, buf) {
            buf.fill(0);
            self.fail(error);
        }
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        if let Err(error) = write_at(&self.file, offset, buf) {
            self.fail(error);
        }
    }
}

/// Fills `buf` from `file` at `offset`.
#[cfg(unix)]
fn read_at(file: &File, offset: u64, buf: &mut [u8]) -> io::Result<()> {
    std::os::unix::fs::FileExt::read_exact_at(file, buf, offset)
}

/// Writes all of `buf` to `file` at `offset`.
#[cfg(unix)]
fn write_at(file: &File, offset: u64, buf: &[u8]) -> io::Result<()> {
    std::os::unix::fs::FileExt::write_all_at(file, buf, offset)
}

/// Fills `buf` from `file` at `offset`.
#[cfg(windows)]
fn read_at(file: &File, mut offset: u64, mut buf: &mut [u8]) -> io::Result<()> {
    use std::os::windows::fs::FileExt;
    while !buf.is_empty() {
        match file.seek_read(buf, offset) {
            Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
            Ok(n) => {
                buf = buf.get_mut(n..).unwrap_or_default();
                offset = offset.saturating_add(u64::try_from(n).unwrap_or(u64::MAX));
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

/// Writes all of `buf` to `file` at `offset`.
#[cfg(windows)]
fn write_at(file: &File, mut offset: u64, mut buf: &[u8]) -> io::Result<()> {
    use std::os::windows::fs::FileExt;
    while !buf.is_empty() {
        match file.seek_write(buf, offset) {
            Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
            Ok(n) => {
                buf = buf.get(n..).unwrap_or_default();
                offset = offset.saturating_add(u64::try_from(n).unwrap_or(u64::MAX));
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}
