//! A memory that is a file: every read and write goes to the file, in place.
//!
//! Writes reach the file as the graph makes them, so a crash in the middle of a change can leave
//! the file holding part of it: a file memory is not crash-safe. A graph that must survive
//! crashes is kept on the heap and saved as a snapshot ([`super::HeapMemory::save`]).

use super::{Durable, Memory, PAGE_SIZE};
use crate::error::GrowFailed;
use core::cell::OnceCell;
use std::fs::{File, OpenOptions};
use std::io;
use std::path::Path;

/// A memory that is a file, read and written in place.
///
/// The [`Memory`] trait's reads and writes cannot fail, but a file's can. The first failure is
/// kept: a read that fails gives zeros, a write that fails is lost, and from then on the graph's
/// contents are not what it wrote. [`Durable::flush`] reports that failure, and so does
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
        Self::from_file(opened(path)?)
    }

    /// The memory `file` holds; it must be open to read and to write.
    ///
    /// # Errors
    ///
    /// The errors of reading the file's length, and [`io::ErrorKind::InvalidData`] when it is
    /// not whole pages.
    pub fn from_file(file: File) -> io::Result<Self> {
        Ok(Self {
            pages: pages_of(&file)?,
            file,
            failure: OnceCell::new(),
        })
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

impl Durable for FileMemory {
    fn flush(&self) -> io::Result<()> {
        if let Some(failure) = self.failure.get() {
            return Err(copied(failure));
        }
        self.file.sync_all()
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

/// The file at `path`, open to read and write, created empty when there is none.
pub(super) fn opened(path: impl AsRef<Path>) -> io::Result<File> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)
}

/// How many pages `file` holds.
///
/// # Errors
///
/// The errors of reading its length, and [`io::ErrorKind::InvalidData`] when it is not whole
/// pages.
pub(super) fn pages_of(file: &File) -> io::Result<u64> {
    let len = file.metadata()?.len();
    if len % PAGE_SIZE == 0 {
        Ok(len / PAGE_SIZE)
    } else {
        Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "a memory is whole pages of 65536 bytes",
        ))
    }
}

/// An error like `error`, of its kind and message.
pub(super) fn copied(error: &io::Error) -> io::Error {
    io::Error::new(error.kind(), alloc::string::ToString::to_string(error))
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
fn read_at(file: &File, offset: u64, buf: &mut [u8]) -> io::Result<()> {
    use std::os::windows::fs::FileExt;
    let len = buf.len();
    in_parts(len, offset, io::ErrorKind::UnexpectedEof, |done, at| {
        file.seek_read(buf.get_mut(done..).unwrap_or_default(), at)
    })
}

/// Writes all of `buf` to `file` at `offset`.
#[cfg(windows)]
fn write_at(file: &File, offset: u64, buf: &[u8]) -> io::Result<()> {
    use std::os::windows::fs::FileExt;
    in_parts(buf.len(), offset, io::ErrorKind::WriteZero, |done, at| {
        file.seek_write(buf.get(done..).unwrap_or_default(), at)
    })
}

/// Moves `len` bytes from `offset` on by calling `part(done, at)` until it has moved them all:
/// `part` moves some of the bytes after the first `done`, at `at` in the file, and says how many.
/// A part of none is `short`. Tested where it is not used, since only Windows has no call that
/// moves all the bytes at once.
#[cfg(any(windows, test))]
fn in_parts(
    len: usize,
    offset: u64,
    short: io::ErrorKind,
    mut part: impl FnMut(usize, u64) -> io::Result<usize>,
) -> io::Result<()> {
    let mut done = 0;
    // Bound: argument: the length to read or write, by a byte at least each step.
    while done < len {
        let at = offset.saturating_add(u64::try_from(done).unwrap_or(u64::MAX));
        match part(done, at) {
            Ok(0) => return Err(short.into()),
            Ok(n) => done = done.saturating_add(n),
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Moves `len` bytes in parts of at most `most`, the first interrupted, and says where each
    /// part started.
    fn moved(len: usize, most: usize) -> (io::Result<()>, alloc::vec::Vec<(usize, u64)>) {
        let mut parts = alloc::vec::Vec::new();
        let mut interrupted = false;
        let result = in_parts(len, 100, io::ErrorKind::WriteZero, |done, at| {
            if !interrupted {
                interrupted = true;
                return Err(io::ErrorKind::Interrupted.into());
            }
            parts.push((done, at));
            Ok(most.min(len - done))
        });
        (result, parts)
    }

    #[test]
    fn bytes_move_in_parts_until_all_have() {
        let (result, parts) = moved(10, 4);
        assert!(result.is_ok());
        assert_eq!(parts, [(0, 100), (4, 104), (8, 108)]);
        let (result, parts) = moved(0, 4);
        assert!(result.is_ok() && parts.is_empty());
    }

    #[test]
    fn a_part_of_none_or_an_error_stops_the_move() {
        let (result, parts) = moved(10, 0);
        assert_eq!(result.map_err(|e| e.kind()), Err(io::ErrorKind::WriteZero));
        assert_eq!(parts, [(0, 100)]);
        // Refused once, then taken whole if asked again: the move stops at the refusal.
        let mut asked = 0;
        let failed = in_parts(10, 0, io::ErrorKind::WriteZero, |_, _| {
            asked += 1;
            if asked == 1 {
                Err(io::ErrorKind::PermissionDenied.into())
            } else {
                Ok(10)
            }
        });
        assert_eq!(
            failed.map_err(|e| e.kind()),
            Err(io::ErrorKind::PermissionDenied)
        );
    }
}
