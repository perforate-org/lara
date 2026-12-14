//! A [`HeapMemory`] saved whole to a file or stream and read back: a snapshot.
//!
//! A save writes a temporary file beside the target, syncs it and renames it over the target,
//! so the target holds either the old snapshot or the new one, never part of each.

use super::{HeapMemory, PAGE_SIZE};
use alloc::vec::Vec;
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

impl HeapMemory {
    /// The memory holding `bytes`, if they are whole pages.
    #[must_use]
    pub fn from_bytes(bytes: Vec<u8>) -> Option<Self> {
        let len = u64::try_from(bytes.len()).ok()?;
        (len % PAGE_SIZE == 0).then_some(Self { bytes })
    }

    /// The bytes, whole pages.
    #[must_use]
    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    /// Writes the bytes to `out`.
    ///
    /// # Errors
    ///
    /// The errors of writing to `out`.
    pub(crate) fn write_to(&self, mut out: impl Write) -> io::Result<()> {
        out.write_all(&self.bytes)?;
        out.flush()
    }

    /// The memory whose bytes `input` holds to its end.
    ///
    /// # Errors
    ///
    /// The errors of reading `input`, and [`io::ErrorKind::InvalidData`] when it does not hold
    /// whole pages.
    pub(crate) fn read_from(mut input: impl Read) -> io::Result<Self> {
        let mut bytes = Vec::new();
        input.read_to_end(&mut bytes)?;
        Self::from_bytes(bytes).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "a memory is whole pages of 65536 bytes",
            )
        })
    }

    /// Saves the bytes to the file at `path`, replacing it at once: a crash leaves the old file
    /// or the new one.
    ///
    /// # Errors
    ///
    /// The errors of writing, syncing and renaming the temporary file beside `path`.
    pub(crate) fn save(&self, path: impl AsRef<Path>) -> io::Result<()> {
        let path = path.as_ref();
        let temporary = beside(path);
        let mut file = File::create(&temporary)?;
        self.write_to(&mut file)?;
        file.sync_all()?;
        drop(file);
        fs::rename(&temporary, path)?;
        sync_directory(path)
    }

    /// The memory the file at `path` holds, as [`Self::save`] wrote it.
    ///
    /// # Errors
    ///
    /// As [`Self::read_from`], and the errors of opening the file.
    pub(crate) fn load(path: impl AsRef<Path>) -> io::Result<Self> {
        Self::read_from(File::open(path)?)
    }
}

/// The temporary file a save of `path` writes first: its name and `.tmp`.
fn beside(path: &Path) -> PathBuf {
    let mut name = OsString::from(path.as_os_str());
    name.push(".tmp");
    PathBuf::from(name)
}

/// Makes the rename of `path` durable by syncing its directory, where the system allows that.
#[cfg(unix)]
fn sync_directory(path: &Path) -> io::Result<()> {
    match path.parent() {
        Some(directory) if !directory.as_os_str().is_empty() => File::open(directory)?.sync_all(),
        _ => File::open(".")?.sync_all(),
    }
}

/// Makes the rename of `path` durable: the system syncs a directory with its files.
#[cfg(not(unix))]
#[expect(clippy::unnecessary_wraps, reason = "the same signature as on Unix")]
fn sync_directory(_: &Path) -> io::Result<()> {
    Ok(())
}
