//! A [`HeapMemory`] saved whole to a file or stream and read back: a snapshot.
//!
//! A save writes a temporary file of its own beside the target, syncs it and renames it over the
//! target, so the target holds either the old snapshot or the new one, never part of each, even
//! when two saves of one target run at once. A target that is a symbolic link is saved where the
//! link points, and the link is kept.

use super::{HeapMemory, PAGE_SIZE};
use alloc::format;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering};
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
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
    /// or the new one. A save that fails removes its temporary file.
    ///
    /// # Errors
    ///
    /// The errors of resolving `path` when it is a symbolic link, and of creating, writing,
    /// syncing and renaming the temporary file beside it.
    pub(crate) fn save(&self, path: impl AsRef<Path>) -> io::Result<()> {
        let path = target(path.as_ref())?;
        let temporary = beside(&path);
        let written = self
            .write_new(&temporary)
            .and_then(|()| fs::rename(&temporary, &path));
        if let Err(error) = written {
            let _removed = fs::remove_file(&temporary);
            return Err(error);
        }
        sync_directory(&path)
    }

    /// Writes the bytes to a new file at `path` and syncs it.
    fn write_new(&self, path: &Path) -> io::Result<()> {
        let mut file = OpenOptions::new().write(true).create_new(true).open(path)?;
        self.write_to(&mut file)?;
        file.sync_all()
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

/// The file a save of `path` replaces: where `path` points, through symbolic links, even when
/// what the last one names does not exist yet.
fn target(path: &Path) -> io::Result<PathBuf> {
    /// Links followed before a save gives up, as the system's own limit on Linux.
    const LINKS: usize = 40;
    let mut path = path.to_path_buf();
    // Bound: constant: `LINKS` links.
    for _ in 0..LINKS {
        match fs::symlink_metadata(&path) {
            Ok(meta) if meta.file_type().is_symlink() => {
                let to = fs::read_link(&path)?;
                path = match path.parent() {
                    Some(directory) => directory.join(to),
                    None => to,
                };
            }
            _ => return Ok(path),
        }
    }
    Err(io::Error::other("too many levels of symbolic links"))
}

/// The temporary file a save of `path` writes first: its name, the process's id, a number no
/// other save of this process takes, and `.tmp`.
fn beside(path: &Path) -> PathBuf {
    static SAVES: AtomicU64 = AtomicU64::new(0);
    let save = SAVES.fetch_add(1, Ordering::Relaxed);
    let mut name = OsString::from(path.as_os_str());
    name.push(format!(".{}.{save}.tmp", std::process::id()));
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

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// A file named without a directory is in the current one; a missing directory is an error.
    #[test]
    fn the_directory_synced_is_the_file_s_own() {
        assert!(sync_directory(Path::new("graph.lara")).is_ok());
        assert!(sync_directory(Path::new("/")).is_ok());
        assert!(sync_directory(&std::env::temp_dir().join("graph.lara")).is_ok());
        let missing = std::env::temp_dir().join(format!("lara-missing-{}", std::process::id()));
        assert!(sync_directory(&missing.join("graph.lara")).is_err());
    }
}
