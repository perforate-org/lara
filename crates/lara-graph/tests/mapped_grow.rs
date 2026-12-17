//! A mapped memory whose grow cannot map the file at its new length: the grow fails and the
//! memory stays as it was, or, when not even its old length maps again, says so and refuses to
//! flush. Its own test binary, with one test, since it caps the whole process's address space.
#![cfg(all(target_os = "linux", feature = "mmap"))]
#![expect(
    clippy::unwrap_used,
    reason = "a test stops at the first thing it did not expect"
)]

use lara_graph::memory::{Durable, Memory, MmapMemory, PAGE_SIZE};

/// The process's address space in bytes, as the system counts it.
fn address_space() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let line = status.lines().find(|l| l.starts_with("VmSize:")).unwrap();
    let kib: u64 = line.split_whitespace().nth(1).unwrap().parse().unwrap();
    kib * 1024
}

/// Runs `f` with the address space capped at `room` bytes past what the process has now (before
/// it, when `room` is negative).
#[expect(
    unsafe_code,
    reason = "getrlimit and setrlimit on the process's own limit"
)]
fn capped<T>(room: i64, f: impl FnOnce() -> T) -> T {
    let mut old = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    // SAFETY: `old` is a valid rlimit to write to.
    assert_eq!(unsafe { libc::getrlimit(libc::RLIMIT_AS, &raw mut old) }, 0);
    let cap = libc::rlimit {
        rlim_cur: address_space().saturating_add_signed(room),
        rlim_max: old.rlim_max,
    };
    // SAFETY: lowers the soft limit only, within the hard one.
    assert_eq!(
        unsafe { libc::setrlimit(libc::RLIMIT_AS, &raw const cap) },
        0
    );
    let out = f();
    // SAFETY: restores the limit read above.
    assert_eq!(
        unsafe { libc::setrlimit(libc::RLIMIT_AS, &raw const old) },
        0
    );
    out
}

/// A memory mapping a new file of the test's own, named by `name`.
fn fresh(name: &str) -> (MmapMemory, std::path::PathBuf) {
    let path = std::env::temp_dir().join(format!("lara-mapped-{name}-{}.file", std::process::id()));
    let _ = std::fs::remove_file(&path);
    // SAFETY: nothing else opens the test's file.
    #[expect(unsafe_code, reason = "the test's file is its own")]
    let memory = unsafe { MmapMemory::open(&path) }.unwrap();
    (memory, path)
}

#[test]
fn grows_the_system_cannot_map() {
    a_grow_the_system_cannot_map_fails_and_keeps_the_memory();
    a_memory_that_cannot_map_again_says_so();
}

fn a_grow_the_system_cannot_map_fails_and_keeps_the_memory() {
    let (mut memory, path) = fresh("grow");
    memory.grow(1).unwrap();
    memory.write(8, &[7; 8]);
    // 4 GiB: the file grows (sparse), but the mapping does not fit under the cap.
    let refused = capped(256 << 20, || memory.grow((4 << 30) / PAGE_SIZE));
    assert!(refused.is_err());
    assert_eq!(memory.size(), 1);
    assert_eq!(std::fs::metadata(&path).unwrap().len(), PAGE_SIZE);
    let mut read = [0; 8];
    memory.read(8, &mut read);
    assert_eq!(read, [7; 8]);
    assert!(memory.failure().is_none());
    memory.flush().unwrap();
    memory.grow(1).unwrap();
    assert_eq!(memory.size(), 2);
    drop(memory);
    std::fs::remove_file(&path).unwrap();
}

/// 64 MiB mapped, and the cap set 32 MiB below what the process holds: the grow unmaps them, then
/// can map neither the new length nor the old one.
fn a_memory_that_cannot_map_again_says_so() {
    let (mut memory, path) = fresh("remap");
    let pages = (64 << 20) / PAGE_SIZE;
    memory.grow(pages).unwrap();
    memory.write(8, &[7; 8]);
    assert_eq!(memory.slice(8, 8), Some([7; 8].as_slice()));
    let refused = capped(-(32 << 20), || memory.grow((4 << 30) / PAGE_SIZE));
    assert!(refused.is_err());
    assert!(memory.failure().is_some());
    assert!(memory.flush().is_err());
    drop(memory);
    std::fs::remove_file(&path).unwrap();
}
