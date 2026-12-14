//! Where a graph's bytes live, for those who bring their own: the [`Memory`] trait a backend
//! implements, and the backends this crate has.
//!
//! [`Graph::new`](crate::Graph::new) keeps a graph on the heap and
//! [`Graph::save`](crate::Graph::save) writes it to a file; nothing here is needed for that.
//! [`Graph::new_in`](crate::Graph::new_in), [`Graph::open`](crate::Graph::open) and
//! [`Graph::init`](crate::Graph::init) take any memory: the IC's stable memory with the
//! `ic-stable-structures` feature, a [`FileMemory`] that reads and writes a file in place, or a
//! [`MmapMemory`] that maps one (with the `mmap` feature).

pub use crate::error::GrowFailed;
#[cfg(all(feature = "std", not(verus_keep_ghost)))]
pub use crate::store::memory::Durable;
#[cfg(all(feature = "std", any(unix, windows), not(verus_keep_ghost)))]
pub use crate::store::memory::FileMemory;
#[cfg(all(feature = "mmap", not(verus_keep_ghost)))]
pub use crate::store::memory::MmapMemory;
pub use crate::store::memory::{HeapMemory, Memory, PAGE_SIZE, Prefetch};
