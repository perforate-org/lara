//! The next LARA: a labeled multigraph store on paged memory whose buckets stay sorted by target.
//!
//! Built beside `lara-graph` to replace it once it measures as well or better on every canbench
//! scene (the design: <https://claude.ai/artifact/3NY1A3NfXuE1WbwrquZJ2C>). This first stage is
//! the store: one memory, its pages and slab extents, and the node table.

#![no_std]
// Verus reads loop invariants from attributes on loops (`just verus-next`).
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

extern crate alloc;

// vstd is used only under Verus (`verus_keep_ghost`); a plain build with the feature links it
// unused.
#[cfg(feature = "verus")]
use vstd as _;

mod bucket;
mod edge;
mod error;
mod graph;
mod labels;
mod le;
mod record;
mod store;

pub use edge::{Direction, LABELS, Label, MAX_WIDTH, NodeId, Width};
pub use error::{Error, OpenError};
pub use graph::Graph;
pub use lara_graph::{Memory, VecMemory};
