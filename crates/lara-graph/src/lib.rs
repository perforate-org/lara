//! A formally verified, compact labeled multigraph on any paged memory, with fast scans and
//! bounded-cost updates.
//!
//! A graph lives in a [`memory::Memory`]. [`Graph::new`] puts it on the heap, in a
//! [`memory::HeapMemory`]; [`Graph::new_in`] and [`Graph::open`] take any other memory, such as
//! the IC's stable memory with the `ic-stable-structures` feature.
//!
//! The crate root holds the graph as most callers use it: nodes, edges given as `(a, b, label)`
//! the way `petgraph` gives them, and values of a type ([`EdgeLabel`]). Two modules hold the
//! rest: [`memory`], for those who keep a graph in a memory of their own, and [`low_level`], for
//! values as bytes, the fast paths that reuse buffers or take closures, and deleting a node in
//! steps.
//!
//! With the `std` feature, on by default, a graph on the heap is kept in a file as a snapshot:
//! `Graph::save` replaces the file whole, so a crash leaves the old snapshot or the new one, and
//! `Graph::load` reads it back. A `FileMemory` instead reads and writes a file in place
//! (`Graph::open_file`, `Graph::flush`): no load or save, but not crash-safe.
//!
//! # Features
//!
//! The crate depends on no other crate, with the default features and with
//! `default-features = false` (`no_std` + `alloc`). Only an optional feature pulls one in:
//!
//! - `std` (default): snapshots in a file (`Graph::save`, `Graph::load`) and `FileMemory`;
//! - `mmap`: `MmapMemory`, a memory that maps a file, through [memmap2](https://crates.io/crates/memmap2);
//! - `petgraph`: a label's edges as a [petgraph](https://crates.io/crates/petgraph) graph, for [petgraph](https://crates.io/crates/petgraph)'s algorithms;
//! - `ic-stable-structures`: every [ic-stable-structures](https://crates.io/crates/ic-stable-structures) memory is a [`memory::Memory`];
//! - `verus`: for the proofs only (`just verus`), through a pinned [`vstd`](https://crates.io/crates/vstd).

#![no_std]
// Verus reads loop invariants from attributes on loops (`just verus`).
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![cfg_attr(verus_keep_ghost, feature(sized_hierarchy))]

extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

// The README's examples run as doctests, so that it says what the code does.
#[cfg(doctest)]
#[doc = include_str!("../../../README.md")]
struct ReadmeDoctests;

// vstd is used only under Verus (`verus_keep_ghost`); a plain build with the feature links it
// unused.
#[cfg(feature = "verus")]
use vstd as _;

/// A ghost or tracked field's value in the build that erases proofs: Verus compiles a crate twice,
/// verifying with `verus_keep_ghost_body` and then building without it, and a constructor's
/// `proof_with!` fields are dropped from the second build.
#[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
macro_rules! erased {
    (Tracked) => {
        vstd::prelude::Tracked::assume_new_fallback(|| unreachable!())
    };
    (Ghost) => {
        vstd::prelude::Ghost::assume_new_fallback(|| unreachable!())
    };
}

/// A newtype over a `u16` number: `new` and `id`, and for the proofs the closed `number`.
///
/// `$hide`, if given, goes on the type and its methods: an attribute for a type that the crate
/// exports only to the proofs.
macro_rules! numbered {
    ($(#[$doc:meta])* $name:ident, $what:literal $(, #[$hide:meta])?) => {
        $(#[$doc])*
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        $(#[$hide])?
        pub struct $name(u16);

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl $name {
            #[doc = concat!("The ", $what, " numbered `id`.")]
            $(#[$hide])?
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures
                    r.number() == id,
            ))]
            #[must_use]
            pub const fn new(id: u16) -> Self {
                Self(id)
            }

            #[doc = concat!("The ", $what, "'s number.")]
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures
                    r == self.number(),
            ))]
            #[must_use]
            $(#[$hide])?
            pub const fn id(self) -> u16 {
                self.0
            }
        }

        #[cfg(verus_keep_ghost)]
        verus! {

        impl $name {
            #[doc = concat!("The ", $what, "'s number.")]
            pub closed spec fn number(self) -> u16 {
                self.0
            }
        }

        } // verus!
    };
}

/// Specifies a walk over neighbours by its `ahead()`: it yields exactly those
/// nodes, in order, then stops.
#[cfg(verus_keep_ghost)]
macro_rules! walks_ahead {
    ($walk:ty $(, $lt:lifetime)? $(, $param:ident: $bound:path)?) => {
        verus! {
            impl<$($lt)? $(, $param: $bound)?> vstd::std_specs::iter::IteratorSpecImpl for $walk {
                open spec fn obeys_prophetic_iter_laws(&self) -> bool {
                    true
                }

                /// The nodes not yet walked.
                open spec fn remaining(&self) -> Seq<NodeId> {
                    self.ahead()
                }

                open spec fn will_return_none(&self) -> bool {
                    true
                }

                /// The nodes not yet walked.
                open spec fn decrease(&self) -> Option<nat> {
                    Some(self.ahead().len())
                }

                open spec fn peek(&self, index: int) -> Option<NodeId> {
                    None
                }
            }
        }
    };
}

mod bucket;
mod edge;
mod error;
mod graph;
mod labels;
pub mod memory {
    //! Where a graph's bytes live, for those who bring their own: the [`Memory`] trait a backend
    //! implements, and the backends this crate has.
    //!
    //! [`Graph::new`](crate::Graph::new) keeps a graph on the heap and
    //! [`Graph::save`](crate::Graph::save) writes it to a file; nothing here is needed for that.
    //! [`Graph::new_in`](crate::Graph::new_in), [`Graph::open`](crate::Graph::open) and
    //! [`Graph::init`](crate::Graph::init) take any memory: the IC's stable memory with the
    //! `ic-stable-structures` feature, a [`FileMemory`] that reads and writes a file in place, or a
    //! [`MmapMemory`] that maps one (with the `mmap` feature), or a [`CowMemory`] over bytes held
    //! elsewhere, which opens a graph without copying them.

    pub use crate::error::GrowFailed;
    #[cfg(not(verus_keep_ghost))]
    pub use crate::store::memory::CowMemory;
    #[cfg(all(feature = "std", not(verus_keep_ghost)))]
    pub use crate::store::memory::Durable;
    #[cfg(all(feature = "std", any(unix, windows), not(verus_keep_ghost)))]
    pub use crate::store::memory::FileMemory;
    #[cfg(all(feature = "mmap", not(verus_keep_ghost)))]
    pub use crate::store::memory::MmapMemory;
    pub use crate::store::memory::{HeapMemory, Memory, PAGE_SIZE, Prefetch, prefetch_in};
}
pub mod neighbors;
mod node;
mod record;
mod store;

pub use bucket::read::lend::Adjacent;
/// The specifications of the graph's reads.
#[cfg(verus_keep_ghost)]
pub use bucket::{kept, numbers, ordered, rising_from, targets};
pub use edge::{Direction, MAX_WIDTH, NodeId, ValueKind};
/// The edge types the proofs name; callers reach them through [`low_level`] and [`EdgeLabel`].
#[cfg(verus_keep_ghost)]
pub use edge::{Edge, Label, Width};
/// The memory error the proofs name; callers reach it through [`memory`].
#[cfg(verus_keep_ghost)]
pub use error::GrowFailed;
#[cfg(feature = "std")]
pub use error::LoadError;
pub use error::{BatchError, Error, OpenError};
pub use graph::Edges;
pub use graph::Graph;
/// The edges of a label, for the proofs; callers reach them through [`low_level`].
#[cfg(verus_keep_ghost)]
pub use graph::LabelEdges;
/// The specification of common neighbours.
#[cfg(verus_keep_ghost)]
pub use graph::ascending;
#[cfg(verus_keep_ghost)]
pub use graph::labels_of;
pub use graph::low_level;
#[cfg(feature = "petgraph")]
pub use graph::petgraph;
/// The specification of reading edges by a range of the other end.
#[cfg(verus_keep_ghost)]
pub use graph::within;
pub use graph::{EdgeLabel, Property, Value};
/// What a graph saves of itself to be opened again, for the proofs.
#[cfg(verus_keep_ghost)]
pub use graph::{Kept, between, none_at, shrunk_at, unjoined, without};
/// The specification of removing edges by the values they carry.
#[cfg(verus_keep_ghost)]
pub use graph::{all_wide, left_of, unjoined_carrying, values_in, without_carrying};
/// The specification of counting edges.
#[cfg(verus_keep_ghost)]
pub use graph::{looped, loops, pairs};
pub use neighbors::Neighbors;
/// The column types the proofs name; callers name [`Property`].
#[cfg(verus_keep_ghost)]
pub use node::columns::{Column, MAX_COLUMN_WIDTH};
pub use node::label::NodeLabel;
/// The specifications of a node's labels.
#[cfg(verus_keep_ghost)]
pub use node::label::{label_numbers, rising};
/// The specification of visiting a label's nodes.
#[cfg(verus_keep_ghost)]
pub use node::postings::visited;
/// The node states the proofs name; callers reach them through [`low_level`].
#[cfg(verus_keep_ghost)]
pub use node::{NodeState, Progress};
/// The memories the proofs name; callers reach them through [`memory`].
#[cfg(verus_keep_ghost)]
pub use store::memory::{HeapMemory, Memory, PAGE_SIZE, Prefetch};
