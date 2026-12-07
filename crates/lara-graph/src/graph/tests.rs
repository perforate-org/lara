use super::*;
use crate::bucket::LabelBucketKey;
use crate::bucket::descriptor::{Descriptor, PACKED_SLOTS, PAGE_SLOTS, Paged, Slot};
use crate::bucket::paged;
use crate::bucket::slots;
use crate::bucket::target_index;
use crate::bucket::values;
use crate::bucket::{Index, LabelBucket};
use crate::error::{BatchError, InitError};
use crate::graph::memories::Memories;
use crate::id::{
    Adjacency, Direction, EdgeLabel, EdgeRef, Halves, NodeId, NodeLabel, NodeState, Position,
    ValueVersion, Width,
};
use crate::input::{Cursor, Order, Placement};
use crate::input::{Edge, EdgeValue};
use crate::node::label_bucket_list;
use crate::node::layout::{Compact, Inline};
use crate::outcome::{BucketFill, Progress, Removal, RemovedEdge};
use crate::store::memory::{Memory, PAGE_SIZE, VecMemory};
use crate::store::page_store::{ByteClass, Extent, Pages};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::num::NonZeroU32;
use core::ops::ControlFlow;

/// The record layout the graph tests run under: the default, [`Inline`](crate::Inline);
/// `--cfg lara_compact` runs them all with every label bucket listed in the page store.
#[cfg(lara_compact)]
type TestLayout = Compact;
#[cfg(not(lara_compact))]
type TestLayout = Inline;

/// The graph the tests make.
type TestGraph = Graph<VecMemory, TestLayout>;

/// The backing memories of a test graph; graphs borrow them so they can be reopened.
#[derive(Default)]
struct Backing {
    memories: [VecMemory; 4],
}

impl Backing {
    fn memories(&self) -> Memories<VecMemory> {
        Memories::from_fn(|role| self.memories[usize::from(role.index())].clone())
    }

    fn create(&self, n: u32) -> TestGraph {
        self.create_as(n)
    }

    fn create_as<L: Layout>(&self, n: u32) -> Graph<VecMemory, L> {
        let mut g = Graph::format(self.memories());
        for _ in 0..n {
            g.add_node(&[]).unwrap();
        }
        g
    }

    fn open(&self) -> TestGraph {
        self.open_as()
    }

    fn open_as<L: Layout>(&self) -> Graph<VecMemory, L> {
        Graph::load(self.memories())
    }
}

/// `edges`, each placed by `placement`.
fn placed<'a>(edges: &[Edge<'a>], placement: Placement) -> Vec<Edge<'a>> {
    edges.iter().map(|e| e.placement(placement)).collect()
}

/// `half`'s edge value, `None` when it is not live: [`Graph::edge_value`] into a fresh buffer.
fn value_of<M: Memory, L: Layout>(
    g: &Graph<M, L>,
    half: EdgeRef,
) -> Result<Option<Vec<u8>>, Error> {
    let mut value = Vec::new();
    Ok(g.edge_value(half, &mut value)?.then_some(value))
}

fn v(i: u32) -> NodeId {
    NodeId::new(i)
}

fn l(i: u16) -> EdgeLabel {
    EdgeLabel::new(i)
}

fn nl(i: u16) -> NodeLabel {
    NodeLabel::new(i)
}

fn p(i: u32) -> Position {
    Position::new(i)
}

/// The live edges of `x`'s `(label, direction)` bucket as `(position, target)`.
fn edges_on<M: Memory, L: Layout>(
    g: &Graph<M, L>,
    x: NodeId,
    label: EdgeLabel,
    direction: Direction,
) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    g.neighbors(x, Adjacency::new(label, direction), &mut out)
        .unwrap();
    out.into_iter()
        .map(|e| (e.position().index(), e.node().index()))
        .collect()
}

/// The live out-edges of `x` under `label`.
fn edges<M: Memory, L: Layout>(g: &Graph<M, L>, x: NodeId, label: EdgeLabel) -> Vec<(u32, u32)> {
    edges_on(g, x, label, Direction::Outgoing)
}

fn out_ref(x: NodeId, label: EdgeLabel, at: Position) -> EdgeRef {
    EdgeRef::new(x, label.outgoing(), at)
}

/// Inserts `from -[label]-> to` and returns the out half's position.
fn insert<M: Memory, L: Layout>(
    g: &mut Graph<M, L>,
    from: NodeId,
    label: EdgeLabel,
    to: NodeId,
) -> Position {
    g.add_edge(Edge::directed(from, label, to))
        .unwrap()
        .canonical()
        .position()
}

/// The halves a removal reports, if it removed an edge.
fn removed(removal: Result<Removal, Error>) -> Option<Halves> {
    match removal {
        Ok(Removal::Removed(edge)) => Some(edge.halves()),
        Ok(Removal::Absent) | Err(_) => None,
    }
}

/// Removes the directed edge whose out half is at `at`; returns its target if it was live.
fn remove<M: Memory, L: Layout>(
    g: &mut Graph<M, L>,
    from: NodeId,
    label: EdgeLabel,
    at: Position,
) -> Option<u32> {
    match g.remove_edge(out_ref(from, label, at)).unwrap() {
        Removal::Removed(r) => Some(r.halves().other().node().index()),
        Removal::Absent => None,
    }
}

fn out_bucket<M: Memory, L: Layout>(
    g: &Graph<M, L>,
    x: NodeId,
    label: EdgeLabel,
) -> Option<Descriptor> {
    g.bucket(
        x,
        LabelBucketKey {
            label,
            direction: Direction::Outgoing,
        },
    )
    .unwrap()
}

mod attributes;
mod batch_writes;
mod bucket_forms;
mod compaction;
mod detach;
mod edges;
mod index_pages;
mod inline_record;
mod invariants;
mod lifecycle;
mod model;
mod proxies;
mod reads;

use invariants::check;
