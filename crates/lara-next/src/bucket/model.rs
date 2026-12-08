//! The model of a bucket that the graph is checked against, whatever its tier: the edges it
//! holds, what keeps it right ([`bucket_ok`]), and the graph's bytes it takes beyond its head
//! ([`bucket_set`]).

use super::array::{array_edges, array_ok, extent_set};
use super::hub::{hub_edges_of, hub_held, hub_roomy, hub_set, hub_spot, spot_edge};
use super::{Bucket, Place, Spot, Tier, in_place, sits, sorted};
use crate::edge::{MAX_WIDTH, Width};
use crate::store::{NODE_RECORD, Store};
use vstd::prelude::*;

verus! {

/// The edges a bucket holds, with values of `width`: in order for an inline bucket or an array,
/// leaf by leaf for a hub.
pub(in crate::bucket) open spec fn bucket_edges<M>(store: &Store<M>, b: Bucket, width: Width) -> Seq<(u32, Seq<u8>)> {
    match b.head_of().tier {
        Tier::Inline { .. } => b.edges_of(width),
        Tier::Array { .. } => array_edges(store, b.head_of(), width.size() as int),
        Tier::Hub { .. } => hub_edges_of(store, b.head_of(), width.size() as int),
    }
}

/// The graph's bytes a bucket takes beyond its head: an array's extent, or a hub's pages.
pub(in crate::bucket) open spec fn bucket_set<M>(store: &Store<M>, b: Bucket) -> Set<nat> {
    match b.head_of().tier {
        Tier::Inline { .. } => Set::empty(),
        Tier::Array { .. } => extent_set(b.head_of()),
        Tier::Hub { .. } => hub_set(store, b.head_of()),
    }
}

/// A bucket of node `node` with values of `width` is right: its head sits at its place and fits
/// it, and its edges are where the head says, apart from the head.
pub(in crate::bucket) open spec fn bucket_ok<M>(store: &Store<M>, node: int, b: Bucket, width: Width) -> bool {
    &&& width.size() <= MAX_WIDTH
    &&& sits(store, node, b.place_of())
    &&& b.place_of() matches Place::Record { .. } ==> store.record_bytes(node).len() == NODE_RECORD
    &&& b.head_of().fits(b.place_of().slot_of())
    &&& b.head_of().laid(b.place_of().slot_of(), width)
    &&& match b.head_of().tier {
        Tier::Inline { .. } => sorted(b.edges_of(width)),
        Tier::Array { .. } => array_ok(store, b.head_of(), width.size() as int),
        Tier::Hub { .. } => hub_held(store, b.head_of(), width.size() as int),
    }
    &&& forall|x: nat| #[trigger] bucket_set(store, b).contains(x) ==> !in_place(b.place_of(), x as int)
}

/// A bucket can take an edge more: a hub can count it and has room for a leaf more.
pub(in crate::bucket) open spec fn roomy<M>(store: &Store<M>, b: Bucket) -> bool {
    b.head_of().tier is Hub ==> hub_roomy(store, b.head_of())
}

/// A spot in a bucket: an index below its count, or a hub's leaf edge.
pub(in crate::bucket) open spec fn spot_ok<M>(store: &Store<M>, b: Bucket, spot: Spot, width: Width) -> bool {
    match b.head_of().tier {
        Tier::Hub { .. } => hub_spot(store, b.head_of(), spot),
        _ => spot matches Spot::Index(i) && i < bucket_edges(store, b, width).len(),
    }
}

/// The edge at a spot in a bucket.
pub(in crate::bucket) open spec fn spot_of<M>(store: &Store<M>, b: Bucket, spot: Spot, width: Width) -> (u32, Seq<u8>) {
    match spot {
        Spot::Index(i) => bucket_edges(store, b, width)[i as int],
        Spot::Leaf { .. } => spot_edge(store, spot, width.size() as int),
    }
}

/// The bucket `after` grew from `before` only by bytes the graph did not hold.
pub(in crate::bucket) open spec fn grew<M>(after: &Store<M>, before: &Store<M>, b: Bucket, was: Bucket) -> bool {
    forall|x: nat| #[trigger] bucket_set(after, b).contains(x)
        ==> bucket_set(before, was).contains(x) || !before.owned().contains_key(x)
}

impl Bucket {
    /// The bucket is right, at node `node` with values of `width` ([`bucket_ok`]).
    pub(crate) closed spec fn ok<M>(self, store: &Store<M>, node: int, width: Width) -> bool {
        bucket_ok(store, node, self, width)
    }

    /// The edges the bucket holds, with values of `width` ([`bucket_edges`]).
    pub(crate) closed spec fn edges_in<M>(self, store: &Store<M>, width: Width) -> Seq<(u32, Seq<u8>)> {
        bucket_edges(store, self, width)
    }

    /// The graph's bytes the bucket takes beyond its head ([`bucket_set`]).
    pub(crate) closed spec fn set_in<M>(self, store: &Store<M>) -> Set<nat> {
        bucket_set(store, self)
    }

    /// What [`Self::ok`], [`Self::edges_in`] and [`Self::set_in`] are.
    pub(in crate::bucket) proof fn lemma_model<M>(self, store: &Store<M>, node: int, width: Width)
        ensures
            self.ok(store, node, width) == bucket_ok(store, node, self, width),
            self.edges_in(store, width) == bucket_edges(store, self, width),
            self.set_in(store) == bucket_set(store, self),
    {
    }
}

} // verus!
