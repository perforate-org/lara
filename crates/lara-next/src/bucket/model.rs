//! The model of a bucket that the graph is checked against, whatever its tier: the edges it
//! holds, what keeps it right ([`bucket_ok`]), and the graph's bytes it takes beyond its head
//! ([`bucket_set`]).

use super::array::{array_edges, array_ok, extent_set};
use super::hub::{hub_edges_of, hub_held, hub_roomy, hub_set, hub_spot, spot_edge};
use super::{
    Bucket, Place, Spot, Tier, changed, in_place, kept_but, lemma_changed, records_kept, saved,
    sits, sorted,
};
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

/// What inserting `edge` into bucket `bs.1` of node `node`, making it `bs.0`, leaves: the head where
/// it was, of its key; the bucket right; the store changed only in the bytes either took, grown
/// only by bytes the graph did not hold; and the edge added.
pub(in crate::bucket) open spec fn took_edge<M>(
    after: &Store<M>,
    before: &Store<M>,
    node: int,
    bs: (Bucket, Bucket),
    width: Width,
    edge: (u32, Seq<u8>),
) -> bool {
    &&& bs.0.place_of() == bs.1.place_of()
    &&& bs.0.head_of().spec_key() == bs.1.head_of().spec_key()
    &&& bucket_ok(after, node, bs.0, width)
    &&& changed(after, before, node, bs.0, bucket_set(before, bs.1) + bucket_set(after, bs.0))
    &&& grew(after, before, bs.0, bs.1)
    &&& bucket_edges(after, bs.0, width).to_multiset() == bucket_edges(before, bs.1, width).to_multiset().insert(edge)
}

/// A store changed only in `r` is changed only in any set holding `r`.
pub(in crate::bucket) proof fn lemma_changed_in<M>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, r: Set<nat>, wider: Set<nat>)
    requires
        changed(after, before, node, b, r),
        r.subset_of(wider),
    ensures
        changed(after, before, node, b, wider),
{
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) implies wider.contains(a) by {
        assert(r.contains(a));
    }
}

/// A store changed in `rs.1` since `mid`, which changed only in `rs.0` since `before` and kept the
/// node records, changed only in both since `before`.
pub(in crate::bucket) proof fn lemma_changed_then<M>(
    after: &Store<M>,
    mid: &Store<M>,
    before: &Store<M>,
    node: int,
    b: Bucket,
    rs: (Set<nat>, Set<nat>),
)
    requires
        changed(after, mid, node, b, rs.1),
        mid.id() == before.id(),
        records_kept(mid, before),
        kept_but(mid, before, rs.0, b.place_of()),
    ensures
        changed(after, before, node, b, rs.0 + rs.1),
{
    let r = rs.0 + rs.1;
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !r.contains(a) && !in_place(b.place_of(), a as int)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(mid.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) implies r.contains(a) by {
        if mid.owned().contains_key(a) {
            assert(rs.0.contains(a));
        } else {
            assert(rs.1.contains(a));
        }
    }
}

/// A head that sat at its place still does once the store changed only around it.
pub(in crate::bucket) proof fn lemma_changed_sits<M>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, r: Set<nat>)
    requires
        changed(after, before, node, b, r),
        sits(before, node, b.place_of()),
        b.place_of() matches Place::Record { .. } ==> before.record_bytes(node).len() == NODE_RECORD,
    ensures
        sits(after, node, b.place_of()),
        b.place_of() matches Place::Record { .. } ==> after.record_bytes(node).len() == NODE_RECORD,
{
}

/// A head saved over its place leaves the store changed only around it, in any set.
pub(in crate::bucket) proof fn lemma_saved_in<M>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, r: Set<nat>)
    requires
        saved(after, before, node, b),
        sits(before, node, b.place_of()),
        b.place_of() matches Place::Record { .. } ==> before.record_bytes(node).len() == NODE_RECORD,
    ensures
        changed(after, before, node, b, r),
        sits(after, node, b.place_of()),
        b.place_of() matches Place::Record { .. } ==> after.record_bytes(node).len() == NODE_RECORD,
{
    lemma_changed(after, before, before, node, b, r);
    lemma_changed_sits(after, before, node, b, r);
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

    /// The bucket can take an edge more ([`roomy`]).
    pub(crate) closed spec fn roomy_in<M>(self, store: &Store<M>) -> bool {
        roomy(store, self)
    }

    /// Inserting `edge` into `was` made the bucket, as [`took_edge`] says.
    pub(crate) closed spec fn took<M>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width, edge: (u32, Seq<u8>)) -> bool {
        took_edge(after, before, node, (self, was), width, edge)
    }

    /// What [`Self::ok`], [`Self::edges_in`], [`Self::set_in`] and [`Self::roomy_in`] are.
    pub(in crate::bucket) proof fn lemma_model<M>(self, store: &Store<M>, node: int, width: Width)
        ensures
            self.ok(store, node, width) == bucket_ok(store, node, self, width),
            self.edges_in(store, width) == bucket_edges(store, self, width),
            self.set_in(store) == bucket_set(store, self),
            self.roomy_in(store) == roomy(store, self),
    {
    }

    /// What [`Self::took`] is.
    pub(in crate::bucket) proof fn lemma_took<M>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width, edge: (u32, Seq<u8>))
        ensures
            self.took(after, before, node, was, width, edge) == took_edge(after, before, node, (self, was), width, edge),
    {
    }
}

} // verus!
