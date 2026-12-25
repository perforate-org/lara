//! The model of a bucket that the graph is checked against, whatever its tier: the edges it
//! holds, what keeps it right ([`bucket_ok`]), and the graph's bytes it takes beyond its head
//! ([`bucket_set`]).

use super::array::{array_edges, array_ok, extent_set, lemma_array_few, lemma_array_frame};
use super::head::FULL;
use super::hub::{
    hub_edges_of, hub_held, hub_roomy, hub_set, hub_spot, leads_to, lemma_hub_few, lemma_hub_frame,
    lemma_hub_owned, lemma_hub_wide, lemma_spot_in, lemma_spot_kept, lemma_spot_run, spot_edge,
    spot_run,
};
use super::{
    Bucket, Held, Place, Slot, Spot, Tier, changed, in_place, kept_but, lemma_changed,
    records_kept, saved, sits, sorted,
};
use crate::edge::{MAX_WIDTH, Width};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{NODE_RECORD, Store, bytes_of};
use vstd::prelude::*;

verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

/// The edges a bucket holds, with values of `width`: in order for an inline bucket or an array,
/// leaf by leaf for a hub.
pub(in crate::bucket) open spec fn bucket_edges<M: Memory>(store: &Store<M>, b: Bucket, width: Width) -> Seq<(u32, Seq<u8>)> {
    match b.head_of().tier {
        Tier::Inline { .. } => b.edges_of(width),
        Tier::Array { .. } => array_edges(store, b.head_of(), width.size() as int),
        Tier::Hub { .. } => hub_edges_of(store, b.head_of(), width.size() as int),
    }
}

/// The graph's bytes a bucket takes beyond its head: an array's extent, or a hub's pages.
pub(in crate::bucket) open spec fn bucket_set<M: Memory>(store: &Store<M>, b: Bucket) -> Set<nat> {
    match b.head_of().tier {
        Tier::Inline { .. } => Set::empty(),
        Tier::Array { .. } => extent_set(b.head_of()),
        Tier::Hub { .. } => hub_set(store, b.head_of()),
    }
}

/// A bucket of node `node` with values of `width` is right: its head sits at its place and fits
/// it, and its edges are where the head says, apart from the head.
pub(in crate::bucket) open spec fn bucket_ok<M: Memory>(store: &Store<M>, node: int, b: Bucket, width: Width) -> bool {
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
pub(in crate::bucket) open spec fn roomy<M: Memory>(store: &Store<M>, b: Bucket) -> bool {
    b.head_of().tier is Hub ==> hub_roomy(store, b.head_of())
}

/// A spot in a bucket: an index below its count, or a hub's leaf edge.
pub(in crate::bucket) open spec fn spot_ok<M: Memory>(store: &Store<M>, b: Bucket, spot: Spot, width: Width) -> bool {
    match b.head_of().tier {
        Tier::Hub { .. } => hub_spot(store, b.head_of(), spot),
        _ => spot matches Spot::Index(i) && i < bucket_edges(store, b, width).len(),
    }
}

/// The edge at a spot in a bucket.
pub(in crate::bucket) open spec fn spot_of<M: Memory>(store: &Store<M>, b: Bucket, spot: Spot, width: Width) -> (u32, Seq<u8>) {
    match spot {
        Spot::Index(i) => bucket_edges(store, b, width)[i as int],
        Spot::Leaf { .. } => spot_edge(store, spot, width.size() as int),
    }
}

/// The bucket `after` grew from `before` only by bytes the graph did not hold.
pub(in crate::bucket) open spec fn grew<M: Memory>(after: &Store<M>, before: &Store<M>, b: Bucket, was: Bucket) -> bool {
    forall|x: nat| #[trigger] bucket_set(after, b).contains(x)
        ==> bucket_set(before, was).contains(x) || !before.owned().contains_key(x)
}

/// What adding edges to bucket `bs.1` of node `node`, making it `bs.0`, leaves but for the edges:
/// the head where it was, of its key; the bucket right; the store changed only in the bytes
/// either took, grown only by bytes the graph did not hold.
pub(in crate::bucket) open spec fn regrown<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, bs: (Bucket, Bucket), width: Width) -> bool {
    &&& bs.0.place_of() == bs.1.place_of()
    &&& bs.0.head_of().spec_key() == bs.1.head_of().spec_key()
    &&& bucket_ok(after, node, bs.0, width)
    &&& changed(after, before, node, bs.0, bucket_set(before, bs.1) + bucket_set(after, bs.0))
    &&& grew(after, before, bs.0, bs.1)
}

/// What inserting `edge` into bucket `bs.1` of node `node`, making it `bs.0`, leaves: as
/// [`regrown`] says, and the edge added.
pub(in crate::bucket) open spec fn took_edge<M: Memory>(
    after: &Store<M>,
    before: &Store<M>,
    node: int,
    bs: (Bucket, Bucket),
    width: Width,
    edge: (u32, Seq<u8>),
) -> bool {
    &&& regrown(after, before, node, bs, width)
    &&& bucket_edges(after, bs.0, width).to_multiset() == bucket_edges(before, bs.1, width).to_multiset().insert(edge)
}

/// What filling bucket `bs.1` of node `node` with `run`, making it `bs.0`, leaves: as
/// [`regrown`] says, and the run's edges added.
pub(in crate::bucket) open spec fn took_run<M: Memory>(
    after: &Store<M>,
    before: &Store<M>,
    node: int,
    bs: (Bucket, Bucket),
    width: Width,
    run: Seq<(u32, Seq<u8>)>,
) -> bool {
    &&& regrown(after, before, node, bs, width)
    &&& bucket_edges(after, bs.0, width).to_multiset() == bucket_edges(before, bs.1, width).to_multiset().add(run.to_multiset())
}

/// A store changed only in `r` is changed only in any set holding `r`.
pub(in crate::bucket) proof fn lemma_changed_in<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, r: Set<nat>, wider: Set<nat>)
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
pub(in crate::bucket) proof fn lemma_changed_then<M: Memory>(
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
pub(in crate::bucket) proof fn lemma_changed_sits<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, r: Set<nat>)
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
pub(in crate::bucket) proof fn lemma_saved_in<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, r: Set<nat>)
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

/// The head of `b` is written at its place in `store`, for node `node`.
pub(crate) open spec fn stored<M: Memory>(store: &Store<M>, node: int, b: Bucket) -> bool {
    match b.place_of() {
        Place::Record { from, slot, .. } => {
            &&& from + slot.size() <= store.record_bytes(node).len()
            &&& b.head_of().written(slot, store.record_bytes(node).subrange(from as int, from + slot.size()))
        },
        Place::Listed { at } => b.head_of().written(Slot::Full, bytes_of(store.owned(), at as nat, FULL as nat)),
        Place::Packed { at, size, .. } => b.head_of().written(Slot::Fit(size), bytes_of(store.owned(), at as nat, size as nat)),
    }
}

/// The bucket `bs.0` is `bs.1` edited where it was: the head at its place, of its key, the bucket
/// right, and the store changed only in the bytes it took, which it still takes.
pub(in crate::bucket) open spec fn edited<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, bs: (Bucket, Bucket), width: Width) -> bool {
    &&& bs.0.place_of() == bs.1.place_of()
    &&& bs.0.head_of().spec_key() == bs.1.head_of().spec_key()
    &&& bucket_ok(after, node, bs.0, width)
    &&& changed(after, before, node, bs.0, bucket_set(before, bs.1))
    &&& bucket_set(after, bs.0) == bucket_set(before, bs.1)
}

/// A store changed in `r` alone, which holds no byte of a stored head's place, is changed only
/// there with the head as it was.
pub(in crate::bucket) proof fn lemma_kept_changed<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, r: Set<nat>)
    requires
        stored(before, node, b),
        sits(before, node, b.place_of()),
        after.wf(),
        after.id() == before.id(),
        records_kept(after, before),
        after.owned().dom() == before.owned().dom(),
        forall|a: nat| #[trigger] before.owned().contains_key(a) && !r.contains(a) ==> after.owned()[a] == before.owned()[a],
        forall|x: nat| #[trigger] r.contains(x) ==> !in_place(b.place_of(), x as int),
    ensures
        changed(after, before, node, b, r),
        stored(after, node, b),
{
    if !(b.place_of() is Record) {
        let (at, len) = crate::bucket::span_of(b.place_of());
        assert(bytes_of(after.owned(), at as nat, len as nat) =~= bytes_of(before.owned(), at as nat, len as nat)) by {
            assert forall|k: int| 0 <= k < len implies #[trigger] after.owned()[(at + k) as nat] == before.owned()[(at + k) as nat] by {
                assert(before.owned().dom().contains((at + k) as nat));
                assert(in_place(b.place_of(), at + k));
            }
        }
        assert forall|k: nat| at <= k < at + len implies #[trigger] after.owned().dom().contains(k) by {
            assert(before.owned().dom().contains(k));
        }
    }
}

/// A store changed around a head has it stored.
pub(in crate::bucket) proof fn lemma_changed_stored<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, r: Set<nat>)
    requires
        changed(after, before, node, b, r),
    ensures
        stored(after, node, b),
{
}

/// A right bucket whose head is where it was and whose bytes are all kept is the same bucket,
/// holding the same edges in the same bytes.
pub(in crate::bucket) proof fn lemma_bucket_frame<M: Memory>(after: &Store<M>, before: &Store<M>, node: int, b: Bucket, width: Width)
    requires
        bucket_ok(before, node, b, width),
        stored(before, node, b),
        after.nodes() >= before.nodes(),
        after.spec_record_at(node) == before.spec_record_at(node),
        after.record_bytes(node).len() == before.record_bytes(node).len(),
        b.place_of() matches Place::Record { from, slot, .. } ==> forall|k: int| from <= k < from + slot.size()
            ==> #[trigger] after.record_bytes(node)[k] == before.record_bytes(node)[k],
        forall|x: nat| #[trigger] bucket_set(before, b).contains(x)
            ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
        forall|x: nat| #[trigger] in_place(b.place_of(), x as int)
            ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
    ensures
        bucket_ok(after, node, b, width),
        stored(after, node, b),
        bucket_set(after, b) == bucket_set(before, b),
        bucket_edges(after, b, width) == bucket_edges(before, b, width),
        roomy(after, b) == roomy(before, b),
{
    let w = width.size() as int;
    match b.head_of().tier {
        Tier::Inline { .. } => {}
        Tier::Array { .. } => {
            assert forall|x: nat| #[trigger] extent_set(b.head_of()).contains(x)
                implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
                assert(bucket_set(before, b).contains(x));
            }
            lemma_array_frame(after, before, b.head_of(), w);
        }
        Tier::Hub { .. } => {
            assert forall|x: nat| #[trigger] hub_set(before, b.head_of()).contains(x)
                implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
                assert(bucket_set(before, b).contains(x));
            }
            lemma_hub_frame(after, before, b.head_of(), w);
        }
    }
    match b.place_of() {
        Place::Record { from, slot, .. } => {
            assert(after.record_bytes(node).subrange(from as int, from + slot.size())
                =~= before.record_bytes(node).subrange(from as int, from + slot.size()));
        }
        _ => {
            let (at, len) = crate::bucket::span_of(b.place_of());
            assert forall|x: nat| at <= x < at + len implies #[trigger] after.owned().dom().contains(x) by {
                assert(in_place(b.place_of(), x as int));
            }
            assert(bytes_of(after.owned(), at as nat, len as nat) =~= bytes_of(before.owned(), at as nat, len as nat)) by {
                assert forall|k: int| 0 <= k < len implies #[trigger] bytes_of(after.owned(), at as nat, len as nat)[k]
                    == bytes_of(before.owned(), at as nat, len as nat)[k] by {
                    assert(in_place(b.place_of(), at + k));
                }
            }
        }
    }
    assert(sits(after, node, b.place_of()));
    assert(bucket_set(after, b) == bucket_set(before, b));
    assert(bucket_edges(after, b, width) == bucket_edges(before, b, width));
    assert(stored(after, node, b));
}

/// The edge at a spot of a bucket is one it holds, its value `width` bytes.
pub(in crate::bucket) proof fn lemma_spot_listed<M: Memory>(store: &Store<M>, node: int, b: Bucket, spot: Spot, width: Width)
    requires
        bucket_ok(store, node, b, width),
        spot_ok(store, b, spot, width),
    ensures
        bucket_edges(store, b, width).contains(spot_of(store, b, spot, width)),
        spot_of(store, b, spot, width).1.len() == width.size(),
{
    match b.head_of().tier {
        Tier::Hub { .. } => lemma_spot_in(store, b.head_of(), spot, width.size() as int),
        _ => {
            lemma_values_wide(store, node, b, width);
            if let Spot::Index(i) = spot {
                assert(bucket_edges(store, b, width)[i as int] == spot_of(store, b, spot, width));
            }
        }
    }
}

/// Every value a right bucket holds is `width` bytes.
pub(in crate::bucket) proof fn lemma_values_wide<M: Memory>(store: &Store<M>, node: int, b: Bucket, width: Width)
    requires
        bucket_ok(store, node, b, width),
    ensures
        forall|k: int| 0 <= k < bucket_edges(store, b, width).len()
            ==> (#[trigger] bucket_edges(store, b, width)[k]).1.len() == width.size(),
{
    let w = width.size() as int;
    match b.head_of().tier {
        Tier::Inline { count, .. } => {
            let slot = b.place_of().slot_of();
            b.head_of().lemma_inline(slot, width);
            b.head_of().lemma_count_tier();
            slot.lemma_room(count as int, w, b.head_of().ids_spec());
            let edges = bucket_edges(store, b, width);
            assert forall|k: int| 0 <= k < edges.len() implies (#[trigger] edges[k]).1.len() == w by {
                assert(0 <= w * k && w * k + w <= count * w) by (nonlinear_arith)
                    requires 0 <= k < count, 0 <= w;
            }
        },
        Tier::Array { .. } => {},
        Tier::Hub { directory, .. } => {
            lemma_hub_wide(store, directory as int, w);
        },
    }
}

/// Removing an edge keeps sorted edges sorted.
pub(in crate::bucket) proof fn lemma_sorted_remove(edges: Seq<(u32, Seq<u8>)>, i: int)
    requires
        sorted(edges),
        0 <= i < edges.len(),
    ensures
        sorted(edges.remove(i)),
{
    let after = edges.remove(i);
    assert forall|a: int, b: int| 0 <= a <= b < after.len() implies #[trigger] after[a].0 <= #[trigger] after[b].0 by {
        let a2 = if a < i { a } else { a + 1 };
        let b2 = if b < i { b } else { b + 1 };
        assert(after[a] == edges[a2] && after[b] == edges[b2]);
        assert(edges[a2].0 <= edges[b2].0);
    }
}

impl Spot {
    /// How many edges of its run come before the spot's.
    pub(crate) open spec fn rank(self) -> int {
        match self {
            Spot::Index(i) => i as int,
            Spot::Leaf { index, .. } => index as int,
        }
    }

    /// The spot of edge `k` of the same run.
    pub(crate) open spec fn nth(self, k: int) -> Spot {
        match self {
            Spot::Index(_) => Spot::Index(k as u32),
            Spot::Leaf { directory, entry, leaf, ids, .. } => Spot::Leaf { directory, entry, leaf, ids, index: k as u32 },
        }
    }
}

impl Bucket {
    /// The bucket is right, at node `node` with values of `width` ([`bucket_ok`]).
    pub(crate) closed spec fn ok<M: Memory>(self, store: &Store<M>, node: int, width: Width) -> bool {
        bucket_ok(store, node, self, width)
    }

    /// A right bucket holds at most half as many edges as it takes bytes beyond its head,
    /// and ten more: an inline bucket's lie in its head.
    pub(crate) proof fn lemma_few<M: Memory>(self, store: &Store<M>, node: int, width: Width)
        requires
            self.ok(store, node, width),
        ensures
            2 * self.edges_in(store, width).len() <= self.set_in(store).len() + 20,
    {
        let head = self.head_of();
        match head.tier {
            Tier::Inline { .. } => head.lemma_few(self.place_of().slot_of(), width),
            Tier::Array { .. } => lemma_array_few(store, head, width.size() as int),
            Tier::Hub { .. } => lemma_hub_few(store, head, width.size() as int),
        }
    }

    /// A right bucket's place is a slot a head can have.
    pub(crate) proof fn lemma_ok_slot<M: Memory>(self, store: &Store<M>, node: int, width: Width)
        requires
            self.ok(store, node, width),
        ensures
            self.place_of().slot_of().wf(),
    {
    }

    /// The edges the bucket holds, with values of `width` ([`bucket_edges`]).
    pub(crate) closed spec fn edges_in<M: Memory>(self, store: &Store<M>, width: Width) -> Seq<(u32, Seq<u8>)> {
        bucket_edges(store, self, width)
    }

    /// The graph's bytes the bucket takes beyond its head ([`bucket_set`]).
    pub(crate) closed spec fn set_in<M: Memory>(self, store: &Store<M>) -> Set<nat> {
        bucket_set(store, self)
    }

    /// The bucket can take an edge more ([`roomy`]).
    pub(crate) closed spec fn roomy_in<M: Memory>(self, store: &Store<M>) -> bool {
        roomy(store, self)
    }

    /// Adding edges to `was` made the bucket, as [`regrown`] says but for the edges.
    pub(crate) closed spec fn regrew<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width) -> bool {
        regrown(after, before, node, (self, was), width)
    }

    /// Filling `was` with `run` made the bucket, as [`took_run`] says.
    pub(crate) closed spec fn took_all<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width, run: Seq<(u32, Seq<u8>)>) -> bool {
        took_run(after, before, node, (self, was), width, run)
    }

    /// Inserting `edge` into `was` made the bucket, as [`took_edge`] says.
    pub(crate) closed spec fn took<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width, edge: (u32, Seq<u8>)) -> bool {
        took_edge(after, before, node, (self, was), width, edge)
    }

    /// What [`Self::ok`], [`Self::edges_in`], [`Self::set_in`] and [`Self::roomy_in`] are.
    pub(in crate::bucket) proof fn lemma_model<M: Memory>(self, store: &Store<M>, node: int, width: Width)
        ensures
            self.ok(store, node, width) == bucket_ok(store, node, self, width),
            self.edges_in(store, width) == bucket_edges(store, self, width),
            self.set_in(store) == bucket_set(store, self),
            self.roomy_in(store) == roomy(store, self),
            forall|spot: Spot| #[trigger] self.spot_in(store, spot, width) == spot_ok(store, self, spot, width),
            forall|spot: Spot| #[trigger] self.edge_in(store, spot, width) == spot_of(store, self, spot, width),
    {
    }

    /// A bucket is its place and its head.
    pub(crate) proof fn lemma_parts(self)
        ensures
            self == Bucket::of(self.place_of(), self.head_of()),
    {
    }

    /// What a right bucket is, seen from outside the bucket: its head sits at its place, fits it
    /// and is laid out for `width`, and it takes bytes of the graph's apart from its head.
    pub(crate) proof fn lemma_ok<M: Memory>(self, store: &Store<M>, node: int, width: Width)
        requires
            self.ok(store, node, width),
        ensures
            width.size() <= MAX_WIDTH,
            sits(store, node, self.place_of()),
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            forall|x: nat| #[trigger] self.set_in(store).contains(x)
                ==> store.owned().contains_key(x) && !in_place(self.place_of(), x as int),
    {
        match self.head_of().tier {
            Tier::Array { .. } => {
                assert forall|x: nat| #[trigger] extent_set(self.head_of()).contains(x)
                    implies store.owned().contains_key(x) by {
                    assert(store.owned().dom().contains(x));
                }
            }
            Tier::Hub { .. } => lemma_hub_owned(store, self.head_of(), width.size() as int),
            Tier::Inline { .. } => {}
        }
    }

    /// What [`Self::stored_in`] is.
    pub(crate) proof fn lemma_stored<M: Memory>(self, store: &Store<M>, node: int)
        ensures
            self.stored_in(store, node) == stored(store, node, self),
    {
    }

    /// A right bucket whose head and bytes are kept is the same bucket ([`lemma_bucket_frame`]).
    pub(crate) proof fn lemma_frame<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, width: Width)
        requires
            self.ok(before, node, width),
            self.stored_in(before, node),
            after.nodes() >= before.nodes(),
            after.spec_record_at(node) == before.spec_record_at(node),
            after.record_bytes(node).len() == before.record_bytes(node).len(),
            self.place_of() matches Place::Record { from, slot, .. } ==> forall|k: int| from <= k < from + slot.size()
                ==> #[trigger] after.record_bytes(node)[k] == before.record_bytes(node)[k],
            forall|x: nat| #[trigger] self.set_in(before).contains(x)
                ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
            forall|x: nat| #[trigger] in_place(self.place_of(), x as int)
                ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
        ensures
            self.ok(after, node, width),
            self.stored_in(after, node),
            self.set_in(after) == self.set_in(before),
            self.edges_in(after, width) == self.edges_in(before, width),
            self.roomy_in(after) == self.roomy_in(before),
            forall|s: Spot| #[trigger] self.spot_in(before, s, width) ==> self.spot_in(after, s, width)
                && self.edge_in(after, s, width) == self.edge_in(before, s, width)
                && self.run_at(after, s, width) == self.run_at(before, s, width),
    {
        assert forall|x: nat| #[trigger] bucket_set(before, self).contains(x)
            implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
            assert(self.set_in(before).contains(x));
        }
        lemma_bucket_frame(after, before, node, self, width);
        assert forall|s: Spot| #[trigger] self.spot_in(before, s, width) implies self.spot_in(after, s, width)
            && self.edge_in(after, s, width) == self.edge_in(before, s, width)
            && self.run_at(after, s, width) == self.run_at(before, s, width) by {
            if self.head_of().tier is Hub {
                assert forall|x: nat| #[trigger] hub_set(before, self.head_of()).contains(x)
                    implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
                    assert(bucket_set(before, self).contains(x));
                }
                lemma_spot_kept(after, before, self.head_of(), s, width.size() as int);
            }
        }
    }

    /// A bucket whose head holds what a right one's did, moved to a place apart from that one's
    /// bytes, which are kept, is right and the same bucket but for its place.
    pub(crate) proof fn lemma_moved<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width)
        requires
            was.ok(before, node, width),
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            self.head_of().held(self.place_of().slot_of(), width) == was.head_of().held(was.place_of().slot_of(), width),
            sits(after, node, self.place_of()),
            self.place_of() matches Place::Record { .. } ==> after.record_bytes(node).len() == NODE_RECORD,
            forall|x: nat| #[trigger] was.set_in(before).contains(x)
                ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] && !in_place(self.place_of(), x as int),
        ensures
            self.ok(after, node, width),
            self.set_in(after) == was.set_in(before),
            self.edges_in(after, width) == was.edges_in(before, width),
            self.roomy_in(after) == was.roomy_in(before),
    {
        let w = width.size() as int;
        self.head_of().lemma_held_same(was.head_of(), (self.place_of().slot_of(), was.place_of().slot_of()), (width, width));
        assert forall|x: nat| #[trigger] bucket_set(before, was).contains(x)
            implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
            assert(was.set_in(before).contains(x));
        }
        match was.head_of().tier {
            Tier::Inline { .. } => {
                assert(self.edges_of(width) == was.edges_of(width));
            }
            Tier::Array { .. } => {
                assert forall|x: nat| #[trigger] extent_set(was.head_of()).contains(x)
                    implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
                    assert(bucket_set(before, was).contains(x));
                }
                lemma_array_frame(after, before, was.head_of(), w);
            }
            Tier::Hub { .. } => {
                assert forall|x: nat| #[trigger] hub_set(before, was.head_of()).contains(x)
                    implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
                    assert(bucket_set(before, was).contains(x));
                }
                lemma_hub_frame(after, before, was.head_of(), w);
            }
        }
        assert(bucket_set(after, self) == bucket_set(before, was));
        assert forall|x: nat| #[trigger] bucket_set(after, self).contains(x) implies !in_place(self.place_of(), x as int) by {
            assert(was.set_in(before).contains(x));
        }
    }

    /// A bucket whose head holds nothing, fits its place and is laid out there is right, empty,
    /// takes no bytes and has room.
    pub(crate) proof fn lemma_empty_ok<M: Memory>(self, store: &Store<M>, node: int, width: Width)
        requires
            width.size() <= MAX_WIDTH,
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            self.head_of().held(self.place_of().slot_of(), width) == Held::empty(self.head_of().spec_key()),
            sits(store, node, self.place_of()),
            self.place_of() matches Place::Record { .. } ==> store.record_bytes(node).len() == NODE_RECORD,
        ensures
            self.ok(store, node, width),
            self.set_in(store) == Set::<nat>::empty(),
            self.edges_in(store, width) == Seq::<(u32, Seq<u8>)>::empty(),
            self.roomy_in(store),
    {
        let h = self.head_of();
        h.lemma_held_same(h, (self.place_of().slot_of(), self.place_of().slot_of()), (width, width));
        if !(h.tier is Inline) {
            assert(h.held(self.place_of().slot_of(), width) == Held::Other { head: h }) by {
                h.lemma_held_other(self.place_of().slot_of(), width);
            }
        }
        assert(self.edges_of(width) =~= Seq::<(u32, Seq<u8>)>::empty());
        assert(bucket_set(store, self) =~= Set::<nat>::empty());
    }

    /// An inline bucket whose head fits its place, is laid out there and holds its edges in
    /// order is right, takes no bytes and has room; its edges are its head's.
    pub(crate) proof fn lemma_inline_ok<M: Memory>(self, store: &Store<M>, node: int, width: Width)
        requires
            width.size() <= MAX_WIDTH,
            self.head_of().is_inline(),
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            sorted(self.edges_of(width)),
            sits(store, node, self.place_of()),
            self.place_of() matches Place::Record { .. } ==> store.record_bytes(node).len() == NODE_RECORD,
        ensures
            self.ok(store, node, width),
            self.set_in(store) == Set::<nat>::empty(),
            self.edges_in(store, width) == self.edges_of(width),
            self.roomy_in(store),
    {
        assert(bucket_set(store, self) =~= Set::<nat>::empty());
    }

    /// What an edit where the bucket was leaves, seen from outside the bucket.
    pub(crate) proof fn lemma_edited_parts<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width)
        requires
            self.edited_from(after, before, node, was, width),
        ensures
            self.place_of() == was.place_of(),
            self.head_of().spec_key() == was.head_of().spec_key(),
            self.ok(after, node, width),
            self.stored_in(after, node),
            self.set_in(after) == was.set_in(before),
            changed(after, before, node, self, was.set_in(before)),
    {
        lemma_changed_stored(after, before, node, self, was.set_in(before));
    }

    /// What adding edges leaves, seen from outside the bucket, but for the edges.
    pub(crate) proof fn lemma_regrown_parts<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width)
        requires
            self.regrew(after, before, node, was, width),
        ensures
            self.place_of() == was.place_of(),
            self.head_of().spec_key() == was.head_of().spec_key(),
            self.ok(after, node, width),
            self.stored_in(after, node),
            changed(after, before, node, self, was.set_in(before) + self.set_in(after)),
            forall|x: nat| #[trigger] self.set_in(after).contains(x)
                ==> was.set_in(before).contains(x) || !before.owned().contains_key(x),
    {
        lemma_changed_stored(after, before, node, self, was.set_in(before) + self.set_in(after));
    }

    /// Inserting an edge regrew the bucket, and added the edge.
    pub(crate) proof fn lemma_took_parts<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width, edge: (u32, Seq<u8>))
        requires
            self.took(after, before, node, was, width, edge),
        ensures
            self.regrew(after, before, node, was, width),
            self.edges_in(after, width).to_multiset() == was.edges_in(before, width).to_multiset().insert(edge),
    {
    }

    /// Filling the bucket regrew it, and added the run's edges.
    pub(crate) proof fn lemma_took_all_parts<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width, run: Seq<(u32, Seq<u8>)>)
        requires
            self.took_all(after, before, node, was, width, run),
        ensures
            self.regrew(after, before, node, was, width),
            self.edges_in(after, width).to_multiset() == was.edges_in(before, width).to_multiset().add(run.to_multiset()),
    {
    }

    /// A bucket that is no hub has room for an edge more: it becomes what holds it.
    pub(in crate::bucket) proof fn lemma_unhubbed<M: Memory>(self, store: &Store<M>)
        ensures
            !(self.head_of().tier is Hub) ==> self.roomy_in(store),
    {
    }

    /// An inline bucket's edges are those its head holds.
    pub(crate) proof fn lemma_inline_edges<M: Memory>(self, store: &Store<M>, width: Width)
        requires
            self.head_of().is_inline(),
        ensures
            self.edges_in(store, width) == self.edges_of(width),
    {
    }

    /// A right bucket holds as many edges as its head counts.
    pub(crate) proof fn lemma_count<M: Memory>(self, store: &Store<M>, node: int, width: Width)
        requires
            self.ok(store, node, width),
        ensures
            self.head_of().count_spec() == self.edges_in(store, width).len(),
    {
        self.head_of().lemma_count_tier();
        if self.head_of().tier is Inline {
            self.head_of().lemma_count(self.place_of().slot_of(), width);
        }
    }

    /// The edge at a spot of a right bucket is one it holds.
    pub(crate) proof fn lemma_spot<M: Memory>(self, store: &Store<M>, node: int, spot: Spot, width: Width)
        requires
            self.ok(store, node, width),
            self.spot_in(store, spot, width),
        ensures
            self.edges_in(store, width).contains(self.edge_in(store, spot, width)),
            self.edge_in(store, spot, width).1.len() == width.size(),
    {
        lemma_spot_listed(store, node, self, spot, width);
    }

    /// The spot one edge earlier in the run of a bucket's spot is one of the bucket's too.
    pub(crate) proof fn lemma_spot_earlier<M: Memory>(self, store: &Store<M>, spot: Spot, width: Width)
        requires
            self.spot_in(store, spot, width),
        ensures
            spot.earlier_of() matches Some(s) ==> self.spot_in(store, s, width) && s.at() < spot.at(),
    {
    }

    /// `spot` is one of the bucket's ([`spot_ok`]).
    pub(crate) closed spec fn spot_in<M: Memory>(self, store: &Store<M>, spot: Spot, width: Width) -> bool {
        spot_ok(store, self, spot, width)
    }

    /// The edge at `spot` ([`spot_of`]).
    pub(crate) closed spec fn edge_in<M: Memory>(self, store: &Store<M>, spot: Spot, width: Width) -> (u32, Seq<u8>) {
        spot_of(store, self, spot, width)
    }

    /// The run of `spot`: the edges listed with the one there, of its leaf for a hub and of the
    /// bucket otherwise.
    pub(crate) closed spec fn run_at<M: Memory>(self, store: &Store<M>, spot: Spot, width: Width) -> Seq<(u32, Seq<u8>)> {
        match spot {
            Spot::Index(_) => bucket_edges(store, self, width),
            Spot::Leaf { .. } => spot_run(store, spot, width.size() as int),
        }
    }

    /// What [`Self::run_at`] is.
    pub(in crate::bucket) proof fn lemma_run_is<M: Memory>(self, store: &Store<M>, spot: Spot, width: Width)
        ensures
            self.run_at(store, spot, width) == match spot {
                Spot::Index(_) => bucket_edges(store, self, width),
                Spot::Leaf { .. } => spot_run(store, spot, width.size() as int),
            },
    {
    }

    /// The run of a spot holds the edge there, lists the spots around it in order, and is a part
    /// of what the bucket holds.
    pub(crate) proof fn lemma_run<M: Memory>(self, store: &Store<M>, node: int, spot: Spot, width: Width)
        requires
            self.ok(store, node, width),
            self.spot_in(store, spot, width),
        ensures
            0 <= spot.rank() < self.run_at(store, spot, width).len() <= u32::MAX,
            forall|k: int| 0 <= k < self.run_at(store, spot, width).len() ==> self.spot_in(store, #[trigger] spot.nth(k), width)
                && self.edge_in(store, spot.nth(k), width) == self.run_at(store, spot, width)[k],
            forall|y: (u32, Seq<u8>)| #[trigger] self.run_at(store, spot, width).to_multiset().count(y)
                <= self.edges_in(store, width).to_multiset().count(y),
    {
        self.lemma_model(store, node, width);
        self.lemma_count(store, node, width);
        if self.head_of().tier is Hub {
            lemma_spot_run(store, self.head_of(), spot, width.size() as int);
        }
    }

    /// The head is written at its place in `store` ([`stored`]).
    pub(crate) closed spec fn stored_in<M: Memory>(self, store: &Store<M>, node: int) -> bool {
        stored(store, node, self)
    }

    /// The bucket is `was` edited where it was, as [`edited`] says.
    pub(crate) closed spec fn edited_from<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width) -> bool {
        edited(after, before, node, (self, was), width)
    }

    /// What [`Self::stored_in`] and [`Self::edited_from`] are.
    pub(in crate::bucket) proof fn lemma_edited<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width)
        ensures
            self.stored_in(after, node) == stored(after, node, self),
            was.stored_in(before, node) == stored(before, node, was),
            self.edited_from(after, before, node, was, width) == edited(after, before, node, (self, was), width),
    {
    }

    /// What [`Self::took`] is.
    pub(in crate::bucket) proof fn lemma_took<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width, edge: (u32, Seq<u8>))
        ensures
            self.took(after, before, node, was, width, edge) == took_edge(after, before, node, (self, was), width, edge),
    {
    }

    /// For a hub, the leaf of `spot` is one its directories still list.
    pub(crate) closed spec fn lists<M: Memory>(self, store: &Store<M>, spot: Spot) -> bool {
        self.head_of().tier matches Tier::Hub { directory: top, .. } ==> (spot matches Spot::Leaf { directory, entry, .. }
            && leads_to(store, top as int, directory, entry))
    }

    /// What [`Self::lists`] is.
    pub(in crate::bucket) proof fn lemma_lists<M: Memory>(self, store: &Store<M>, spot: Spot)
        ensures
            self.lists(store, spot) == (self.head_of().tier matches Tier::Hub { directory: top, .. }
                ==> (spot matches Spot::Leaf { directory, entry, .. } && leads_to(store, top as int, directory, entry))),
    {
    }

    /// A bucket lists the leaf of a spot in it.
    pub(crate) proof fn lemma_spot_lists<M: Memory>(self, store: &Store<M>, spot: Spot, width: Width)
        requires
            self.spot_in(store, spot, width),
        ensures
            self.lists(store, spot),
    {
        self.lemma_model(store, 0, width);
    }

    /// What [`Self::took_all`] is.
    pub(in crate::bucket) proof fn lemma_took_all<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width, run: Seq<(u32, Seq<u8>)>)
        ensures
            self.took_all(after, before, node, was, width, run) == took_run(after, before, node, (self, was), width, run),
    {
    }
}

} // verus!
