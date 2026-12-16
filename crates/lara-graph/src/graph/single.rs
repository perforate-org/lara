//! One edge named by its ends, directed or undirected: whether it is there, its value, removing
//! it and setting its value, each at both of its ends (once for an undirected self-loop).

#[cfg(verus_keep_ghost)]
use super::model::counted::{lemma_half_count, lemma_key_count};
#[cfg(verus_keep_ghost)]
use super::model::*;
use super::remove::Left;
#[cfg(verus_keep_ghost)]
use super::remove::lemma_kept_all;
use super::{Change, Graph, Parallel};
use crate::bucket::read::pick;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::picked::{lemma_picked_count, picked};
use crate::bucket::{Bucket, Removed, Spot, Want};
use crate::edge::{Direction, Key, Label, NodeId, ValueKind, Width};
use crate::error::Error;
#[cfg(verus_keep_ghost)]
use crate::graph::count::lemma_states_kept;
use crate::graph::count::link_counts;
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_remove, lemma_loops_swap, lemma_pair_removed, looped};
use crate::labels::Entry;
#[cfg(verus_keep_ghost)]
use crate::node::NodeState;
#[cfg(verus_keep_ghost)]
use crate::record::same_front;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Out-buckets this small are searched without reading the target's record.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SMALL_SIDE: u32 = 32;

/// Which write [`Graph::put_first`] makes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Put {
    /// Adds an edge.
    Add,
    /// Adds an undirected edge.
    AddUndirected,
    /// Sets the value of an edge.
    Set,
    /// Sets the value of an undirected edge.
    SetUndirected,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// The edges of direction `d`: the undirected ones for `Undirected`, else the directed ones.
    pub(super) open spec fn half_in(&self, d: Direction) -> Multiset<(u32, Label, u32, Seq<u8>)> {
        if d == Direction::Undirected {
            self.undirected()
        } else {
            self.edges()
        }
    }

    /// `side` is a bucket where the edges of direction `d` from `ends.0` to `ends.2` are, with the
    /// node to look for there, or `None` and an end lacks a bucket of the label for them.
    pub(super) open spec fn sided(&self, ends: (NodeId, Label, NodeId), d: Direction, side: Option<(Bucket, NodeId)>) -> bool {
        match side {
            Some((b, other)) => on_side(&self.store, self.heads@, (ends.0.number() as int, ends.2.number() as int),
                (Key::of(ends.1, d), Key::of(ends.1, d.opposite_of())), b, other.number() as int),
            None => !has_key(self.heads@, ends.0.number() as int, Key::of(ends.1, d))
                || !has_key(self.heads@, ends.2.number() as int, Key::of(ends.1, d.opposite_of())),
        }
    }

    /// There is an edge of `label` from `source` to `target` among those of direction `d`.
    spec fn linked_in(&self, source: NodeId, label: Label, target: NodeId, d: Direction) -> bool {
        if d == Direction::Undirected {
            self.joins(source, label, target)
        } else {
            self.linked(source, label, target)
        }
    }

    /// There is an edge of `label` from `source` to `target` among those of direction `d` that
    /// `want` admits.
    spec fn sought_in(&self, ends: (NodeId, Label, NodeId), d: Direction, want: Want<'_>) -> bool {
        exists|v: Seq<u8>| want.admits((ends.2.number(), v), ends.2.number())
            && #[trigger] self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) > 0
    }

    /// How often `ends.0` has an edge of `ends.1` in direction `d` to `ends.2` carrying `v`.
    pub open spec fn times_between(&self, ends: (NodeId, Label, NodeId), d: Direction, v: Seq<u8>) -> nat {
        match d {
            Direction::Outgoing => self.edges().count((ends.0.number(), ends.1, ends.2.number(), v)),
            Direction::Incoming => self.edges().count((ends.2.number(), ends.1, ends.0.number(), v)),
            Direction::Undirected => self.undirected().count((ends.0.number(), ends.1, ends.2.number(), v)),
        }
    }

    /// Any edge between the ends is one a search for the target admits.
    proof fn lemma_sought_target(&self, ends: (NodeId, Label, NodeId), d: Direction)
        ensures
            self.sought_in(ends, d, Want::Target) == self.linked_in(ends.0, ends.1, ends.2, d),
    {
        if self.linked_in(ends.0, ends.1, ends.2, d) {
            let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) > 0;
            assert(Want::Target.admits((ends.2.number(), v), ends.2.number()));
        }
    }

    /// `self` is `before` with edge `x` of direction `d` changed as `change` does.
    spec fn edited(&self, before: &Self, x: (u32, Label, u32, Seq<u8>), change: Change<'_>, d: Direction) -> bool {
        if d == Direction::Undirected {
            &&& self.edges() == before.edges()
            &&& self.undirected() == reswapped(before.undirected(), x, change.after(x))
        } else {
            &&& self.edges() == swapped(before.edges(), x, change.after(x))
            &&& self.undirected() == before.undirected()
        }
    }

    /// What an edit of edge `x` of direction `d` does to the counts: a removal takes the
    /// directed edge, or the undirected edge's ends (one end and a loop for a self-loop); a new
    /// value takes nothing.
    spec fn recounted(&self, before: &Self, x: (u32, Label, u32, Seq<u8>), change: Change<'_>, d: Direction) -> bool {
        let (c, b) = (self.counts(), before.counts());
        &&& change is Set ==> c == b
        &&& change is Remove && d != Direction::Undirected ==> c.0 + 1 == b.0 && c.1 == b.1 && c.2 == b.2
        &&& change is Remove && d == Direction::Undirected && looped(x) ==> c.0 == b.0 && c.1 + 1 == b.1 && c.2 + 1 == b.2
        &&& change is Remove && d == Direction::Undirected && !looped(x) ==> c.0 == b.0 && c.1 + 2 == b.1 && c.2 == b.2
    }

    /// The graph is right again once edge `x` of direction `d` was changed by `change` in each
    /// half that holds it, its counts as `recounted` gives.
    proof fn lemma_edited(&self, before: &Self, x: (u32, Label, u32, Seq<u8>), change: Change<'_>, d: Direction)
        requires
            before.inv(),
            self.labels == before.labels,
            self.spills == before.spills,
            self.postings == before.postings,
            self.columns == before.columns,
            self.store.id() == before.store.id(),
            sound(&self.store, &self.labels, self.heads@),
            self.scratch.ready(),
            labeled(&self.labels, self.heads@),
            marks_kept(&self.store, &before.store),
            self.store.nodes() == before.store.nodes(),
            half(&before.store, &before.labels, before.heads@, d).count(x) > 0,
            change.after(x) matches Some(e) ==> e.0 == x.0 && e.1 == x.1 && e.2 == x.2,
            d == Direction::Undirected ==> {
                &&& half(&self.store, &self.labels, self.heads@, d) == reswapped(half(&before.store, &before.labels, before.heads@, d), x, change.after(x))
                &&& half(&self.store, &self.labels, self.heads@, Direction::Outgoing) == half(&before.store, &before.labels, before.heads@, Direction::Outgoing)
                &&& half(&self.store, &self.labels, self.heads@, Direction::Incoming) == half(&before.store, &before.labels, before.heads@, Direction::Incoming)
            },
            d != Direction::Undirected ==> {
                &&& half(&self.store, &self.labels, self.heads@, Direction::Outgoing) == swapped(half(&before.store, &before.labels, before.heads@, Direction::Outgoing), x, change.after(x))
                &&& half(&self.store, &self.labels, self.heads@, Direction::Incoming) == swapped(half(&before.store, &before.labels, before.heads@, Direction::Incoming), x, change.after(x))
                &&& half(&self.store, &self.labels, self.heads@, Direction::Undirected) == half(&before.store, &before.labels, before.heads@, Direction::Undirected)
            },
        ensures
            self.census_of() == before.census_of(),
            self.fit(),
            self.keeps_nodes(before),
            self.nodes() == before.nodes(),
            d == Direction::Undirected ==> self.edges() == before.edges()
                && self.undirected() == reswapped(before.undirected(), x, change.after(x)),
            d != Direction::Undirected ==> self.edges() == swapped(before.edges(), x, change.after(x))
                && self.undirected() == before.undirected(),
            self.recounted(before, x, change, d),
    {
        lemma_states_kept(&self.store, &before.store);
        let s0 = before.store;
        let h0 = before.heads@;
        let u = Direction::Undirected;
        if d == u {
            lemma_ends_same(before.edges());
            lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
            lemma_reswapped(&self.store, &s0, before.undirected(), x, change.after(x));
        } else {
            lemma_ends_swapped(before.edges(), x, change.after(x));
            lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
            lemma_undirected_kept(&self.store, &s0, before.undirected());
        }
        lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
        }
        self.lemma_edit_counts(before, x, change, d);
    }

    /// The counts are those `recounted` gives.
    proof fn lemma_edit_counts(&self, before: &Self, x: Edge, change: Change<'_>, d: Direction)
        requires
            before.inv(),
            self.edited(before, x, change, d),
            before.half_in(d).count(x) > 0,
        ensures
            self.recounted(before, x, change, d),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        let m = before.half_in(d);
        if d == Direction::Undirected {
            assert(undirected_ok(&before.store, before.undirected()));
            assert(m.count(x) == m.count(mirror(x)));
        }
        match change {
            Change::Set(v) => {
                let y = (x.0, x.1, x.2, v@);
                lemma_loops_swap(m, x, y);
                if d == Direction::Undirected && !looped(x) {
                    let m1 = m.remove(x).insert(y);
                    assert(m1.count(mirror(x)) == m.count(mirror(x)));
                    lemma_loops_swap(m1, mirror(x), mirror(y));
                }
            },
            Change::Remove(_) => {
                if d == Direction::Undirected {
                    lemma_pair_removed(m, x, self.undirected());
                } else {
                    lemma_loops_remove(m, x);
                }
            },
        }
    }

    /// The bucket [`Self::smaller_side`] gave holds the edges of direction `d` between the ends
    /// as often as the graph does.
    proof fn lemma_side_count(&self, ends: (NodeId, Label, NodeId), d: Direction, side: (Bucket, NodeId), v: Seq<u8>)
        requires
            self.inv(),
            d != Direction::Incoming,
            on_side(&self.store, self.heads@, (ends.0.number() as int, ends.2.number() as int),
                (Key::of(ends.1, d), Key::of(ends.1, d.opposite_of())), side.0, side.1.number() as int),
        ensures
            self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) == side.0.edges_in(&self.store,
                width_at(&self.labels, self.heads@, self.side_of(ends, d, side.0, side.1).0,
                    key_at(self.heads@, self.side_of(ends, d, side.0, side.1).0, self.side_of(ends, d, side.0, side.1).1)))
                .to_multiset().count((side.1.number(), v)),
    {
        let (b, other) = side;
        let n = self.side_of(ends, d, b, other).0;
        let key = self.side_of(ends, d, b, other).1;
        self.lemma_side(ends, d, b, other);
        let x = (ends.0.number(), ends.1, ends.2.number(), v);
        Key::lemma_of(ends.1, d);
        Key::lemma_of(ends.1, d.opposite_of());
        lemma_half_count(&self.store, &self.labels, self.heads@, n, key, (other.number(), v));
        lemma_key_count(&self.store, &self.labels, self.heads@, x, d);
    }

    /// Without a bucket of the label at one of the ends, there is no edge of direction `d`
    /// between them.
    proof fn lemma_lacking(&self, ends: (NodeId, Label, NodeId), d: Direction, v: Seq<u8>)
        requires
            self.inv(),
            d != Direction::Incoming,
            !has_key(self.heads@, ends.0.number() as int, Key::of(ends.1, d))
                || !has_key(self.heads@, ends.2.number() as int, Key::of(ends.1, d.opposite_of())),
        ensures
            self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) == 0,
    {
        let x = (ends.0.number(), ends.1, ends.2.number(), v);
        Key::lemma_of(ends.1, d);
        Key::lemma_of(ends.1, d.opposite_of());
        lemma_half_count(&self.store, &self.labels, self.heads@, ends.0.number() as int, Key::of(ends.1, d), (ends.2.number(), v));
        lemma_half_count(&self.store, &self.labels, self.heads@, ends.2.number() as int, Key::of(ends.1, d.opposite_of()), (ends.0.number(), v));
        lemma_key_count(&self.store, &self.labels, self.heads@, x, d);
    }

    /// The node and key of a bucket [`Self::smaller_side`] gave.
    spec fn side_of(&self, ends: (NodeId, Label, NodeId), d: Direction, b: Bucket, other: NodeId) -> (int, Key) {
        if has_key(self.heads@, ends.0.number() as int, Key::of(ends.1, d))
            && b == bucket_at(&self.store, self.heads@, ends.0.number() as int,
                key_at(self.heads@, ends.0.number() as int, Key::of(ends.1, d)))
            && other.number() == ends.2.number() {
            (ends.0.number() as int, Key::of(ends.1, d))
        } else {
            (ends.2.number() as int, Key::of(ends.1, d.opposite_of()))
        }
    }

    /// A bucket [`Self::smaller_side`] gave is right, of the label, at the source and looking for
    /// the target or at the target and looking for the source.
    proof fn lemma_side(&self, ends: (NodeId, Label, NodeId), d: Direction, b: Bucket, other: NodeId)
        requires
            sound(&self.store, &self.labels, self.heads@),
            on_side(&self.store, self.heads@, (ends.0.number() as int, ends.2.number() as int),
                (Key::of(ends.1, d), Key::of(ends.1, d.opposite_of())), b, other.number() as int),
        ensures
            ({
                let n = self.side_of(ends, d, b, other).0;
                let key = self.side_of(ends, d, b, other).1;
                let j = key_at(self.heads@, n, key);
                &&& has_key(self.heads@, n, key)
                &&& is_at(self.heads@, n, j)
                &&& b == bucket_at(&self.store, self.heads@, n, j)
                &&& b.ok(&self.store, n, width_at(&self.labels, self.heads@, n, j))
                &&& width_at(&self.labels, self.heads@, n, j) == self.labels.width_of(ends.1)
                &&& self.store.wf()
                &&& key == Key::of(ends.1, d) && n == ends.0.number() as int && other.number() == ends.2.number()
                    || key == Key::of(ends.1, d.opposite_of()) && n == ends.2.number() as int && other.number() == ends.0.number()
            }),
    {
        let n = self.side_of(ends, d, b, other).0;
        let key = self.side_of(ends, d, b, other).1;
        let j = key_at(self.heads@, n, key);
        assert(is_at(self.heads@, n, j) && self.heads@[n][j].spec_key() == key);
        assert(node_ok(&self.store, &self.labels, self.heads@, n));
        Key::lemma_of(ends.1, d);
        Key::lemma_of(ends.1, d.opposite_of());
    }

    /// An edge of direction `d` is the graph's when the bucket of its label in `d` at its first
    /// end holds it, and when the one the other way at its other end does.
    proof fn lemma_linked(&self, ends: (NodeId, Label, NodeId), v: Seq<u8>, d: Direction)
        requires
            self.inv(),
            d != Direction::Incoming,
        ensures
            self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) > 0 <==> holds_at(&self.store, &self.labels, self.heads@,
                ends.0.number() as int, Key::of(ends.1, d), (ends.2.number(), v)),
            self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) > 0 <==> holds_at(&self.store, &self.labels, self.heads@,
                ends.2.number() as int, Key::of(ends.1, d.opposite_of()), (ends.0.number(), v)),
    {
        lemma_edge_in(&self.store, &self.labels, self.heads@, (ends.0.number(), ends.1, ends.2.number(), v), d);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Declares that `label`'s edges carry values of `width` bytes (none until declared) and of
    /// `kind`. Raw bytes declared at the width the label has leave its kind as it is, and a
    /// label edges were added under keeps its kind.
    ///
    /// # Errors
    ///
    /// [`Error::LabelInUse`] when edges of `label` were added with another width,
    /// [`Error::OutOfMemory`] when the label table needs a page the memory cannot hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            r is Ok ==> final(self).width_of(label) == width,
            r is Err ==> final(self).width_of(label) == old(self).width_of(label),
            forall|l: Label| l != label ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Ok ==> final(self).label_ready(label),
            r is Err || old(self).label_used(label) ==> final(self).entry_of(label) == old(self).entry_of(label),
            forall|l: Label| l != label ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            forall|l: Label| #[trigger] final(self).label_used(l) == old(self).label_used(l),
            final(self).nodes() == old(self).nodes(),
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_nodes(old(self)),
    ))]
    pub(crate) fn declare_kind(
        &mut self,
        label: Label,
        width: Width,
        kind: ValueKind,
    ) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost l0 = self.labels;
        }
        let declared = self.labels.declare(&mut self.store, label, width, kind);
        #[cfg(verus_keep_ghost)]
        proof! {
            let heads = self.heads@;
            assert forall|n: int| 0 <= n < s0.nodes() implies same_front(#[trigger] self.store.record_bytes(n), s0.record_bytes(n)) by {
                assert(self.store.record_bytes(n) == s0.record_bytes(n));
            }
            lemma_store_kept(&self.store, &s0, &l0, heads);
            assert forall|m: int, j: int| is_at(heads, m, j)
                implies #[trigger] width_at(&self.labels, heads, m, j) == width_at(&l0, heads, m, j) by {
                assert(l0.used(heads[m][j].spec_key().label_of()));
            }
            lemma_labels_kept(&self.store, &self.labels, &l0, heads);
            assert forall|n: int, i: int| is_at(heads, n, i) implies #[trigger] self.labels.used(heads[n][i].spec_key().label_of()) by {
                assert(l0.used(heads[n][i].spec_key().label_of()));
            }
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {}
            lemma_alive_same((&self.store, &self.labels, heads), (&s0, &l0, heads));
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            lemma_states_kept(&self.store, &s0);
        }
        declared
    }

    /// Puts back what `label`'s byte in the label table said when `entry` was taken of it, no
    /// edges of it having been added since: the edges stay as they are.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
            old(self).labels.ready(label),
            !old(self).label_used(label),
            entry.byte() & 0x80u8 == 0,
        ensures
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            final(self).entry_of(label) == entry.byte(),
            forall|l: Label| l != label ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            forall|l: Label| #[trigger] final(self).label_used(l) == old(self).label_used(l),
    ))]
    fn restore_label(&mut self, label: Label, entry: Entry) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost l0 = self.labels;
        }
        self.labels.restore(&mut self.store, label, entry);
        #[cfg(verus_keep_ghost)]
        proof! {
            let heads = self.heads@;
            assert forall|n: int| 0 <= n < s0.nodes() implies same_front(#[trigger] self.store.record_bytes(n), s0.record_bytes(n)) by {
                assert(self.store.record_bytes(n) == s0.record_bytes(n));
            }
            lemma_store_kept(&self.store, &s0, &l0, heads);
            assert forall|m: int, j: int| is_at(heads, m, j)
                implies #[trigger] width_at(&self.labels, heads, m, j) == width_at(&l0, heads, m, j) by {
                assert(l0.used(heads[m][j].spec_key().label_of()));
                assert(heads[m][j].spec_key().label_of() != label);
            }
            lemma_labels_kept(&self.store, &self.labels, &l0, heads);
            assert forall|n: int, i: int| is_at(heads, n, i) implies #[trigger] self.labels.used(heads[n][i].spec_key().label_of()) by {
                assert(l0.used(heads[n][i].spec_key().label_of()));
            }
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {}
            lemma_alive_same((&self.store, &self.labels, heads), (&s0, &l0, heads));
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            lemma_states_kept(&self.store, &s0);
        }
    }

    /// Writes `value` on the edges between `ends.0` and `ends.2` of label `ends.1` by `put`,
    /// through the core write `put` names: no edge is there to set under a label none were added
    /// under.
    ///
    /// # Errors
    ///
    /// The core write's.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            r is Err ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            !old(self).label_used(ends.1) ==> {
                &&& forall|l: Label| l != ends.1 ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l)
                &&& forall|l: Label| old(self).label_ready(l) ==> #[trigger] final(self).label_ready(l)
                &&& !final(self).label_used(ends.1) ==> final(self).entry_of(ends.1) == old(self).entry_of(ends.1)
            },
    ))]
    pub(crate) fn put_core(
        &mut self,
        ends: (NodeId, Label, NodeId),
        value: &[u8],
        put: Put,
    ) -> Result<bool, Error> {
        let (a, label, b) = ends;
        match put {
            Put::Add => match self.add_edge_with(a, label, b, value) {
                Ok(()) => Ok(true),
                Err(e) => Err(e),
            },
            Put::AddUndirected => match self.add_undirected_edge_with(a, label, b, value) {
                Ok(()) => Ok(true),
                Err(e) => Err(e),
            },
            // No edge of a label none were added under is there to set.
            Put::Set if self.labels.is_used(label) => self.set_edge_value_inner(a, label, b, value),
            Put::SetUndirected if self.labels.is_used(label) => {
                self.set_undirected_edge_value_inner(a, label, b, value)
            }
            Put::Set | Put::SetUndirected => Ok(false),
        }
    }

    /// Writes `value` on the edges between `ends.0` and `ends.2` of label `ends.1` by `put`, as the
    /// label's first value: declares the label's values of `typed.0` bytes and of kind `typed.1`
    /// first. When no value is left under the label after, as when the write fails or finds no
    /// edge, the label is put back as it was: a write that fails changes nothing.
    ///
    /// # Errors
    ///
    /// [`Error::WrongKind`] when the label keeps another kind, and the errors of declaring the
    /// label and of `put`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            old(self).label_used(ends.1) && r is Err ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            !old(self).label_used(ends.1) && (r is Err || !final(self).label_used(ends.1))
                ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
    ))]
    pub(crate) fn put_first(
        &mut self,
        ends: (NodeId, Label, NodeId),
        value: &[u8],
        typed: (Width, ValueKind),
        put: Put,
    ) -> Result<bool, Error> {
        let label = ends.1;
        let entry = self.labels.entry(label);
        let unused = !self.labels.is_used(label);
        self.declare_kind(label, typed.0, typed.1)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost typed_as = *self;
            assert(self.label_ready(label));
        }
        let written = if self.labels.kind(label) == typed.1 {
            self.put_core(ends, value, put)
        } else {
            Err(Error::WrongKind)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.labels.lemma_entry_used(label);
            typed_as.labels.lemma_entry_used(label);
            old(self).labels.lemma_entry_used(label);
            if unused && written is Err {
                assert(self.entry_of(label) == typed_as.entry_of(label));
                assert(typed_as.label_used(label) == old(self).label_used(label));
                assert(!self.label_used(label));
            }
        }
        if unused && !self.labels.is_used(label) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost mid = *self;
                assert(typed_as.label_ready(label));
                assert(self.label_ready(label));
                assert(forall|l: Label| #[trigger] mid.entry_of(l) == typed_as.entry_of(l));
            }
            self.restore_label(label, entry);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|l: Label| #[trigger] self.entry_of(l) == old(self).entry_of(l) by {
                    if l != label {
                        assert(self.entry_of(l) == mid.entry_of(l));
                        assert(typed_as.entry_of(l) == old(self).entry_of(l));
                    }
                }
            }
        }
        written
    }

    /// Whether there is an edge from `source` to `target`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.linked(source, label, target),
    ))]
    #[must_use]
    pub(crate) fn contains_edge_inner(&self, source: NodeId, label: Label, target: NodeId) -> bool {
        self.contains_in(source, label, target, Direction::Outgoing)
    }

    /// Whether there is an undirected edge between `a` and `b`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.joins(a, label, b),
    ))]
    #[must_use]
    pub(crate) fn contains_undirected_edge_inner(
        &self,
        a: NodeId,
        label: Label,
        b: NodeId,
    ) -> bool {
        self.contains_in(a, label, b, Direction::Undirected)
    }

    /// Appends the values of `node`'s edges of `label` in `direction` whose other end is `other`
    /// to `out`, one after another, returning how many there are: the parallel edges between the
    /// two, each with its value. The values are in storage order; edges with the same value
    /// cannot be told apart.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            exists|vs: Seq<Seq<u8>>| #![trigger vs.flatten()] {
                &&& r == vs.len()
                &&& final(out)@ == old(out)@ + vs.flatten()
                &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).len() == self.width_of(label).size()
                &&& forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v) == self.times_between((node, label, other), direction, v)
            },
    ))]
    pub(crate) fn edges_between(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        other: NodeId,
        out: &mut Vec<u8>,
    ) -> usize {
        match direction {
            Direction::Incoming => self.between_in((other, label, node), Direction::Outgoing, out),
            Direction::Outgoing => self.between_in((node, label, other), Direction::Outgoing, out),
            Direction::Undirected => {
                self.between_in((node, label, other), Direction::Undirected, out)
            }
        }
    }

    /// Adds an edge from `source` to `target` carrying `value`, as [`Self::add_edge_with`] does,
    /// and appends the values of the edges of `label` from `source` to `target` there were before
    /// to `out`, returning how many: [`Self::edges_between`] and the add in one step, which finds
    /// both ends' buckets once. `out` is as it was when it fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Ok ==> final(self).edges() == old(self).edges().insert((source.number(), label, target.number(), value@)),
            r is Err ==> final(self).edges() == old(self).edges() && final(out)@ == old(out)@,
            final(self).undirected() == old(self).undirected(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<usize, Error>(Error::WrongWidth),
            source.number() >= old(self).nodes() || target.number() >= old(self).nodes() ==> r is Err,
            final(self).keeps_nodes(old(self)),
            old(self).state(source) != NodeState::Live || old(self).state(target) != NodeState::Live ==> r is Err,
            r matches Ok(c) ==> exists|vs: Seq<Seq<u8>>| #![trigger vs.flatten()] {
                &&& c == vs.len()
                &&& final(out)@ == old(out)@ + vs.flatten()
                &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).len() == old(self).width_of(label).size()
                &&& forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v)
                    == old(self).times_between((source, label, target), Direction::Outgoing, v)
            },
    ))]
    pub(crate) fn add_edge_among(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<usize, Error> {
        self.link_among((source, label, target), value, Direction::Outgoing, out)
    }

    /// Adds an undirected edge between `a` and `b` carrying `value`, as
    /// [`Self::add_undirected_edge_with`] does, and appends the values of the undirected edges of
    /// `label` between them there were before to `out`, returning how many, as
    /// [`Self::add_edge_among`] does for a directed edge.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).edges() == old(self).edges(),
            r is Ok ==> final(self).undirected() == if a == b {
                old(self).undirected().insert((a.number(), label, b.number(), value@))
            } else {
                old(self).undirected().insert((a.number(), label, b.number(), value@)).insert((b.number(), label, a.number(), value@))
            },
            r is Err ==> final(self).undirected() == old(self).undirected() && final(out)@ == old(out)@,
            value@.len() != old(self).width_of(label).size() ==> r == Err::<usize, Error>(Error::WrongWidth),
            a.number() >= old(self).nodes() || b.number() >= old(self).nodes() ==> r is Err,
            final(self).keeps_nodes(old(self)),
            old(self).state(a) != NodeState::Live || old(self).state(b) != NodeState::Live ==> r is Err,
            r matches Ok(c) ==> exists|vs: Seq<Seq<u8>>| #![trigger vs.flatten()] {
                &&& c == vs.len()
                &&& final(out)@ == old(out)@ + vs.flatten()
                &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).len() == old(self).width_of(label).size()
                &&& forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v)
                    == old(self).times_between((a, label, b), Direction::Undirected, v)
            },
    ))]
    pub(crate) fn add_undirected_edge_among(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
        value: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<usize, Error> {
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(a, b);
        }
        self.link_among((a, label, b), value, Direction::Undirected, out)
    }

    /// Adds an edge of direction `direction` between `ends.0` and `ends.2` carrying `value`, and
    /// appends the values of the parallel edges there were before to `out`, returning how many:
    /// [`Self::add_edge_among`] for `Direction::Outgoing`, [`Self::add_undirected_edge_among`] for
    /// `Direction::Undirected`. `out` is as it was when it fails.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            direction != Direction::Incoming,
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Ok ==> final(self).joined(old(self), (ends.0.number(), ends.1, ends.2.number(), value@), direction),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected()
                && final(out)@ == old(out)@,
            value@.len() != old(self).width_of(ends.1).size() ==> r == Err::<usize, Error>(Error::WrongWidth),
            ends.0.number() >= old(self).nodes() || ends.2.number() >= old(self).nodes() ==> r is Err,
            final(self).keeps_nodes(old(self)),
            old(self).state(ends.0) != NodeState::Live || old(self).state(ends.2) != NodeState::Live ==> r is Err,
            r matches Ok(c) ==> exists|vs: Seq<Seq<u8>>| #![trigger vs.flatten()] {
                &&& c == vs.len()
                &&& final(out)@ == old(out)@ + vs.flatten()
                &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).len() == old(self).width_of(ends.1).size()
                &&& forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v)
                    == old(self).half_in(direction).count((ends.0.number(), ends.1, ends.2.number(), v))
            },
    ))]
    fn link_among(
        &mut self,
        ends: (NodeId, Label, NodeId),
        value: &[u8],
        direction: Direction,
        out: &mut Vec<u8>,
    ) -> Result<usize, Error> {
        self.stain();
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(ends.0, ends.2);
        }
        let start = out.len();
        let linked = self.add_link(ends, value, direction, out, Parallel::Gather);
        match linked {
            Ok(c) => {
                self.count_on(link_counts(direction, ends.0, ends.2));
                Ok(c)
            }
            Err(e) => {
                out.truncate(start);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(out@ =~= old(out)@);
                }
                Err(e)
            }
        }
    }

    /// The parallel edges of direction `direction` between `ends.0` and `ends.2` there are, when
    /// `parallel` gathers them: their values appended to `values` and how many, read at the
    /// smaller of `found`, the buckets of the ends [`Self::found_both`] gave.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(direction): Ghost<Direction>
        requires
            self.inv(),
            direction != Direction::Incoming,
            self.found_ok(ends.0.number() as int, Key::of(ends.1, direction), found.0),
            self.found_ok(ends.2.number() as int, Key::of(ends.1, direction.opposite_of()), found.1),
        ensures
            parallel is Skip ==> r == 0 && final(values)@ == old(values)@,
            final(values)@.len() >= old(values)@.len(),
            final(values)@.subrange(0, old(values)@.len() as int) == old(values)@,
            parallel is Gather ==> exists|vs: Seq<Seq<u8>>| #![trigger vs.flatten()] {
                &&& r == vs.len()
                &&& final(values)@ == old(values)@ + vs.flatten()
                &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).len() == self.width_of(ends.1).size()
                &&& forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v)
                    == self.half_in(direction).count((ends.0.number(), ends.1, ends.2.number(), v))
            },
    ))]
    #[inline]
    pub(super) fn gather(
        &self,
        ends: (NodeId, Label, NodeId),
        found: (Option<Bucket>, Option<Bucket>),
        values: &mut Vec<u8>,
        parallel: Parallel,
    ) -> usize {
        match parallel {
            Parallel::Skip => 0,
            Parallel::Gather => {
                let side = match found {
                    (Some(o), Some(i)) => Some(if o.count() <= i.count() {
                        (o, ends.2)
                    } else {
                        (i, ends.0)
                    }),
                    _ => None,
                };
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(ends), Ghost(direction));
                let count = self.between_on(ends.1, side, values);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(values@.subrange(0, old(values)@.len() as int) =~= old(values)@);
                }
                count
            }
        }
    }

    /// The edges of direction `d` between `ends.0` and `ends.2`, as [`Self::edges_between`]
    /// gives them, read at the end with fewer edges of the label.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            d != Direction::Incoming,
        ensures
            exists|vs: Seq<Seq<u8>>| #![trigger vs.flatten()] {
                &&& r == vs.len()
                &&& final(out)@ == old(out)@ + vs.flatten()
                &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).len() == self.width_of(ends.1).size()
                &&& forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v)
                    == self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v))
            },
    ))]
    fn between_in(&self, ends: (NodeId, Label, NodeId), d: Direction, out: &mut Vec<u8>) -> usize {
        let side = self.smaller_side(ends.0, ends.1, ends.2, d);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(ends), Ghost(d));
        self.between_on(ends.1, side, out)
    }

    /// The edges of direction `d` between `ends.0` and `ends.2`, as [`Self::edges_between`]
    /// gives them, read at `side`: a bucket of one end and the other end to look for there, or
    /// `None` when an end lacks a bucket of the label.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(ends): Ghost<(NodeId, Label, NodeId)>, Ghost(d): Ghost<Direction>
        requires
            self.inv(),
            d != Direction::Incoming,
            ends.1 == label,
            self.sided(ends, d, side),
        ensures
            exists|vs: Seq<Seq<u8>>| #![trigger vs.flatten()] {
                &&& r == vs.len()
                &&& final(out)@ == old(out)@ + vs.flatten()
                &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).len() == self.width_of(ends.1).size()
                &&& forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v)
                    == self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v))
            },
    ))]
    pub(super) fn between_on(
        &self,
        label: Label,
        side: Option<(Bucket, NodeId)>,
        out: &mut Vec<u8>,
    ) -> usize {
        let width = self.labels.width(label).len();
        let Some((bucket, other)) = side else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let vs = Seq::<Seq<u8>>::empty();
                assert(out@ =~= old(out)@ + vs.flatten());
                assert forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v)
                    == self.half_in(d).count((ends.0.number(), label, ends.2.number(), v)) by {
                    broadcast use vstd::multiset::group_multiset_axioms;
                    broadcast use vstd::seq_lib::group_to_multiset_ensures;
                    assert(vs.to_multiset().len() == 0);
                    self.lemma_lacking(ends, d, v);
                }
            }
            return 0;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = self.side_of(ends, d, bucket, other).0;
            let ghost key = self.side_of(ends, d, bucket, other).1;
            let ghost model = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
            self.lemma_side(ends, d, bucket, other);
            let ghost vs = picked(bucket.edges_in(&self.store, model), other.number());
            let ghost out0 = out@;
        }
        let mut buffer = self.buffer.take();
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(model));
        let count = pick::values_to(&bucket, &self.store, &mut buffer, (other.id(), width), out);
        self.buffer.put(buffer);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(count == vs.len());
            assert(out@ =~= out0 + vs.flatten());
            lemma_picked_count(bucket.edges_in(&self.store, model), other.number());
            assert forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v)
                == self.half_in(d).count((ends.0.number(), label, ends.2.number(), v)) by {
                self.lemma_side_count(ends, d, (bucket, other), v);
            }
        }
        count
    }

    /// Whether there is an edge from `source` to `target` among those of direction `d`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            d != Direction::Incoming,
        ensures
            r == self.linked_in(source, label, target, d),
    ))]
    #[inline]
    fn contains_in(&self, source: NodeId, label: Label, target: NodeId, d: Direction) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ends = (source, label, target);
            let ghost t = target.number();
        }
        match self.smaller_side(source, label, target, d) {
            Some((bucket, other)) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost n = self.side_of(ends, d, bucket, other).0;
                    let ghost key = self.side_of(ends, d, bucket, other).1;
                    let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                    self.lemma_side(ends, d, bucket, other);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(width));
                let found = bucket.contains(&self.store, other.id());
                #[cfg(verus_keep_ghost)]
                proof! {
                    let es = bucket.edges_in(&self.store, width);
                    if found {
                        let k = choose|k: int| 0 <= k < es.len() && #[trigger] es[k].0 == other.number();
                        self.lemma_linked(ends, es[k].1, d);
                        assert(es[k] == (other.number(), es[k].1));
                        assert(self.half_in(d).count((source.number(), label, t, es[k].1)) > 0);
                    }
                    if self.linked_in(source, label, target, d) {
                        let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, t, v)) > 0;
                        self.lemma_linked(ends, v, d);
                        let k = choose|k: int| 0 <= k < es.len() && es[k] == (other.number(), v);
                        assert(es[k].0 == other.number());
                    }
                }
                found
            }
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if self.linked_in(source, label, target, d) {
                        let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, t, v)) > 0;
                        self.lemma_linked(ends, v, d);
                    }
                }
                false
            }
        }
    }

    /// Reads the value of an edge from `source` to `target` into `out`, returning whether there
    /// is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            old(out)@.len() != self.width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth) && final(out)@ == old(out)@,
            old(out)@.len() == self.width_of(label).size() ==> r == Ok::<bool, Error>(self.linked(source, label, target)),
            r == Ok::<bool, Error>(true) ==> self.edges().count((source.number(), label, target.number(), final(out)@)) > 0,
            r != Ok::<bool, Error>(true) ==> final(out)@ == old(out)@,
    ))]
    pub(crate) fn edge_value_inner(
        &self,
        source: NodeId,
        label: Label,
        target: NodeId,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.value_in((source, label, target), out, Direction::Outgoing)
    }

    /// Reads the value of an undirected edge between `a` and `b` into `out`, returning whether
    /// there is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            old(out)@.len() != self.width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth) && final(out)@ == old(out)@,
            old(out)@.len() == self.width_of(label).size() ==> r == Ok::<bool, Error>(self.joins(a, label, b)),
            r == Ok::<bool, Error>(true) ==> self.undirected().count((a.number(), label, b.number(), final(out)@)) > 0,
            r != Ok::<bool, Error>(true) ==> final(out)@ == old(out)@,
    ))]
    pub(crate) fn undirected_edge_value_inner(
        &self,
        a: NodeId,
        label: Label,
        b: NodeId,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.value_in((a, label, b), out, Direction::Undirected)
    }

    /// Reads the value of an edge of direction `d` from `ends.0` to `ends.2` into `out`,
    /// returning whether there is such an edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            d != Direction::Incoming,
        ensures
            old(out)@.len() != self.width_of(ends.1).size() ==> r == Err::<bool, Error>(Error::WrongWidth) && final(out)@ == old(out)@,
            old(out)@.len() == self.width_of(ends.1).size() ==> r == Ok::<bool, Error>(self.linked_in(ends.0, ends.1, ends.2, d)),
            r == Ok::<bool, Error>(true) ==> self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), final(out)@)) > 0,
            r != Ok::<bool, Error>(true) ==> final(out)@ == old(out)@,
    ))]
    #[inline]
    fn value_in(
        &self,
        ends: (NodeId, Label, NodeId),
        out: &mut [u8],
        d: Direction,
    ) -> Result<bool, Error> {
        let source = ends.0;
        let label = ends.1;
        let target = ends.2;
        if out.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost t = target.number();
        }
        let Some((bucket, other)) = self.smaller_side(source, label, target, d) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.linked_in(source, label, target, d) {
                    let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, t, v)) > 0;
                    self.lemma_linked(ends, v, d);
                }
            }
            return Ok(false);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = self.side_of(ends, d, bucket, other).0;
            let ghost key = self.side_of(ends, d, bucket, other).1;
            let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
            self.lemma_side(ends, d, bucket, other);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(width));
        let found = bucket.value(&self.store, other.id(), out);
        #[cfg(verus_keep_ghost)]
        proof! {
            let es = bucket.edges_in(&self.store, width);
            if found {
                let e = choose|e: (u32, Seq<u8>)| #[trigger] es.contains(e) && e.0 == other.number() && e.1 == out@;
                assert(e == (other.number(), out@));
                self.lemma_linked(ends, out@, d);
            }
            if self.linked_in(source, label, target, d) {
                let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, t, v)) > 0;
                self.lemma_linked(ends, v, d);
                let k = choose|k: int| 0 <= k < es.len() && es[k] == (other.number(), v);
                assert(es[k].0 == other.number());
            }
        }
        Ok(found)
    }

    /// Removes one edge from `source` to `target`, returning whether there was one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            r == old(self).linked(source, label, target),
            r ==> exists|v: Seq<u8>| #[trigger] old(self).edges().count((source.number(), label, target.number(), v)) > 0
                && final(self).edges() == old(self).edges().remove((source.number(), label, target.number(), v)),
            !r ==> final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn remove_edge_inner(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
    ) -> bool {
        self.stain();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = *self;
        }
        let width = self.labels.width(label);
        let mut room = [0; 16];
        let Some(was) = room.get_mut(..width.len()) else {
            return false;
        };
        let change = Change::Remove(width);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_sought_target((source, label, target), Direction::Outgoing);
        }
        let r = self.change_edge(
            (source, label, target),
            (was, change, Want::Target),
            Direction::Outgoing,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            if r {
                let v = choose|v: Seq<u8>| #[trigger] g0.half_in(Direction::Outgoing).count((source.number(), label, target.number(), v)) > 0
                    && self.edited(&g0, (source.number(), label, target.number(), v), change, Direction::Outgoing);
                assert(g0.edges().count((source.number(), label, target.number(), v)) > 0);
            }
        }
        r
    }

    /// Removes one undirected edge between `a` and `b`, at both of its ends, returning whether
    /// there was one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            r == old(self).joins(a, label, b),
            r ==> exists|v: Seq<u8>| #[trigger] old(self).undirected().count((a.number(), label, b.number(), v)) > 0
                && final(self).undirected() == if a == b {
                    old(self).undirected().remove((a.number(), label, b.number(), v))
                } else {
                    old(self).undirected().remove((a.number(), label, b.number(), v)).remove((b.number(), label, a.number(), v))
                },
            !r ==> final(self).undirected() == old(self).undirected(),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn remove_undirected_edge_inner(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
    ) -> bool {
        self.stain();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = *self;
        }
        let width = self.labels.width(label);
        let mut room = [0; 16];
        let Some(was) = room.get_mut(..width.len()) else {
            return false;
        };
        let change = Change::Remove(width);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_sought_target((a, label, b), Direction::Undirected);
        }
        let r = self.change_edge(
            (a, label, b),
            (was, change, Want::Target),
            Direction::Undirected,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(a, b);
            if r {
                let v = choose|v: Seq<u8>| #[trigger] g0.half_in(Direction::Undirected).count((a.number(), label, b.number(), v)) > 0
                    && self.edited(&g0, (a.number(), label, b.number(), v), change, Direction::Undirected);
                assert(g0.undirected().count((a.number(), label, b.number(), v)) > 0);
            }
        }
        r
    }

    /// Sets the value of an edge from `source` to `target`, at both ends, returning whether there
    /// is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).width_of(label).size() ==> r == Ok::<bool, Error>(old(self).linked(source, label, target)),
            r == Ok::<bool, Error>(true) ==> exists|v: Seq<u8>| #[trigger] old(self).edges().count((source.number(), label, target.number(), v)) > 0
                && final(self).edges() == old(self).edges().remove((source.number(), label, target.number(), v))
                    .insert((source.number(), label, target.number(), value@)),
            r != Ok::<bool, Error>(true) ==> final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Err ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn set_edge_value_inner(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &[u8],
    ) -> Result<bool, Error> {
        let width = self.labels.width(label);
        if value.len() != width.len() {
            return Err(Error::WrongWidth);
        }
        let mut room = [0; 16];
        let Some(was) = room.get_mut(..width.len()) else {
            return Ok(false);
        };
        let change = Change::Set(value);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_sought_target((source, label, target), Direction::Outgoing);
        }
        let r = self.change_edge(
            (source, label, target),
            (was, change, Want::Target),
            Direction::Outgoing,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            if r {
                let v = choose|v: Seq<u8>| #[trigger] old(self).half_in(Direction::Outgoing).count((source.number(), label, target.number(), v)) > 0
                    && self.edited(old(self), (source.number(), label, target.number(), v), change, Direction::Outgoing);
                assert(old(self).edges().count((source.number(), label, target.number(), v)) > 0);
            }
        }
        Ok(r)
    }

    /// Sets the value of an undirected edge between `a` and `b`, at both of its ends, returning
    /// whether there is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).width_of(label).size() ==> r == Ok::<bool, Error>(old(self).joins(a, label, b)),
            r == Ok::<bool, Error>(true) ==> exists|v: Seq<u8>| #[trigger] old(self).undirected().count((a.number(), label, b.number(), v)) > 0
                && final(self).undirected() == if a == b {
                    old(self).undirected().remove((a.number(), label, b.number(), v)).insert((a.number(), label, b.number(), value@))
                } else {
                    old(self).undirected().remove((a.number(), label, b.number(), v)).insert((a.number(), label, b.number(), value@))
                        .remove((b.number(), label, a.number(), v)).insert((b.number(), label, a.number(), value@))
                },
            r != Ok::<bool, Error>(true) ==> final(self).undirected() == old(self).undirected(),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Err ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn set_undirected_edge_value_inner(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
        value: &[u8],
    ) -> Result<bool, Error> {
        let width = self.labels.width(label);
        if value.len() != width.len() {
            return Err(Error::WrongWidth);
        }
        let mut room = [0; 16];
        let Some(was) = room.get_mut(..width.len()) else {
            return Ok(false);
        };
        let change = Change::Set(value);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_sought_target((a, label, b), Direction::Undirected);
        }
        let r = self.change_edge(
            (a, label, b),
            (was, change, Want::Target),
            Direction::Undirected,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(a, b);
            if r {
                let v = choose|v: Seq<u8>| #[trigger] old(self).half_in(Direction::Undirected).count((a.number(), label, b.number(), v)) > 0
                    && self.edited(old(self), (a.number(), label, b.number(), v), change, Direction::Undirected);
                assert(old(self).undirected().count((a.number(), label, b.number(), v)) > 0);
            }
        }
        Ok(r)
    }

    /// Removes one edge from `source` to `target` carrying `value`, at both ends, returning
    /// whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).width_of(label).size()
                ==> r == Ok::<bool, Error>(old(self).edges().count((source.number(), label, target.number(), value@)) > 0),
            r == Ok::<bool, Error>(true) ==> final(self).edges() == old(self).edges().remove((source.number(), label, target.number(), value@)),
            r != Ok::<bool, Error>(true) ==> final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn remove_edge_carrying(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &[u8],
    ) -> Result<bool, Error> {
        let width = self.labels.width(label);
        self.change_carrying(
            (source, label, target),
            Direction::Outgoing,
            value,
            Change::Remove(width),
        )
    }

    /// Removes one undirected edge between `a` and `b` carrying `value`, at both of its ends,
    /// returning whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).width_of(label).size()
                ==> r == Ok::<bool, Error>(old(self).undirected().count((a.number(), label, b.number(), value@)) > 0),
            r == Ok::<bool, Error>(true) ==> final(self).undirected() == if a == b {
                old(self).undirected().remove((a.number(), label, b.number(), value@))
            } else {
                old(self).undirected().remove((a.number(), label, b.number(), value@)).remove((b.number(), label, a.number(), value@))
            },
            r != Ok::<bool, Error>(true) ==> final(self).undirected() == old(self).undirected(),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn remove_undirected_edge_carrying(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
        value: &[u8],
    ) -> Result<bool, Error> {
        let width = self.labels.width(label);
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(a, b);
        }
        self.change_carrying(
            (a, label, b),
            Direction::Undirected,
            value,
            Change::Remove(width),
        )
    }

    /// Sets the value of one edge from `source` to `target` carrying `values.0` to `values.1`,
    /// at both ends, returning whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when either value is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            values.0@.len() != old(self).width_of(label).size() || values.1@.len() != old(self).width_of(label).size()
                ==> r == Err::<bool, Error>(Error::WrongWidth),
            values.0@.len() == old(self).width_of(label).size() && values.1@.len() == old(self).width_of(label).size()
                ==> r == Ok::<bool, Error>(old(self).edges().count((source.number(), label, target.number(), values.0@)) > 0),
            r == Ok::<bool, Error>(true) ==> final(self).edges() == old(self).edges().remove((source.number(), label, target.number(), values.0@))
                .insert((source.number(), label, target.number(), values.1@)),
            r != Ok::<bool, Error>(true) ==> final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn replace_edge_value(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        values: (&[u8], &[u8]),
    ) -> Result<bool, Error> {
        if values.1.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        self.change_carrying(
            (source, label, target),
            Direction::Outgoing,
            values.0,
            Change::Set(values.1),
        )
    }

    /// Sets the value of one undirected edge between `a` and `b` carrying `values.0` to
    /// `values.1`, at both of its ends, returning whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when either value is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            values.0@.len() != old(self).width_of(label).size() || values.1@.len() != old(self).width_of(label).size()
                ==> r == Err::<bool, Error>(Error::WrongWidth),
            values.0@.len() == old(self).width_of(label).size() && values.1@.len() == old(self).width_of(label).size()
                ==> r == Ok::<bool, Error>(old(self).undirected().count((a.number(), label, b.number(), values.0@)) > 0),
            r == Ok::<bool, Error>(true) ==> final(self).undirected() == if a == b {
                old(self).undirected().remove((a.number(), label, b.number(), values.0@)).insert((a.number(), label, b.number(), values.1@))
            } else {
                old(self).undirected().remove((a.number(), label, b.number(), values.0@)).insert((a.number(), label, b.number(), values.1@))
                    .remove((b.number(), label, a.number(), values.0@)).insert((b.number(), label, a.number(), values.1@))
            },
            r != Ok::<bool, Error>(true) ==> final(self).undirected() == old(self).undirected(),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn replace_undirected_edge_value(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
        values: (&[u8], &[u8]),
    ) -> Result<bool, Error> {
        if values.1.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(a, b);
        }
        self.change_carrying(
            (a, label, b),
            Direction::Undirected,
            values.0,
            Change::Set(values.1),
        )
    }

    /// Changes one edge of direction `d` from `ends.0` to `ends.2` carrying `value` as `change`
    /// does, at both ends, returning whether there was one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            d != Direction::Incoming,
            change.fits(old(self).width_of(ends.1)),
        ensures
            final(self).inv(),
            value@.len() != old(self).width_of(ends.1).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).width_of(ends.1).size()
                ==> r == Ok::<bool, Error>(old(self).half_in(d).count((ends.0.number(), ends.1, ends.2.number(), value@)) > 0),
            r == Ok::<bool, Error>(true) ==> final(self).edited(old(self), (ends.0.number(), ends.1, ends.2.number(), value@), change, d),
            r != Ok::<bool, Error>(true) ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    fn change_carrying(
        &mut self,
        ends: (NodeId, Label, NodeId),
        d: Direction,
        value: &[u8],
        change: Change<'_>,
    ) -> Result<bool, Error> {
        let width = self.labels.width(ends.1);
        if value.len() != width.len() {
            return Err(Error::WrongWidth);
        }
        let mut room = [0; 16];
        let Some(was) = room.get_mut(..width.len()) else {
            return Ok(false);
        };
        if matches!(change, Change::Remove(_)) {
            self.stain();
        }
        let want = Want::Edge(value);
        let r = self.change_edge(ends, (was, change, want), d);
        #[cfg(verus_keep_ghost)]
        proof! {
            let x = (ends.0.number(), ends.1, ends.2.number(), value@);
            if r {
                let v = choose|v: Seq<u8>| #[trigger] old(self).half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) > 0
                    && want.admits((ends.2.number(), v), ends.2.number())
                    && self.edited(old(self), (ends.0.number(), ends.1, ends.2.number(), v), change, d);
                assert(v == value@);
            } else {
                assert(want.admits((ends.2.number(), value@), ends.2.number()));
            }
        }
        Ok(r)
    }

    /// Changes one edge of direction `d` from `ends.0` to `ends.2` at both ends (once for an
    /// undirected self-loop), its value read into `edit.0`, returning whether there was one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            d != Direction::Incoming,
            old(edit.0)@.len() == old(self).width_of(ends.1).size(),
            edit.1.fits(old(self).width_of(ends.1)),
            edit.2.wide(old(self).width_of(ends.1).size() as int),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).inv(),
            r == old(self).sought_in(ends, d, edit.2),
            r ==> exists|v: Seq<u8>| #[trigger] old(self).half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) > 0
                && edit.2.admits((ends.2.number(), v), ends.2.number())
                && final(self).edited(old(self), (ends.0.number(), ends.1, ends.2.number(), v), edit.1, d),
            !r ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    #[expect(
        clippy::inline_always,
        reason = "inlined into each caller, the change folds away: set_edge_value is 1.3 % cheaper (canbench)"
    )]
    #[inline(always)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
    fn change_edge(
        &mut self,
        ends: (NodeId, Label, NodeId),
        edit: (&mut [u8], Change<'_>, Want<'_>),
        d: Direction,
    ) -> bool {
        let ((source, label, target), (was, change, want)) = (ends, edit);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = source.number() as int;
            let ghost t = target.number() as int;
            let ghost kout = Key::of(label, d);
            let ghost kin = Key::of(label, d.opposite_of());
            Key::lemma_both(label, d);
            NodeId::lemma_numbered(source, target);
        }
        let Some((out, spot)) = self.find_near(ends, d, want) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_bucket_of(s, kout);
            let ghost width = self.labels.width_of(label);
            out.lemma_spot(&self.store, s, spot, width);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(s), Ghost(width));
        out.read(&self.store, spot, was);
        let was: &[u8] = was;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost x = (source.number(), label, target.number(), was@);
            let ghost y = edge_of(t, kin, (source.number(), was@));
            let ghost e = out.edge_in(&self.store, spot, width);
            assert(edge_of(s, kout, e) == x);
            self.lemma_linked(ends, was@, d);
            assert(half(&old(self).store, &self.labels, old(self).heads@, d).count(y) > 0);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(s), Ghost(kout), Ghost((t, kin, spot)));
        let out = self.apply(out, spot, change);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(s), Ghost(kout), Ghost((t, kin, spot)));
        let out_left = self.settle_removed(out, (change, spot));
        if matches!(d, Direction::Undirected) && source.id() == target.id() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(edge_opt(s, kout, change.after_of(e)) == change.after(x));
                self.lemma_edited(old(self), x, change, d);
            }
            self.count_off(change.gone(d, (source, target)));
            self.tidy_end(source, Key::new(label, d), out_left);
            return true;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(half(&self.store, &self.labels, self.heads@, kin.direction_of()).count(y) > 0);
            lemma_half_has(&self.store, &self.labels, self.heads@, t, kin, (source.number(), was@));
            let ghost s1 = self.store;
        }
        let Some(into) = self.bucket(target, Key::new(label, d.opposite())) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return true;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_bucket_of(t, kin);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(width));
        let Some(spot) = into.find(&self.store, source.id(), Want::Edge(was)) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let es = into.edges_in(&self.store, width);
                let k = choose|k: int| 0 <= k < es.len() && es[k] == (source.number(), was@);
                assert(!Want::Edge(was).admits(es[k], source.number()));
            }
            return true;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let e2 = into.edge_in(&self.store, spot, width);
            assert(edge_of(t, kin, e2) == y);
            assert(edge_opt(t, kin, change.after_of(e2)) == if d == Direction::Undirected { mirror_opt(change.after(x)) } else { change.after(x) });
            assert(edge_opt(s, kout, change.after_of(e)) == change.after(x));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(kin), Ghost((s, kout, spot)));
        let into = self.apply(into, spot, change);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(kin), Ghost((s, kout, spot)));
        let into_left = self.settle_removed(into, (change, spot));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|m: int| 0 <= m < old(self).store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&old(self).store, m) && tail_of(&self.store, m) == tail_of(&old(self).store, m) by {
                assert(mark_of(&s1, m) == mark_of(&old(self).store, m) && tail_of(&s1, m) == tail_of(&old(self).store, m));
            }
            self.lemma_edited(old(self), x, change, d);
        }
        self.count_off(change.gone(d, (source, target)));
        self.drop_ends(ends, d, (out_left, into_left));
        true
    }

    /// Moves `bucket`, node `node`'s of `key`, to a smaller place if `edit.0` removed the edge at
    /// `edit.1` and left it far from full ([`Self::settle_at`]), returning how many edges it has.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(key): Ghost<Key>, Ghost(keep): Ghost<(int, Key, Spot)>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            has_key(old(self).heads@, node, key),
            bucket == bucket_at(&old(self).store, old(self).heads@, node, key_at(old(self).heads@, node, key)),
            edit.0.fits(old(self).labels.width_of(key.label_of())),
            edit.0 is Remove ==> bucket.lists(&old(self).store, edit.1),
        ensures
            final(self).tally == old(self).tally,
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            sound(&final(self).store, &final(self).labels, final(self).heads@),
            final(self).scratch.ready(),
            final(self).labels == old(self).labels,
            final(self).store.id() == old(self).store.id(),
            labeled(&final(self).labels, final(self).heads@),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
            marks_kept(&final(self).store, &old(self).store),
            final(self).store.nodes() == old(self).store.nodes(),
            has_key(final(self).heads@, node, key),
            kept_spot(&final(self).store, &old(self).store, &old(self).labels, (final(self).heads@, old(self).heads@), (node, key), keep),
    ))]
    #[inline]
    pub(super) fn settle_removed(&mut self, bucket: Bucket, edit: (Change<'_>, Spot)) -> Left {
        if let Change::Remove(width) = edit.0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                old(self).labels.lemma_narrow(key.label_of());
            }
            let left = Left::of(&bucket, width);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(key), Ghost(keep));
            self.settle_at(bucket, (width, Removed::At(edit.1)));
            left
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_kept_all(&self.store, &self.labels, self.heads@, (node, key), keep);
            }
            Left::kept(&bucket)
        }
    }

    /// The bucket of `label` in `d` at `ends.0` and the spot of an edge to `ends.2` that `want`
    /// admits in it, if there is such an edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            d != Direction::Incoming,
            want.wide(self.labels.width_of(ends.1).size() as int),
        ensures
            match r {
                Some((b, spot)) => {
                    &&& has_key(self.heads@, ends.0.number() as int, Key::of(ends.1, d))
                    &&& b == bucket_at(&self.store, self.heads@, ends.0.number() as int,
                        key_at(self.heads@, ends.0.number() as int, Key::of(ends.1, d)))
                    &&& b.spot_in(&self.store, spot, self.labels.width_of(ends.1))
                    &&& want.admits(b.edge_in(&self.store, spot, self.labels.width_of(ends.1)), ends.2.number())
                    &&& b.edges_in(&self.store, self.labels.width_of(ends.1)).contains(b.edge_in(&self.store, spot, self.labels.width_of(ends.1)))
                },
                None => !self.sought_in(ends, d, want),
            },
    ))]
    #[inline]
    fn find_near(
        &self,
        ends: (NodeId, Label, NodeId),
        d: Direction,
        want: Want<'_>,
    ) -> Option<(Bucket, Spot)> {
        let (source, label, target) = ends;
        // The far end is looked for when this one is done: its record is fetched meanwhile.
        self.hint_record(target);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = source.number() as int;
            let ghost kout = Key::of(label, d);
            Key::lemma_of(label, d);
            let ghost width = self.labels.width_of(label);
        }
        let Some(out) = self.bucket(source, Key::new(label, d)) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.sought_in(ends, d, want) {
                    let v = choose|v: Seq<u8>| want.admits((target.number(), v), target.number())
                        && #[trigger] self.half_in(d).count((source.number(), label, target.number(), v)) > 0;
                    self.lemma_linked(ends, v, d);
                }
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_bucket_of(s, kout);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(s), Ghost(width));
        let found = out.find(&self.store, target.id(), want);
        let Some(spot) = found else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.sought_in(ends, d, want) {
                    let v = choose|v: Seq<u8>| want.admits((target.number(), v), target.number())
                        && #[trigger] self.half_in(d).count((source.number(), label, target.number(), v)) > 0;
                    self.lemma_linked(ends, v, d);
                    let es = out.edges_in(&self.store, width);
                    let k = choose|k: int| 0 <= k < es.len() && es[k] == (target.number(), v);
                    assert(!want.admits(es[k], target.number()));
                }
            }
            return None;
        };
        Some((out, spot))
    }

    /// The cheaper end to search for an edge from `source` to `target` of direction `d`, with
    /// the node to look for there; `None` when either end lacks a bucket of `label` for it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
        ensures
            match r {
                Some((b, other)) => on_side(&self.store, self.heads@, (source.number() as int, target.number() as int),
                    (Key::of(label, d), Key::of(label, d.opposite_of())), b, other.number() as int),
                None => !has_key(self.heads@, source.number() as int, Key::of(label, d))
                    || !has_key(self.heads@, target.number() as int, Key::of(label, d.opposite_of())),
            },
    ))]
    #[inline]
    fn smaller_side(
        &self,
        source: NodeId,
        label: Label,
        target: NodeId,
        d: Direction,
    ) -> Option<(Bucket, NodeId)> {
        let out = self.bucket(source, Key::new(label, d))?;
        if out.count() <= SMALL_SIDE {
            return Some((out, target));
        }
        let into = self.bucket(target, Key::new(label, d.opposite()))?;
        Some(if out.count() <= into.count() {
            (out, target)
        } else {
            (into, source)
        })
    }
}
