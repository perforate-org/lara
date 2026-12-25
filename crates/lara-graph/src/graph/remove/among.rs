//! Removing many of the parallel edges between two nodes at once, by the values they carry: each
//! end's bucket walked once over its edges to the other end, rather than once for every value.

#[cfg(verus_keep_ghost)]
use crate::bucket::values_in;
use crate::bucket::{Bag, Bucket, Removed, Spot, Want};
use crate::edge::{Direction, Key, Label, MAX_LEN, NodeId, Width};
use crate::error::Error;
use crate::graph::count::Counts;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
#[cfg(verus_keep_ghost)]
use crate::graph::remove::between::{
    between, fewer, lemma_lacks, lemma_one_fewer, lemma_sides, lemma_unjoined, sides,
};
use crate::graph::remove::shrink::Left;
use crate::graph::{Change, Graph};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Every value of `values` is `width` bytes.
pub open spec fn all_wide(values: Seq<&[u8]>, width: int) -> bool {
    forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i])@.len() == width
}

/// What is left of `was` once `gone` are taken away, or as many as there are.
pub open spec fn left_of(was: nat, gone: nat) -> nat {
    if was > gone { (was - gone) as nat } else { 0 }
}

/// `now` is `was` without, for each value, as many edges of `label` from `source` to `target`
/// carrying it as `gone` has of it, or all if there are fewer.
pub open spec fn without_carrying(
    now: Multiset<(u32, Label, u32, Seq<u8>)>,
    was: Multiset<(u32, Label, u32, Seq<u8>)>,
    ends: (NodeId, Label, NodeId),
    gone: Multiset<Seq<u8>>,
) -> bool {
    forall|x: (u32, Label, u32, Seq<u8>)| #[trigger] now.count(x)
        == if between(x, ends.0, ends.1, ends.2) { left_of(was.count(x), gone.count(x.3)) } else { was.count(x) }
}

/// `now` is `was` without, for each value, as many undirected edges of `ends.1` between `ends.0`
/// and `ends.2` carrying it as `gone` has of it, or all if there are fewer, seen from either end.
pub open spec fn unjoined_carrying(
    now: Multiset<(u32, Label, u32, Seq<u8>)>,
    was: Multiset<(u32, Label, u32, Seq<u8>)>,
    ends: (NodeId, Label, NodeId),
    gone: Multiset<Seq<u8>>,
) -> bool {
    forall|x: (u32, Label, u32, Seq<u8>)| #[trigger] now.count(x)
        == if between(x, ends.0, ends.1, ends.2) || between(x, ends.2, ends.1, ends.0) {
            left_of(was.count(x), gone.count(x.3))
        } else {
            was.count(x)
        }
}

/// Of the edges between the ends, `now` lacks as many as `was` had that `given` has and `rest`
/// no longer does; of the others, none.
spec fn plucked(now: Multiset<Edge>, was: Multiset<Edge>, ends: (NodeId, Label, NodeId), given: Multiset<Seq<u8>>, rest: Multiset<Seq<u8>>) -> bool {
    forall|x: Edge| #[trigger] now.count(x) + (if between(x, ends.0, ends.1, ends.2) { (given.count(x.3) - rest.count(x.3)) as int } else { 0 })
        == was.count(x)
}

/// Taking edge `x`, whose value is one of `rest`, away as well.
proof fn lemma_plucked_one(now: Multiset<Edge>, was: Multiset<Edge>, ends: (NodeId, Label, NodeId), given: Multiset<Seq<u8>>, rest: Multiset<Seq<u8>>, x: Edge)
    requires
        plucked(now, was, ends, given, rest),
        between(x, ends.0, ends.1, ends.2),
        now.count(x) > 0,
        rest.count(x.3) > 0,
    ensures
        plucked(now.remove(x), was, ends, given, rest.remove(x.3)),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (after, less) = (now.remove(x), rest.remove(x.3));
    assert forall|y: Edge| #[trigger] after.count(y)
        + (if between(y, ends.0, ends.1, ends.2) { (given.count(y.3) - less.count(y.3)) as int } else { 0 }) == was.count(y) by {
        assert(now.count(y) + (if between(y, ends.0, ends.1, ends.2) { (given.count(y.3) - rest.count(y.3)) as int } else { 0 }) == was.count(y));
        if between(y, ends.0, ends.1, ends.2) && y.3 == x.3 {
            assert(y == x);
        }
    }
}

/// Nothing more to take: no value is left, or no edge carrying one.
proof fn lemma_plucked_all(now: Multiset<Edge>, was: Multiset<Edge>, ends: (NodeId, Label, NodeId), given: Multiset<Seq<u8>>, rest: Multiset<Seq<u8>>)
    requires
        plucked(now, was, ends, given, rest),
        rest.subset_of(given),
        forall|x: Edge| between(x, ends.0, ends.1, ends.2) && rest.count(x.3) > 0 ==> #[trigger] now.count(x) == 0,
    ensures
        without_carrying(now, was, ends, given),
{
    assert forall|x: Edge| #[trigger] now.count(x)
        == if between(x, ends.0, ends.1, ends.2) { left_of(was.count(x), given.count(x.3)) } else { was.count(x) } by {
        assert(rest.count(x.3) <= given.count(x.3));
    }
}

/// As many edges go of one as of the other when each has those of the other seen from the other end.
proof fn lemma_mirrored_len(one: Multiset<Edge>, other: Multiset<Edge>)
    requires
        forall|x: Edge| #[trigger] one.count(x) == other.count(mirror(x)),
    ensures
        one.len() == other.len(),
    decreases one.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if one.len() == 0 {
        assert forall|y: Edge| #[trigger] other.count(y) == 0 by {
            assert(mirror(mirror(y)) == y);
            assert(one.count(mirror(y)) == other.count(mirror(mirror(y))));
        }
        assert(other =~= Multiset::empty());
    } else {
        let x = one.choose();
        assert(one.count(x) > 0);
        let (fewer, less) = (one.remove(x), other.remove(mirror(x)));
        assert forall|y: Edge| #[trigger] fewer.count(y) == less.count(mirror(y)) by {
            assert(one.count(y) == other.count(mirror(y)));
            assert(mirror(mirror(y)) == y && mirror(mirror(x)) == x);
        }
        lemma_mirrored_len(fewer, less);
    }
}

/// The edges between two nodes taken from `was` at one end, then at the other, are as many.
proof fn lemma_plucked_alike(was: Multiset<Edge>, mid: Multiset<Edge>, now: Multiset<Edge>, ends: (NodeId, Label, NodeId), gone: Multiset<Seq<u8>>)
    requires
        ends.0.number() != ends.2.number(),
        forall|x: Edge| #[trigger] was.count(x) == was.count(mirror(x)),
        without_carrying(mid, was, ends, gone),
        without_carrying(now, mid, (ends.2, ends.1, ends.0), gone),
    ensures
        was.len() - mid.len() == mid.len() - now.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (one, other) = (was.sub(mid), mid.sub(now));
    assert(mid.subset_of(was));
    assert(now.subset_of(mid));
    assert forall|x: Edge| #[trigger] one.count(x) == other.count(mirror(x)) by {
        assert(was.count(x) == was.count(mirror(x)));
        assert(mid.count(x) <= was.count(x) && now.count(mirror(x)) <= mid.count(mirror(x)));
    }
    lemma_mirrored_len(one, other);
}

} // verus!

/// Whether every value of `values` is `width` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == all_wide(values@, width as int),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn are_wide(values: &[&[u8]], width: usize) -> bool {
    let mut i = 0;
    // Bound: slice: the values given.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] values@[j])@.len() == width,
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if values[i].len() != width {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Removes, for each of `values`, one edge of `label` from `source` to `target` carrying it,
    /// at both ends, returning how many there were.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when one of `values` is not as wide as `label` declares; then none
    /// is removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            !all_wide(values@, old(self).width_of(label).size() as int)
                ==> r == Err::<u32, Error>(Error::WrongWidth) && final(self).edges() == old(self).edges(),
            all_wide(values@, old(self).width_of(label).size() as int) ==> r is Ok
                && r->Ok_0 + final(self).edges().len() == old(self).edges().len()
                && without_carrying(final(self).edges(), old(self).edges(), (source, label, target), values_in(values@)),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn remove_edges_carrying_inner(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        values: &[&[u8]],
    ) -> Result<u32, Error> {
        let width = self.labels.width(label).len();
        if !are_wide(values, width) {
            return Err(Error::WrongWidth);
        }
        self.stain();
        let tally = self.tally;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = *self;
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost ends = (source, label, target);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(ends));
        let (removed, out_left) = self.pluck(
            (source, Key::new(label, Direction::Outgoing)),
            target,
            Bag::new(values, width),
        );
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(ends));
        let (_, into_left) = self.pluck(
            (target, Key::new(label, Direction::Incoming)),
            source,
            Bag::new(values, width),
        );
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0.counts()));
        let shrunk = tally.shrunk(Counts::new(u64::from(removed), 0, 0));
        self.tally = shrunk;
        #[cfg(verus_keep_ghost)]
        proof! {
            let was = half(&s0, &self.labels, h0, Direction::Outgoing);
            assert(g0.store == s0 && g0.heads@ == h0 && g0.labels == self.labels);
            assert(was == half(&s0, &self.labels, h0, Direction::Incoming));
            assert(half(&self.store, &self.labels, self.heads@, Direction::Outgoing)
                =~= half(&self.store, &self.labels, self.heads@, Direction::Incoming));
            assert(without_carrying(self.edges(), g0.edges(), ends, values_in(values@)));
            assert forall|x: Edge| #[trigger] self.edges().count(x) > 0
                implies was.count((x.0, x.1, x.2, x.3)) > 0 by {}
            lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
            lemma_undirected_through((&self.store, self.heads@), (&s1, h1), (&s0, h0), &self.labels);
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            assert forall|n: NodeId| n.number() < g0.nodes() implies #[trigger] self.state(n) == g0.state(n) by {
                assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
            }
            self.lemma_census_same(&g0);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(*old(self)));
        self.drop_drained(
            (source, label, target),
            Direction::Outgoing,
            (out_left, into_left),
        );
        Ok(removed)
    }

    /// Removes, for each of `values`, one undirected edge of `label` between `a` and `b` carrying
    /// it, at both of its ends, returning how many there were.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when one of `values` is not as wide as `label` declares; then none
    /// is removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            !all_wide(values@, old(self).width_of(label).size() as int)
                ==> r == Err::<u32, Error>(Error::WrongWidth) && final(self).undirected() == old(self).undirected(),
            all_wide(values@, old(self).width_of(label).size() as int) ==> r is Ok
                && (if a == b { 1int } else { 2 }) * r->Ok_0 + final(self).undirected().len() == old(self).undirected().len()
                && unjoined_carrying(final(self).undirected(), old(self).undirected(), (a, label, b), values_in(values@)),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn remove_undirected_edges_carrying_inner(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
        values: &[&[u8]],
    ) -> Result<u32, Error> {
        let width = self.labels.width(label).len();
        if !are_wide(values, width) {
            return Err(Error::WrongWidth);
        }
        self.stain();
        let (removed, left) = self.pluck_joined((a, label, b), values, width);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(*old(self)));
        self.drop_drained((a, label, b), Direction::Undirected, left);
        Ok(removed)
    }

    /// [`Self::remove_undirected_edges_carrying_inner`] of values `width` wide, but that emptied
    /// buckets stay in the nodes' records: also gives what it left of the two buckets.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            width == old(self).width_of(ends.1).size(),
            all_wide(values@, width as int),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            unjoined_carrying(final(self).undirected(), old(self).undirected(), ends, values_in(values@)),
            (if ends.0 == ends.2 { 1int } else { 2 }) * r.0 + final(self).undirected().len() == old(self).undirected().len(),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    fn pluck_joined(
        &mut self,
        ends: (NodeId, Label, NodeId),
        values: &[&[u8]],
        width: usize,
    ) -> (u32, (Left, Left)) {
        let (a, label, b) = ends;
        let tally = self.tally;
        let key = Key::new(label, Direction::Undirected);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = *self;
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost u = Direction::Undirected;
            NodeId::lemma_numbered(a, b);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(ends));
        let (removed, left) = self.pluck((a, key), b, Bag::new(values, width));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
            let ghost gone = values_in(values@);
        }
        let (ends_gone, loops_gone, far_left) = if a.id() == b.id() {
            (u64::from(removed), u64::from(removed), Left::Gone)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost((b, label, a)));
            let (mirrored, far_left) = self.pluck((b, key), a, Bag::new(values, width));
            #[cfg(verus_keep_ghost)]
            proof! {
                let (was, mid, now) = (half(&s0, &self.labels, h0, u), half(&s1, &self.labels, h1, u), half(&self.store, &self.labels, self.heads@, u));
                assert forall|x: Edge| #[trigger] was.count(x) == was.count(mirror(x)) by {}
                lemma_plucked_alike(was, mid, now, ends, gone);
            }
            (u64::from(removed) + u64::from(mirrored), 0, far_left)
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0.counts()));
        let shrunk = tally.shrunk(Counts::new(0, ends_gone, loops_gone));
        self.tally = shrunk;
        #[cfg(verus_keep_ghost)]
        proof! {
            let was = half(&s0, &self.labels, h0, u);
            assert(g0.store == s0 && g0.heads@ == h0 && g0.labels == self.labels);
            assert(unjoined_carrying(self.undirected(), g0.undirected(), ends, gone));
            assert(half(&self.store, &self.labels, self.heads@, Direction::Outgoing) == half(&s0, &self.labels, h0, Direction::Outgoing));
            assert(half(&self.store, &self.labels, self.heads@, Direction::Incoming) == half(&s0, &self.labels, h0, Direction::Incoming));
            assert forall|x: Edge| #[trigger] self.edges().count(x) > 0
                implies g0.edges().count((x.0, x.1, x.2, x.3)) > 0 by {}
            lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
            assert forall|x: Edge| #[trigger] self.undirected().count(x) == self.undirected().count(mirror(x)) by {
                assert(was.count(x) == was.count(mirror(x)));
            }
            lemma_unjoined(&self.store, &s0, self.undirected(), was);
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            assert forall|n: NodeId| n.number() < g0.nodes() implies #[trigger] self.state(n) == g0.state(n) by {
                assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
            }
            self.lemma_census_same(&g0);
        }
        (removed, (left, far_left))
    }

    /// Removes from `at.0`'s bucket of key `at.1`, for each value of `bag`, one edge with `other`
    /// at the other end carrying it, returning how many there were and what that left of the
    /// bucket: the half of the key's direction loses edges of `ends.1` from `ends.0` to `ends.2`,
    /// which those are. The bucket moves to a smaller place if that leaves it far from full, a hub
    /// as each of its leaves goes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(ends): Ghost<(NodeId, Label, NodeId)>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            sides(at, other, ends),
            bag.wf(),
            bag.width_of() == old(self).labels.width_of(at.1.label_of()).size(),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            sound(&final(self).store, &final(self).labels, final(self).heads@),
            final(self).scratch.ready(),
            final(self).labels == old(self).labels,
            final(self).store.id() == old(self).store.id(),
            labeled(&final(self).labels, final(self).heads@),
            without_carrying(half(&final(self).store, &final(self).labels, final(self).heads@, at.1.direction_of()),
                half(&old(self).store, &old(self).labels, old(self).heads@, at.1.direction_of()), ends, bag.rest()),
            rest_kept(&final(self).store, &old(self).store, &old(self).labels, final(self).heads@, old(self).heads@, at.1.direction_of()),
            fewer(half(&final(self).store, &final(self).labels, final(self).heads@, at.1.direction_of()),
                half(&old(self).store, &old(self).labels, old(self).heads@, at.1.direction_of()), r.0 as nat, ends),
            marks_kept(&final(self).store, &old(self).store),
            final(self).store.nodes() == old(self).store.nodes(),
    ))]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the edges go"
    )]
    fn pluck(&mut self, at: (NodeId, Key), other: NodeId, bag: Bag<'_>) -> (u32, Left) {
        let (node, key) = at;
        let mut bag = bag;
        let width = self.labels.width(key.label());
        let mut room = [0; MAX_LEN];
        let Some(value) = room.get_mut(..width.len()) else {
            return (0, Left::Gone);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = node.number() as int;
            let ghost d = key.direction_of();
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost labels = self.labels;
            let ghost w = self.labels.width_of(key.label_of());
            let ghost given = bag.rest();
            let ghost was = half(&s0, &labels, h0, d);
            lemma_sides(at, other, ends);
        }
        let Some(mut bucket) = self.bucket(node, key) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_lacks(&s0, &labels, h0, (n, key), other.number(), ends, Want::Target);
                assert(without_carrying(was, was, ends, given));
            }
            return (0, Left::Gone);
        };
        let mut removed = 0_u32;
        let mut past = 0;
        let mut hint = None;
        let mut last = None;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost len0 = bucket.edges_in(&s0, w).len();
            self.lemma_bucket_of(n, key);
            bucket.lemma_count(&s0, n, w);
        }
        // Bound: argument: the values given, one taken each time.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.spills == old(self).spills,
            self.postings == old(self).postings,
            self.columns == old(self).columns,
            sound(&self.store, &self.labels, self.heads@),
            self.scratch.ready(),
            self.labels == labels,
            old(self).labels == labels && old(self).store == s0 && old(self).heads@ == h0,
            labeled(&self.labels, self.heads@),
            has_key(self.heads@, n, key),
            n == node.number() && at == (node, key) && d == key.direction_of(),
            sides(at, other, ends),
            w == labels.width_of(key.label_of()),
            width == w,
            value@.len() == w.size(),
            bucket == bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key)),
            hint matches Some(s) ==> bucket.spot_in(&self.store, s, w),
            last matches Some(s) ==> bucket.lists(&self.store, s),
            bag.wf(),
            bag.width_of() == w.size(),
            bag.rest().subset_of(given),
            was == half(&s0, &labels, h0, d),
            plucked(half(&self.store, &self.labels, self.heads@, d), was, ends, given, bag.rest()),
            rest_kept(&self.store, &s0, &labels, self.heads@, h0, d),
            removed + bucket.edges_in(&self.store, w).len() == len0,
            fewer(half(&self.store, &self.labels, self.heads@, d), was, removed as nat, ends),
            len0 <= u32::MAX,
            marks_kept(&self.store, &s0) && self.store.nodes() == s0.nodes() && self.store.id() == s0.id(),
        ensures
            without_carrying(half(&self.store, &self.labels, self.heads@, d), was, ends, given),
        decreases bag.rest().len(),
        ))]
        loop {
            if bag.is_empty() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(bag.rest() =~= Multiset::empty());
                    lemma_plucked_all(half(&self.store, &self.labels, self.heads@, d), was, ends, given, bag.rest());
                }
                break;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_bucket_of(n, key);
                lemma_sides(at, other, ends);
            }
            let near = match hint.take() {
                Some(from) => {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(n), Ghost(w));
                    bucket.find_back(&self.store, from, other.id(), Want::Among(&bag))
                }
                None => None,
            };
            let spot = if let Some(spot) = near {
                spot
            } else {
                // Done with the leaf, or the array: joined to the next now, or it would stay.
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(key));
                let settled = self.settle_last(bucket, width, last.take());
                bucket = settled;
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_bucket_of(n, key);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(w));
                let far = bucket.find_past(&self.store, other.id(), Want::Among(&bag), past);
                let Some((spot, leaves)) = far else {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_lacks(&self.store, &self.labels, self.heads@, (n, key), other.number(), ends, Want::Among(&bag));
                        lemma_plucked_all(half(&self.store, &self.labels, self.heads@, d), was, ends, given, bag.rest());
                    }
                    break;
                };
                past = leaves;
                spot
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                bucket.lemma_spot(&self.store, n, spot, w);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(w));
            bucket.read(&self.store, spot, value);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                let ghost now = half(&before.store, &labels, before.heads@, d);
                let ghost rest = bag.rest();
                let ghost e = bucket.edge_in(&self.store, spot, w);
                let ghost x = edge_of(n, key, e);
                assert(bucket.edges_in(&self.store, w).len() > 0);
            }
            bag.take(value);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(key), Ghost((n, key, spot)));
            let edited = self.apply(bucket, spot, Change::Remove(width));
            bucket = edited;
            hint = spot.earlier();
            last = Some(spot);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(now.count(x) > 0);
                assert(between(x, ends.0, ends.1, ends.2));
                assert(x.3 == value@);
                lemma_plucked_one(now, was, ends, given, rest, x);
                lemma_one_fewer(half(&self.store, &self.labels, self.heads@, d), now, was, removed as nat, x, ends);
            }
            removed += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key));
        let settled = self.settle_last(bucket, width, last);
        bucket = settled;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key));
        let left = self.settle_drained(bucket, (width, other.id()), removed);
        (removed, left)
    }

    /// Moves `bucket`, node `node`'s of `key`, to a smaller place if removals left it far from
    /// full, the graph's edges as they were, and gives it back: a hub checks the leaf of `last`,
    /// where an edge was removed; with none removed since the last check nothing is to do.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            has_key(old(self).heads@, node, key),
            bucket == bucket_at(&old(self).store, old(self).heads@, node, key_at(old(self).heads@, node, key)),
            width == old(self).labels.width_of(key.label_of()),
            last matches Some(s) ==> bucket.lists(&old(self).store, s),
        ensures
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
            rest_kept(&final(self).store, &old(self).store, &old(self).labels, final(self).heads@, old(self).heads@, key.direction_of()),
            marks_kept(&final(self).store, &old(self).store),
            final(self).store.nodes() == old(self).store.nodes(),
            has_key(final(self).heads@, node, key),
            r == bucket_at(&final(self).store, final(self).heads@, node, key_at(final(self).heads@, node, key)),
            r.edges_in(&final(self).store, width).len() == bucket.edges_in(&old(self).store, width).len(),
    ))]
    fn settle_last(&mut self, bucket: Bucket, width: Width, last: Option<Spot>) -> Bucket {
        let Some(spot) = last else {
            return bucket;
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(key), Ghost((node, key, Spot::Index(0))));
        let settled = self.settle_at(bucket, (width, Removed::At(spot)));
        #[cfg(verus_keep_ghost)]
        proof! {
            bucket.edges_in(&old(self).store, width).to_multiset_ensures();
            settled.edges_in(&self.store, width).to_multiset_ensures();
        }
        settled
    }
}
