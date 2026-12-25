//! Adding many edges at once by sorting their halves and merging each run of them into the
//! bucket it goes to, made first when its node has none.
//!
//! Each bucket is then read and written once for all its edges, rather than once an edge, which
//! is what a large batch gains; what it costs is the sorting, and the memory the halves take
//! while it lasts.

#[cfg(verus_keep_ghost)]
use super::super::model::*;
use super::batch::AHEAD;
#[cfg(verus_keep_ghost)]
use super::batch::lemma_grown;
#[cfg(verus_keep_ghost)]
use super::run::run_of;
use super::{Graph, Half, Source, run_end};
#[cfg(verus_keep_ghost)]
use super::{
    Seen, alike, gain, in_order, lemma_run, lemma_run_gain, lemma_total_append, seen_all,
    sorts_before, span, starts, total,
};
use crate::bucket::{Bucket, PAGES_PER_EDGE};
#[cfg(verus_keep_ghost)]
use crate::bucket::{pairs, sorted as rising};
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::edge::{Direction, Key};
use crate::error::Error;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::room_of;
#[cfg(verus_keep_ghost)]
use crate::store::MAX_PAGES;
use crate::store::ids::{Ids, Targets};
use crate::store::le;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Edges of a laid out run, from the `from`th on, are those of the parts of the run's targets
/// and values from there on.
proof fn lemma_pairs_part(targets: Seq<u32>, values: Seq<u8>, w: int, from: int, n: int)
    requires
        0 <= from,
        0 <= n,
        from + n <= targets.len(),
        0 <= w,
        values.len() == w * targets.len(),
    ensures
        0 <= w * from,
        0 <= w * n,
        w * from + w * n <= values.len(),
        pairs(targets.subrange(from, from + n), values.subrange(w * from, w * from + w * n), w)
            == pairs(targets, values, w).subrange(from, from + n),
{
    let len = targets.len() as int;
    assert(0 <= w * from && 0 <= w * n && w * from + w * n <= w * len) by (nonlinear_arith)
        requires 0 <= w, 0 <= from, 0 <= n, from + n <= len;
    let part = values.subrange(w * from, w * from + w * n);
    assert forall|k: int| 0 <= k < n implies #[trigger] part.subrange(w * k, w * k + w)
        == values.subrange(w * (from + k), w * (from + k) + w) by {
        assert(w * (from + k) == w * from + w * k && 0 <= w * k && w * k + w <= w * n) by (nonlinear_arith)
            requires 0 <= w, 0 <= from, 0 <= k < n;
        assert(part.subrange(w * k, w * k + w) =~= values.subrange(w * (from + k), w * (from + k) + w));
    }
    assert(pairs(targets.subrange(from, from + n), part, w) =~= pairs(targets, values, w).subrange(from, from + n));
}

impl<M: Memory> Graph<M> {
    /// The graph is `before` with the edges `es` put in node `n`'s bucket of `key`: the labels,
    /// the marks and the other halves as they were.
    spec fn swollen(&self, before: &Self, n: int, key: Key, es: Seq<(u32, Seq<u8>)>) -> bool {
        &&& sound(&self.store, &self.labels, self.heads@)
        &&& labeled(&self.labels, self.heads@)
        &&& self.labels == before.labels
        &&& self.scratch.ready()
        &&& self.spills == before.spills
        &&& self.postings == before.postings
        &&& self.columns == before.columns
        &&& self.store.id() == before.store.id()
        &&& self.store.nodes() == before.store.nodes()
        &&& marks_kept(&self.store, &before.store)
        &&& forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&before.store, &before.labels, before.heads@, d)
                .add(if d == key.direction_of() { edges_from(n, key, es) } else { Multiset::empty() })
    }

    /// `b` is node `n`'s bucket of `key`.
    spec fn keeps_at(&self, n: int, key: Key, b: Bucket) -> bool {
        &&& has_key(self.heads@, n, key)
        &&& b == bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key))
    }

    /// The graph, which came from `g0`, is ready to join the run of `sorted` from `run.0` to
    /// `run.1` to the bucket it goes to, those before joined.
    spec fn joining(&self, g0: &Self, sorted: Seq<Half>, run: (int, int)) -> bool {
        let s = seen_all(sorted);
        &&& self.kept_from(g0)
        &&& in_order(s)
        &&& 0 <= run.0 < run.1 <= sorted.len()
        &&& forall|q: int| run.0 <= q < run.1 ==> alike(#[trigger] s[q], s[run.0])
        &&& run.1 == sorted.len() || !alike(s[run.1 - 1], s[run.1])
        &&& starts(s, run.0)
        &&& forall|k: int| 0 <= k < sorted.len() ==> #[trigger] g0.half_ok(sorted[k].seen())
        &&& self.joined_to(g0, s, run.0)
    }

    /// The graph has the halves `g0` had and those of `s` before `at`.
    spec fn joined_to(&self, g0: &Self, s: Seq<Seen>, at: int) -> bool {
        forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(at), |v: Seen| gain(v, d)))
    }

    /// The graph has the halves `g0` had.
    spec fn as_had(&self, g0: &Self) -> bool {
        forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&g0.store, &g0.labels, g0.heads@, d)
    }

    /// The graph `g0` has the halves it had and those of none.
    proof fn lemma_joined_none(&self, s: Seq<Seen>)
        ensures
            self.joined_to(self, s, 0),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&self.store, &self.labels, self.heads@, d).add(total(s.take(0), |v: Seen| gain(v, d))) by {
            assert(total(s.take(0), |v: Seen| gain(v, d)) == Multiset::<Edge>::empty());
            assert(half(&self.store, &self.labels, self.heads@, d).add(Multiset::empty())
                =~= half(&self.store, &self.labels, self.heads@, d));
        }
    }

    /// The edges `a` put in a bucket, and then `b`, are the edges `a + b` put in it.
    proof fn lemma_swollen_then(&self, mid: &Self, before: &Self, n: int, key: Key, a: Seq<(u32, Seq<u8>)>, b: Seq<(u32, Seq<u8>)>)
        requires
            mid.swollen(before, n, key, a),
            self.swollen(mid, n, key, b),
        ensures
            self.swollen(before, n, key, a + b),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        vstd::seq_lib::lemma_multiset_commutative(a, b);
        lemma_edges_add(n, key, a + b, a, b);
        assert forall|m: int| 0 <= m < before.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&before.store, m)
            && tail_of(&self.store, m) == tail_of(&before.store, m) by {
            assert(mark_of(&self.store, m) == mark_of(&mid.store, m) && tail_of(&self.store, m) == tail_of(&mid.store, m));
            assert(mark_of(&mid.store, m) == mark_of(&before.store, m) && tail_of(&mid.store, m) == tail_of(&before.store, m));
        }
        assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&before.store, &before.labels, before.heads@, d)
                .add(if d == key.direction_of() { edges_from(n, key, a + b) } else { Multiset::empty() }) by {
            let more = |es: Seq<(u32, Seq<u8>)>| if d == key.direction_of() { edges_from(n, key, es) } else { Multiset::<Edge>::empty() };
            assert(half(&self.store, &self.labels, self.heads@, d) == half(&mid.store, &mid.labels, mid.heads@, d).add(more(b)));
            assert(half(&mid.store, &mid.labels, mid.heads@, d) == half(&before.store, &before.labels, before.heads@, d).add(more(a)));
            assert(half(&self.store, &self.labels, self.heads@, d)
                =~= half(&before.store, &before.labels, before.heads@, d).add(more(a + b)));
        }
    }

    /// Putting the next edges `es` of the run of `sorted` from `from.0`, those from `from.1` on,
    /// joins their halves.
    proof fn lemma_swollen_joins(&self, before: &Self, g0: &Self, sorted: Seq<Half>, from: int, es: Seq<(u32, Seq<u8>)>, n: u32, key: Key)
        requires
            before.kept_from(g0),
            before.joined_to(g0, seen_all(sorted), from),
            self.swollen(before, n as int, key, es),
            0 <= from,
            from + es.len() <= sorted.len(),
            es == run_of(sorted, from, from + es.len()),
            forall|q: int| from <= q < from + es.len() ==> (#[trigger] sorted[q]).node == n && sorted[q].key == key,
        ensures
            self.kept_from(g0),
            self.joined_to(g0, seen_all(sorted), from + es.len()),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        let s = seen_all(sorted);
        let to = from + es.len();
        assert forall|m: int| 0 <= m < g0.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&g0.store, m)
            && tail_of(&self.store, m) == tail_of(&g0.store, m) by {
            assert(mark_of(&self.store, m) == mark_of(&before.store, m) && tail_of(&self.store, m) == tail_of(&before.store, m));
            assert(mark_of(&before.store, m) == mark_of(&g0.store, m) && tail_of(&before.store, m) == tail_of(&g0.store, m));
        }
        assert forall|j: int| 0 <= j < es.len() implies (#[trigger] s[from + j]).0 == n && s[from + j].1 == key
            && es[j] == (s[from + j].2, s[from + j].3) by {
            assert(s[from + j] == sorted[from + j].seen());
        }
        assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(to), |v: Seen| gain(v, d))) by {
            lemma_run_gain(s, from, es, n, key, d);
            lemma_total_append(s.take(from), s.subrange(from, to), |v: Seen| gain(v, d));
            assert(s.take(from) + s.subrange(from, to) =~= s.take(to));
            assert(half(&before.store, &before.labels, before.heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(from), |v: Seen| gain(v, d))));
            assert(half(&self.store, &self.labels, self.heads@, d)
                =~= half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(to), |v: Seen| gain(v, d))));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Puts the halves `sorted` in the buckets they go to, a run at a time. When one cannot take
    /// its run, the runs before it are taken out again and the halves are as they were.
    ///
    /// # Errors
    ///
    /// As adding the edges one at a time would fail, but maybe with an error of another edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            origin.holds(sorted@),
            old(self).kept_from(old(self)),
            in_order(seen_all(sorted@)),
            forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] old(self).half_ok(sorted@[k].seen()),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).kept_from(old(self)),
            r is Ok ==> old(self).live_halves(seen_all(sorted@))
                && forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d).add(total(seen_all(sorted@), |v: Seen| gain(v, d))),
            r is Err ==> forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
    ))]
    pub(super) fn join_runs(&mut self, sorted: &[Half], origin: Source<'_>) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost len = s.len() as int;
            let ghost g0 = *self;
            self.lemma_joined_none(s);
        }
        let mut room = (Vec::new(), Vec::new());
        let mut hinted: usize = 0;
        let mut at: usize = 0;
        // Bound: slice: `at` walks `sorted`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s == seen_all(sorted@),
                len == sorted@.len(),
                origin.holds(sorted@),
                in_order(s),
                g0 == *old(self),
                forall|k: int| 0 <= k < len ==> #[trigger] g0.half_ok(sorted@[k].seen()),
                self.kept_from(&g0),
                0 <= at <= len,
                at == len || starts(s, at as int),
                self.joined_to(&g0, s, at as int),
                forall|p: int| 0 <= p < at ==> mark_of(&g0.store, (#[trigger] s[p]).0 as int) == 0,
            decreases len - at,
        ))]
        while at < sorted.len() {
            if at >= hinted {
                hinted = self.hint_runs(sorted, at);
            }
            let end = run_end(sorted, at);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(g0));
            let joined = self.join_run(sorted, (at, end), (&mut room.0, &mut room.1), origin);
            joined?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|p: int| 0 <= p < end implies mark_of(&g0.store, (#[trigger] s[p]).0 as int) == 0 by {
                    if p >= at {
                        assert(alike(s[p], s[at as int]));
                    }
                }
            }
            at = end;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(s.take(len) =~= s);
            assert forall|p: int| 0 <= p < len implies (#[trigger] s[p]).0 < g0.store.nodes() && s[p].2 < g0.store.nodes()
                && mark_of(&g0.store, s[p].0 as int) == 0 by {
                assert(g0.half_ok(sorted@[p].seen()));
            }
        }
        Ok(())
    }

    /// Hints the memory at what joining the [`AHEAD`] runs of `sorted` from `from` on reads:
    /// first their nodes' records, then, found in those, their buckets. Returns where the runs
    /// after them start.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(&self.store, &self.labels, self.heads@),
            from < sorted@.len(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves the indices in bounds"
    )]
    fn hint_runs(&self, sorted: &[Half], from: usize) -> usize {
        if !self.far() {
            return sorted.len();
        }
        let mut firsts = [from; AHEAD];
        let mut at = from;
        let mut n = 0;
        // Bound: constant: `AHEAD` runs.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                sound(&self.store, &self.labels, self.heads@),
                n <= AHEAD,
                firsts@.len() == AHEAD,
                forall|k: int| 0 <= k < AHEAD ==> #[trigger] firsts@[k] < sorted@.len(),
            decreases AHEAD - n,
        ))]
        while n < AHEAD && at < sorted.len() {
            firsts[n] = at;
            self.hint_record(NodeId::new(sorted[at].node));
            at = run_end(sorted, at);
            n += 1;
        }
        let mut k = 0;
        // Bound: constant: `AHEAD` runs.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                sound(&self.store, &self.labels, self.heads@),
                n <= AHEAD,
                firsts@.len() == AHEAD,
                forall|j: int| 0 <= j < AHEAD ==> #[trigger] firsts@[j] < sorted@.len(),
            decreases n - k,
        ))]
        while k < n {
            let first = sorted[firsts[k]];
            if let Some(bucket) = self.bucket(NodeId::new(first.node), first.key) {
                bucket.hint(&self.store);
            }
            k += 1;
        }
        at
    }

    /// Puts the run of `sorted` from `run.0` to `run.1` in the bucket it goes to, made first when
    /// its node has none, or, when it cannot, takes the halves before the run out again.
    ///
    /// # Errors
    ///
    /// As [`Self::goes_to`], [`Self::grow_for`] and [`Self::join_next`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(g0): Ghost<Self>
        requires
            origin.holds(sorted@),
            old(self).joining(&g0, sorted@, (run.0 as int, run.1 as int)),
        ensures
            final(self).kept_from(&g0),
            r is Ok ==> final(self).joined_to(&g0, seen_all(sorted@), run.1 as int)
                && mark_of(&g0.store, sorted@[run.0 as int].node as int) == 0,
            r is Err ==> final(self).as_had(&g0),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn join_run(
        &mut self,
        sorted: &[Half],
        run: (usize, usize),
        room: (&mut Vec<u8>, &mut Vec<u8>),
        origin: Source<'_>,
    ) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost (at, end) = (run.0 as int, run.1 as int);
            let ghost first = sorted@[at];
            assert(s[at] == first.seen());
            assert(g0.half_ok(first.seen()));
            lemma_run(s, at, end);
        }
        let found = match self.goes_to(sorted[run.0]) {
            Ok(found) => found,
            Err(error) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(g0));
                self.unload(sorted, run.0, origin);
                return Err(error);
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(mark_of(&self.store, first.node as int) == mark_of(&g0.store, first.node as int));
        }
        if let Some(bucket) = found {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(g0));
            let joined = self.join_into(bucket, sorted, run, room, origin);
            return joined;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0));
        let grown = self.grow_or_undo(sorted, run, origin);
        grown?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            assert forall|q: int| at <= q < end implies (#[trigger] s[q]).3.len()
                == self.labels.width_of(s[at].1.label_of()).size() by {
                assert(g0.half_ok(sorted@[q].seen()));
                assert(alike(s[q], s[at]));
            }
            assert forall|a: int, b: int| at <= a <= b < end implies (#[trigger] s[a]).2 <= (#[trigger] s[b]).2 by {
                assert(sorts_before(s[a], s[b]));
                assert(alike(s[a], s[at]) && alike(s[b], s[at]));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0));
        self.fill_run(sorted, run, room, origin);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(end), |v: Seen| gain(v, d))) by {
                lemma_total_append(s.take(at), s.subrange(at, end), |v: Seen| gain(v, d));
                assert(s.take(at) + s.subrange(at, end) =~= s.take(end));
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(half(&before.store, &before.labels, before.heads@, d)
                    == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(at), |v: Seen| gain(v, d))));
                assert(half(&self.store, &self.labels, self.heads@, d)
                    =~= half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(end), |v: Seen| gain(v, d))));
            }
        }
        Ok(())
    }

    /// The bucket `first`'s run goes to, or none when its node, which has room for it, lacks it.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::Deleted`] or [`Error::Deleting`] when its node is not a
    /// live one, [`Error::TooManyKeys`] when the node has no room for the bucket it lacks.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
        ensures
            r matches Ok(found) ==> {
                &&& mark_of(&self.store, first.node as int) == 0
                &&& match found {
                    Some(b) => self.keeps_at(first.node as int, first.key, b),
                    None => !has_key(self.heads@, first.node as int, first.key)
                        && room_of(self.store.record_bytes(first.node as int)) >= 1,
                }
            },
    ))]
    #[inline]
    fn goes_to(&self, first: Half) -> Result<Option<Bucket>, Error> {
        let Some(record) = Record::read(&self.store, first.node) else {
            return Err(Error::UnknownNode);
        };
        if record.mark() != 0 {
            return Err(Self::refused(record.mark()));
        }
        let found = self.find_key(&record, first.key);
        #[cfg(verus_keep_ghost)]
        proof! {
            record.lemma_room(&self.store);
            record.lemma_mark(&self.store);
        }
        if found.is_none() && !record.has_room_for(1) {
            return Err(Error::TooManyKeys);
        }
        Ok(found)
    }

    /// Puts the run of `sorted` from `run.0` to `run.1`, laid out in `room`, in `bucket`, or,
    /// when it cannot, takes the halves of `sorted` put in so far out again.
    ///
    /// # Errors
    ///
    /// As [`Self::join_next`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(g0): Ghost<Self>
        requires
            origin.holds(sorted@),
            old(self).joining(&g0, sorted@, (run.0 as int, run.1 as int)),
            old(self).keeps_at(sorted@[run.0 as int].node as int, sorted@[run.0 as int].key, bucket),
        ensures
            final(self).kept_from(&g0),
            r is Ok ==> final(self).joined_to(&g0, seen_all(sorted@), run.1 as int),
            r is Err ==> final(self).as_had(&g0),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn join_into(
        &mut self,
        mut bucket: Bucket,
        sorted: &[Half],
        run: (usize, usize),
        room: (&mut Vec<u8>, &mut Vec<u8>),
        origin: Source<'_>,
    ) -> Result<(), Error> {
        let (at, end) = run;
        let (targets, values) = room;
        let width = self.labels.width(sorted[at].label()).len();
        let ids = Ids::holding(sorted[end - 1].other);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost (n, key) = (sorted@[at as int].node, sorted@[at as int].key);
            let ghost w = width as int;
            let ghost all = run_of(sorted@, at as int, end as int);
            self.labels.lemma_narrow(key.label_of());
            assert forall|q: int| at <= q < end implies (#[trigger] sorted@[q]).node == n && sorted@[q].key == key
                && sorted@[q].value@.len() == w by {
                assert(alike(s[q], s[at as int]));
                assert(g0.half_ok(sorted@[q].seen()));
            }
            assert forall|a: int, b: int| at <= a <= b < end implies (#[trigger] sorted@[a]).other <= (#[trigger] sorted@[b]).other by {
                assert(sorts_before(s[a], s[b]));
                assert(alike(s[a], s[at as int]) && alike(s[b], s[at as int]));
            }
            assert(rising(all));
        }
        // An edge alone is put in as it is.
        let count = end - at;
        if count > 1 {
            if count.checked_mul(4 + width).is_none() {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(g0));
                self.unload(sorted, at, origin);
                return Err(Error::BucketFull);
            }
            origin.lay(sorted, run, (width, ids), targets, values);
        }
        let laid = Targets::new(targets.as_slice(), ids);
        let mut q = at;
        // Bound: slice: the run lies in `sorted`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s == seen_all(sorted@),
                origin.holds(sorted@),
                forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] g0.half_ok(sorted@[k].seen()),
                at <= q <= end <= sorted@.len(),
                count == end - at,
                w == width,
                w <= 32,
                all == run_of(sorted@, at as int, end as int),
                rising(all),
                forall|k: int| at <= k < end ==> (#[trigger] sorted@[k]).node == n && sorted@[k].key == key
                    && sorted@[k].value@.len() == w,
                self.labels.width_of(key.label_of()).size() == w,
                self.kept_from(&g0),
                self.joined_to(&g0, s, q as int),
                self.keeps_at(n as int, key, bucket),
                count > 1 ==> laid@.len() == count && values@.len() == w * count && pairs(laid@, values@, w) == all,
            decreases end - q,
        ))]
        while q < end {
            let left = end - q;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                if left > 1 {
                    let _len = values@.len();
                    lemma_pairs_part(laid@, values@, w, q - at, left as int);
                    assert(all.subrange(q - at, count as int) =~= run_of(sorted@, q as int, end as int));
                }
            }
            let rest = if left > 1 {
                let _len = values.len();
                (
                    laid.part(q - at, left),
                    le::slice(values.as_slice(), width * (q - at), width * left),
                )
            } else {
                (Targets::none(), le::slice(&[], 0, 0))
            };
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n as int), Ghost(key));
            let next = self.join_next(bucket, sorted, (q, end), rest, origin);
            match next {
                Ok((grown, taken)) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_swollen_joins(&before, &g0, sorted@, q as int, run_of(sorted@, q as int, q + taken), n, key);
                    }
                    bucket = grown;
                    q += taken;
                }
                Err(error) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(run_of(sorted@, q as int, q as int) =~= Seq::<(u32, Seq<u8>)>::empty());
                        self.lemma_swollen_joins(&before, &g0, sorted@, q as int, Seq::empty(), n, key);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(g0));
                    self.unload(sorted, q, origin);
                    return Err(error);
                }
            }
        }
        Ok(())
    }

    /// Puts the next edges of the run of `sorted` that ends at `run.1`, those from `run.0` on, in
    /// `bucket`: as many as merge into it at once out of `rest`, all that are left laid out when
    /// they are more than one, or else the first. Returns the bucket as it is then and how many
    /// went in.
    ///
    /// # Errors
    ///
    /// [`Error::BucketFull`] when the bucket takes no edge more, or not so many,
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when the memory cannot grow.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            origin.holds(sorted@),
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            labeled(&old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            old(self).keeps_at(n, key, bucket),
            run.0 < run.1 <= sorted@.len(),
            old(self).labels.width_of(key.label_of()).size() <= 32,
            sorted@[run.0 as int].node == n,
            sorted@[run.0 as int].value@.len() == old(self).labels.width_of(key.label_of()).size(),
            rising(run_of(sorted@, run.0 as int, run.1 as int)),
            run.1 - run.0 > 1 ==> rest.1@.len() == old(self).labels.width_of(key.label_of()).size() * rest.0@.len()
                && pairs(rest.0@, rest.1@, old(self).labels.width_of(key.label_of()).size() as int)
                    == run_of(sorted@, run.0 as int, run.1 as int),
        ensures
            match r {
                Ok((b, taken)) => 1 <= taken <= run.1 - run.0
                    && final(self).swollen(old(self), n, key, run_of(sorted@, run.0 as int, run.0 + taken))
                    && final(self).keeps_at(n, key, b),
                Err(_) => final(self).swollen(old(self), n, key, Seq::empty()),
            },
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn join_next(
        &mut self,
        bucket: Bucket,
        sorted: &[Half],
        run: (usize, usize),
        rest: (Targets<'_>, &[u8]),
        origin: Source<'_>,
    ) -> Result<(Bucket, usize), Error> {
        let mut bucket = bucket;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (from, end) = (run.0 as int, run.1 as int);
            let ghost all = run_of(sorted@, from, end);
            let ghost none = Seq::<(u32, Seq<u8>)>::empty();
            self.lemma_bucket_of(n, key);
            self.lemma_key_of(n, key, bucket);
            self.lemma_swollen_none(n, key);
        }
        if run.1 - run.0 > 1 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(all.len() == rest.0@.len());
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(key));
            let swollen = self.swell_into(bucket, rest);
            let (grown, taken) = swollen?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(all.take(taken as int) =~= run_of(sorted@, from, from + taken));
            }
            if taken > 0 {
                return Ok((grown, taken));
            }
            bucket = grown;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
            assert(run_of(sorted@, from, from) =~= none);
            assert(mid.swollen(old(self), n, key, none));
            mid.lemma_key_of(n, key, bucket);
        }
        let half = sorted[run.0];
        let width = self.labels.width(bucket.key().label()).len();
        let Some(value) = origin.value(&half, width) else {
            return Err(Error::WrongWidth);
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key));
        let put = self.put_one(
            bucket,
            (NodeId::new(half.node), NodeId::new(half.other)),
            value,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            let e = (half.other, value@);
            let es = if put is Ok { seq![e] } else { none };
            self.lemma_swollen_then(&mid, old(self), n, key, none, es);
            assert(none + es =~= es);
            assert(run_of(sorted@, from, from + 1) =~= seq![e]);
        }
        Ok((put?, 1))
    }

    /// Merges as many of the first edges of `run`, sorted, into `bucket` as go in at once, and
    /// returns the bucket as it is then and how many: none when they go in for less one at a time.
    ///
    /// # Errors
    ///
    /// As [`Self::join_next`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            labeled(&old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            old(self).keeps_at(n, key, bucket),
            run.1@.len() == old(self).labels.width_of(key.label_of()).size() * run.0@.len(),
            rising(pairs(run.0@, run.1@, old(self).labels.width_of(key.label_of()).size() as int)),
        ensures
            match r {
                Ok((b, taken)) => taken <= run.0@.len()
                    && final(self).swollen(old(self), n, key,
                        pairs(run.0@, run.1@, old(self).labels.width_of(key.label_of()).size() as int).take(taken as int))
                    && final(self).keeps_at(n, key, b),
                Err(_) => final(self).swollen(old(self), n, key, Seq::empty()),
            },
    ))]
    fn swell_into(
        &mut self,
        bucket: Bucket,
        run: (Targets<'_>, &[u8]),
    ) -> Result<(Bucket, usize), Error> {
        let mut bucket = bucket;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_key_of(n, key, bucket);
            self.lemma_swollen_none(n, key);
            self.labels.lemma_narrow(key.label_of());
        }
        let width = self.labels.width(bucket.key().label());
        let Ok(edges) = u32::try_from(run.0.len()) else {
            return Err(Error::BucketFull);
        };
        let Some(pages) = bucket.swell_pages(edges, width.len()) else {
            return Err(Error::BucketFull);
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key), Ghost(bucket));
        let ensured = self.ensure_for(pages);
        ensured?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
            let ghost i = key_at(h1, n, key);
            let ghost mid = *self;
            let ghost all = pairs(run.0@, run.1@, width.size() as int);
            self.lemma_bucket_of(n, key);
            assert(bucket.swells(s1.spare() as int, run.0@.len() as int, width.size() as int));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let taken = bucket.swell(&mut self.store, &mut self.scratch, run, width);
        #[cfg(verus_keep_ghost)]
        proof! {
            let es = all.take(taken as int);
            if taken > 0 {
                lemma_took_all(&self.store, &s1, &self.labels, h1, (n, i), bucket, es);
                self.heads@ = edit(h1, n, i, bucket.head_of());
                lemma_edit_keys(&self.labels, h1, n, i, bucket.head_of());
                lemma_key_at(&self.store, &self.labels, self.heads@, n, i);
                assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&s1, &self.labels, h1, d)
                        .add(if d == key.direction_of() { edges_from(n, key, es) } else { Multiset::empty() }) by {
                    broadcast use vstd::multiset::group_multiset_axioms;
                    if d != key.direction_of() {
                        assert(half(&self.store, &self.labels, self.heads@, d) == half(&s1, &self.labels, h1, d));
                        assert(half(&s1, &self.labels, h1, d).add(Multiset::empty()) =~= half(&s1, &self.labels, h1, d));
                    }
                }
            } else {
                assert(es =~= Seq::empty());
                mid.lemma_swollen_none(n, key);
            }
            self.lemma_swollen_then(&mid, old(self), n, key, Seq::empty(), es);
            assert(Seq::<(u32, Seq<u8>)>::empty() + es =~= es);
        }
        Ok((bucket, taken))
    }

    /// Puts the edge from `ends.0` to `ends.1` carrying `value` in `bucket`, and returns the
    /// bucket as it is then.
    ///
    /// # Errors
    ///
    /// As [`Self::join_next`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            labeled(&old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            old(self).keeps_at(n, key, bucket),
            n == ends.0.number(),
            value@.len() == old(self).labels.width_of(key.label_of()).size(),
        ensures
            match r {
                Ok(b) => final(self).swollen(old(self), n, key, seq![(ends.1.number(), value@)])
                    && final(self).keeps_at(n, key, b),
                Err(_) => final(self).swollen(old(self), n, key, Seq::empty()),
            },
    ))]
    fn put_one(
        &mut self,
        bucket: Bucket,
        ends: (NodeId, NodeId),
        value: &[u8],
    ) -> Result<Bucket, Error> {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key), Ghost(bucket));
        let ensured = self.ensure_for(PAGES_PER_EDGE);
        ensured?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key));
        let full = self.full(Some(bucket));
        if full {
            return Err(Error::BucketFull);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key));
        let bucket = self.put_into(bucket, ends, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            let e = (ends.1.number(), value@);
            let es = seq![e];
            let none = Seq::<(u32, Seq<u8>)>::empty();
            assert(es.drop_last() =~= none);
            assert(edges_from(n, key, es) == edges_from(n, key, none).insert(edge_of(n, key, e)));
            assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&mid.store, &mid.labels, mid.heads@, d)
                    .add(if d == key.direction_of() { edges_from(n, key, es) } else { Multiset::empty() }) by {
                broadcast use vstd::multiset::group_multiset_axioms;
                let was = half(&mid.store, &mid.labels, mid.heads@, d);
                if d == key.direction_of() {
                    assert(was.insert(edge_of(n, key, e)) =~= was.add(edges_from(n, key, es)));
                } else {
                    assert(half(&self.store, &self.labels, self.heads@, d) == was);
                    assert(was.add(Multiset::empty()) =~= was);
                }
            }
            self.lemma_swollen_then(&mid, old(self), n, key, none, es);
            assert(none + es =~= es);
        }
        Ok(bucket)
    }

    /// Makes sure `pages` can be taken, the buckets staying as they are.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when the memory cannot grow.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<int>, Ghost(key): Ghost<Key>, Ghost(bucket): Ghost<Bucket>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            labeled(&old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            old(self).keeps_at(n, key, bucket),
            pages <= MAX_PAGES,
        ensures
            r is Ok ==> final(self).store.spare() >= pages,
            final(self).swollen(old(self), n, key, Seq::empty()),
            final(self).keeps_at(n, key, bucket),
    ))]
    #[inline]
    fn ensure_for(&mut self, pages: u64) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_bucket_of(n, key);
            self.lemma_swollen_none(n, key);
        }
        let ensured = self.store.ensure(pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_grown(&self.store, &old(self).store, &self.labels, self.heads@);
            assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d)
                    .add(if d == key.direction_of() { edges_from(n, key, Seq::empty()) } else { Multiset::empty() }) by {
                assert(half(&self.store, &self.labels, self.heads@, d) == half(&old(self).store, &old(self).labels, old(self).heads@, d));
                assert(half(&old(self).store, &old(self).labels, old(self).heads@, d)
                    == half(&old(self).store, &old(self).labels, old(self).heads@, d)
                        .add(if d == key.direction_of() { edges_from(n, key, Seq::empty()) } else { Multiset::empty() }));
            }
            let i = key_at(self.heads@, n, key);
            assert(roomy_kept(&self.store, &old(self).store, self.heads@, self.heads@, n, i));
        }
        ensured
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// No edges put in a bucket leave the graph as it was.
    proof fn lemma_swollen_none(&self, n: int, key: Key)
        requires
            sound(&self.store, &self.labels, self.heads@),
            labeled(&self.labels, self.heads@),
            self.scratch.ready(),
        ensures
            self.swollen(self, n, key, Seq::empty()),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&self.store, &self.labels, self.heads@, d)
                .add(if d == key.direction_of() { edges_from(n, key, Seq::empty()) } else { Multiset::empty() }) by {
            let was = half(&self.store, &self.labels, self.heads@, d);
            assert(was.add(Multiset::empty()) =~= was);
        }
    }

    /// A node's bucket of `key` has it in its head.
    proof fn lemma_key_of(&self, n: int, key: Key, b: Bucket)
        requires
            sound(&self.store, &self.labels, self.heads@),
            self.keeps_at(n, key, b),
        ensures
            b.head_of().spec_key() == key,
    {
        self.lemma_bucket_of(n, key);
        let j = key_at(self.heads@, n, key);
        Bucket::lemma_of(crate::record::places(&self.store, n)[j], self.heads@[n][j]);
    }
}

} // verus!
