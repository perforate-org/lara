//! Loading all the runs of a node that has no bucket yet: its list of heads laid out once, an
//! empty bucket for each run, then each bucket filled where it lies. Making the buckets one by
//! one lays the list anew for each.

#[cfg(verus_keep_ghost)]
use super::super::model::blanked::lemma_laid_blank;
#[cfg(verus_keep_ghost)]
use super::super::model::*;
#[cfg(verus_keep_ghost)]
use super::batch::lemma_grown;
use super::run::coming;
use super::{Graph, Half, Source, run_end};
#[cfg(verus_keep_ghost)]
use super::{
    Seen, alike, asked, gain, in_order, lemma_keys_rise, lemma_run, lemma_run_at_rises,
    lemma_run_gain, lemma_runs_flat, lemma_runs_rise, lemma_span_pos, lemma_total_append,
    node_keys, run_at, runs_before, seen_all, sorts_before, span, starts, total,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::lemma_fill_cost;
use crate::bucket::{Bucket, Head, Place};
#[cfg(verus_keep_ghost)]
use crate::edge::Direction;
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::{Key, NodeId};
use crate::error::Error;
use crate::record::{MOST, Record};
#[cfg(verus_keep_ghost)]
use crate::record::{laid_blank, places, rank_of, room_of, same_front, width_for};
use crate::store::ids::Ids;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The key of a run of a node's halves, with how many halves the run holds, at most 255, and how
/// wide their other ends are.
type Run = (Key, (u8, Ids));

/// Where a bucket lies in its node's list, from the list's start, and its size.
type Spot = (usize, u8);

/// The empty buckets laid for a node's runs: their keys, the offset of the node's list and
/// where each lies in it.
type Laid<'a> = (&'a [Run], u64, &'a [Spot]);

/// The room a node's load works in: its runs' keys, where their buckets lie, and the
/// neighbors and the values of a run.
type Room<'a> = (
    &'a mut Vec<Run>,
    &'a mut Vec<Spot>,
    &'a mut Vec<u8>,
    &'a mut Vec<u8>,
);

/// The keys of the runs of `sorted` from `run.0` of the node kept there, each with what its run
/// asks of its bucket, into `keys`, the first run ending at `run.1`; returns where the node's
/// runs end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        run.0 < run.1 <= sorted@.len(),
        starts(seen_all(sorted@), run.0 as int),
        forall|q: int| run.0 <= q < run.1 ==> alike(#[trigger] seen_all(sorted@)[q], seen_all(sorted@)[run.0 as int]),
        run.1 == sorted@.len() || !alike(seen_all(sorted@)[run.1 - 1], seen_all(sorted@)[run.1 as int]),
    ensures
        node_keys(seen_all(sorted@), run.0 as int, final(keys)@),
        r == run_at(seen_all(sorted@), run.0 as int, final(keys)@.len() as int),
        final(keys)@.len() >= 1,
        r == sorted@.len() || starts(seen_all(sorted@), r as int),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
pub(super) fn keys_of(sorted: &[Half], run: (usize, usize), keys: &mut Vec<Run>) -> usize {
    let (at, first) = run;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s = seen_all(sorted@);
        assert(s[at as int] == sorted@[at as int].seen());
        lemma_run(s, at as int, first as int);
    }
    let node = sorted[at].node;
    keys.clear();
    keys.push((sorted[at].key, coming(sorted, (at, first))));
    let mut p = first;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run_at(s, at as int, 0) == at);
        assert(run_at(s, at as int, 1) == run_at(s, at as int, 0) + span(s, run_at(s, at as int, 0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s == seen_all(sorted@),
            at < sorted@.len(),
            at <= p <= sorted@.len(),
            node == s[at as int].0,
            p == run_at(s, at as int, keys@.len() as int),
            p == at <==> keys@.len() == 0,
            p == sorted@.len() || starts(s, p as int),
            forall|j: int| 0 <= j < keys@.len() ==> {
                let a = #[trigger] run_at(s, at as int, j);
                &&& at <= a < s.len()
                &&& starts(s, a)
                &&& s[a].0 == s[at as int].0
                &&& keys@[j].0 == s[a].1
                &&& (keys@[j].1.0 as int, keys@[j].1.1) == asked(s, a, a + span(s, a))
            },
        decreases sorted@.len() - p,
    ))]
    // Bound: slice: the run lies in `sorted`.
    while p < sorted.len() && sorted[p].node == node {
        let end = run_end(sorted, p);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(s[p as int] == sorted@[p as int].seen());
            lemma_run(s, p as int, end as int);
        }
        keys.push((sorted[p].key, coming(sorted, (p, end))));
        p = end;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if p < sorted@.len() {
            assert(s[p as int] == sorted@[p as int].seen());
        }
    }
    p
}

/// The run of `sorted` from `run.0` to `run.1` is the first of its node's and not the last:
/// the node's runs may be loaded at once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        run.0 < run.1 <= sorted@.len(),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
#[inline]
pub(super) fn leads(sorted: &[Half], run: (usize, usize)) -> bool {
    let (at, first) = run;
    let node = sorted[at].node;
    first < sorted.len() && sorted[first].node == node && (at == 0 || sorted[at - 1].node != node)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Records that edges of the labels of `keys` are added, the graph as it was.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(g0): Ghost<Self>
        requires
            old(self).kept_from(&g0),
            forall|i: int| 0 <= i < keys@.len() ==> g0.labels.ready((#[trigger] keys@[i]).0.label_of()),
        ensures
            final(self).kept_from(&g0),
            final(self).heads == old(self).heads,
            forall|i: int| 0 <= i < keys@.len() ==> final(self).labels.used((#[trigger] keys@[i]).0.label_of()),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
            final(self).store.spare() == old(self).store.spare(),
            final(self).store.owned() == old(self).store.owned(),
            forall|i: int| #[trigger] final(self).store.spec_record_at(i) == old(self).store.spec_record_at(i),
            forall|i: int| 0 <= i < old(self).store.nodes()
                ==> #[trigger] final(self).store.record_bytes(i) == old(self).store.record_bytes(i),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn use_keys(&mut self, keys: &[Run]) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre = *self;
        }
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                pre.kept_from(&g0),
                self.kept_from(&g0),
                self.heads == pre.heads,
                forall|j: int| 0 <= j < keys@.len() ==> g0.labels.ready((#[trigger] keys@[j]).0.label_of()),
                forall|j: int| 0 <= j < i ==> self.labels.used((#[trigger] keys@[j]).0.label_of()),
                forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&pre.store, &pre.labels, pre.heads@, d),
                self.store.spare() == pre.store.spare(),
                self.store.owned() == pre.store.owned(),
                forall|m: int| #[trigger] self.store.spec_record_at(m) == pre.store.spec_record_at(m),
                forall|m: int| 0 <= m < pre.store.nodes() ==> #[trigger] self.store.record_bytes(m) == pre.store.record_bytes(m),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let label = keys[i].0.label();
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s0 = self.store;
                let ghost l0 = self.labels;
                let ghost h0 = self.heads@;
                assert(g0.labels.ready(keys@[i as int].0.label_of()));
            }
            self.labels.use_label(&mut self.store, label);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|m: int| 0 <= m < s0.nodes() implies same_front(#[trigger] self.store.record_bytes(m), s0.record_bytes(m)) by {
                    assert(self.store.record_bytes(m) == s0.record_bytes(m));
                }
                lemma_store_kept(&self.store, &s0, &l0, h0);
                lemma_label_used(&self.store, &self.labels, &l0, h0, label);
                assert forall|m: int| 0 <= m < g0.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&g0.store, m)
                    && tail_of(&self.store, m) == tail_of(&g0.store, m) by {
                    assert(self.store.record_bytes(m) == s0.record_bytes(m));
                    assert(mark_of(&s0, m) == mark_of(&g0.store, m) && tail_of(&s0, m) == tail_of(&g0.store, m));
                }
                assert forall|j: int| 0 <= j <= i implies self.labels.used((#[trigger] keys@[j]).0.label_of()) by {
                    if j < i {
                        assert(l0.used(keys@[j].0.label_of()));
                    }
                }
            }
            i += 1;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// Node `n`'s buckets from the `j`-th on are the empty ones laid for `keys`, in the list
    /// at `at.0` where `at.1` says.
    spec fn pending(&self, n: int, keys: Seq<(Key, (u8, Ids))>, at: (u64, Seq<(usize, u8)>), j: int) -> bool {
        let (base, spots) = at;
        &&& 0 <= n < self.heads@.len()
        &&& self.heads@[n].len() == keys.len()
        &&& spots.len() == keys.len()
        &&& forall|i: int| j <= i < keys.len() ==> {
            &&& base + spots[i].0 <= u64::MAX
            &&& #[trigger] places(&self.store, n)[i] == Place::Packed { at: (base + spots[i].0) as u64, size: spots[i].1, index: i as u8 }
            &&& self.heads@[n][i].spec_key() == keys[i].0
            &&& self.heads@[n][i].blank()
            &&& (11 <= spots[i].1 || self.heads@[n][i].takes_more(width_for(&self.labels, self.heads@[n][i]), (keys[i].1.0 as int, keys[i].1.1), spots[i].1 as int))
        }
    }

    /// What loading a node's runs keeps of the graph `pre` at the other nodes: their buckets'
    /// keys and their records.
    spec fn beside(&self, pre: &Self, n: int) -> bool {
        &&& forall|m: int, key: Key| has_key(self.heads@, m, key) && m != n ==> #[trigger] has_key(pre.heads@, m, key)
        &&& forall|m: int| 0 <= m < pre.store.nodes() && m != n ==> #[trigger] self.store.record_bytes(m) == pre.store.record_bytes(m)
    }

    /// Filling the buckets laid for a node's runs, those of `sorted` from `step.0`, has come to
    /// the `step.1`-th, whose run starts at `step.2`: the graph is `pre`, which came from `g0`,
    /// with the runs before loaded and the buckets from there on still empty.
    spec fn filling(&self, g0: &Self, pre: &Self, sorted: Seq<Half>, laid: (Seq<Run>, u64, Seq<Spot>), step: (int, int, int)) -> bool {
        let s = seen_all(sorted);
        let (at, j, q) = step;
        let n = s[at].0 as int;
        &&& in_order(s)
        &&& node_keys(s, at, laid.0)
        &&& laid.0.len() <= MOST
        &&& pre.kept_from(g0)
        &&& forall|k: int| 0 <= k < sorted.len() ==> #[trigger] g0.half_ok(sorted[k].seen())
        &&& forall|p: int| 0 <= p < sorted.len() && #[trigger] starts(s, p) ==> g0.run_fits(s, p)
        &&& 0 <= j <= laid.0.len()
        &&& q == run_at(s, at, j)
        &&& self.kept_from(g0)
        &&& self.pending(n, laid.0, (laid.1, laid.2), j)
        &&& self.beside(pre, n)
        &&& forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(q), |v: Seen| gain(v, d)))
    }

    /// The runs of `sorted` before `at` are loaded into the graph, which came from `g0`, and
    /// none from there on: the nodes those are of lack their buckets and have room for them.
    pub(super) open spec fn loaded_to(&self, g0: &Self, sorted: Seq<Half>, at: int) -> bool {
        let s = seen_all(sorted);
        &&& forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(at), |v: Seen| gain(v, d)))
        &&& forall|p: int| at <= p < s.len() ==> !has_key(self.heads@, (#[trigger] s[p]).0 as int, s[p].1)
        &&& forall|m: u32| m < self.store.nodes() && #[trigger] runs_before(s, s.len() as int, m) - runs_before(s, at, m) > 0
            ==> runs_before(s, s.len() as int, m) - runs_before(s, at, m) <= room_of(self.store.record_bytes(m as int))
    }

    /// The graph, which came from `g0`, is ready to load the run of `sorted` from `run.0` to
    /// `run.1`, those before loaded.
    pub(super) open spec fn ready_at(&self, g0: &Self, sorted: Seq<Half>, run: (int, int)) -> bool {
        let s = seen_all(sorted);
        &&& self.kept_from(g0)
        &&& in_order(s)
        &&& 0 <= run.0 < run.1 <= sorted.len()
        &&& forall|q: int| run.0 <= q < run.1 ==> alike(#[trigger] s[q], s[run.0])
        &&& run.1 == sorted.len() || !alike(s[run.1 - 1], s[run.1])
        &&& starts(s, run.0)
        &&& forall|k: int| 0 <= k < sorted.len() ==> #[trigger] g0.half_ok(sorted[k].seen())
        &&& forall|p: int| 0 <= p < sorted.len() && #[trigger] starts(s, p) ==> g0.run_fits(s, p)
        &&& self.loaded_to(g0, sorted, run.0)
    }

    /// What [`Self::load_bare`] leaves of the graph `was`, which had loaded the runs of
    /// `sorted` before `at`: as it was when it loads none, as `g0` had it when it fails, and
    /// loaded to where it says otherwise.
    pub(super) open spec fn went_on(&self, was: &Self, g0: &Self, sorted: Seq<Half>, at: int, r: Result<Option<usize>, Error>) -> bool {
        &&& self.kept_from(g0)
        &&& r matches Ok(None) ==> *self == *was
        &&& r is Err ==> forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&g0.store, &g0.labels, g0.heads@, d)
        &&& r matches Ok(Some(end)) ==> {
            &&& at < end <= sorted.len()
            &&& end == sorted.len() || starts(seen_all(sorted), end as int)
            &&& self.loaded_to(g0, sorted, end as int)
        }
    }

    /// Filling that had come to a bucket (`before`, `step.1` its run's start) goes on to the
    /// next once that bucket is filled with its run, which ends at `step.2`.
    proof fn lemma_filled_next(&self, before: &Self, was: (Self, Self, int), sorted: Seq<Half>, laid: (Seq<Run>, u64, Seq<Spot>), step: (int, int, int))
        requires
            before.filling(&was.0, &was.1, sorted, laid, (was.2, step.0, step.1)),
            step.0 < laid.0.len(),
            0 <= step.1 < step.2 <= sorted.len(),
            span(seen_all(sorted), step.1) == step.2 - step.1,
            forall|x: int| step.1 <= x < step.2 ==> (#[trigger] sorted[x]).node == seen_all(sorted)[was.2].0 && sorted[x].key == laid.0[step.0].0,
            exists|cost: int| self.filled(before, (seen_all(sorted)[was.2].0 as int, step.0), laid.0[step.0].0,
                super::run::run_of(sorted, step.1, step.2), cost),
        ensures
            self.filling(&was.0, &was.1, sorted, laid, (was.2, step.0 + 1, step.2)),
    {
        let (g0, pre, at) = was;
        let (j, a, end) = step;
        let s = seen_all(sorted);
        let n = s[at].0 as int;
        let key = laid.0[j].0;
        let (s1, h1) = (before.store, before.heads@);
        let es = super::run::run_of(sorted, a, end);
        let b = choose|b: Bucket| #[trigger] regrown_at(&self.store, &s1, &self.labels, h1, (n, j), b)
            && self.heads@ == edit(h1, n, j, b.head_of());
        assert forall|m: int| 0 <= m < g0.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&g0.store, m)
            && tail_of(&self.store, m) == tail_of(&g0.store, m) by {
            assert(mark_of(&self.store, m) == mark_of(&s1, m) && tail_of(&self.store, m) == tail_of(&s1, m));
        }
        assert forall|i: int| j < i < laid.0.len() implies {
            &&& #[trigger] places(&self.store, n)[i] == places(&s1, n)[i]
            &&& self.heads@[n][i] == h1[n][i]
        } by {
            assert(is_at(h1, n, i));
            assert(bucket_at(&self.store, self.heads@, n, i) == bucket_at(&s1, h1, n, i));
            Bucket::lemma_of(places(&self.store, n)[i], self.heads@[n][i]);
            Bucket::lemma_of(places(&s1, n)[i], h1[n][i]);
        }
        assert forall|m: int, k: Key| has_key(self.heads@, m, k) && m != n implies #[trigger] has_key(pre.heads@, m, k) by {
            assert(has_key(h1, m, k));
        }
        assert forall|m: int| 0 <= m < pre.store.nodes() && m != n implies #[trigger] self.store.record_bytes(m)
            == pre.store.record_bytes(m) by {
            assert(places(&self.store, m) == places(&s1, m));
        }
        assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(end), |v: Seen| gain(v, d))) by {
            lemma_run_gain(s, a, es, n as u32, key, d);
            assert(s.subrange(a, a + es.len()) =~= s.subrange(a, end));
            lemma_total_append(s.take(a), s.subrange(a, end), |v: Seen| gain(v, d));
            assert(s.take(a) + s.subrange(a, end) =~= s.take(end));
            broadcast use vstd::multiset::group_multiset_axioms;
            assert(half(&self.store, &self.labels, self.heads@, d)
                =~= half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(end), |v: Seen| gain(v, d))));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Lays the list of the node `record` reads, which has no bucket: an empty bucket for each
    /// of `keys`, the node's runs in order. Returns the list's offset, `spots` where each
    /// bucket lies in it.
    ///
    /// # Errors
    ///
    /// As [`crate::store::Store::ensure`] when the memory cannot grow by the list's page; nothing changes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(g0): Ghost<Self>
        requires
            old(self).kept_from(&g0),
            record.read_from(&old(self).store),
            record.is_bare(),
            1 <= keys@.len() <= MOST,
            forall|i: int, j: int| 0 <= i < j < keys@.len() ==> rank_of(#[trigger] keys@[i].0) < rank_of(#[trigger] keys@[j].0),
            forall|i: int| 0 <= i < keys@.len() ==> g0.labels.ready((#[trigger] keys@[i]).0.label_of()),
        ensures
            final(self).kept_from(&g0),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
            final(self).beside(&*old(self), record.node_of()),
            r matches Ok(base) ==> final(self).pending(record.node_of(), keys@, (base, final(spots)@), 0),
            r is Err ==> final(self).heads == old(self).heads,
    ))]
    fn lay_node(
        &mut self,
        record: Record,
        keys: &[Run],
        spots: &mut Vec<Spot>,
    ) -> Result<u64, Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre = *self;
            let ghost n = record.node_of();
            record.lemma_node(&pre.store);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0));
        self.use_keys(keys);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost used = *self;
        }
        let ensured = self.store.ensure(1);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_grown(&self.store, &used.store, &self.labels, self.heads@);
            assert forall|m: int| 0 <= m < g0.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&g0.store, m)
                && tail_of(&self.store, m) == tail_of(&g0.store, m) by {
                assert(mark_of(&self.store, m) == mark_of(&used.store, m) && tail_of(&self.store, m) == tail_of(&used.store, m));
            }
            record.lemma_read_kept(&self.store, &pre.store);
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            record.lemma_bare(&s0);
            assert(node_ok(&s0, &self.labels, h0, n));
        }
        ensured?;
        let laid = record.lay_blanks(&mut self.store, &self.labels, keys, spots);
        let Some(base) = laid else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return Ok(0);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let later = choose|later: Seq<Head>| #[trigger] laid_blank(&self.store, &s0, &self.labels, n, keys@, later, (base, spots@));
            assert forall|i: int| 0 <= i < keys@.len() implies self.labels.width_of((#[trigger] keys@[i]).0.label_of()).size() <= MAX_WIDTH by {
                self.labels.lemma_narrow(keys@[i].0.label_of());
            }
            lemma_laid_blank(&self.store, &s0, &self.labels, h0, n, keys@, later, (base, spots@));
            self.heads@ = h0.update(n, later);
            assert forall|m: int| 0 <= m < g0.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&g0.store, m)
                && tail_of(&self.store, m) == tail_of(&g0.store, m) by {
                assert(mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m));
            }
            assert forall|m: int, key: Key| has_key(self.heads@, m, key) && m != n implies #[trigger] has_key(pre.heads@, m, key) by {
                let j = choose|j: int| is_at(self.heads@, m, j) && #[trigger] self.heads@[m][j].spec_key() == key;
                assert(is_at(h0, m, j) && h0[m][j].spec_key() == key);
            }
        }
        Ok(base)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Drops `node`'s buckets of `keys` from the `from`-th on, laid and still empty, so that a
    /// load that fails leaves none behind; the halves as they were.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(g0): Ghost<Self>
        requires
            old(self).kept_from(&g0),
        ensures
            final(self).kept_from(&g0),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn drop_blanks(&mut self, node: u32, keys: &[Run], from: usize) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre = *self;
        }
        let mut i = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                pre.kept_from(&g0),
                self.kept_from(&g0),
                forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&pre.store, &pre.labels, pre.heads@, d),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost was = *self;
            }
            self.drop_bare(NodeId::new(node), keys[i].0);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|m: int| 0 <= m < g0.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&g0.store, m)
                    && tail_of(&self.store, m) == tail_of(&g0.store, m) by {
                    assert(mark_of(&self.store, m) == mark_of(&was.store, m) && tail_of(&self.store, m) == tail_of(&was.store, m));
                }
            }
            i += 1;
        }
    }

    /// Fills the empty buckets laid for the runs of `sorted` from `at`, a node's (`laid`: their
    /// keys, the offset of the node's list and where each lies in it), each with its run,
    /// growing the memory before each run by what it may take.
    ///
    /// # Errors
    ///
    /// As [`Self::grow_for`]; the empty buckets are dropped then and the runs loaded so far
    /// taken out again.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(g0): Ghost<Self>
        requires
            origin.holds(sorted@),
            old(self).filling(&g0, &*old(self), sorted@, (laid.0@, laid.1, laid.2@), (at as int, 0, at as int)),
        ensures
            final(self).kept_from(&g0),
            r is Ok ==> forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d)
                    .add(total(seen_all(sorted@).take(run_at(seen_all(sorted@), at as int, laid.0@.len() as int)), |v: Seen| gain(v, d))),
            r is Err ==> forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d),
            r is Ok ==> final(self).beside(&*old(self), seen_all(sorted@)[at as int].0 as int),
    ))]
    fn fill_node(
        &mut self,
        sorted: &[Half],
        at: usize,
        laid: Laid<'_>,
        room: (&mut Vec<u8>, &mut Vec<u8>),
        origin: Source<'_>,
    ) -> Result<(), Error> {
        let (targets, values) = room;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre = *self;
        }
        let mut q = at;
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                origin.holds(sorted@),
                self.filling(&g0, &pre, sorted@, (laid.0@, laid.1, laid.2@), (at as int, j as int, q as int)),
            decreases laid.0@.len() - j,
        ))]
        while j < laid.0.len() {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost((g0, pre, at as int)));
            let filled = self.fill_one(sorted, (j, q), laid, (targets, values), origin);
            q = filled?;
            j += 1;
        }
        Ok(())
    }

    /// Fills the `step.0`-th of the empty buckets laid for a node's runs in `sorted` with its
    /// run, which starts at `step.1`; returns where the run ends.
    ///
    /// # Errors
    ///
    /// As [`Self::fill_node`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<(Self, Self, int)>
        requires
            origin.holds(sorted@),
            step.0 < laid.0@.len(),
            old(self).filling(&was.0, &was.1, sorted@, (laid.0@, laid.1, laid.2@), (was.2, step.0 as int, step.1 as int)),
        ensures
            r matches Ok(end) ==> final(self).filling(&was.0, &was.1, sorted@, (laid.0@, laid.1, laid.2@),
                (was.2, step.0 + 1, end as int)),
            r is Err ==> final(self).kept_from(&was.0),
            r is Err ==> forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&was.0.store, &was.0.labels, was.0.heads@, d),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[expect(
        clippy::as_conversions,
        reason = "an offset within a page widens to the store's"
    )]
    fn fill_one(
        &mut self,
        sorted: &[Half],
        step: (usize, usize),
        laid: Laid<'_>,
        room: (&mut Vec<u8>, &mut Vec<u8>),
        origin: Source<'_>,
    ) -> Result<usize, Error> {
        let (keys, base, spots) = laid;
        let (targets, values) = room;
        let (j, q) = step;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (g0, pre, at) = was;
            let ghost s = seen_all(sorted@);
            let ghost n = s[at as int].0 as int;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost a = q as int;
            assert(a == run_at(s, at as int, j as int));
            assert(s[a] == sorted@[a].seen());
        }
        let end = run_end(sorted, q);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_run(s, a, end as int);
            assert(g0.half_ok(sorted@[a].seen()));
            assert(g0.run_fits(s, a));
            let ghost mid = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0));
        let grown = self.grow_for(sorted, (q, end));
        if let Err(error) = grown {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(g0));
            self.drop_blanks(sorted[q].node, keys, j);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(g0));
            self.unload(sorted, q, origin);
            return Err(error);
        }
        let key = keys[j].0;
        let (offset, size) = spots[j];
        let Ok(index) = u8::try_from(j) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return Ok(end);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(node_ok(&mid.store, &mid.labels, mid.heads@, n));
            assert(places(&self.store, n) == places(&mid.store, n));
            assert(places(&self.store, n)[j as int] == places(&mid.store, n)[j as int]);
        }
        let place = Place::Packed {
            at: base + offset as u64,
            size,
            index,
        };
        let bucket = Bucket::new(place, Head::empty(key));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost grown_to = *self;
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
            assert(grown_to.filling(&g0, &pre, sorted@, (keys@, base, spots@), (at, j as int, a)));
            let ghost w = self.labels.width_of(key.label_of());
            let ghost es = super::run::run_of(sorted@, a, end as int);
            h1[n][j as int].lemma_blank_one(bucket.head_of());
            bucket.lemma_parts();
            assert(bucket == bucket_at(&s1, h1, n, j as int));
            assert forall|x: int| a <= x < end implies (#[trigger] sorted@[x]).node == n && sorted@[x].key == key
                && sorted@[x].value@.len() == w.size() by {
                assert(alike(s[x], s[a]));
                assert(g0.half_ok(sorted@[x].seen()));
            }
            assert forall|x: int, y: int| a <= x <= y < end implies (#[trigger] sorted@[x]).other <= (#[trigger] sorted@[y]).other by {
                assert(sorts_before(s[x], s[y]));
                assert(alike(s[x], s[a]) && alike(s[y], s[a]));
            }
            self.labels.lemma_narrow(key.label_of());
            lemma_fill_cost(end - a, w.size() as int);
            assert(self.fills(bucket, (n, j as int), sorted@, (a, end as int)));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((n, j as int)));
        self.fill_made(bucket, sorted, (q, end), (targets, values), origin);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_filled_next(&grown_to, (g0, pre, at), sorted@, (keys@, base, spots@), (j as int, a, end as int));
        }
        Ok(end)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Loads the runs of `sorted` from `node.0`, all those of the node `node.1` reads, which
    /// has no bucket: lays the node's list once, an empty bucket for each of `keys`, the runs'
    /// keys, and fills each with its run.
    ///
    /// # Errors
    ///
    /// As [`Self::grow_for`] when the memory cannot grow; the runs loaded so far are taken out
    /// again then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(g0): Ghost<Self>
        requires
            origin.holds(sorted@),
            old(self).kept_from(&g0),
            in_order(seen_all(sorted@)),
            node_keys(seen_all(sorted@), node.0 as int, keys@),
            1 <= keys@.len() <= MOST,
            node.1.read_from(&old(self).store),
            node.1.node_of() == seen_all(sorted@)[node.0 as int].0,
            node.1.is_bare(),
            forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] g0.half_ok(sorted@[k].seen()),
            forall|p: int| 0 <= p < sorted@.len() && #[trigger] starts(seen_all(sorted@), p) ==> g0.run_fits(seen_all(sorted@), p),
            forall|d: Direction| #[trigger] half(&old(self).store, &old(self).labels, old(self).heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d).add(total(seen_all(sorted@).take(node.0 as int), |v: Seen| gain(v, d))),
        ensures
            final(self).kept_from(&g0),
            r is Ok ==> forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d)
                    .add(total(seen_all(sorted@).take(run_at(seen_all(sorted@), node.0 as int, keys@.len() as int)), |v: Seen| gain(v, d))),
            r is Err ==> forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d),
            r is Ok ==> final(self).beside(&*old(self), seen_all(sorted@)[node.0 as int].0 as int),
    ))]
    fn load_node(
        &mut self,
        sorted: &[Half],
        node: (usize, Record),
        keys: &[Run],
        room: (&mut Vec<Spot>, &mut Vec<u8>, &mut Vec<u8>),
        origin: Source<'_>,
    ) -> Result<(), Error> {
        let (at, record) = node;
        let (spots, targets, values) = room;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost pre = *self;
            let ghost n = s[at as int].0 as int;
            lemma_keys_rise(s, at as int, keys@);
            assert forall|i: int| 0 <= i < keys@.len() implies g0.labels.ready((#[trigger] keys@[i]).0.label_of()) by {
                let a = run_at(s, at as int, i);
                assert(g0.half_ok(sorted@[a].seen()));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0));
        let laid = self.lay_node(record, keys, spots);
        let base = match laid {
            Ok(base) => base,
            Err(error) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(g0));
                self.unload(sorted, at, origin);
                return Err(error);
            }
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0));
        let filled = self.fill_node(
            sorted,
            at,
            (keys, base, spots.as_slice()),
            (targets, values),
            origin,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            if filled is Ok {
                assert forall|m: int, key: Key| has_key(self.heads@, m, key) && m != n implies #[trigger] has_key(pre.heads@, m, key) by {
                    assert(has_key(mid.heads@, m, key));
                }
                assert forall|m: int| 0 <= m < pre.store.nodes() && m != n implies #[trigger] self.store.record_bytes(m)
                    == pre.store.record_bytes(m) by {
                    assert(mid.store.record_bytes(m) == pre.store.record_bytes(m));
                }
            }
        }
        filled
    }

    /// Loads all the runs of the node kept at `sorted[run.0]` at once ([`Self::load_node`])
    /// when they start there ([`leads`]), the first ending at `run.1`, the node has no bucket
    /// yet and its runs make a list; returns where they end, or nothing, the graph untouched, when they are
    /// to be loaded one by one.
    ///
    /// # Errors
    ///
    /// As [`Self::load_node`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(g0): Ghost<Self>
        requires
            origin.holds(sorted@),
            old(self).ready_at(&g0, sorted@, (run.0 as int, run.1 as int)),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).went_on(&*old(self), &g0, sorted@, run.0 as int, r),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[inline(never)]
    pub(super) fn load_bare(
        &mut self,
        sorted: &[Half],
        run: (usize, usize),
        room: Room<'_>,
        origin: Source<'_>,
    ) -> Result<Option<usize>, Error> {
        let at = run.0;
        let (keys, spots, targets, values) = room;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost len = s.len() as int;
            let ghost pre = *self;
            let ghost n = s[at as int].0;
            assert(s[at as int] == sorted@[at as int].seen());
            assert(g0.half_ok(sorted@[at as int].seen()));
        }
        let Some(record) = Record::read(&self.store, sorted[at].node) else {
            return Ok(None);
        };
        if !record.has_none() {
            return Ok(None);
        }
        let end = keys_of(sorted, run, keys);
        if keys.len() < LISTED || keys.len() > usize::from(MOST) {
            return Ok(None);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            record.lemma_node(&pre.store);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0));
        let loaded = self.load_node(
            sorted,
            (at, record),
            keys.as_slice(),
            (spots, targets, values),
            origin,
        );
        loaded?;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_span_pos(s, at as int);
            if keys@.len() > 1 {
                lemma_run_at_rises(s, at as int, 0, keys@.len() as int);
            }
            assert forall|p: int| end <= p < len implies (#[trigger] s[p]).0 != n by {
                assert(sorts_before(s[at as int], s[end as int]));
                assert(sorts_before(s[end as int], s[p]));
            }
            assert forall|p: int| end <= p < len implies !has_key(self.heads@, (#[trigger] s[p]).0 as int, s[p].1) by {
                assert(!has_key(pre.heads@, s[p].0 as int, s[p].1));
            }
            assert forall|m: u32| m < self.store.nodes() && #[trigger] runs_before(s, len, m) - runs_before(s, end as int, m) > 0
                implies runs_before(s, len, m) - runs_before(s, end as int, m) <= room_of(self.store.record_bytes(m as int)) by {
                if m == n {
                    lemma_runs_flat(s, end as int, len, m);
                } else {
                    lemma_runs_rise(s, at as int, end as int, m);
                    assert(self.store.record_bytes(m as int) == pre.store.record_bytes(m as int));
                }
            }
        }
        Ok(Some(end))
    }
}

/// The runs of a node with no bucket that are loaded at once: fewer go into its record, as
/// its one bucket or its two.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const LISTED: usize = 3;
