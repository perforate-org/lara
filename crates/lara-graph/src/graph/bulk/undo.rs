//! Growing the memory for one run of a load at a time, and taking the runs loaded so far out
//! again when it cannot grow, so that a load that fails leaves the graph's halves as they were.

#[cfg(verus_keep_ghost)]
use super::super::model::counted::lemma_half_count;
#[cfg(verus_keep_ghost)]
use super::super::model::unmade::lemma_unmade;
#[cfg(verus_keep_ghost)]
use super::super::model::*;
use super::super::{Change, Graph};
#[cfg(verus_keep_ghost)]
use super::batch::lemma_grown;
use super::fill_for;
use super::{Half, Source};
#[cfg(verus_keep_ghost)]
use super::{Seen, alike, gain, seen_all, span, starts, total};
use crate::bucket::Want;
#[cfg(verus_keep_ghost)]
use crate::bucket::{Bucket, Head};
#[cfg(verus_keep_ghost)]
use crate::edge::Direction;
use crate::edge::{Key, NodeId};
use crate::error::Error;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{places, unmade_as};
use crate::store::MAX_PAGES;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Grows the memory so that loading the run of `sorted` from `run.0` to `run.1` cannot run
    /// out of pages, leaving the graph as it was but for the memory's size.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when the memory cannot grow
    /// that far, [`Error::BucketFull`] when no bucket holds the run.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(g0): Ghost<Self>
        requires
            old(self).kept_from(&g0),
            run.0 < run.1 <= sorted@.len(),
            span(seen_all(sorted@), run.0 as int) == run.1 - run.0,
            g0.half_ok(seen_all(sorted@)[run.0 as int]),
        ensures
            final(self).kept_from(&g0),
            final(self).labels == old(self).labels,
            final(self).heads == old(self).heads,
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
            forall|i: int| #[trigger] final(self).store.record_bytes(i) == old(self).store.record_bytes(i),
            forall|m: int| #[trigger] places(&final(self).store, m) == places(&old(self).store, m),
            final(self).store.nodes() == old(self).store.nodes(),
            r is Ok ==> final(self).store.spare() >= g0.cost_at(seen_all(sorted@), run.0 as int),
            r is Ok ==> g0.run_fits(seen_all(sorted@), run.0 as int),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[inline]
    pub(super) fn grow_for(&mut self, sorted: &[Half], run: (usize, usize)) -> Result<(), Error> {
        let width = self.labels.width(sorted[run.0].label()).len();
        let Some(fill) = fill_for(run.1 - run.0, width) else {
            return Err(Error::BucketFull);
        };
        let Some(cost) = fill.checked_add(3) else {
            return Err(Error::AddressSpaceExhausted);
        };
        if cost > MAX_PAGES {
            return Err(Error::AddressSpaceExhausted);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            self.labels.lemma_narrow(sorted@[run.0 as int].key.label_of());
        }
        let ensured = self.store.ensure(cost);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_grown(&self.store, &before.store, &self.labels, self.heads@);
            assert forall|m: int| 0 <= m < g0.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&g0.store, m)
                && tail_of(&self.store, m) == tail_of(&g0.store, m) by {
                assert(mark_of(&self.store, m) == mark_of(&before.store, m) && tail_of(&self.store, m) == tail_of(&before.store, m));
            }
        }
        ensured
    }

    /// Grows the memory for the run of `sorted` from `run.0` to `run.1`, as [`Self::grow_for`]
    /// does, or, when it cannot, takes the halves loaded before the run out again
    /// ([`Self::unload`]).
    ///
    /// # Errors
    ///
    /// As [`Self::grow_for`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(g0): Ghost<Self>
        requires
            origin.holds(sorted@),
            old(self).kept_from(&g0),
            run.0 < run.1 <= sorted@.len(),
            span(seen_all(sorted@), run.0 as int) == run.1 - run.0,
            forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] g0.half_ok(sorted@[k].seen()),
            forall|d: Direction| #[trigger] half(&old(self).store, &old(self).labels, old(self).heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d).add(total(seen_all(sorted@).take(run.0 as int), |v: Seen| gain(v, d))),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).kept_from(&g0),
            r is Ok ==> final(self).labels == old(self).labels && final(self).heads == old(self).heads
                && final(self).store.nodes() == old(self).store.nodes()
                && final(self).store.spare() >= g0.cost_at(seen_all(sorted@), run.0 as int)
                && g0.run_fits(seen_all(sorted@), run.0 as int)
                && (forall|i: int| #[trigger] final(self).store.record_bytes(i) == old(self).store.record_bytes(i))
                && (forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                    == half(&old(self).store, &old(self).labels, old(self).heads@, d)),
            r is Err ==> forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d),
    ))]
    pub(super) fn grow_or_undo(
        &mut self,
        sorted: &[Half],
        run: (usize, usize),
        origin: Source<'_>,
    ) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(seen_all(sorted@)[run.0 as int] == sorted@[run.0 as int].seen());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0));
        let grown = self.grow_for(sorted, run);
        if grown.is_err() {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(g0));
            self.unload(sorted, run.0, origin);
        }
        grown
    }

    /// Takes the halves of `sorted` before `upto`, which a load put in, out again, one at a
    /// time from the last.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(g0): Ghost<Self>
        requires
            origin.holds(sorted@),
            old(self).kept_from(&g0),
            upto <= sorted@.len(),
            forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] g0.half_ok(sorted@[k].seen()),
            forall|d: Direction| #[trigger] half(&old(self).store, &old(self).labels, old(self).heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d).add(total(seen_all(sorted@).take(upto as int), |v: Seen| gain(v, d))),
        ensures
            final(self).kept_from(&g0),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    pub(super) fn unload(&mut self, sorted: &[Half], upto: usize, origin: Source<'_>) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
        }
        let mut k = upto;
        // Bound: slice: `upto` is at most the length of `sorted`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s == seen_all(sorted@),
                origin.holds(sorted@),
                k <= upto <= sorted@.len(),
                forall|q: int| 0 <= q < sorted@.len() ==> #[trigger] g0.half_ok(sorted@[q].seen()),
                self.kept_from(&g0),
                forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(k as int), |v: Seen| gain(v, d))),
            decreases k,
        ))]
        while k > 0 {
            k -= 1;
            let h = sorted[k];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                let ghost n = h.node as int;
                let ghost key = h.key;
                let ghost e = (h.other, h.value@);
                let ghost x = edge_of(n, key, e);
                assert(s[k as int] == h.seen());
                assert(g0.half_ok(h.seen()));
                assert(s.take(k + 1).drop_last() =~= s.take(k as int));
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(half(&self.store, &self.labels, self.heads@, key.direction_of()).count(x) > 0);
                lemma_half_count(&self.store, &self.labels, self.heads@, n, key, e);
            }
            let width = self.labels.width(h.label());
            let Some(value) = origin.value(&h, width.len()) else {
                return;
            };
            let Some(bucket) = self.bucket(NodeId::new(h.node), h.key) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
                return;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                self.lemma_bucket_of(n, key);
                let ghost w = self.labels.width_of(key.label_of());
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(w));
            let Some(spot) = bucket.find(&self.store, h.other, Want::Edge(&value)) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    broadcast use vstd::seq_lib::group_to_multiset_ensures;
                    let es = bucket.edges_in(&self.store, w);
                    assert(es.to_multiset().count(e) > 0);
                    let j = choose|j: int| 0 <= j < es.len() && es[j] == e;
                    assert(!Want::Edge(&value).admits(es[j], h.other));
                }
                return;
            };
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(key), Ghost((n, key, spot)));
            let left = self.change_end(bucket, spot, Change::Remove(width));
            if left.is_empty() {
                self.drop_bare(NodeId::new(h.node), h.key);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(bucket_at(&before.store, before.heads@, n, key_at(before.heads@, n, key)).edge_in(&before.store, spot, w) == e);
                assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(k as int), |v: Seen| gain(v, d))) by {
                    broadcast use vstd::multiset::group_multiset_axioms;
                    assert(total(s.take(k + 1), |v: Seen| gain(v, d))
                        == total(s.take(k as int), |v: Seen| gain(v, d)).add(gain(s[k as int], d)));
                    assert(half(&self.store, &self.labels, self.heads@, d)
                        =~= half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(k as int), |v: Seen| gain(v, d))));
                }
                assert forall|m: int| 0 <= m < g0.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&g0.store, m)
                    && tail_of(&self.store, m) == tail_of(&g0.store, m) by {
                    assert(mark_of(&before.store, m) == mark_of(&g0.store, m) && tail_of(&before.store, m) == tail_of(&g0.store, m));
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&g0.store, &g0.labels, g0.heads@, d) by {
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(s.take(0) =~= Seq::<Seen>::empty());
                assert(half(&self.store, &self.labels, self.heads@, d) =~= half(&g0.store, &g0.labels, g0.heads@, d));
            }
        }
    }

    /// Drops `node`'s bucket of `key` from its record when it is empty and in its head, so that
    /// a later load can make it again; the halves as they were.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            labeled(&old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
        ensures
            sound(&final(self).store, &final(self).labels, final(self).heads@),
            labeled(&final(self).labels, final(self).heads@),
            final(self).labels == old(self).labels,
            final(self).scratch.ready(),
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).store.id() == old(self).store.id(),
            final(self).store.nodes() == old(self).store.nodes(),
            marks_kept(&final(self).store, &old(self).store),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
    ))]
    pub(super) fn drop_bare(&mut self, node: NodeId, key: Key) {
        let Some(record) = Record::read(&self.store, node.id()) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = node.number() as int;
            let ghost h0 = self.heads@;
            let ghost s0 = self.store;
            record.lemma_node(&s0);
            assert(node_ok(&self.store, &self.labels, h0, n));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h0[n]));
        let dropped = record.drop_bare(&mut self.store, &mut self.scratch, &self.labels, key);
        if dropped {
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = choose|p: int| #[trigger] crate::record::dropped(&self.store, &s0, &self.labels, n, h0[n], p, key);
                assert(is_at(h0, n, p));
                lemma_key_at(&s0, &self.labels, h0, n, p);
                old(self).lemma_bucket_of(n, key);
                Bucket::lemma_of(places(&s0, n)[p], h0[n][p]);
                bucket_at(&s0, h0, n, p).lemma_count(&s0, n, width_at(&self.labels, h0, n, p));
                let later = choose|later: Seq<Head>| #[trigger] unmade_as(&self.store, &s0, &self.labels, n, h0[n], (p, later));
                assert(bucket_at(&s0, h0, n, p).edges_in(&s0, width_at(&self.labels, h0, n, p)) =~= Seq::<(u32, Seq<u8>)>::empty());
                lemma_unmade(&self.store, &s0, &self.labels, h0, n, p, later);
                self.heads@ = h0.update(n, later);
            }
        }
    }
}
