//! Making a node's bucket of a key it lacks, empty: the one bucket whose edges fill the node's
//! record first moves them out, where both heads then fit.

use crate::bucket::Bucket;
#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::edge::Direction;
use crate::edge::Key;
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{made_as, places, room_of, snug};
#[cfg(verus_keep_ghost)]
use crate::store::Store;
use crate::store::ids::Ids;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// A bucket put at node `n`'s place `p` leaves every label used and every other key where it was.
pub(in crate::graph) proof fn lemma_put_keys(labels: &Labels, heads: Seq<Seq<Head>>, n: int, later: Seq<Head>, p: int, key: Key)
    requires
        labeled(labels, heads),
        labels.used(key.label_of()),
        0 <= n < heads.len(),
        0 <= p < later.len(),
        later[p].spec_key() == key,
        forall|i: int| 0 <= i < later.len() && i != p
            ==> is_at(heads, n, #[trigger] back_from(i, p)) && later[i].spec_key() == heads[n][back_from(i, p)].spec_key(),
    ensures
        labeled(labels, heads.update(n, later)),
        forall|m: int, k: Key| has_key(heads.update(n, later), m, k) && !(m == n && k == key)
            ==> #[trigger] has_key(heads, m, k),
{
    let hs = heads.update(n, later);
    assert forall|m: int, i: int| is_at(hs, m, i) implies #[trigger] labels.used(hs[m][i].spec_key().label_of()) by {
        if m != n {
            assert(is_at(heads, m, i));
        } else if i != p {
            assert(is_at(heads, m, back_from(i, p)));
        }
    }
    assert forall|m: int, k: Key| has_key(hs, m, k) && !(m == n && k == key) implies #[trigger] has_key(heads, m, k) by {
        let j = choose|j: int| is_at(hs, m, j) && #[trigger] hs[m][j].spec_key() == k;
        if m != n {
            assert(is_at(heads, m, j) && heads[m][j].spec_key() == k);
        } else {
            assert(j != p);
            assert(is_at(heads, n, back_from(j, p)) && heads[n][back_from(j, p)].spec_key() == k);
        }
    }
}

impl<M: Memory> Graph<M> {
    /// The graph holds the edges and labels `before` does, its store and heads kept in step.
    pub(in crate::graph) open spec fn beside_heads(&self, before: &Self) -> bool {
        &&& self.spills == before.spills
        &&& self.postings == before.postings
        &&& self.columns == before.columns
        &&& self.tally == before.tally
        &&& self.labels == before.labels
        &&& self.scratch.ready()
        &&& self.store.id() == before.store.id()
        &&& self.store.nodes() == before.store.nodes()
        &&& sound(&self.store, &self.labels, self.heads@)
        &&& labeled(&self.labels, self.heads@)
        &&& forall|i: int| #[trigger] self.store.spec_record_at(i) == before.store.spec_record_at(i)
        &&& forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&before.store, &before.labels, before.heads@, d)
        &&& marks_kept(&self.store, &before.store)
    }

    /// The graph is `before` with node `n`'s edges maybe moved out of its record: every bucket
    /// has the edges and the room it had.
    spec fn uncrowded_from(&self, before: &Self, n: int) -> bool {
        &&& self.beside_heads(before)
        &&& self.heads@.len() == before.heads@.len()
        &&& self.heads@[n].len() == before.heads@[n].len()
        &&& forall|m: int| 0 <= m < before.heads@.len() && m != n ==> #[trigger] self.heads@[m] == before.heads@[m]
        &&& forall|j: int| 0 <= j < before.heads@[n].len()
            ==> #[trigger] self.heads@[n][j].spec_key() == before.heads@[n][j].spec_key()
        &&& forall|m: int, j: int| is_at(before.heads@, m, j)
            ==> #[trigger] roomy_moved(&self.store, &before.store, self.heads@, before.heads@, (m, j), j)
        &&& forall|m: int| 0 <= m < before.heads@.len() && m != n ==> #[trigger] places(&self.store, m) == places(&before.store, m)
            && self.store.record_bytes(m) == before.store.record_bytes(m)
        &&& room_of(self.store.record_bytes(n)) == room_of(before.store.record_bytes(n))
    }

    /// The graph is `before` with node `n`'s bucket of `key` made, `b`, empty.
    pub(in crate::graph) open spec fn made(&self, before: &Self, n: int, key: Key, b: Bucket) -> bool {
        &&& self.beside_heads(before)
        &&& self.store.spare() + 3 >= before.store.spare()
        &&& has_key(self.heads@, n, key)
        &&& b == bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key))
        &&& b.head_of().spec_key() == key
        &&& b.head_of().blank()
        &&& b.roomy_in(&self.store)
        &&& forall|m: int| 0 <= m < before.heads@.len() && m != n ==> #[trigger] places(&self.store, m) == places(&before.store, m)
            && self.store.record_bytes(m) == before.store.record_bytes(m)
        &&& room_of(self.store.record_bytes(n)) + 1 >= room_of(before.store.record_bytes(n))
        &&& stays(&self.store, &before.store, self.heads@, before.heads@, n, key)
        &&& forall|m: int, k: Key| has_key(self.heads@, m, k) && !(m == n && k == key)
            ==> #[trigger] has_key(before.heads@, m, k)
    }
}

/// A step that keeps every bucket's key, place among its node's and room, then one that
/// [`stays`], together [`stays`].
proof fn lemma_stays_after<M: Memory>(
    stores: (&Store<M>, &Store<M>, &Store<M>),
    hs: (Seq<Seq<Head>>, Seq<Seq<Head>>, Seq<Seq<Head>>),
    n: int,
    key: Key,
)
    requires
        0 <= n < hs.0.len(),
        hs.1.len() == hs.0.len(),
        hs.1[n].len() == hs.0[n].len(),
        forall|m: int| 0 <= m < hs.0.len() && m != n ==> #[trigger] hs.1[m] == hs.0[m],
        forall|j: int| 0 <= j < hs.0[n].len() ==> #[trigger] hs.1[n][j].spec_key() == hs.0[n][j].spec_key(),
        forall|m: int, j: int| is_at(hs.0, m, j) ==> #[trigger] roomy_moved(stores.1, stores.0, hs.1, hs.0, (m, j), j),
        stays(stores.2, stores.1, hs.2, hs.1, n, key),
    ensures
        stays(stores.2, stores.0, hs.2, hs.0, n, key),
{
    let p = choose|p: int| #[trigger] stays_at(stores.2, stores.1, hs.2, hs.1, n, key, p);
    assert forall|m: int| 0 <= m < hs.0.len() && m != n implies #[trigger] hs.2[m] == hs.0[m] by {
        assert(hs.1[m] == hs.0[m]);
    }
    assert forall|j: int| 0 <= j < hs.0[n].len()
        implies hs.2[n][#[trigger] moved_to(hs.2, hs.0, (n, j), (n, p))].spec_key() == hs.0[n][j].spec_key() by {
        assert(moved_to(hs.2, hs.1, (n, j), (n, p)) == moved_to(hs.2, hs.0, (n, j), (n, p)));
        assert(hs.1[n][j].spec_key() == hs.0[n][j].spec_key());
    }
    assert forall|m: int, j: int| is_at(hs.0, m, j) && !(m == n && hs.0[m][j].spec_key() == key)
        implies roomy_moved(stores.2, stores.0, hs.2, hs.0, (m, j), #[trigger] moved_to(hs.2, hs.0, (m, j), (n, p))) by {
        assert(roomy_moved(stores.1, stores.0, hs.1, hs.0, (m, j), j));
        if m == n {
            assert(hs.1[n][j].spec_key() == hs.0[n][j].spec_key());
        } else {
            assert(hs.1[m] == hs.0[m]);
        }
        assert(is_at(hs.1, m, j));
        let i = moved_to(hs.2, hs.1, (m, j), (n, p));
        assert(i == moved_to(hs.2, hs.0, (m, j), (n, p)));
        assert(roomy_moved(stores.2, stores.1, hs.2, hs.1, (m, j), i));
    }
    assert(stays_at(stores.2, stores.0, hs.2, hs.0, n, key, p));
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Makes the empty bucket of the key `of.0`, which the node `record` reads lacks, with room
    /// for the edges `of.1` counts where its head can hold them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            labeled(&old(self).labels, old(self).heads@),
            old(self).labels.used(of.0.label_of()),
            old(self).scratch.ready(),
            old(self).store.spare() >= 3,
            record.read_from(&old(self).store),
            !has_key(old(self).heads@, record.node_of(), of.0),
            room_of(old(self).store.record_bytes(record.node_of())) >= 1,
        ensures
            r matches Some(b) && final(self).made(old(self), record.node_of(), of.0, b)
                && b.spacious(old(self).labels.width_of(of.0.label_of()), (of.1.0 as int, of.1.1)),
    ))]
    pub(in crate::graph) fn make_bucket(
        &mut self,
        record: Record,
        of: (Key, (u8, Ids)),
    ) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = record.node_of();
            let ghost (s0, h0) = (self.store, self.heads@);
            record.lemma_node(&s0);
        }
        let record = self.uncrowded(record);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (s1, h1) = (self.store, self.heads@);
            record.lemma_node(&s1);
            record.lemma_room(&s1);
            assert(node_ok(&s1, &self.labels, h1, n));
            assert forall|i: int| 0 <= i < h1[n].len() implies #[trigger] h1[n][i].spec_key() != of.0 by {
                assert(is_at(h0, n, i));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h1[n]));
        let made = record.make(&mut self.store, &mut self.scratch, &self.labels, of);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Some(b) = made {
                let key = of.0;
                let put = choose|put: (Seq<Head>, int)| #[trigger] made_as(&self.store, &s1, &self.labels, n, h1[n], b, put);
                self.labels.lemma_narrow(key.label_of());
                lemma_made(&self.store, &s1, &self.labels, h1, n, b, put);
                self.heads@ = h1.update(n, put.0);
                lemma_put_keys(&self.labels, h1, n, put.0, put.1, key);
                lemma_key_at(&self.store, &self.labels, self.heads@, n, put.1);
                lemma_stays_after((&s0, &s1, &self.store), (h0, h1, self.heads@), n, key);
                lemma_same_then((&s0, &s1, &self.store), h0.len(), n);
                assert forall|m: int, k: Key| has_key(self.heads@, m, k) && !(m == n && k == key)
                    implies #[trigger] has_key(h0, m, k) by {
                    assert(has_key(h1, m, k));
                    let j = choose|j: int| is_at(h1, m, j) && #[trigger] h1[m][j].spec_key() == k;
                    assert(is_at(h0, m, j) && h0[m][j].spec_key() == k);
                }
                assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m)
                    && tail_of(&self.store, m) == tail_of(&s0, m) by {
                    assert(mark_of(&s1, m) == mark_of(&s0, m) && tail_of(&s1, m) == tail_of(&s0, m));
                }
                assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&s0, &self.labels, h0, d) by {
                    assert(half(&s1, &self.labels, h1, d) == half(&s0, &self.labels, h0, d));
                }
            }
        }
        made
    }

    /// `record`, its one bucket's edges moved out of its head if they leave no room for a second
    /// head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            labeled(&old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            old(self).store.spare() >= 1,
            record.read_from(&old(self).store),
        ensures
            final(self).uncrowded_from(old(self), record.node_of()),
            r.read_from(&final(self).store),
            r.node_of() == record.node_of(),
            final(self).store.spare() == old(self).store.spare() || {
                &&& final(self).store.spare() + 1 >= old(self).store.spare()
                &&& snug(&final(self).store, &final(self).labels, record.node_of(), final(self).heads@[record.node_of()])
            },
    ))]
    fn uncrowded(&mut self, record: Record) -> Record {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = record.node_of();
            let ghost (s0, h0) = (self.store, self.heads@);
            record.lemma_node(&s0);
            assert(node_ok(&s0, &self.labels, h0, n));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h0[n]));
        let crowded = record.crowded(&self.store, &self.labels);
        let Some(mut one) = crowded else {
            return record;
        };
        let width = self.labels.width(one.key().label()).len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost w = width_at(&self.labels, h0, n, 0);
            assert(is_at(h0, n, 0));
            Bucket::lemma_of(places(&s0, n)[0], h0[n][0]);
            one.lemma_parts();
            assert(one == bucket_at(&s0, h0, n, 0));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(w));
        one.outgrow(&mut self.store, width);
        #[cfg(verus_keep_ghost)]
        proof! {
            let key = h0[n][0].spec_key();
            let none = Seq::<(u32, Seq<u8>)>::empty();
            lemma_took_all(&self.store, &s0, &self.labels, h0, (n, 0), one, none);
            assert(regrown_at(&self.store, &s0, &self.labels, h0, (n, 0), one));
            lemma_regrown_kept(&self.store, &s0, &self.labels, h0, (n, 0), one);
            self.heads@ = edit(h0, n, 0, one.head_of());
            assert(edges_from(n, key, none) == Multiset::<Edge>::empty());
            assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&s0, &self.labels, h0, d) by {
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(half(&s0, &self.labels, h0, d).add(Multiset::<Edge>::empty()) =~= half(&s0, &self.labels, h0, d));
            }
            assert forall|m: int, j: int| is_at(h0, m, j)
                implies #[trigger] roomy_moved(&self.store, &s0, self.heads@, h0, (m, j), j) by {
                if m != n || j != 0 {
                    assert(bucket_at(&self.store, self.heads@, m, j) == bucket_at(&s0, h0, m, j));
                }
            }
            assert(node_ok(&self.store, &self.labels, self.heads@, n));
            Bucket::lemma_of(places(&self.store, n)[0], one.head_of());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(&s0));
        record.again(&self.store)
    }
}
