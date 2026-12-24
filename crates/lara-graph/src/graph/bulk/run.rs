//! Loading one run of halves: making the bucket they go to and filling it, in the record at
//! once when the node has no bucket yet and they fit its head.

#[cfg(verus_keep_ghost)]
use super::super::model::*;
use super::{Graph, Half, Source};
#[cfg(verus_keep_ghost)]
use super::{Seen, alike, gain, lemma_run_gain, seen_all, span, starts, total};
#[cfg(not(verus_keep_ghost))]
use crate::bucket::Bucket;
#[cfg(verus_keep_ghost)]
use crate::bucket::{Bucket, Head, Slot, fill_cost, fill_fits, lemma_fill_cost, pairs};
#[cfg(verus_keep_ghost)]
use crate::edge::{Direction, Key, MAX_WIDTH};
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{made_as, places, room_of, same_front};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u32_of};
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Edges at most that a node's first bucket holds in the record, whatever their width.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const IN_HEAD: usize = 5;

/// Bytes of edges a node's first bucket holds in the record.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const HEAD_ROOM: usize = 20;

#[cfg(verus_keep_ghost)]
verus! {

/// The edges of the run of halves of `s` from `at` to `end`: their other ends and values.
pub(super) open spec fn run_of(s: Seq<Half>, at: int, end: int) -> Seq<(u32, Seq<u8>)> {
    Seq::new((end - at) as nat, |j: int| (s[at + j].other, s[at + j].value@))
}

impl<M: Memory> Graph<M> {
    /// The graph can take the run of halves of `s` from `run.0` to `run.1` into a new bucket
    /// of their node, read as `record`: of their key, which it lacks, sorted by other end.
    spec fn takes(&self, record: Record, s: Seq<Half>, run: (int, int)) -> bool {
        let (at, end) = run;
        let n = s[at].node as int;
        let key = s[at].key;
        let w = self.labels.width_of(key.label_of());
        &&& sound(&self.store, &self.labels, self.heads@)
        &&& labeled(&self.labels, self.heads@)
        &&& self.labels.used(key.label_of())
        &&& self.scratch.ready()
        &&& record.read_from(&self.store)
        &&& record.node_of() == n
        &&& 0 <= at < end <= s.len()
        &&& forall|q: int| at <= q < end ==> (#[trigger] s[q]).node == n && s[q].key == key && s[q].value@.len() == w.size()
        &&& forall|a: int, b: int| at <= a <= b < end ==> (#[trigger] s[a]).other <= (#[trigger] s[b]).other
        &&& w.size() <= MAX_WIDTH
        &&& forall|i: int| 0 <= i < self.heads@[n].len() ==> #[trigger] self.heads@[n][i].spec_key() != key
        &&& room_of(self.store.record_bytes(n)) >= 1
        &&& fill_fits(end - at, w.size() as int)
        &&& end - at <= u32::MAX
        &&& (end - at) * (4 + w.size()) <= usize::MAX
        &&& self.store.spare() >= 3 + fill_cost(end - at, w.size() as int)
    }

    /// The graph is `before` with node `n`'s bucket of `key` made, holding `run`, taking
    /// `cost` pages at most.
    spec fn took_run(&self, before: &Self, n: int, key: Key, run: Seq<(u32, Seq<u8>)>, cost: int) -> bool {
        &&& sound(&self.store, &self.labels, self.heads@)
        &&& labeled(&self.labels, self.heads@)
        &&& self.labels == before.labels
        &&& self.scratch.ready()
        &&& self.spills == before.spills
        &&& self.postings == before.postings
        &&& self.columns == before.columns
        &&& self.store.id() == before.store.id()
        &&& self.store.nodes() == before.store.nodes()
        &&& self.store.spare() + cost >= before.store.spare()
        &&& forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&before.store, &before.labels, before.heads@, d)
                .add(if d == key.direction_of() { edges_from(n, key, run) } else { Multiset::empty() })
        &&& forall|m: int, k: Key| has_key(self.heads@, m, k) && !(m == n && k == key) ==> #[trigger] has_key(before.heads@, m, k)
        &&& forall|m: int| 0 <= m < before.store.nodes() && m != n
            ==> #[trigger] self.store.record_bytes(m) == before.store.record_bytes(m)
        &&& room_of(self.store.record_bytes(n)) + 1 >= room_of(before.store.record_bytes(n))
        &&& marks_kept(&self.store, &before.store)
    }
}

impl<M: Memory> Graph<M> {
    /// The graph can fill node `at.0`'s empty bucket `bucket`, its `at.1`-th, with the run of
    /// halves of `s` from `run.0` to `run.1`: of its key, sorted by other end, with room in its
    /// slot for as many as it was made for.
    pub(super) open spec fn fills(&self, bucket: Bucket, at: (int, int), s: Seq<Half>, run: (int, int)) -> bool {
        let (from, end) = run;
        let key = s[from].key;
        let w = self.labels.width_of(key.label_of());
        &&& sound(&self.store, &self.labels, self.heads@)
        &&& labeled(&self.labels, self.heads@)
        &&& self.scratch.ready()
        &&& is_at(self.heads@, at.0, at.1)
        &&& bucket == bucket_at(&self.store, self.heads@, at.0, at.1)
        &&& bucket.head_of().blank()
        &&& bucket.head_of().spec_key() == key
        &&& bucket.spacious(w, if end - from <= u8::MAX { end - from } else { u8::MAX as int })
        &&& 0 <= from < end <= s.len()
        &&& forall|q: int| from <= q < end ==> (#[trigger] s[q]).node == at.0 && s[q].key == key && s[q].value@.len() == w.size()
        &&& forall|a: int, b: int| from <= a <= b < end ==> (#[trigger] s[a]).other <= (#[trigger] s[b]).other
        &&& w.size() <= MAX_WIDTH
        &&& fill_fits(end - from, w.size() as int)
        &&& end - from <= u32::MAX
        &&& (end - from) * (4 + w.size()) <= usize::MAX
        &&& self.store.spare() >= fill_cost(end - from, w.size() as int)
    }

    /// The graph is `before` with node `at.0`'s bucket `at.1`, of `key`, filled with `run`,
    /// taking `cost` pages at most: the other buckets, the records and the marks as they were.
    pub(super) open spec fn filled(&self, before: &Self, at: (int, int), key: Key, run: Seq<(u32, Seq<u8>)>, cost: int) -> bool {
        &&& exists|b: Bucket| #[trigger] regrown_at(&self.store, &before.store, &before.labels, before.heads@, at, b)
            && self.heads@ == edit(before.heads@, at.0, at.1, b.head_of())
        &&& labeled(&self.labels, self.heads@)
        &&& self.labels == before.labels
        &&& self.scratch.ready()
        &&& self.spills == before.spills
        &&& self.postings == before.postings
        &&& self.columns == before.columns
        &&& self.store.spare() + cost >= before.store.spare()
        &&& forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&before.store, &before.labels, before.heads@, d)
                .add(if d == key.direction_of() { edges_from(at.0, key, run) } else { Multiset::empty() })
        &&& forall|m: int, k: Key| #[trigger] has_key(self.heads@, m, k) ==> has_key(before.heads@, m, k)
    }
}

/// Node `n`'s heads now `later`, with one of `key`, used, at `p` and the rest those it had,
/// are labeled and have only the keys they had and `key`.
proof fn lemma_put_keys(labels: &Labels, heads: Seq<Seq<Head>>, n: int, later: Seq<Head>, p: int, key: Key)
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

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Makes node `sorted[at].node`'s bucket of `sorted[at].key`, which it lacks, and fills it
    /// with the run of halves from `at` to `end`, laid out in `room` unless they fit the record.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(g0): Ghost<Self>
        requires
            origin.holds(sorted@),
            old(self).kept_from(&g0),
            0 <= run.0 < run.1 <= sorted@.len(),
            starts(seen_all(sorted@), run.0 as int),
            span(seen_all(sorted@), run.0 as int) == run.1 - run.0,
            forall|q: int| run.0 <= q < run.1 ==> alike(#[trigger] seen_all(sorted@)[q], seen_all(sorted@)[run.0 as int]),
            forall|q: int| run.0 <= q < run.1 ==> (#[trigger] seen_all(sorted@)[q]).3.len()
                == old(self).labels.width_of(seen_all(sorted@)[run.0 as int].1.label_of()).size(),
            forall|a: int, b: int| run.0 <= a <= b < run.1 ==> (#[trigger] seen_all(sorted@)[a]).2 <= (#[trigger] seen_all(sorted@)[b]).2,
            g0.half_ok(seen_all(sorted@)[run.0 as int]),
            g0.run_fits(seen_all(sorted@), run.0 as int),
            !has_key(old(self).heads@, seen_all(sorted@)[run.0 as int].0 as int, seen_all(sorted@)[run.0 as int].1),
            room_of(old(self).store.record_bytes(seen_all(sorted@)[run.0 as int].0 as int)) >= 1,
            old(self).store.spare() >= g0.cost_at(seen_all(sorted@), run.0 as int),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).kept_from(&g0),
            final(self).store.spare() + g0.cost_at(seen_all(sorted@), run.0 as int) >= old(self).store.spare(),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d)
                    .add(total(seen_all(sorted@).subrange(run.0 as int, run.1 as int), |v: Seen| gain(v, d))),
            forall|m: int, key: Key| has_key(final(self).heads@, m, key)
                && !(m == seen_all(sorted@)[run.0 as int].0 && key == seen_all(sorted@)[run.0 as int].1)
                ==> #[trigger] has_key(old(self).heads@, m, key),
            forall|m: int| 0 <= m < g0.store.nodes() && m != seen_all(sorted@)[run.0 as int].0
                ==> #[trigger] final(self).store.record_bytes(m) == old(self).store.record_bytes(m),
            room_of(final(self).store.record_bytes(seen_all(sorted@)[run.0 as int].0 as int)) + 1
                >= room_of(old(self).store.record_bytes(seen_all(sorted@)[run.0 as int].0 as int)),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    pub(super) fn fill_run(
        &mut self,
        sorted: &[Half],
        run: (usize, usize),
        room: (&mut Vec<u8>, &mut Vec<u8>),
        origin: Source<'_>,
    ) {
        let (at, end) = run;
        let first = sorted[at];
        let key = first.key;
        let label = key.label();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost n = first.node as int;
            let ghost s0 = self.store;
            let ghost l0 = self.labels;
            let ghost h0 = self.heads@;
            assert(s[at as int] == first.seen());
            assert(g0.labels.ready(label));
        }
        self.labels.use_label(&mut self.store, label);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert forall|i: int| 0 <= i < s0.nodes() implies same_front(#[trigger] self.store.record_bytes(i), s0.record_bytes(i)) by {
                assert(self.store.record_bytes(i) == s0.record_bytes(i));
            }
            lemma_store_kept(&self.store, &s0, &l0, h0);
            lemma_label_used(&self.store, &self.labels, &l0, h0, label);
            let ghost sa = self.store;
        }
        let Some(record) = Record::read(&self.store, first.node) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return;
        };
        let width = self.labels.width(label).len();
        let count = end - at;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            record.lemma_room(&sa);
            self.labels.lemma_narrow(label);
            Key::lemma_of(label, key.direction_of());
            assert forall|i: int| 0 <= i < h0[n].len() implies #[trigger] h0[n][i].spec_key() != key by {
                assert(is_at(h0, n, i));
            }
            assert forall|q: int| at <= q < end implies (#[trigger] sorted@[q]).node == n && sorted@[q].key == key
                && sorted@[q].value@.len() == width by {
                assert(alike(s[q], s[at as int]));
            }
            assert forall|a: int, b: int| at <= a <= b < end implies (#[trigger] sorted@[a]).other <= (#[trigger] sorted@[b]).other by {
                assert(s[a].2 <= s[b].2);
            }
            let ghost before = *self;
            let ghost run = run_of(sorted@, at as int, end as int);
            assert(self.takes(record, sorted@, (at as int, end as int)));
        }
        let bare = if count <= IN_HEAD && count * (4 + width) <= HEAD_ROOM {
            record.bare(key)
        } else {
            None
        };
        match bare {
            Some(bucket) => self.start_run((&record, bucket), sorted, (at, end), origin),
            None => self.make_run(record, sorted, (at, end), room, origin),
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_fill_cost(end - at, before.labels.width_of(key.label_of()).size() as int);
            assert(sorted@[at as int].key == s[at as int].1);
            assert(sa.spare() == s0.spare());
            assert(self.store.spare() + g0.cost_at(s, at as int) >= s0.spare());
            assert forall|m: int| 0 <= m < g0.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&g0.store, m)
                && tail_of(&self.store, m) == tail_of(&g0.store, m) by {
                assert(mark_of(&self.store, m) == mark_of(&sa, m) && tail_of(&self.store, m) == tail_of(&sa, m));
                assert(mark_of(&sa, m) == mark_of(&s0, m) && tail_of(&sa, m) == tail_of(&s0, m));
                assert(mark_of(&s0, m) == mark_of(&g0.store, m) && tail_of(&s0, m) == tail_of(&g0.store, m));
            }
            assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&s0, &l0, h0, d).add(total(s.subrange(at as int, end as int), |v: Seen| gain(v, d))) by {
                lemma_run_gain(s, at as int, run, n as u32, key, d);
                assert(s.subrange(at as int, at + run.len()) =~= s.subrange(at as int, end as int));
                assert(half(&sa, &self.labels, h0, d) == half(&s0, &l0, h0, d));
            }
        }
    }

    /// Makes node `sorted[run.0].node`'s first bucket in its record, `bucket` as
    /// [`Record::bare`] placed it, holding the run of halves from `run.0` to `run.1`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            origin.holds(sorted@),
            old(self).takes(*bare.0, sorted@, (run.0 as int, run.1 as int)),
            (run.1 - run.0) * (4 + old(self).labels.width_of(sorted@[run.0 as int].key.label_of()).size()) <= HEAD_ROOM,
            bare.0.is_bare(),
            bare.1.place_of() == bare.0.place_spec(1, Slot::Full),
            bare.1.place_of().slot_of() == Slot::Full,
            bare.1.head_of().blank(),
            bare.1.head_of().spec_key() == sorted@[run.0 as int].key,
        ensures
            final(self).took_run(&*old(self), sorted@[run.0 as int].node as int, sorted@[run.0 as int].key,
                run_of(sorted@, run.0 as int, run.1 as int), 3),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn start_run(
        &mut self,
        bare: (&Record, Bucket),
        sorted: &[Half],
        run: (usize, usize),
        origin: Source<'_>,
    ) {
        let (record, bucket) = bare;
        let (at, end) = run;
        let mut bucket = bucket;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = record.node_of();
            let ghost key = sorted@[at as int].key;
            let ghost width = self.labels.width_of(key.label_of());
            let ghost w = width.size() as int;
            let ghost es = run_of(sorted@, at as int, end as int);
            let ghost was = bucket;
            let ghost sa = self.store;
            let ghost h0 = self.heads@;
            bucket.head_of().lemma_blank(Slot::Full, width);
            assert(bucket.edges_of(width) =~= Seq::<(u32, Seq<u8>)>::empty());
            assert(es.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
            record.lemma_node(&sa);
            assert(node_ok(&sa, &self.labels, h0, n));
        }
        let size = self.labels.width(sorted[at].label()).len();
        let mut q = at;
        // Bound: slice: the run lies in `sorted`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= q <= end <= sorted@.len(),
                (end - at) * (4 + w) <= HEAD_ROOM,
                w == width.size(),
                size == w,
                w <= MAX_WIDTH,
                es == run_of(sorted@, at as int, end as int),
                origin.holds(sorted@),
                forall|p: int| at <= p < end ==> (#[trigger] sorted@[p]).value@.len() == w,
                bucket.place_of() == was.place_of(),
                bucket.place_of().slot_of() == Slot::Full,
                bucket.head_of().spec_key() == key,
                bucket.head_of().fits(Slot::Full),
                bucket.head_of().laid(Slot::Full, width),
                bucket.head_of().holds_inline(q - at),
                q > at ==> bucket.head_of().is_inline(),
                bucket.edges_of(width).to_multiset() == es.take(q - at).to_multiset(),
                crate::bucket::sorted(bucket.edges_of(width)),
            decreases end - q,
        ))]
        while q < end {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((q - at + 1) * (4 + w) <= (end - at) * (4 + w)) by (nonlinear_arith)
                    requires q < end, w >= 0, at <= q;
            }
            let Some(value) = origin.value(&sorted[q], size) else {
                return;
            };
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(width), Ghost(q - at));
            bucket.add_inline(sorted[q].other, value);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(es[q - at] == (sorted@[q as int].other, sorted@[q as int].value@));
                assert(es.take(q - at).push(es[q - at]) =~= es.take(q - at + 1));
            }
            q += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(es.take(end - at) =~= es);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h0[n]));
        record.start_with(&mut self.store, &self.labels, &bucket);
        #[cfg(verus_keep_ghost)]
        proof! {
            let put = choose|put: (Seq<Head>, int)| #[trigger] made_as(&self.store, &sa, &self.labels, n, h0[n], bucket, put);
            lemma_made(&self.store, &sa, &self.labels, h0, n, bucket, put);
            self.heads@ = h0.update(n, put.0);
            lemma_put_keys(&self.labels, h0, n, put.0, put.1, key);
            assert(bucket.edges_of(width).to_multiset() =~= Seq::<(u32, Seq<u8>)>::empty().to_multiset().add(es.to_multiset())) by {
                broadcast use vstd::multiset::group_multiset_axioms;
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
            }
            lemma_edges_add(n, key, bucket.edges_of(width), Seq::empty(), es);
            assert(edges_from(n, key, Seq::<(u32, Seq<u8>)>::empty()) == Multiset::<Edge>::empty());
            assert(edges_from(n, key, bucket.edges_of(width)) =~= edges_from(n, key, es)) by {
                broadcast use vstd::multiset::group_multiset_axioms;
            }
        }
    }

    /// Makes node `sorted[run.0].node`'s bucket of `sorted[run.0].key` and fills it with the run
    /// of halves from `run.0` to `run.1`, laid out in `room`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            origin.holds(sorted@),
            old(self).takes(record, sorted@, (run.0 as int, run.1 as int)),
        ensures
            final(self).took_run(&*old(self), sorted@[run.0 as int].node as int, sorted@[run.0 as int].key,
                run_of(sorted@, run.0 as int, run.1 as int),
                3 + fill_cost(run.1 - run.0, old(self).labels.width_of(sorted@[run.0 as int].key.label_of()).size() as int)),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn make_run(
        &mut self,
        record: Record,
        sorted: &[Half],
        run: (usize, usize),
        room: (&mut Vec<u8>, &mut Vec<u8>),
        origin: Source<'_>,
    ) {
        let (at, end) = run;
        let (targets, values) = room;
        let key = sorted[at].key;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = record.node_of();
            let ghost sa = self.store;
            let ghost h0 = self.heads@;
            let ghost es = run_of(sorted@, at as int, end as int);
            record.lemma_node(&sa);
            record.lemma_room(&sa);
            assert(node_ok(&sa, &self.labels, h0, n));
            lemma_fill_cost(end - at, self.labels.width_of(key.label_of()).size() as int);
        }
        let of = (key, saturated(end - at));
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h0[n]));
        let made = record.make(&mut self.store, &mut self.scratch, &self.labels, of);
        let Some(bucket) = made else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost put = choose|put: (Seq<Head>, int)| #[trigger] made_as(&self.store, &sa, &self.labels, n, h0[n], bucket, put);
            lemma_made(&self.store, &sa, &self.labels, h0, n, bucket, put);
            self.heads@ = h0.update(n, put.0);
            lemma_put_keys(&self.labels, h0, n, put.0, put.1, key);
            lemma_key_at(&self.store, &self.labels, self.heads@, n, put.1);
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
            let ghost i = put.1;
            self.lemma_bucket_of(n, key);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((n, i)));
        self.fill_made(bucket, sorted, (at, end), (targets, values), origin);
        #[cfg(verus_keep_ghost)]
        proof! {
            let b = choose|b: Bucket| #[trigger] regrown_at(&self.store, &s1, &self.labels, h1, (n, i), b)
                && self.heads@ == edit(h1, n, i, b.head_of());
            assert forall|m: int| 0 <= m < sa.nodes() && m != n implies #[trigger] self.store.record_bytes(m)
                == sa.record_bytes(m) by {
                assert(node_ok(&sa, &self.labels, h0, m));
                assert(s1.record_bytes(m) == sa.record_bytes(m));
                assert(h1.len() == s1.nodes());
                assert(places(&self.store, m) == places(&s1, m));
                assert(self.store.record_bytes(m) == s1.record_bytes(m));
            }
            assert forall|m: int| 0 <= m < s1.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&sa, m)
                && tail_of(&self.store, m) == tail_of(&sa, m) by {
                assert(mark_of(&self.store, m) == mark_of(&s1, m) && tail_of(&self.store, m) == tail_of(&s1, m));
            }
            assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&sa, &self.labels, h0, d)
                    .add(if d == key.direction_of() { edges_from(n, key, es) } else { Multiset::empty() }) by {
                assert(half(&s1, &self.labels, h1, d) == half(&sa, &self.labels, h0, d));
            }
            assert forall|m: int, k: Key| has_key(self.heads@, m, k) && !(m == n && k == key) implies #[trigger] has_key(h0, m, k) by {
                assert(has_key(h1, m, k));
            }
        }
    }

    /// Fills node `at.0`'s empty bucket `bucket`, its `at.1`-th, with the run of halves from
    /// `run.0` to `run.1`, laid out in `room`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(at): Ghost<(int, int)>
        requires
            origin.holds(sorted@),
            old(self).fills(bucket, at, sorted@, (run.0 as int, run.1 as int)),
        ensures
            final(self).filled(&*old(self), at, sorted@[run.0 as int].key, run_of(sorted@, run.0 as int, run.1 as int),
                fill_cost(run.1 - run.0, old(self).labels.width_of(sorted@[run.0 as int].key.label_of()).size() as int)),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[inline]
    pub(super) fn fill_made(
        &mut self,
        mut bucket: Bucket,
        sorted: &[Half],
        run: (usize, usize),
        room: (&mut Vec<u8>, &mut Vec<u8>),
        origin: Source<'_>,
    ) {
        let (from, end) = run;
        let (targets, values) = room;
        let key = sorted[from].key;
        let label = key.label();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (n, i) = at;
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
            let ghost es = run_of(sorted@, from as int, end as int);
            let ghost w = self.labels.width_of(label);
            assert(node_ok(&s1, &self.labels, h1, n));
            Bucket::lemma_of(places(&s1, n)[i], h1[n][i]);
            assert(h1[n][i].spec_key() == key);
            assert(width_at(&self.labels, h1, n, i) == w);
        }
        let width = self.labels.width(label).len();
        origin.lay(sorted, (from, end), width, targets, values);
        let Ok(edges) = u32::try_from(end - from) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(pairs(targets@, values@, width as int) == es);
            bucket.lemma_ok_slot(&self.store, n, w);
            if bucket.place_of().slot_of().size() < 11 {
                let size = bucket.place_of().slot_of().size();
                let more = if end - from <= u8::MAX { end - from } else { u8::MAX as int };
                bucket.head_of().lemma_takes_fewer(w, more, more, size as int);
                assert(more == edges as int);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(self.labels.width_of(label)));
        bucket.fill(
            &mut self.store,
            &mut self.scratch,
            (targets.as_slice(), values.as_slice()),
            edges,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_took_all(&self.store, &s1, &self.labels, h1, (n, i), bucket, es);
            self.heads@ = edit(h1, n, i, bucket.head_of());
            lemma_edit_keys(&self.labels, h1, n, i, bucket.head_of());
            assert(regrown_at(&self.store, &s1, &self.labels, h1, (n, i), bucket) && self.heads@ == edit(h1, n, i, bucket.head_of()));
            assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&s1, &self.labels, h1, d)
                    .add(if d == key.direction_of() { edges_from(n, key, es) } else { Multiset::empty() }) by {
                broadcast use vstd::multiset::group_multiset_axioms;
                if d != key.direction_of() {
                    assert(half(&self.store, &self.labels, self.heads@, d) == half(&s1, &self.labels, h1, d));
                    assert(half(&s1, &self.labels, h1, d).add(Multiset::empty()) =~= half(&s1, &self.labels, h1, d));
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Source<'_> {
    /// Lays the other ends and values of the halves of `sorted` from `run.0` to `run.1` out in
    /// `targets` and `values`, as a bucket holds a run: the ends as `u32`s, then the values, each
    /// `width` bytes.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.holds(sorted@),
            width <= 32,
            run.0 < run.1 <= sorted@.len(),
            (run.1 - run.0) * (4 + width) <= usize::MAX,
            forall|q: int| run.0 <= q < run.1 ==> (#[trigger] sorted@[q]).value@.len() == width,
        ensures
            final(targets)@.len() == 4 * (run.1 - run.0),
            final(values)@.len() == width * (run.1 - run.0),
            pairs(final(targets)@, final(values)@, width as int)
                == Seq::new((run.1 - run.0) as nat, |j: int| (sorted@[run.0 + j].other, sorted@[run.0 + j].value@)),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn lay(
        &self,
        sorted: &[Half],
        run: (usize, usize),
        width: usize,
        targets: &mut Vec<u8>,
        values: &mut Vec<u8>,
    ) {
        let n = run.1 - run.0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(4 * n <= usize::MAX && width * n <= usize::MAX) by (nonlinear_arith)
                requires n * (4 + width) <= usize::MAX;
        }
        targets.clear();
        targets.resize(4 * n, 0);
        values.clear();
        values.resize(width * n, 0);
        let mut k: usize = 0;
        // Bound: slice: the run lies in `sorted`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= n,
                n == run.1 - run.0,
                self.holds(sorted@),
                width <= 32,
                run.1 <= sorted@.len(),
                n * (4 + width) <= usize::MAX,
                4 * n <= usize::MAX,
                width * n <= usize::MAX,
                forall|q: int| run.0 <= q < run.1 ==> (#[trigger] sorted@[q]).value@.len() == width,
                targets@.len() == 4 * n,
                values@.len() == width * n,
                forall|j: int| 0 <= j < k ==> u32_of(#[trigger] targets@.subrange(4 * j, 4 * j + 4)) == sorted@[run.0 + j].other
                    && values@.subrange(width * j, width * j + width) == sorted@[run.0 + j].value@,
            decreases n - k,
        ))]
        while k < n {
            let h = &sorted[run.0 + k];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost t0 = targets@;
                let ghost v0 = values@;
                assert(4 * k + 4 <= 4 * n && width * k + width <= width * n) by (nonlinear_arith)
                    requires k < n;
            }
            le::put_u32(targets.as_mut_slice(), 4 * k, h.other);
            let Some(value) = self.value(h, width) else {
                return;
            };
            le::put(values.as_mut_slice(), width * k, value);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_u32();
                assert forall|j: int| 0 <= j <= k implies u32_of(#[trigger] targets@.subrange(4 * j, 4 * j + 4)) == sorted@[run.0 + j].other
                    && values@.subrange(width * j, width * j + width) == sorted@[run.0 + j].value@ by {
                    if j < k {
                        assert(4 * j + 4 <= 4 * k && width * j + width <= width * k) by (nonlinear_arith)
                            requires j < k;
                        assert(targets@.subrange(4 * j, 4 * j + 4) =~= t0.subrange(4 * j, 4 * j + 4));
                        assert(values@.subrange(width * j, width * j + width) =~= v0.subrange(width * j, width * j + width));
                    } else {
                        assert(targets@.subrange(4 * j, 4 * j + 4) =~= le::u32_bytes(h.other));
                        assert(values@.subrange(width * j, width * j + width) =~= h.value@);
                    }
                }
            }
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(pairs(targets@, values@, width as int)
                =~= Seq::new(n as nat, |j: int| (sorted@[run.0 + j].other, sorted@[run.0 + j].value@)));
        }
    }
}

/// `n` as a byte, or the largest byte when it does not fit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r as int == if n <= u8::MAX as usize { n as int } else { u8::MAX as int },
))]
#[expect(
    clippy::manual_unwrap_or,
    reason = "Verus knows no `Result::unwrap_or`, and the proofs trust nothing but the memory"
)]
pub(super) fn saturated(n: usize) -> u8 {
    match u8::try_from(n) {
        Ok(b) => b,
        Err(_) => u8::MAX,
    }
}
