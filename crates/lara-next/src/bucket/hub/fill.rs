//! Filling a hub from a sorted run, as a bulk load does: an empty bucket becomes a hub whose
//! first leaf takes the run's first edges, and each further leaf of them becomes a new last leaf.
//!
//! # Proof
//!
//! Checked by Verus (`just verus-next`): [`Bucket::fill_hub`] leaves the bucket right, holding
//! just the run, as `took_run` says, and [`append_run`] adds the rest of the run to the
//! multiset. A path to the hub's last leaf is carried from leaf to leaf with its
//! `path_load`, which each leaf raises by one and making room keeps; `hub_fits` bounds it
//! so that the top never runs out of room for a root.

use super::grow::{extend_hub, start_hub};
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Path, leaf_cap};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::took_run;
#[cfg(verus_keep_ghost)]
use crate::bucket::model::{bucket_edges, bucket_ok, bucket_set, grew, lemma_changed_sits};
use crate::bucket::{Bucket, Scratch, Tier};
#[cfg(verus_keep_ghost)]
use crate::bucket::{changed, kept_but, lemma_changed, lemma_saved_apart, records_kept};
#[cfg(verus_keep_ghost)]
use crate::bucket::{lemma_pairs_window, pairs, sorted};
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;

#[cfg(verus_keep_ghost)]
verus! {

/// How many leaves `k` edges with values of `width` bytes fill.
pub(in crate::bucket) open spec fn leaves_for(k: int, width: int) -> int {
    (k + leaf_cap_of(width) - 1) / leaf_cap_of(width)
}

/// A hub of one leaf has room for `k` more edges, with values of `width` bytes, a leaf at a time.
pub(in crate::bucket) open spec fn hub_fits(k: int, width: int) -> bool {
    let h = (DIRECTORY_MAX / 2) as int;
    h * h + h + 1 + leaves_for(k, width) <= h * h * DIRECTORY_MAX
}

/// A run of `k` more edges takes one leaf less after a full leaf, or the last of them.
proof fn lemma_leaf_less(k: int, width: int, taken: int)
    requires
        0 <= width <= MAX_WIDTH,
        1 <= k,
        taken == if k < leaf_cap_of(width) { k } else { leaf_cap_of(width) },
    ensures
        leaves_for(k - taken, width) + 1 == leaves_for(k, width),
        leaves_for(k, width) >= 1,
{
    let cap = leaf_cap_of(width);
    lemma_leaf(width, 0);
    assert(cap >= 1);
    if k < cap {
        vstd::arithmetic::div_mod::lemma_basic_div(cap - 1, cap);
        vstd::arithmetic::div_mod::lemma_basic_div(k - 1, cap);
        vstd::arithmetic::div_mod::lemma_div_plus_one(k - 1, cap);
        assert(leaves_for(k - taken, width) == 0);
        assert(leaves_for(k, width) == 1);
    } else {
        vstd::arithmetic::div_mod::lemma_div_plus_one(k - 1, cap);
        assert(leaves_for(k - taken, width) == (k - 1) / cap);
        assert(leaves_for(k, width) == (cap + (k - 1)) / cap);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(cap, k - 1 + cap, cap);
        vstd::arithmetic::div_mod::lemma_div_basics(cap);
    }
}

/// A run of `k` edges from `at` of `n`, each of `w` bytes, is in the run's bytes.
proof fn lemma_chunk_in(n: int, at: int, k: int, w: int)
    requires
        0 <= at,
        0 <= k,
        at + k <= n,
        w >= 0,
    ensures
        w * at + w * k <= w * n,
        0 <= w * at,
        w * k >= 0,
        at * w == w * at,
        k * w == w * k,
{
    assert(w * at + w * k <= w * n && 0 <= w * at && w * k >= 0 && at * w == w * at && k * w == w * k) by (nonlinear_arith)
        requires at + k <= n, w >= 0, at >= 0, k >= 0;
}

/// The edges `held`, the first `at` of the sorted `es`, come no later than the run of `k` from
/// `at`.
proof fn lemma_below(held: Seq<(u32, Seq<u8>)>, es: Seq<(u32, Seq<u8>)>, at: int, k: int)
    requires
        sorted(es),
        0 <= at < at + k <= es.len(),
        held.to_multiset() == es.take(at).to_multiset(),
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] held.to_multiset().count(e) > 0
            ==> e.0 <= es.subrange(at, at + k)[0].0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert forall|e: (u32, Seq<u8>)| #[trigger] held.to_multiset().count(e) > 0
        implies e.0 <= es.subrange(at, at + k)[0].0 by {
        assert(es.take(at).to_multiset().count(e) > 0);
        assert(es.take(at).contains(e));
        let i = choose|i: int| 0 <= i < at && es.take(at)[i] == e;
        assert(es[i].0 <= es[at].0);
    }
}

/// The first `at` edges of `es` and those from `at` to `next` are its first `next`.
proof fn lemma_take_more(es: Seq<(u32, Seq<u8>)>, at: int, next: int)
    requires
        0 <= at <= next <= es.len(),
    ensures
        es.take(at).to_multiset().add(es.subrange(at, next).to_multiset()) == es.take(next).to_multiset(),
{
    vstd::seq_lib::lemma_multiset_commutative(es.take(at), es.subrange(at, next));
    assert(es.take(at) + es.subrange(at, next) =~= es.take(next));
}

/// A hub started in `s.1` from `s.2` and grown into `s.0` changed only the bytes of its pages,
/// none of them the graph's before nor a head's at `place`.
proof fn lemma_hub_placed<M>(s: (&Store<M>, &Store<M>, &Store<M>), tops: (int, int), place: Place)
    requires
        0 <= tops.0,
        0 <= tops.1,
        place_held(s.2, place),
        forall|i: int| 0 <= i < hub_pages(s.1, tops.1).len() ==> fresh_off(s.2, #[trigger] hub_pages(s.1, tops.1)[i]),
        forall|a: nat| #[trigger] s.2.owned().contains_key(a)
            ==> s.1.owned().contains_key(a) && s.1.owned()[a] == s.2.owned()[a],
        forall|a: nat| #[trigger] s.1.owned().contains_key(a) && !s.2.owned().contains_key(a)
            ==> in_pages(hub_pages(s.1, tops.1), a as int),
        hub_grown(s.0, s.1, tops),
    ensures
        place_held(s.0, place),
        kept_but(s.0, s.2, pages_set(hub_pages(s.0, tops.0)), place),
        forall|x: nat| #[trigger] pages_set(hub_pages(s.0, tops.0)).contains(x) ==> !s.2.owned().contains_key(x),
        forall|x: nat| #[trigger] pages_set(hub_pages(s.0, tops.0)).contains(x) ==> !in_place(place, x as int),
        forall|a: nat| #[trigger] s.0.owned().contains_key(a) && !s.2.owned().contains_key(a)
            ==> pages_set(hub_pages(s.0, tops.0)).contains(a),
{
    let (s2, s1, s0) = s;
    let p1 = pages_set(hub_pages(s1, tops.1));
    let p2 = pages_set(hub_pages(s2, tops.0));
    lemma_pages_placed(s1, tops.1);
    lemma_pages_placed(s2, tops.0);
    assert forall|x: nat| #[trigger] p1.contains(x) implies !in_place(place, x as int) by {
        let i = choose|i: int| 0 <= i < hub_pages(s1, tops.1).len() && #[trigger] hub_pages(s1, tops.1)[i] <= x < hub_pages(s1, tops.1)[i] + PAGE;
        assert(fresh_off(s0, hub_pages(s1, tops.1)[i]));
        if let Place::Listed { at } = place {
            if at <= x < at + FULL {
                assert(s0.owned().dom().contains(x));
            }
        }
    }
    if let Place::Listed { at } = place {
        assert forall|i: nat| at <= i < at + FULL implies #[trigger] s1.owned().dom().contains(i) by {
            assert(s0.owned().dom().contains(i));
        }
        reveal(hub_grown);
        assert forall|i: nat| at <= i < at + FULL implies #[trigger] s2.owned().dom().contains(i) by {
            assert(s1.owned().contains_key(i));
            assert(!p1.contains(i));
            assert(!in_pages(hub_pages(s1, tops.1), i as int));
        }
    }
    lemma_grown_place(s2, s1, (tops.0, tops.1), place);
    assert forall|a: nat| #[trigger] s2.owned().contains_key(a) && !s0.owned().contains_key(a) implies p2.contains(a) by {
        if s1.owned().contains_key(a) {
            assert(p1.contains(a));
        }
    }
    assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !p2.contains(a) && !in_place(place, a as int)
        implies s2.owned().contains_key(a) && s2.owned()[a] == s0.owned()[a] by {
        assert(s1.owned().contains_key(a));
        if p1.contains(a) {
            let i = choose|i: int| 0 <= i < hub_pages(s1, tops.1).len() && #[trigger] hub_pages(s1, tops.1)[i] <= a < hub_pages(s1, tops.1)[i] + PAGE;
            assert(fresh_off(s0, hub_pages(s1, tops.1)[i]));
        }
    }
    assert(kept_but(s2, s0, p2, place));
    assert forall|x: nat| #[trigger] p2.contains(x) implies !s0.owned().contains_key(x) by {
        if p1.contains(x) {
            let i = choose|i: int| 0 <= i < hub_pages(s1, tops.1).len() && #[trigger] hub_pages(s1, tops.1)[i] <= x < hub_pages(s1, tops.1)[i] + PAGE;
            assert(fresh_off(s0, hub_pages(s1, tops.1)[i]));
        }
    }
}

} // verus!

/// Adds the edges of the `n` whose targets and values are `run`, sorted, from edge `from` on to
/// the hub under `top`, of one leaf under a lone directory holding the first `from`; returns
/// the hub's top.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(w): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        0 <= w <= MAX_WIDTH,
        hub_ok(old(store), hub.0 as int, hub.1 as int, w),
        level_of(word_of(old(store), hub.0 as int)) == 0,
        hub_leaves(old(store), hub.0 as int).len() == 1,
        1 <= hub.1 <= n,
        run.0@.len() == 4 * n,
        run.1@.len() == w * n,
        sorted(pairs(run.0@, run.1@, w)),
        hub_edges(old(store), hub.0 as int, w).to_multiset() == pairs(run.0@, run.1@, w).take(hub.1 as int).to_multiset(),
        hub_fits(n - hub.1, w),
        old(store).spare() >= 4 * leaves_for(n - hub.1, w),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 4 * leaves_for(n - hub.1, w) >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r as int, n as int, w),
        hub_edges(final(store), r as int, w).to_multiset() == pairs(run.0@, run.1@, w).to_multiset(),
        hub_grown(final(store), old(store), (r as int, hub.0 as int)),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no `usize::from(u32)`; the run is in memory"
)]
pub(in crate::bucket) fn append_run<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    hub: (u64, u32),
    run: (&[u8], &[u8]),
    n: u32,
) -> u64 {
    let (top, from) = hub;
    let (targets, values) = (run.0.len(), run.1.len());
    let width = values / n as usize;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost top0 = top as int;
        let ghost es = pairs(run.0@, run.1@, w);
        let ghost l0 = leaves_for(n - from, w);
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish(w, n as int);
        assert(w * n == n * w) by (nonlinear_arith);
        assert(width == w);
        lemma_frame_grown(store, store, top0);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(from as int), Ghost(w));
    let mut path = Path::to(store, top, u32::MAX);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_lone_path(store, (top0, from as int, w), path);
        lemma_leaf(w, 0);
        let lone = hub_leaves(store, top0);
        assert(lone.map_values(|e: Entry| leaf_edges(store, e, w)) =~= seq![leaf_edges(store, lone[0], w)]);
        lemma_flat_one(leaf_edges(store, lone[0], w));
        assert(es.take(from as int).len() == from);
        assert(hub_edges(store, top0, w).len() == from);
        assert(leaf_edges(store, lone.last(), w).len() == from);
    }
    let cap = leaf_cap(width);
    let mut top = top;
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.id() == before.id(),
            records_kept(store, &before),
            scratch.ready(),
            0 <= w <= MAX_WIDTH,
            width == w,
            cap == leaf_cap_of(w),
            from <= at <= n,
            targets == 4 * n,
            values == w * n,
            run.0@.len() == 4 * n,
            run.1@.len() == w * n,
            sorted(es),
            es == pairs(run.0@, run.1@, w),
            hub_ok(store, top as int, at as int, w),
            hub_edges(store, top as int, w).to_multiset() == es.take(at as int).to_multiset(),
            hub_grown(store, &before, (top as int, top0)),
            path_ok(store, top as int, path),
            path_last(path),
            path_pos(store, top as int, path) == hub_leaves(store, top as int).len() - 1,
            path_load(path) + leaves_for(n - at, w)
                <= (DIRECTORY_MAX / 2) * (DIRECTORY_MAX / 2) * DIRECTORY_MAX,
            leaf_edges(store, hub_leaves(store, top as int).last(), w).len() >= 1,
            store.spare() >= 4 * leaves_for(n - at, w),
            store.spare() + 4 * (l0 - leaves_for(n - at, w)) >= before.spare(),
            l0 == leaves_for(n - from, w),
        decreases n - at,
    ))]
    while (at as usize) * 4 < targets {
        let k = if n - at < cap { n - at } else { cap };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *store;
            let ghost t0 = top as int;
            let ghost p0 = path;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            lemma_leaf_less((n - at) as int, w, k as int);
            lemma_pairs_window(run.0@, run.1@, w, n as int, at as int, k as int);
            lemma_chunk_in(n as int, at as int, k as int, w);
            lemma_below(hub_edges(store, t0, w), es, at as int, k as int);
            assert(at * 4 + k * 4 <= run.0@.len());
            assert(at * width + k * width <= values);
        }
        let chunk = (
            le::slice(run.0, at as usize * 4, k as usize * 4),
            le::slice(run.1, at as usize * width, k as usize * width),
        );
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(at as int), Ghost(w));
        let grown = extend_hub(store, scratch, (top, path), chunk, k);
        top = grown.0;
        path = grown.1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_grown_twice(store, &was, &before, (top as int, t0, top0));
            lemma_take_more(es, at as int, (at + k) as int);
        }
        at += k;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(es.take(n as int) =~= es);
    }
    top
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Moves an empty inline bucket to a hub of the `n` edges whose targets and values are
    /// `run`, sorted, a leaf at a time.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(scratch).ready(),
            bucket_ok(old(store), node, *old(self), width),
            old(self).head_of().tier matches Tier::Inline { count, .. } && count == 0,
            1 <= n,
            run.0@.len() == 4 * n,
            run.1@.len() == width.size() * n,
            sorted(pairs(run.0@, run.1@, width.size() as int)),
            hub_fits(n as int, width.size() as int),
            old(store).spare() >= 2 + 4 * leaves_for(n as int, width.size() as int),
        ensures
            final(store).spare() + 2 + 4 * leaves_for(n as int, width.size() as int) >= old(store).spare(),
            final(scratch).ready(),
            took_run(final(store), old(store), node, (*final(self), *old(self)), width, pairs(run.0@, run.1@, width.size() as int)),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `usize::from(u32)`; a leaf holds at most 1024 edges"
    )]
    pub(in crate::bucket) fn fill_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        run: (&[u8], &[u8]),
        n: u32,
    ) {
        let width_len = run.1.len() / n as usize;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost w = width.size() as int;
            let ghost es = pairs(run.0@, run.1@, w);
            let ghost was = *self;
            let ghost slot = self.place.slot_of();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(w, n as int);
            assert(w * n == n * w) by (nonlinear_arith);
            assert(width_len == w);
        }
        let cap = leaf_cap(width_len);
        let first = if n < cap { n } else { cap };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_leaf(w, first as int);
            lemma_pairs_window(run.0@, run.1@, w, n as int, 0, first as int);
            assert(w * first <= w * n && first * width_len == w * first) by (nonlinear_arith)
                requires first <= n, w >= 0, width_len == w;
            assert(window(run.0@, 0, 4 * first) =~= run.0@.subrange(0, 4 * first));
            assert(es.subrange(0, first as int) =~= es.take(first as int));
            let lead = pairs(window(run.0@, 0, 4 * first), window(run.1@, 0, w * first), w);
            assert(sorted(lead));
            let cap0 = leaf_cap_of(w);
            vstd::arithmetic::div_mod::lemma_div_is_ordered(n - first + cap0 - 1, n + cap0 - 1, cap0);
        }
        let top = start_hub(
            store,
            scratch,
            (
                le::slice(run.0, 0, first as usize * 4),
                le::slice(run.1, 0, first as usize * width_len),
            ),
            first,
            width_len,
        );
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *old(store);
            let ghost s1 = *store;
            let ghost top1 = top as int;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(w));
        let top = append_run(store, scratch, (top, first), run, n);
        self.head.tier = Tier::Hub {
            count: n,
            directory: top,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s2 = *store;
            let ghost p1 = pages_set(hub_pages(&s1, top1));
            let ghost p2 = pages_set(hub_pages(&s2, top as int));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_hub(slot);
            was.head.lemma_inline(slot, width);
            assert(hub_page_ok(&s2, top as int));
            lemma_hub_page_owns(&s2, top as int);
            assert(s2.owns(top as int, PAGE - BODY));
            store.lemma_bounded(top as int, PAGE - BODY);
            assert(top / PAGE <= u32::MAX) by (nonlinear_arith)
                requires top + 64 < 0x1000_0000_0000;
            lemma_hub_placed((&s2, &s1, &s0), (top as int, top1), self.place);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            lemma_saved_apart(store, &s2, node, *self, p2);
            lemma_hub_apart(store, &s2, (top as int, n as int, w));
            lemma_changed(store, &s2, &s0, node, *self, p2);
            lemma_changed_sits(store, &s0, node, *self, p2);
            assert(bucket_set(store, *self) == p2);
            assert(bucket_set(&s0, was) =~= Set::<nat>::empty());
            assert(Set::<nat>::empty() + p2 =~= p2);
            assert(was.edges_of(width).len() == 0);
            assert(bucket_edges(&s0, was, width) =~= Seq::<(u32, Seq<u8>)>::empty());
            let none = bucket_edges(&s0, was, width).to_multiset();
            assert(none =~= Multiset::empty());
            assert(none.add(es.to_multiset()) =~= es.to_multiset());
        }
    }
}
