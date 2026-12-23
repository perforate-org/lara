//! Reading an inline bucket in ascending order, straight from its head.

use super::super::sink::Until;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Halt, Walk, emit};
use crate::bucket::{Bucket, Tier};
use crate::store::Store;
use crate::store::le;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

} // verus!

/// What [`visit_inline`] did: read an inline bucket, the head holding its edges, or left a
/// bucket whose edges lie in the graph's bytes to [`super::visit_ascending`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Quick<B> {
    /// The bucket was inline; the break value, if `f` broke.
    Read(Option<Halt<B>>),
    /// The bucket's edges lie elsewhere: an array's or a hub's.
    Elsewhere,
}

/// The targets and values of `bucket`'s edges, if it is inline, as its head holds them, and how
/// many there are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        width == model.size(),
    ensures
        r is None ==> !bucket.head_of().is_inline(),
        r matches Some((words, values, n)) ==> {
            let (edges, w) = (bucket.edges_of(model), width as int);
            &&& bucket.head_of().is_inline()
            &&& bucket.edges_in(store, model) == edges
            &&& edges.len() == n
            &&& words@.len() == 4 * n
            &&& values@.len() == n * w
            &&& values@.len() == w * n
            &&& n * w <= 20
            &&& n <= 5
            &&& width <= 32
            &&& forall|k: int| 0 <= k < n ==> #[trigger] edges[k]
                == (key_of(words@, k), values@.subrange(w * k, w * k + w))
            &&& forall|k: int| 0 <= k < n ==> (#[trigger] edges[k]).1.len() == w
            &&& forall|a: int, b: int| 0 <= a <= b < n ==> #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b)
        },
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs read the store")
)]
pub(crate) fn inline_edges<'b, M: Memory>(
    bucket: &'b Bucket,
    store: &Store<M>,
    width: usize,
) -> Option<(&'b [u8], &'b [u8], usize)> {
    let Tier::Inline { count, data } = &bucket.head.tier else {
        #[cfg(verus_keep_ghost)]
        proof! {
            bucket.head_of().lemma_tier_inline();
        }
        return None;
    };
    let n = usize::from(*count);
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
    }
    let at = bucket.slot().cap_bytes(width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost slot = bucket.place_of().slot_of();
        let ghost w = width as int;
        bucket.head_of().lemma_inline(slot, model);
        slot.lemma_room(n as int, w);
        let ghost edges = bucket.edges_of(model);
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (4 + w) <= 20, 0 <= w;
        assert(n * w == w * n) by (nonlinear_arith);
        assert(n <= 5) by (nonlinear_arith)
            requires n * (4 + w) <= 20, 0 <= w;
    }
    let words = le::slice(data, 0, n * 4);
    let values = le::slice(data, at, n * width);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(edges.len() == n);
        assert forall|k: int| 0 <= k < n implies #[trigger] edges[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            lemma_key_of(words@, k);
            assert(words@.subrange(4 * k, 4 * k + 4) =~= data@.subrange(0, 4 * n).subrange(4 * k, 4 * k + 4));
            assert(w * k + w <= n * w && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(values@.subrange(w * k, w * k + w)
                =~= data@.subrange(at as int, at + n * w).subrange(w * k, w * k + w));
        }
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
            assert(edges[a].0 <= edges[b].0);
        }
    }
    Some((words, values, n))
}

/// [`super::visit_ascending`] for an inline bucket, straight from its head with no read buffer;
/// leaves any other bucket, and `log`, alone.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        sizes.1 <= sizes.2,
        store.wf(),
        bucket.ok(store, node, model),
        sizes.0 == model.size(),
        old(walk).noted().len() == 0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
    ensures
        r matches Quick::Read(x) ==> rising_from(final(walk).noted(), bucket.edges_in(store, model), sizes.1 as int, x is Some),
        r is Elsewhere ==> final(walk).noted() == old(walk).noted() && !bucket.head_of().is_inline(),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        r matches Quick::Read(x) ==> under(final(walk).noted(), sizes.2 as int, x matches Some(Halt::Past)),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs count the edges")
)]
pub(super) fn visit_inline<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Quick<B> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let Some((words, values, n)) = inline_edges(bucket, store, sizes.0) else {
        return Quick::Elsewhere;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        let edges = bucket.edges_of(model);
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] targets(edges)[a] <= #[trigger] targets(edges)[b] by {
            assert(edges[a].0 <= edges[b].0);
        }
        assert forall|k: int| 0 <= k < n implies 0 <= #[trigger] edges[k].0 <= u32::MAX by {}
        assert(targets(walk.noted()) =~= Seq::<u32>::empty());
        assert(edges.take(n as int) =~= edges);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(bucket.edges_of(model)), Ghost((0, u32::MAX as int)));
    let r = emit(words, values, sizes, walk);
    Quick::Read(r)
}

/// [`visit_inline`] for an inline bucket whose head `bytes` hold, in a slot of `shape.0`,
/// holding `shape.1` edges: straight from the head's bytes, with no decoding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Ghost(bucket): Ghost<Bucket>
    requires
        sizes.1 <= sizes.2,
        bucket.ok(store, node, model),
        bucket.place_of().slot_of() == crate::bucket::Slot::Fit(shape.0),
        bucket.head_of().written(crate::bucket::Slot::Fit(shape.0), bytes@),
        bucket.head_of().is_inline(),
        shape.1 == bucket.head_of().count_spec(),
        sizes.0 == model.size(),
        old(walk).noted().len() == 0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
    ensures
        rising_from(final(walk).noted(), bucket.edges_in(store, model), sizes.1 as int, r is Some),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs read the store")
)]
pub(crate) fn visit_head<M: Memory, B, S: Until<B>>(
    store: &Store<M>,
    bytes: &[u8; crate::bucket::FULL],
    shape: (u8, usize),
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_head_bytes(store, node, bucket, model, bytes@, shape.0);
    }
    let (width, count) = (sizes.0, shape.1);
    let at = 3 + crate::bucket::Slot::Fit(shape.0).cap_bytes(width);
    let words = le::slice(bytes, 3, count * 4);
    let values = le::slice(bytes, at, count * width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (n, w) = (count as int, width as int);
        let ghost edges = bucket.edges_in(store, model);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (4 + w) <= 20, 0 <= w;
        assert(words@.len() == 4 * n);
        assert(values@.len() == n * w);
        assert forall|k: int| 0 <= k < n implies #[trigger] edges[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            lemma_key_of(words@, k);
            assert(words@.subrange(4 * k, 4 * k + 4) =~= window(bytes@, 3 + 4 * k, 4));
            assert(w * k + w <= n * w && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(values@.subrange(w * k, w * k + w) =~= bytes@.subrange(at + w * k, at + w * k + w));
        }
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] targets(edges)[a] <= #[trigger] targets(edges)[b] by {
            assert(edges[a].0 <= edges[b].0);
        }
        assert forall|k: int| 0 <= k < n implies 0 <= #[trigger] edges[k].0 <= u32::MAX by {}
        assert(targets(walk.noted()) =~= Seq::<u32>::empty());
        assert(edges.take(n as int) =~= edges);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(edges), Ghost((0, u32::MAX as int)));
    emit(words, values, sizes, walk)
}
