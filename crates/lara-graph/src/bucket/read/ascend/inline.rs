//! Reading an inline bucket in ascending order, straight from its head.

use super::super::sink::Until;
#[cfg(verus_keep_ghost)]
use super::_VERUS_VERIFIED_emit;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Halt, Walk, emit};
use crate::bucket::{Bucket, Tier};
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::neighbors::Neighbors;
use crate::store::Store;
use crate::store::ids::{Ids, Targets};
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
            &&& words@.len() == n
            &&& values@.len() == n * w
            &&& values@.len() == w * n
            &&& n * w <= 20
            &&& n <= 10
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
) -> Option<(Targets<'b>, &'b [u8], usize)> {
    let Tier::Inline { count, ids, data } = &bucket.head.tier else {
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
    let at = bucket.slot().cap_bytes(*ids, width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost slot = bucket.place_of().slot_of();
        let ghost w = width as int;
        bucket.head_of().lemma_inline(slot, model);
        slot.lemma_room(n as int, w, *ids);
        ids.lemma_off(n as int);
        let ghost z = ids.size();
        let ghost edges = bucket.edges_of(model);
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (z + w) <= 20, 0 <= w, 2 <= z, 0 <= n;
        assert(n * w == w * n) by (nonlinear_arith);
        assert(n <= 10) by (nonlinear_arith)
            requires n * (z + w) <= 20, 0 <= w, 2 <= z, 0 <= n;
    }
    let words = Targets::within(data, 0, n, *ids);
    let values = le::slice(data, at, n * width);
    #[cfg(verus_keep_ghost)]
    proof! {
        ids.lemma_part(data@, 0, n as int);
        assert(edges.len() == n);
        assert forall|k: int| 0 <= k < n implies #[trigger] edges[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            assert(edges[k].0 == ids.all(data@)[k]);
            assert(words@[k] == ids.all(data@)[k]);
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
        bucket.place_of().slot_of().size() == shape.0,
        bucket.head_of().written(crate::bucket::Slot::Fit(shape.0), bytes@),
        bucket.head_of().is_inline(),
        shape.1.0 == bucket.head_of().count_spec(),
        shape.1.1 == bucket.head_of().ids_spec(),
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
    shape: (u8, (usize, Ids)),
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_head_bytes(store, node, bucket, model, bytes@, shape.0);
    }
    let (width, (count, ids)) = (sizes.0, shape.1);
    let at = 3 + crate::bucket::Slot::Fit(shape.0).cap_bytes(ids, width);
    let words = Targets::within(bytes, 3, count, ids);
    let values = le::slice(bytes, at, count * width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (n, w, z) = (count as int, width as int, ids.size());
        let ghost edges = bucket.edges_in(store, model);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (z + w) <= 20, 0 <= w, 2 <= z, 0 <= n;
        assert(words@.len() == n);
        assert(values@.len() == n * w);
        assert forall|k: int| 0 <= k < n implies #[trigger] edges[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            ids.lemma_off(k);
            assert(words.spelled().subrange(ids.off(k), ids.off(k) + z) =~= window(bytes@, 3 + ids.off(k), z));
            assert(words@[k] == ids.word(window(bytes@, 3 + ids.off(k), z)));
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Calls `f` with each node at the other end of the bucket's edges, if it holds them in its
    /// head, returning whether it did: those need no buffer. The proofs note each in `log`.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<Width>, Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
        requires
            self.head_of().fits(self.place_of().slot_of()),
            forall|t: NodeId| call_requires(*old(f), (t,)),
        ensures
            r == self.head_of().is_inline(),
            r ==> final(log)@ == old(log)@ + targets(self.edges_of(width)),
            !r ==> final(log)@ == old(log)@,
            forall|t: NodeId| call_requires(*final(f), (t,)),
    ))]
    pub(crate) fn visit_inline(&self, f: &mut impl FnMut(NodeId)) -> bool {
        let Tier::Inline { count, ids, data } = self.head.tier else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost slot = self.place_of().slot_of();
            let ghost edges = self.edges_of(width);
            let ghost log0 = log@;
            crate::bucket::lemma_fitted(self.head, slot);
            self.head.lemma_inline(slot, width);
            assert(edges.len() == count);
            ids.lemma_part(data@, 0, count as int);
            assert(forall|i: int| 0 <= i < count ==> #[trigger] edges[i].0 == ids.all(data@)[i]);
        }
        let mut k = 0;
        // Bound: constant: an inline bucket's count, a u8.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= count,
            count <= ids.all(data@).len(),
            edges == self.edges_of(width),
            edges.len() == count,
            forall|i: int| 0 <= i < count ==> #[trigger] edges[i].0 == ids.all(data@)[i],
            log@ == log0 + targets(edges.take(k as int)),
            forall|t: NodeId| call_requires(*f, (t,)),
        decreases count - k,
        ))]
        while k < usize::from(count) {
            let t = ids.key(&data, k);
            f(NodeId::new(t));
            #[cfg(verus_keep_ghost)]
            proof! {
                *log = Ghost(log@.push(t));
                assert(targets(edges.take(k + 1)) =~= targets(edges.take(k as int)).push(t));
            }
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(edges.take(count as int) =~= edges);
        }
        true
    }

    /// Appends the nodes at the other end of the bucket's edges to `out`, if it holds them in its
    /// head, returning whether it did: those need no buffer.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<Width>
        requires
            self.head_of().fits(self.place_of().slot_of()),
        ensures
            r == self.head_of().is_inline(),
            r ==> final(out)@ == old(out)@ + targets(self.edges_of(width)),
            !r ==> final(out)@ == old(out)@,
    ))]
    pub(crate) fn append_inline(&self, out: &mut Neighbors) -> bool {
        let Tier::Inline { count, ids, data } = self.head.tier else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place_of().slot_of();
            crate::bucket::lemma_fitted(self.head, slot);
            self.head.lemma_inline(slot, width);
        }
        let words = Targets::within(&data, 0, usize::from(count), ids);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words@ =~= targets(self.edges_of(width)));
            assert(words.whole());
        }
        out.append(words);
        true
    }
}
