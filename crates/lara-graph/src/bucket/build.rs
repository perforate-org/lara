//! Building a bucket from a sorted run of edges at once, as a bulk load does: an empty bucket
//! takes the whole run.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`Bucket::fill`] leaves an empty inline bucket holding
//! exactly the run, as `took_run` says: in its head when the run fits there
//! ([`Bucket::fill_inline`]), else in an array ([`Bucket::fill_array`]) when the run fits one,
//! else in a hub (`Bucket::fill_hub`).

#[cfg(verus_keep_ghost)]
use super::ARRAY_MAX;
#[cfg(verus_keep_ghost)]
use super::array::{array_edges, extent_set, lemma_laid_out, lemma_moved_in, lemma_roomy};
#[cfg(verus_keep_ghost)]
use super::hub::leaf_cap_of;
#[cfg(verus_keep_ghost)]
use super::hub::{hub_fits, leaves_for, lemma_leaf};
#[cfg(verus_keep_ghost)]
use super::model::{
    bucket_edges, bucket_ok, bucket_set, lemma_changed_in, lemma_changed_sits, lemma_saved_in,
    took_run,
};
#[cfg(verus_keep_ghost)]
use super::shrink::kept_but_set;
#[cfg(verus_keep_ghost)]
use super::{BODY, changed, in_place, lemma_pairs_last, pairs, sorted};
use super::{Bucket, DIRECTORY_MAX, Head, Scratch, Tier, array, hub};
#[cfg(verus_keep_ghost)]
use super::{lemma_pairs_window, lemma_saved_apart};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::store::ids::{Ids, Targets};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

/// A bucket can hold `n` edges with values of `width` bytes filled at once: a hub has room for
/// the leaves they take.
pub(crate) closed spec fn fill_fits(n: int, width: int) -> bool {
    hub_fits(n, width)
}

/// The pages filling a bucket with `n` edges with values of `width` bytes may take.
pub(crate) closed spec fn fill_cost(n: int, width: int) -> int {
    2 + 4 * leaves_for(n, width)
}

/// Filling a bucket takes no pages fewer than none.
pub(crate) proof fn lemma_fill_cost(n: int, width: int)
    requires
        n >= 0,
        0 <= width <= MAX_WIDTH,
    ensures
        fill_cost(n, width) >= 0,
{
    let cap = leaf_cap_of(width, Ids::Long);
    lemma_leaf(width, 0, Ids::Long);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(n + cap - 1, cap);
}

} // verus!

/// The pages filling a bucket with `n` edges with values of `width` bytes may take, or none
/// when a bucket cannot hold them filled at once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
    ensures
        match r {
            Some(p) => fill_fits(n as int, width as int) && p == fill_cost(n as int, width as int),
            None => !fill_fits(n as int, width as int),
        },
))]
pub(crate) fn fill_pages(n: u32, width: usize) -> Option<u64> {
    let cap = u64::from(hub::leaf_cap(Ids::Long, width));
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width as int, 0, Ids::Long);
    }
    #[expect(
        clippy::manual_div_ceil,
        reason = "Verus has no specification of `div_ceil`"
    )]
    let leaves = (u64::from(n) + cap - 1) / cap;
    let half = u64::from(DIRECTORY_MAX / 2);
    if half * half + half + 1 + leaves <= half * half * u64::from(DIRECTORY_MAX) {
        Some(2 + 4 * leaves)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Moves an empty inline bucket to an array of the `sizes.0` edges whose targets and values
    /// are `run`, sorted, in an extent with room for `sizes.1` edges.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            bucket_ok(old(store), node, *old(self), width),
            old(self).head_of().tier matches Tier::Inline { count, .. } && count == 0,
            11 <= old(self).place_of().slot_of().size(),
            1 <= sizes.0 <= sizes.1,
            sizes.1 <= 2 * ARRAY_MAX,
            sizes.1 <= leaf_cap_of(width.size() as int, run.0.width_spec()),
            run.0@.len() == sizes.0,
            run.1@.len() == width.size() * sizes.0,
            sorted(pairs(run.0@, run.1@, width.size() as int)),
        ensures
            final(store).spare() + 1 >= old(store).spare(),
            took_run(final(store), old(store), node, (*final(self), *old(self)), width, pairs(run.0@, run.1@, width.size() as int)),
            final(self).head_of().tier is Array,
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus has no `u64::from(usize)` or `u16::try_from(u32)`; an array holds at most 1024 edges"
    )]
    pub(super) fn fill_array<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        run: (Targets<'_>, &[u8]),
        sizes: (u32, u32),
    ) {
        let (n, room) = sizes;
        let width_len = run.1.len() / n as usize;
        let (_, ids) = run.0.parts();
        let last = n as usize - 1;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost w = width.size() as int;
            let ghost z = ids.size();
            let ghost was = *self;
            let ghost region = bucket_set(old(store), was);
            let ghost o0 = *store;
            let ghost slot = self.place.slot_of();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(w, n as int);
            assert(w * n == n * w) by (nonlinear_arith);
            assert(width_len == w);
            assert(room * (z + w) <= BODY) by (nonlinear_arith)
                requires room <= BODY as int / (z + w), w >= 0, z >= 2;
            lemma_pairs_last(run.0@, run.1@, w, n as int);
            assert(w * (n - 1) + w == w * n) by (nonlinear_arith);
            assert(last * width_len == w * (n - 1)) by (nonlinear_arith)
                requires last == n - 1, width_len == w;
            self.head.lemma_inline(slot, width);
            ids.lemma_off(n as int);
            ids.lemma_off(last as int);
            ids.lemma_off(0);
            ids.lemma_held(run.0.spelled());
        }
        let Some(class) = Class::fitting(u64::from(room) * (ids.bytes() + width_len as u64)) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            class.lemma_valid();
            lemma_roomy(class.id() as int, w, room as int, ids);
        }
        let moved = array::spill_out(
            store,
            class,
            (run.0.part(0, last), le::slice(run.1, 0, last * width_len)),
            (n - 1, n - 1),
            (
                run.0.key(last),
                le::slice(run.1, last * width_len, width_len),
            ),
        );
        self.head.tier = Tier::Array {
            count: n as u16,
            class,
            at: moved,
            ids,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(run.1@.subrange(0, w * (n - 1)) =~= window(run.1@, 0, w * (n - 1)));
            self.head.lemma_array(slot, width);
            assert forall|x: nat| #[trigger] Set::<nat>::empty().contains(x) implies !in_place(self.place, x as int) by {}
            lemma_moved_in(store, &o0, node, *self, Set::empty(), w);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            let laid = Set::<nat>::empty() + extent_set(self.head);
            assert(laid =~= extent_set(self.head));
            lemma_laid_out(store, &mid, &o0, node, *self, laid, w);
            self.head.lemma_array(self.place.slot_of(), width);
            let r = region + bucket_set(store, *self);
            assert(extent_set(self.head).subset_of(r));
            lemma_changed_in(store, old(store), node, *self, extent_set(self.head), r);
            lemma_changed_sits(store, old(store), node, *self, r);
            assert(was.edges_of(width).len() == 0);
            assert(bucket_edges(old(store), was, width) =~= Seq::<(u32, Seq<u8>)>::empty());
            assert(array_edges(store, self.head, w) == pairs(run.0@, run.1@, w));
            assert(bucket_edges(store, *self, width) == pairs(run.0@, run.1@, w));
            let none = bucket_edges(old(store), was, width).to_multiset();
            assert(none =~= vstd::multiset::Multiset::empty());
            assert(none.add(pairs(run.0@, run.1@, w).to_multiset()) =~= pairs(run.0@, run.1@, w).to_multiset());
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Fills an empty bucket with the `n` edges whose targets and values are `run`, sorted: in
    /// its head, an array or a hub, as many as they need.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(scratch).ready(),
            old(self).ok(old(store), node, width),
            old(self).head_of().blank(),
            old(self).spacious(width, (n as int, run.0.width_spec())),
            1 <= n,
            run.0@.len() == n,
            run.1@.len() == width.size() * n,
            sorted(pairs(run.0@, run.1@, width.size() as int)),
            fill_fits(n as int, width.size() as int),
            old(store).spare() >= fill_cost(n as int, width.size() as int),
        ensures
            final(store).spare() + fill_cost(n as int, width.size() as int) >= old(store).spare(),
            final(scratch).ready(),
            final(self).took_all(final(store), old(store), node, *old(self), width, pairs(run.0@, run.1@, width.size() as int)),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `usize::from(u32)`; the run is in memory"
    )]
    pub(crate) fn fill<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        run: (Targets<'_>, &[u8]),
        n: u32,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
        }
        let width_len = run.1.len() / n as usize;
        let (_, ids) = run.0.parts();
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            self.lemma_model(store, node, width);
            self.head.lemma_blank_inline();
            self.head.lemma_count_tier();
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(w, n as int);
            assert(w * n == n * w) by (nonlinear_arith);
            assert(width_len == w);
            let cap = leaf_cap_of(w, Ids::Long);
            lemma_leaf(w, 0, Ids::Long);
            lemma_leaf(w, 0, ids);
            vstd::arithmetic::div_mod::lemma_div_is_ordered(cap, n + cap - 1, cap);
            vstd::arithmetic::div_mod::lemma_div_basics(cap);
        }
        if n <= u32::from(self.slot().cap(ids, width_len)) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let room = self.place_of().slot_of().room();
                let w = width.size() as int;
                let z = ids.size();
                assert(n * (z + w) <= room) by (nonlinear_arith)
                    requires n <= room / (z + w), w >= 0, z >= 2, room >= 0;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            self.fill_inline(store, run, n);
        } else if n <= array::most(ids, width_len) {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_spilling(width, (n as int, ids));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            self.fill_array(store, run, (n, n));
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_spilling(width, (n as int, ids));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            self.fill_hub(store, scratch, run, n);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_took_all(store, old(store), node, was, width, pairs(run.0@, run.1@, width.size() as int));
        }
    }

    /// Fills an empty inline bucket with the `n` edges whose targets and values are `run`,
    /// sorted, which fit its head.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            bucket_ok(old(store), node, *old(self), width),
            old(self).head_of().tier matches Tier::Inline { count, .. } && count == 0,
            1 <= n,
            n * (run.0.width_spec().size() + width.size()) <= old(self).place_of().slot_of().room(),
            run.0@.len() == n,
            run.1@.len() == width.size() * n,
            sorted(pairs(run.0@, run.1@, width.size() as int)),
        ensures
            final(store).spare() == old(store).spare(),
            took_run(final(store), old(store), node, (*final(self), *old(self)), width, pairs(run.0@, run.1@, width.size() as int)),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `usize::from(u32)`; an inline bucket holds at most 10 edges"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the bucket holds the edges put in it"
    )]
    pub(super) fn fill_inline<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        run: (Targets<'_>, &[u8]),
        n: u32,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost w = width.size() as int;
            let ghost ids = run.0.width_spec();
            let ghost z = ids.size();
            let ghost es = pairs(run.0@, run.1@, w);
            let ghost was = *self;
            let ghost slot = self.place_of().slot_of();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            was.head.lemma_inline(slot, width);
            assert(was.edges_of(width).len() == 0);
            assert(was.edges_of(width) =~= es.take(0));
            assert(n * (z + w) <= 20) by (nonlinear_arith)
                requires n * (z + w) <= slot.room(), slot.room() <= 20;
            was.head.lemma_count_tier();
            ids.lemma_held(run.0.spelled());
        }
        let width_len = run.1.len() / n as usize;
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(w, n as int);
            assert(w * n == n * w) by (nonlinear_arith);
            assert(width_len == w);
        }
        let mut k: u32 = 0;
        // Bound: slice: the run's targets lie in `run.0`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= n,
                n * (z + w) <= slot.room(),
                n * (z + w) <= 20,
                0 <= w <= MAX_WIDTH,
                width.size() == w,
                width_len == w,
                ids == run.0.width_spec(),
                2 <= z == ids.size(),
                ids.holds_all(run.0@),
                self.head_of().ids_spec() is Short || ids is Long,
                run.0@.len() == n,
                run.1@.len() == w * n,
                es == pairs(run.0@, run.1@, w),
                sorted(es),
                slot == was.place_of().slot_of(),
                self.place_of() == was.place_of(),
                self.head_of().spec_key() == was.head_of().spec_key(),
                self.head_of().fits(slot),
                self.head_of().laid(slot, width),
                self.head_of().tier matches Tier::Inline { count, .. } && count == k,
                self.edges_of(width).to_multiset() == es.take(k as int).to_multiset(),
                sorted(self.edges_of(width)),
            decreases n - k,
        ))]
        while k < n {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((k + 1) * (z + w) <= n * (z + w)) by (nonlinear_arith)
                    requires k < n, w >= 0, z >= 2;
                assert(k * width_len + width_len <= w * n && k as usize * width_len == w * k) by (nonlinear_arith)
                    requires k < n, width_len == w, w >= 0;
                assert(k * width_len <= 400) by (nonlinear_arith)
                    requires k < n, n * (z + w) <= 20, width_len == w, w >= 0, z >= 2;
                lemma_pairs_window(run.0@, run.1@, w, n as int, k as int, 1);
                let wide = self.head_of().ids_spec().or_spec(Ids::holding_spec(run.0@[k as int]));
                assert(ids.holds(run.0@[k as int]));
                assert(wide.size() <= z);
                assert((k + 1) * (wide.size() + w) <= (k + 1) * (z + w)) by (nonlinear_arith)
                    requires wide.size() <= z, k >= 0;
                self.head.lemma_count_tier();
                self.head.lemma_takes_more(width, (1, Ids::holding_spec(run.0@[k as int])), slot.size());
                assert(window(run.1@, w * k, w).subrange(0, w) =~= window(run.1@, w * k, w));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(width));
            self.put_inline(
                run.0.key(k as usize),
                le::slice(run.1, k as usize * width_len, width_len),
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(es.take(k as int).push(es[k as int]) =~= es.take(k + 1));
            }
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(es.take(n as int) =~= es);
            assert(sorted(was.edges_of(width)));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            self.head.lemma_inline(slot, width);
            lemma_saved_apart(store, old(store), node, *self, Set::empty());
            lemma_saved_in(store, old(store), node, *self, Set::empty());
            lemma_changed_sits(store, old(store), node, *self, Set::empty());
            assert(Set::<nat>::empty() + Set::<nat>::empty() =~= Set::<nat>::empty());
            assert(bucket_edges(old(store), was, width) =~= Seq::<(u32, Seq<u8>)>::empty());
            let none = bucket_edges(old(store), was, width).to_multiset();
            assert(none =~= vstd::multiset::Multiset::empty());
            assert(none.add(es.to_multiset()) =~= es.to_multiset());
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Moves the edges of an inline bucket that has some out of its head, to an array.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(of): Ghost<Width>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            old(self).ok(old(store), node, of),
            old(self).head_of().is_inline(),
            old(self).head_of().count_spec() >= 1,
            11 <= old(self).place_of().slot_of().size(),
            width == of.size(),
        ensures
            final(store).spare() + 1 >= old(store).spare(),
            final(self).took_all(final(store), old(store), node, *old(self), of, Seq::empty()),
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().laid(super::Slot::Compact, of),
            old(self).roomy_in(old(store)),
            final(self).roomy_in(final(store)),
    ))]
    pub(crate) fn outgrow<M: Memory>(&mut self, store: &mut Store<M>, width: usize) {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, of);
            self.head.lemma_count_tier();
            self.head.lemma_inline(self.place.slot_of(), of);
            self.head.lemma_tier_inline();
        }
        let Tier::Inline { count, ids, data } = self.head.tier else {
            return;
        };
        let n = u32::from(count);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost slot = self.place.slot_of();
            let ghost w = width as int;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            slot.lemma_room(n as int, w, ids);
            vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(BODY as int, ids.size() + w, 36);
            assert(BODY as int / 36 == 112) by (compute);
            assert(n <= 10) by (nonlinear_arith)
                requires n * (ids.size() + w) <= slot.room(), slot.room() <= 20, ids.size() >= 2, w >= 0;
        }
        let values = self.slot().cap_bytes(ids, width);
        let run = (
            Targets::within(&data, 0, usize::from(count), ids),
            le::slice(&data, values, usize::from(count) * width),
        );
        self.head = Head::empty(self.head.key());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost emptied = *self;
            let ghost es = pairs(run.0@, run.1@, w);
            assert(es == was.edges_of(of));
            assert(kept_but_set(store, store, was));
            self.lemma_emptied(store, store, node, was, of);
            self.head.lemma_blank_inline();
            assert(n * w == w * n) by (nonlinear_arith);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(of));
        self.fill_array(store, run, (n, n));
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_refilled(store, old(store), old(store), node, (was, emptied), of, es);
            self.head_of().lemma_count_tier();
            self.head_of().lemma_uncompact(of);
            was.lemma_ok(old(store), node, of);
            self.lemma_unhubbed(store);
            was.lemma_unhubbed(old(store));
        }
    }
}
