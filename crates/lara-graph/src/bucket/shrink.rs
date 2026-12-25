//! Shrinking a bucket that removals left far from full: an array moves to a smaller extent, or
//! back into its head, and gives its extent back.
//!
//! A bucket moves only once it holds at most half of what the smaller place holds, so that it
//! takes as many edges again before it grows back: a bucket moves only after about as many
//! edges as it holds were added or removed, and inserts and removals that alternate never move
//! it each time.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`Bucket::shrink`] leaves the bucket holding the edges
//! it held, as `took_run` says for no edges added.

mod cut;
mod sink;

use super::ARRAY_MAX;
#[cfg(verus_keep_ghost)]
use super::array::{array_edges, arrays_of, lemma_arrays};
#[cfg(verus_keep_ghost)]
use super::changed;
use super::hub::lone;
use super::hub::lone::Stature;
#[cfg(verus_keep_ghost)]
use super::hub::{leaf_cap_of, lemma_hub_owned, lemma_leaf, lone_hub};
#[cfg(verus_keep_ghost)]
use super::model::{
    bucket_edges, bucket_ok, bucket_set, grew, lemma_changed_then, lemma_kept_changed,
    lemma_saved_in, regrown, stored, took_run,
};
#[cfg(verus_keep_ghost)]
use super::run::lemma_pairs_read;
use super::{BODY, Bucket, Head, Removed, Scratch, Tier, array};
#[cfg(verus_keep_ghost)]
use super::{Place, in_place, pairs, records_kept, saved, sorted};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::Width;
use crate::store::ids::{Ids, Targets};
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Where a shrinking bucket's edges go.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
enum Fit {
    /// Into the head.
    Head,
    /// Into an extent of a smaller class.
    Extent,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Whether the bucket's edges are in its head, where it cannot shrink.
    #[inline]
    pub(crate) const fn in_head(&self) -> bool {
        matches!(self.head.tier, Tier::Inline { .. })
    }

    /// Whether the bucket holds no edges, and nothing out of its head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r ==> self.head_of().count_spec() == 0,
    ))]
    #[inline]
    pub(crate) fn is_bare(&self) -> bool {
        self.in_head() && self.count() == 0
    }

    /// Whether removals may have left the bucket so far from full that it shrinks: an array
    /// that moves to a smaller place, or any hub, whose leaves are checked where the removal was.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.place_of().slot_of().wf(),
    ))]
    #[inline]
    pub(crate) fn loose(&self, width: Width) -> bool {
        match self.head.tier {
            Tier::Array {
                count, class, ids, ..
            } => self
                .fit(
                    u32::from(count),
                    Some((class, ids)),
                    usize::from(width.bytes()),
                )
                .is_some(),
            Tier::Hub { .. } => true,
            Tier::Inline { .. } => false,
        }
    }

    /// Where `n` edges with values of `width` bytes, an array's of class `class` or a hub's
    /// (`None`), move: the smallest place with room for `2 * n` edges, if it is the head or a
    /// smaller class.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width <= MAX_WIDTH,
            self.place_of().slot_of().wf(),
        ensures
            r matches Some(Fit::Head) ==> 2 * n * (ids_in(class).size() + width) <= self.place_of().slot_of().room(),
            r matches Some(Fit::Extent) ==> {
                &&& 2 * n <= 2 * ARRAY_MAX
                &&& 2 * n <= leaf_cap_of(width as int, ids_in(class))
            },
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `u64::from(usize)`; widths are below 33"
    )]
    fn fit(&self, n: u32, class: Option<(Class, Ids)>, width: usize) -> Option<Fit> {
        if n > 2 * ARRAY_MAX {
            return None;
        }
        let room = 2 * n;
        let ids = if let Some((_, ids)) = class {
            ids
        } else {
            Ids::Long
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(0 <= room * (ids.size() + width) <= 4 * ARRAY_MAX * 36) by (nonlinear_arith)
                requires 0 <= room <= 4 * ARRAY_MAX, 0 <= width <= MAX_WIDTH, 0 <= ids.size() <= 4;
        }
        // In bytes, which no place is divided for: every removal from an array asks.
        let bytes = u64::from(room) * (ids.bytes() + width as u64);
        if bytes <= self.slot().data() as u64 {
            return Some(Fit::Head);
        }
        if room > array::words_most(ids) || bytes > BODY {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let stride = ids.size() + width;
            assert(room <= BODY as int / stride) by (nonlinear_arith)
                requires room * stride <= BODY, stride > 0;
        }
        match class {
            Some((class, _)) if !class.exceeds(bytes) => None,
            Some(_) | None => Some(Fit::Extent),
        }
    }

    /// Moves the bucket to a smaller place if removals left it holding at most half of what that
    /// place holds: an array to a smaller extent, or into the head. It stays when it would move
    /// to an extent and the store cannot take a page. A hub joins the leaf where the edge
    /// `hint.1` was removed with a neighbour instead ([`Self::shrink_hub`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            old(self).ok(old(store), node, hint.0),
            old(self).stored_in(old(store), node),
            hint.1 matches Removed::At(s) ==> old(self).lists(old(store), s),
        ensures
            final(store).spare() + 1 >= old(store).spare(),
            final(store).id() == old(store).id(),
            final(scratch).ready(),
            final(self).took_all(final(store), old(store), node, *old(self), hint.0, Seq::empty()),
    ))]
    pub(crate) fn shrink<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        hint: (Width, Removed),
    ) {
        let width = hint.0;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
            self.lemma_edited(store, store, node, *self, width);
        }
        let w = width.len();
        let (n, class) = match self.head.tier {
            Tier::Array {
                count, class, ids, ..
            } => (u32::from(count), Some((class, ids))),
            Tier::Hub { count, .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                let stature = self.stature(store);
                if !matches!(stature, Stature::Lone) {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(node));
                    self.settle_hub(store, scratch, hint, stature);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_took_all(store, old(store), node, *old(self), width, Seq::empty());
                    }
                    return;
                }
                (count, None)
            }
            Tier::Inline { .. } => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_kept(store, node, width);
                }
                return;
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_count_tier();
        }
        let Some(fit) = self.fit(n, class, w) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_kept(store, node, width);
            }
            return;
        };
        if matches!(fit, Fit::Extent) && store.ensure(1).is_err() {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_kept_in(store, old(store), node, width);
                self.lemma_kept(store, node, width);
                self.lemma_took_kept(store, store, old(store), node, *self, width);
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            if fit is Head {
                assert(s0 == *old(store));
            }
            self.lemma_kept_in(store, old(store), node, width);
            let ghost was = *self;
        }
        if class.is_some() {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node));
            self.relocate(store, scratch, (n, fit), width);
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node));
            self.collapse(store, scratch, (n, fit), width);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_took_kept(store, &s0, old(store), node, was, width);
        }
    }

    /// Moves an array bucket of `sizes.0` edges to the smaller place `sizes.1`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            bucket_ok(old(store), node, *old(self), width),
            old(self).stored_in(old(store), node),
            old(self).head_of().tier matches Tier::Array { count, .. } && count == sizes.0,
            sizes.1 matches Fit::Head
                ==> 2 * sizes.0 * (old(self).head_of().ids_spec().size() + width.size()) <= old(self).place_of().slot_of().room(),
            sizes.1 matches Fit::Extent ==> {
                &&& 2 * sizes.0 <= 2 * ARRAY_MAX
                &&& 2 * sizes.0 <= leaf_cap_of(width.size() as int, old(self).head_of().ids_spec())
                &&& old(store).spare() >= 1
            },
        ensures
            final(store).spare() + 1 >= old(store).spare(),
            final(store).id() == old(store).id(),
            final(scratch).ready(),
            final(self).took_all(final(store), old(store), node, *old(self), width, Seq::empty()),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `usize::from(u32)`; an array holds at most 1024 edges"
    )]
    fn relocate<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        sizes: (u32, Fit),
        width: Width,
    ) {
        let (n, fit) = sizes;
        let (class, at, ids) = match self.head.tier {
            Tier::Array { class, at, ids, .. } => (class, at, ids),
            Tier::Inline { .. } | Tier::Hub { .. } => return,
        };
        let w = width.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost was = *self;
            let ghost wi = w as int;
            let ghost arrays = arrays_of(self.head, wi);
            self.head.lemma_array(self.place.slot_of(), width);
            lemma_arrays(store, self.head, wi, n as int);
            class.lemma_valid();
            was.head.lemma_count_tier();
            ids.lemma_off(n as int);
            assert(0 <= wi * n) by (nonlinear_arith) requires 0 <= wi, 0 <= n;
            assert(ids.off(n as int) <= 4096 && wi * n <= 4096);
        }
        let (one_targets, one_values) = scratch.one.split_at_mut(4096);
        let (Some(targets), Some(values)) = (
            one_targets.get_mut(..n as usize * ids.len()),
            one_values.get_mut(..n as usize * w),
        ) else {
            return;
        };
        store.read(at, targets);
        if w > 0 {
            store.read(array::values_of(class, at, w, ids), values);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if wi == 0 {
                assert(values@ =~= bytes_of(store.owned(), arrays.1 as nat, 0));
            }
            assert(wi * n == n * wi) by (nonlinear_arith);
            lemma_pairs_read(store, arrays, n as int, wi, ids);
            assert(pairs(ids.all(targets@), values@, wi) == array_edges(store, was.head, wi));
        }
        store.give(class, at);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_gave_extent(store, &s0, was);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width), Ghost(was), Ghost(s0));
        self.refill(store, (Targets::new(targets, ids), &*values), (n, fit));
    }

    /// Moves a hub bucket of `sizes.0` edges, one leaf under a lone directory, to the smaller
    /// place `sizes.1`, and gives its pages back.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            bucket_ok(old(store), node, *old(self), width),
            stored(old(store), node, *old(self)),
            old(self).head_of().tier matches Tier::Hub { count, .. } && count == sizes.0,
            lone_hub(old(store), old(self).head_of()),
            sizes.1 matches Fit::Head
                ==> 2 * sizes.0 * (old(self).head_of().ids_spec().size() + width.size()) <= old(self).place_of().slot_of().room(),
            sizes.1 matches Fit::Extent ==> {
                &&& 2 * sizes.0 <= 2 * ARRAY_MAX
                &&& 2 * sizes.0 <= leaf_cap_of(width.size() as int, old(self).head_of().ids_spec())
                &&& old(store).spare() >= 1
            },
        ensures
            final(store).spare() + 1 >= old(store).spare(),
            final(store).id() == old(store).id(),
            final(scratch).ready(),
            final(self).took_all(final(store), old(store), node, *old(self), width, Seq::empty()),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no `usize::from(u32)`; the hub holds at most 128 edges"
    )]
    fn collapse<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        sizes: (u32, Fit),
        width: Width,
    ) {
        let (n, fit) = sizes;
        let Tier::Hub { directory: top, .. } = self.head.tier else {
            return;
        };
        let w = width.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost was = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        let leaf = self.merge_lone(store, scratch, width);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost wi = w as int;
            was.head.lemma_count_tier();
            lemma_leaf(wi, 0, Ids::Long);
            leaf.ids.lemma_off(n as int);
            vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(BODY as int, leaf.ids.size() + wi, 4 + wi);
            vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(BODY as int, 4 + wi, 36);
            assert(BODY as int / 36 == 112) by (compute);
            if fit is Head {
                assert(n <= 5) by (nonlinear_arith) requires 2 * n * (4 + wi) <= 20, wi >= 0;
            }
            lemma_leaf(wi, n as int, leaf.ids);
            assert(2 * n * (leaf.ids.size() + wi) <= 2 * n * (4 + wi)) by (nonlinear_arith)
                requires 0 <= n, leaf.ids.size() <= 4;
        }
        let (one_targets, one_values) = scratch.one.split_at_mut(4096);
        let (Some(targets), Some(values)) = (
            one_targets.get_mut(..n as usize * leaf.ids.len()),
            one_values.get_mut(..n as usize * w),
        ) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_took_all(store, old(store), node, *self, width, Seq::empty());
            }
            return;
        };
        lone::read_lone(store, leaf, targets, values, w);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(s0), Ghost(was.head));
        lone::give_lone(store, top, leaf.leaf);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width), Ghost(was), Ghost(s0));
        self.refill(store, (Targets::new(targets, leaf.ids), &*values), (n, fit));
    }

    /// Empties the bucket `was`, whose edges in `before` were taken out as `run`, sorted, and
    /// whose extent or pages were given back, and fills it with them in the place `sizes.1` for
    /// `sizes.0` edges.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>, Ghost(was): Ghost<Bucket>, Ghost(before): Ghost<Store<M>>
        requires
            old(store).wf(),
            old(store).id() == before.id(),
            records_kept(old(store), &before),
            kept_but_set(old(store), &before, was),
            bucket_ok(&before, node, was, width),
            *old(self) == was,
            run.0@.len() == sizes.0,
            run.1@.len() == width.size() * sizes.0,
            sorted(pairs(run.0@, run.1@, width.size() as int)),
            pairs(run.0@, run.1@, width.size() as int).to_multiset() == bucket_edges(&before, was, width).to_multiset(),
            sizes.1 matches Fit::Head
                ==> 2 * sizes.0 * (run.0.width_spec().size() + width.size()) <= was.place_of().slot_of().room(),
            sizes.1 matches Fit::Extent ==> {
                &&& 11 <= was.place_of().slot_of().size()
                &&& 2 * sizes.0 <= 2 * ARRAY_MAX
                &&& 2 * sizes.0 <= leaf_cap_of(width.size() as int, run.0.width_spec())
                &&& old(store).spare() >= 1
            },
        ensures
            final(store).spare() + 1 >= old(store).spare(),
            final(store).id() == old(store).id(),
            final(self).took_all(final(store), &before, node, was, width, Seq::empty()),
    ))]
    fn refill<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        run: (Targets<'_>, &[u8]),
        sizes: (u32, Fit),
    ) {
        let (n, fit) = sizes;
        self.head = Head::empty(self.head.key());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost wi = width.size() as int;
            let ghost s1 = *store;
            let ghost emptied = *self;
            self.lemma_emptied(store, &before, node, was, width);
            self.head.lemma_blank_inline();
            lemma_run_count(run, n as int, wi, bucket_edges(&before, was, width));
        }
        if n == 0 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node));
            self.save(store);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_saved_empty(store, &s1, &before, node, was, width);
            }
            return;
        }
        match fit {
            Fit::Head => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let room = self.place.slot_of().room();
                    let z = run.0.width_spec().size();
                    assert(n * (z + wi) <= room) by (nonlinear_arith)
                        requires 2 * n * (z + wi) <= room, wi >= 0, z >= 0;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                self.fill_inline(store, run, n);
            }
            Fit::Extent => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                self.fill_array(store, run, (n, 2 * n));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_refilled(store, &s1, &before, node, (was, emptied), width, pairs(run.0@, run.1@, wi));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

/// How wide the targets of an array of `class`, or of a hub (`None`), may be.
spec fn ids_in(class: Option<(Class, Ids)>) -> Ids {
    match class {
        Some((_, ids)) => ids,
        None => Ids::Long,
    }
}

impl Bucket {
    /// A bucket left as it was took no edges.
    proof fn lemma_kept<M: Memory>(self, store: &Store<M>, node: int, width: Width)
        requires
            store.wf(),
            bucket_ok(store, node, self, width),
            self.stored_in(store, node),
        ensures
            self.took_all(store, store, node, self, width, Seq::empty()),
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        self.lemma_edited(store, store, node, self, width);
        let r = bucket_set(store, self) + bucket_set(store, self);
        lemma_kept_changed(store, store, node, self, r);
        let m = bucket_edges(store, self, width).to_multiset();
        assert(m.add(Seq::<(u32, Seq<u8>)>::empty().to_multiset()) =~= m);
        self.lemma_took_all(store, store, node, self, width, Seq::empty());
    }

    /// A bucket is the same in a store that kept the graph's bytes and records.
    proof fn lemma_kept_in<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, width: Width)
        requires
            bucket_ok(before, node, self, width),
            self.stored_in(before, node),
            same_store(after, before),
        ensures
            bucket_ok(after, node, self, width),
            self.stored_in(after, node),
            bucket_edges(after, self, width) == bucket_edges(before, self, width),
            bucket_set(after, self) == bucket_set(before, self),
    {
        self.lemma_model(before, node, width);
        self.lemma_model(after, node, width);
        assert forall|x: nat| #[trigger] in_place(self.place_of(), x as int)
            implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
            if let Place::Listed { at } = self.place_of() {
                assert(before.owned().dom().contains(x));
            }
        }
        if let Tier::Array { class, at, .. } = self.head_of().tier {
            assert forall|x: nat| #[trigger] bucket_set(before, self).contains(x)
                implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
                assert(at <= x < at + size_of(class.id()));
                assert(before.owned().dom().contains(x));
            }
        }
        if self.head_of().tier is Hub {
            lemma_hub_owned(before, self.head_of(), width.size() as int);
        }
        self.lemma_frame(after, before, node, width);
    }

    /// Taking no edges since a store that `before` is the same as is taking none since `before`.
    proof fn lemma_took_kept<M: Memory>(self, after: &Store<M>, mid: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width)
        requires
            self.took_all(after, mid, node, was, width, Seq::empty()),
            same_store(mid, before),
            bucket_edges(mid, was, width) == bucket_edges(before, was, width),
            bucket_set(mid, was) == bucket_set(before, was),
        ensures
            self.took_all(after, before, node, was, width, Seq::empty()),
    {
        self.lemma_took_all(after, mid, node, was, width, Seq::empty());
        self.lemma_took_all(after, before, node, was, width, Seq::empty());
    }

    /// A bucket whose extent or pages were given back, its head emptied but not yet saved, is
    /// right and holds nothing.
    pub(super) proof fn lemma_emptied<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width)
        requires
            bucket_ok(before, node, was, width),
            kept_but_set(after, before, was),
            after.wf(),
            records_kept(after, before),
            self.place_of() == was.place_of(),
            self.head_of().spec_key() == was.head_of().spec_key(),
            self.head_of().blank(),
        ensures
            bucket_ok(after, node, self, width),
            bucket_set(after, self) == Set::<nat>::empty(),
    {
        self.head_of().lemma_blank(self.place_of().slot_of(), width);
        self.head_of().lemma_blank_inline();
        assert(self.edges_of(width) =~= Seq::<(u32, Seq<u8>)>::empty());
        if !(self.place_of() is Record) {
            let (p, len) = crate::bucket::span_of(self.place_of());
            assert forall|x: nat| p <= x < p + len implies #[trigger] after.owned().dom().contains(x) by {
                assert(before.owned().dom().contains(x));
                assert(in_place(was.place_of(), x as int));
                assert(!bucket_set(before, was).contains(x));
            }
        }
    }
}

impl Bucket {
    /// An emptied array bucket saved holds what it held: nothing.
    proof fn lemma_saved_empty<M: Memory>(self, after: &Store<M>, mid: &Store<M>, before: &Store<M>, node: int, was: Bucket, width: Width)
        requires
            saved(after, mid, node, self),
            bucket_ok(mid, node, self, width),
            bucket_set(mid, self) == Set::<nat>::empty(),
            self.head_of().blank(),
            self.place_of() == was.place_of(),
            self.head_of().spec_key() == was.head_of().spec_key(),
            bucket_edges(before, was, width).len() == 0,
            kept_but_set(mid, before, was),
            records_kept(mid, before),
            mid.id() == before.id(),
        ensures
            self.took_all(after, before, node, was, width, Seq::empty()),
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        lemma_saved_in(after, mid, node, self, Set::empty());
        self.head_of().lemma_blank(self.place_of().slot_of(), width);
        self.head_of().lemma_blank_inline();
        assert(self.edges_of(width) =~= Seq::<(u32, Seq<u8>)>::empty());
        assert(bucket_ok(after, node, self, width));
        let ext = bucket_set(before, was);
        lemma_changed_then(after, mid, before, node, self, (ext, Set::empty()));
        assert(ext + Set::<nat>::empty() =~= bucket_set(before, was) + bucket_set(after, self));
        assert(bucket_edges(after, self, width) =~= bucket_edges(before, was, width));
        let m = bucket_edges(before, was, width).to_multiset();
        assert(m.add(Seq::<(u32, Seq<u8>)>::empty().to_multiset()) =~= m);
        self.lemma_took_all(after, before, node, was, width, Seq::empty());
    }

    /// An emptied array bucket filled with the edges it held holds what it held.
    pub(super) proof fn lemma_refilled<M: Memory>(
        self,
        after: &Store<M>,
        mid: &Store<M>,
        before: &Store<M>,
        node: int,
        bs: (Bucket, Bucket),
        width: Width,
        es: Seq<(u32, Seq<u8>)>,
    )
        requires
            took_run(after, mid, node, (self, bs.1), width, es),
            bucket_set(mid, bs.1) == Set::<nat>::empty(),
            bs.1.head_of().blank(),
            bs.1.place_of() == bs.0.place_of(),
            bs.1.head_of().spec_key() == bs.0.head_of().spec_key(),
            es.to_multiset() == bucket_edges(before, bs.0, width).to_multiset(),
            kept_but_set(mid, before, bs.0),
            records_kept(mid, before),
            mid.id() == before.id(),
        ensures
            self.took_all(after, before, node, bs.0, width, Seq::empty()),
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        let none = Seq::<(u32, Seq<u8>)>::empty();
        assert(bucket_edges(before, bs.0, width).to_multiset().add(none.to_multiset()) =~= es.to_multiset());
        self.lemma_refilled_more(after, mid, before, node, bs, width, (es, none));
    }

    /// An emptied array bucket filled with the edges it held and `es.1`, as `es.0`, took `es.1`.
    pub(super) proof fn lemma_refilled_more<M: Memory>(
        self,
        after: &Store<M>,
        mid: &Store<M>,
        before: &Store<M>,
        node: int,
        bs: (Bucket, Bucket),
        width: Width,
        es: (Seq<(u32, Seq<u8>)>, Seq<(u32, Seq<u8>)>),
    )
        requires
            took_run(after, mid, node, (self, bs.1), width, es.0),
            bucket_set(mid, bs.1) == Set::<nat>::empty(),
            bs.1.head_of().blank(),
            bs.1.place_of() == bs.0.place_of(),
            bs.1.head_of().spec_key() == bs.0.head_of().spec_key(),
            es.0.to_multiset() == bucket_edges(before, bs.0, width).to_multiset().add(es.1.to_multiset()),
            kept_but_set(mid, before, bs.0),
            records_kept(mid, before),
            mid.id() == before.id(),
        ensures
            self.took_all(after, before, node, bs.0, width, es.1),
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        let (was, emptied) = bs;
        emptied.head_of().lemma_blank(emptied.place_of().slot_of(), width);
        emptied.head_of().lemma_blank_inline();
        assert(emptied.edges_of(width) =~= Seq::<(u32, Seq<u8>)>::empty());
        assert(bucket_edges(mid, emptied, width) =~= Seq::<(u32, Seq<u8>)>::empty());
        let ext = bucket_set(before, was);
        let set = bucket_set(after, self);
        lemma_changed_then(after, mid, before, node, self, (ext, Set::<nat>::empty() + set));
        assert(ext + (Set::<nat>::empty() + set) =~= bucket_set(before, was) + set);
        assert forall|x: nat| #[trigger] set.contains(x) implies bucket_set(before, was).contains(x) || !before.owned().contains_key(x) by {
            assert(!mid.owned().contains_key(x));
        }
        let none = Seq::<(u32, Seq<u8>)>::empty().to_multiset();
        assert(none.add(es.0.to_multiset()) =~= es.0.to_multiset());
        self.lemma_took_all(after, before, node, was, width, es.1);
    }
}

/// `after` holds the graph's bytes and node records `before` did.
spec fn same_store<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.owned() == before.owned()
    &&& records_kept(after, before)
}

/// `after` holds no byte `before` did not, and those of them outside what bucket `was` took
/// beyond its head as they were.
pub(super) open spec fn kept_but_set<M: Memory>(after: &Store<M>, before: &Store<M>, was: Bucket) -> bool {
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !bucket_set(before, was).contains(a)
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) ==> before.owned().contains_key(a)
}

/// A bucket `bs.0` that took no edges since it was `bs.1` in `mid`, which took none since it was
/// `bs.2` in `before` and held no byte `before` did not, took none since `before`.
proof fn lemma_took_then<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, node: int, bs: (Bucket, Bucket, Bucket), width: Width)
    requires
        took_run(after, mid, node, (bs.0, bs.1), width, Seq::empty()),
        took_run(mid, before, node, (bs.1, bs.2), width, Seq::empty()),
        forall|x: nat| #[trigger] mid.owned().contains_key(x) ==> before.owned().contains_key(x),
        forall|x: nat| #[trigger] bucket_set(mid, bs.1).contains(x) ==> mid.owned().contains_key(x),
    ensures
        took_run(after, before, node, (bs.0, bs.2), width, Seq::empty()),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let (b, m, was) = bs;
    let r = bucket_set(before, was) + bucket_set(after, b);
    if let Place::Record { from, slot, .. } = b.place_of() {
        assert forall|k: int| 0 <= k < before.record_bytes(node).len() && !(from <= k < from + slot.size())
            implies #[trigger] after.record_bytes(node)[k] == before.record_bytes(node)[k] by {
            assert(mid.record_bytes(node)[k] == before.record_bytes(node)[k]);
        }
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !r.contains(a) && !in_place(b.place_of(), a as int)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        if bucket_set(mid, m).contains(a) {
            assert(bucket_set(before, was).contains(a) || !before.owned().contains_key(a));
        }
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) implies r.contains(a) by {
        assert(!mid.owned().contains_key(a));
    }
    assert(changed(after, before, node, b, r));
    assert forall|x: nat| #[trigger] bucket_set(after, b).contains(x)
        implies bucket_set(before, was).contains(x) || !before.owned().contains_key(x) by {
        if !mid.owned().contains_key(x) && before.owned().contains_key(x) && !bucket_set(before, was).contains(x) {
            if let Place::Listed { at } = b.place_of() {
                if in_place(b.place_of(), x as int) {
                    assert(mid.owned().dom().contains(x));
                }
            }
            assert(in_place(b.place_of(), x as int));
        }
    }
    let e = bucket_edges(before, was, width).to_multiset();
    assert(e.add(Seq::<(u32, Seq<u8>)>::empty().to_multiset()) =~= e);
}

/// A store that gave back the extent of array bucket `was` kept the rest.
pub(super) proof fn lemma_gave_extent<M: Memory>(after: &Store<M>, before: &Store<M>, was: Bucket)
    requires
        was.head_of().tier matches Tier::Array { class, at, .. }
            && after.owned() == before.owned().remove_keys(Set::<nat>::range(at as nat, (at + size_of(class.id())) as nat)),
    ensures
        kept_but_set(after, before, was),
{
}

/// A run of `n` edges, as many as `es` in some order, holds no edge when `n` is 0.
proof fn lemma_run_count(run: (Targets<'_>, &[u8]), n: int, width: int, es: Seq<(u32, Seq<u8>)>)
    requires
        run.0@.len() == n,
        0 <= width,
        pairs(run.0@, run.1@, width).to_multiset() == es.to_multiset(),
    ensures
        n == 0 ==> es.len() == 0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    if n == 0 {
        let ps = pairs(run.0@, run.1@, width);
        assert(ps.len() == 0);
        assert(ps.to_multiset().len() == 0);
        assert(es.to_multiset().len() == es.len());
    }
}

} // verus!
