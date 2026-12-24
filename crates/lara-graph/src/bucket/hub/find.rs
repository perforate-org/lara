//! Finding an edge in a hub: the leaves its target may lie in, by their fences, and in a leaf the
//! sorted part, then the unsorted tail.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Entry, Path, TAIL_BYTES, leaves_most, values_of};
use crate::bucket::search::search_before;
#[cfg(verus_keep_ghost)]
use crate::bucket::search::{lemma_nth_on, lemma_read_keys};
use crate::bucket::{Spot, Want, index, run};
use crate::store::ids::Ids;
use crate::store::memory::Memory;
use crate::store::{Store, le};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Where an edge `want` admits to `target` is in the hub under `top`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_ok(store, top as int, count, width),
        want.wide(width),
    ensures
        match r {
            Some(Spot::Leaf { directory, entry, leaf, ids, index }) => {
                let e = entry_in(store, directory as int, entry as int);
                &&& e.leaf == leaf
                &&& e.ids == ids
                &&& index < e.sorted + e.tail
                &&& want.admits(leaf_edges(store, e, width)[index as int], target)
                &&& exists|i: int| 0 <= i < hub_leaves(store, top as int).len() && #[trigger] hub_leaves(store, top as int)[i] == e
                &&& leads_to(store, top as int, directory, entry)
            },
            Some(Spot::Index(_)) => false,
            None => forall|i: int| 0 <= i < hub_leaves(store, top as int).len()
                ==> #[trigger] lacks_wanted(store, hub_leaves(store, top as int)[i], width, want, target),
        },
))]
pub(in crate::bucket) fn find<M: Memory>(
    store: &Store<M>,
    top: u64,
    target: u32,
    want: Want<'_>,
) -> Option<Spot> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(width));
    let mut path = Path::to(store, top, target);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t = top as int;
        let ghost k = path_pos(store, t, path);
        lemma_path(store, t, count, width, path);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count), Ghost(width));
    let mut fuel = leaves_most(store);
    // Bound: fuel: `leaves_most`, the memory's pages.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            hub_ok(store, t, count, width),
            want.wide(width),
            t == top,
            path_ok(store, t, path),
            path_pos(store, t, path) < fuel,
            leaf_for(hub_fences(store, t), target, k),
            path_pos(store, t, path) <= k,
            forall|j: int| path_pos(store, t, path) < j <= k ==> {
                &&& hub_fences(store, t)[j] == target
                &&& #[trigger] lacks_wanted(store, hub_leaves(store, t)[j], width, want, target)
            },
        decreases path_pos(store, t, path),
    ))]
    while fuel > 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_path(store, t, count, width, path);
        }
        let entry = Entry::read(store, path.directory, path.leaf);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pos = path_pos(store, t, path);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width));
        let found = find_in_leaf(store, &entry, target, want);
        if let Some(index) = found {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_leads_to(store, t, path);
            }
            return Some(Spot::Leaf {
                directory: path.directory,
                entry: path.leaf,
                leaf: entry.leaf,
                ids: entry.ids,
                index,
            });
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hub_leaves(store, t)[pos] == entry);
            assert(lacks_wanted(store, hub_leaves(store, t)[pos], width, want, target));
            assert(hub_fences(store, t)[pos] == entry.fence);
        }
        if entry.fence != target {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|m: int| 0 <= m < hub_leaves(store, t).len()
                    implies #[trigger] lacks_wanted(store, hub_leaves(store, t)[m], width, want, target) by {
                    if !lacks_wanted(store, hub_leaves(store, t)[m], width, want, target) {
                        lemma_wanted_targets(store, t, width, want, target, m);
                        lemma_walk_finds(hub_fences(store, t), hub_targets(store, t, width), target, k, m);
                        if m < pos {
                            assert(hub_fences(store, t)[pos] == target);
                        }
                    }
                }
            }
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(count), Ghost(width));
        let back = path.back(store);
        let Some(earlier) = back else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|m: int| 0 <= m < hub_leaves(store, t).len()
                    implies #[trigger] lacks_wanted(store, hub_leaves(store, t)[m], width, want, target) by {
                    if !lacks_wanted(store, hub_leaves(store, t)[m], width, want, target) {
                        lemma_wanted_targets(store, t, width, want, target, m);
                        lemma_walk_finds(hub_fences(store, t), hub_targets(store, t, width), target, k, m);
                    }
                }
            }
            return None;
        };
        fuel -= 1;
        path = earlier;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, t, count, width, path);
    }
    None
}

/// The index of an edge to `target` in the leaf of `entry`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no specification of `u32::try_from(usize)`; a tail holds at most 64 edges"
)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<int>
    requires
        store.wf(),
        leaf_ok(store, *entry, width),
        want.wide(width),
    ensures
        match r {
            Some(i) => i < entry.sorted + entry.tail && want.admits(leaf_edges(store, *entry, width)[i as int], target),
            None => forall|k: int| 0 <= k < entry.sorted + entry.tail
                ==> !want.admits(#[trigger] leaf_edges(store, *entry, width)[k], target),
        },
))]
fn find_in_leaf<M: Memory>(
    store: &Store<M>,
    entry: &Entry,
    target: u32,
    want: Want<'_>,
) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width, (entry.sorted + entry.tail) as int, entry.ids);
        lemma_leaf(width, entry.sorted as int, entry.ids);
        assert forall|a: nat| entry.leaf <= a < entry.leaf + entry.ids.off(entry.sorted + entry.tail)
            implies #[trigger] store.owned().dom().contains(a) by {}
    }
    if let Want::Edge(value) = want {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width));
        let found = find_edge_in_leaf(store, entry, target, value);
        return found;
    }
    // The last edge to the target in the sorted part: removing it moves the fewest after it.
    let (i, before) = search_before(store, entry.run(), entry.sorted, target);
    if i > 0 && before == target {
        return Some(i - 1);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_word(store, *entry, width);
        assert forall|k: int| 0 <= k < entry.sorted implies #[trigger] nth_of(store, entry.leaf as int, k, entry.ids) != target by {
            if k >= i {
                assert(nth_of(store, entry.leaf as int, i as int, entry.ids) <= nth_of(store, entry.leaf as int, k as int, entry.ids));
            } else {
                assert(nth_of(store, entry.leaf as int, k as int, entry.ids) <= nth_of(store, entry.leaf as int, i - 1, entry.ids));
            }
        }
    }
    if entry.tail == 0 {
        return None;
    }
    let mut bytes = [0; TAIL_BYTES];
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(width));
    read_tail(store, entry, &mut bytes);
    let tail = (&bytes, entry.ids);
    let Some(found) = tail_position(tail, index(entry.tail), target) else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| entry.sorted <= k < entry.sorted + entry.tail
                implies #[trigger] nth_of(store, entry.leaf as int, k, entry.ids) != target by {
                let t = k - entry.sorted;
                assert(tail.0@ == bytes@ && tail.1 == entry.ids);
                assert(entry.ids.all(bytes@)[t] != target);
                assert(entry.ids.all(bytes@)[t] == nth_of(store, entry.leaf as int, entry.sorted + t, entry.ids));
            }
        }
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(entry.ids.all(bytes@)[found as int] == nth_of(store, entry.leaf as int, entry.sorted + found, entry.ids));
    }
    Some(entry.sorted + found as u32)
}

/// Reads the targets of the tail of `entry`'s leaf into the front of `bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(width): Ghost<int>
    requires
        store.wf(),
        leaf_ok(store, *entry, width),
    ensures
        entry.tail <= entry.ids.all(final(bytes)@).len(),
        forall|k: int| 0 <= k < entry.tail ==> #[trigger] entry.ids.all(final(bytes)@)[k]
            == nth_of(store, entry.leaf as int, entry.sorted + k, entry.ids),
))]
#[inline]
pub(super) fn read_tail<M: Memory>(store: &Store<M>, entry: &Entry, bytes: &mut [u8; TAIL_BYTES]) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width, (entry.sorted + entry.tail) as int, entry.ids);
        lemma_leaf(width, entry.sorted as int, entry.ids);
    }
    let len = entry.ids.span(index(entry.tail));
    let from = entry.at(entry.sorted);
    if let Some(part) = bytes.get_mut(..len) {
        store.read(from, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, len as int) == part@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_read_keys(bytes@, store.owned(), from as int, entry.tail as int, entry.ids);
        assert forall|k: int| 0 <= k < entry.tail implies #[trigger] entry.ids.all(bytes@)[k]
            == nth_of(store, entry.leaf as int, entry.sorted + k, entry.ids) by {
            lemma_nth_on(store.owned(), entry.leaf as int, entry.sorted as int, k, entry.ids);
        }
    }
}

/// The index of an edge to `target` carrying `value` in the leaf of `entry`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<int>
    requires
        store.wf(),
        leaf_ok(store, *entry, width),
        value@.len() == width,
    ensures
        match r {
            Some(i) => i < entry.sorted + entry.tail && leaf_edges(store, *entry, width)[i as int] == (target, value@),
            None => forall|k: int| 0 <= k < entry.sorted + entry.tail
                ==> #[trigger] leaf_edges(store, *entry, width)[k] != (target, value@),
        },
))]
fn find_edge_in_leaf<M: Memory>(
    store: &Store<M>,
    entry: &Entry,
    target: u32,
    value: &[u8],
) -> Option<u32> {
    let arrays = (entry.leaf, values_of(entry.run(), value.len()));
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_arrays(store, *entry, width);
        lemma_arrays_prefix(store, arrays, (entry.sorted + entry.tail) as int, entry.sorted as int, width, entry.ids);
    }
    let run = (arrays, entry.ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run.0 == arrays && run.1 == entry.ids);
    }
    if let Some(k) = run::find_edge(store, run, entry.sorted, target, value) {
        return Some(k);
    }
    let found = run::seek_edge(
        store,
        run,
        (entry.sorted, entry.sorted + entry.tail),
        target,
        value,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        if found.is_none() {
            assert forall|k: int| 0 <= k < entry.sorted + entry.tail
                implies #[trigger] leaf_edges(store, *entry, width)[k] != (target, value@) by {
                assert(leaf_edges(store, *entry, width)[k] == edge_at(store, arrays, k, width, entry.ids));
            }
        }
    }
    found
}

/// The first of the `n` targets in `bytes` equal to `target`, if one is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        tail.1.off(n as int) <= TAIL_BYTES,
    ensures
        match r {
            Some(k) => k < n && tail.1.all(tail.0@)[k as int] == target,
            None => forall|k: int| 0 <= k < n ==> #[trigger] tail.1.all(tail.0@)[k] != target,
        },
))]
pub(super) fn tail_position(
    tail: (&[u8; TAIL_BYTES], Ids),
    n: usize,
    target: u32,
) -> Option<usize> {
    let mut k = 0;
    // Bound: constant: the tail lies in `TAIL_BYTES` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            tail.1.off(n as int) <= TAIL_BYTES,
            forall|j: int| 0 <= j < k ==> #[trigger] tail.1.all(tail.0@)[j] != target,
        decreases n - k,
    ))]
    while k < n {
        if tail_word(tail, k) == target {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// Target `k` of a tail read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        tail.1.off(k as int) + tail.1.size() <= TAIL_BYTES,
    ensures
        r == tail.1.all(tail.0@)[k as int],
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline]
pub(super) fn tail_word(tail: (&[u8; TAIL_BYTES], Ids), k: usize) -> u32 {
    let (bytes, ids) = tail;
    if let Ids::Short = ids {
        let at = k * 2;
        #[cfg(verus_keep_ghost)]
        proof! {
            let (a, b) = (bytes@[at as int], bytes@[at + 1]);
            assert(((a as u16) | (b as u16) << 8) as u32 == (a as u32) | (b as u32) << 8) by (bit_vector);
        }
        return u32::from(bytes[at]) | u32::from(bytes[at + 1]) << 8;
    }
    let at = k * 4;
    let word = [bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(word@ =~= bytes@.subrange(at as int, at + 4));
    }
    le::u32_from(word)
}
