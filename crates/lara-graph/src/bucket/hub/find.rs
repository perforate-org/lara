//! Finding an edge in a hub: the leaves its target may lie in, by their fences, and in a leaf the
//! sorted part, then the unsorted tail.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Entry, Path, TAIL_BYTES, leaves_most, values_of};
use crate::bucket::search::{search, word};
use crate::bucket::{Spot, Want, index, run};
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
            Some(Spot::Leaf { directory, entry, leaf, index }) => {
                let e = entry_in(store, directory as int, entry as int);
                &&& e.leaf == leaf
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
        lemma_leaf(width, (entry.sorted + entry.tail) as int);
        assert forall|a: nat| entry.leaf <= a < entry.leaf + 4 * (entry.sorted + entry.tail)
            implies #[trigger] store.owned().dom().contains(a) by {}
    }
    if let Want::Edge(value) = want {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width));
        let found = find_edge_in_leaf(store, entry, target, value);
        return found;
    }
    // The last edge to the target in the sorted part: removing it moves the fewest after it.
    let i = search(store, entry.leaf, entry.sorted, target);
    if i > 0 && word(store, entry.leaf + u64::from(i - 1) * 4) == target {
        return Some(i - 1);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_word(store, *entry, width);
        assert forall|k: int| 0 <= k < entry.sorted implies #[trigger] word_of(store, entry.leaf + 4 * k) != target by {
            if k >= i {
                assert(word_of(store, entry.leaf + 4 * i) <= word_of(store, entry.leaf + 4 * k));
            } else {
                assert(word_of(store, entry.leaf + 4 * k) <= word_of(store, entry.leaf + 4 * (i - 1)));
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
    let Some(found) = tail_position(&bytes, index(entry.tail), target) else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| entry.sorted <= k < entry.sorted + entry.tail
                implies #[trigger] word_of(store, entry.leaf + 4 * k) != target by {
                assert(key_of(bytes@, k - entry.sorted) == word_of(store, entry.leaf + 4 * entry.sorted + 4 * (k - entry.sorted)));
            }
        }
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(key_of(bytes@, found as int) == word_of(store, entry.leaf + 4 * entry.sorted + 4 * found));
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
        forall|k: int| 0 <= k < entry.tail ==> #[trigger] key_of(final(bytes)@, k)
            == word_of(store, entry.leaf + 4 * entry.sorted + 4 * k),
))]
#[inline]
pub(super) fn read_tail<M: Memory>(store: &Store<M>, entry: &Entry, bytes: &mut [u8; TAIL_BYTES]) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(width, (entry.sorted + entry.tail) as int);
    }
    let len = index(entry.tail) * 4;
    let from = entry.leaf + u64::from(entry.sorted) * 4;
    if let Some(part) = bytes.get_mut(..len) {
        store.read(from, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, len as int) == part@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < entry.tail implies #[trigger] key_of(bytes@, k) == word_of(store, from + 4 * k) by {
            lemma_read_key(bytes@, store.owned(), from as int, len as int, k);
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
    let arrays = (entry.leaf, values_of(entry.leaf, value.len()));
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_arrays(store, *entry, width);
        lemma_arrays_prefix(store, arrays, (entry.sorted + entry.tail) as int, entry.sorted as int, width);
    }
    if let Some(k) = run::find_edge(store, arrays, entry.sorted, target, value) {
        return Some(k);
    }
    let found = run::seek_edge(
        store,
        arrays,
        (entry.sorted, entry.sorted + entry.tail),
        target,
        value,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        if found.is_none() {
            assert forall|k: int| 0 <= k < entry.sorted + entry.tail
                implies #[trigger] leaf_edges(store, *entry, width)[k] != (target, value@) by {
                assert(leaf_edges(store, *entry, width)[k] == edge_at(store, arrays, k, width));
            }
        }
    }
    found
}

/// The first of the `n` targets in `bytes` equal to `target`, if one is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        4 * n <= TAIL_BYTES,
    ensures
        match r {
            Some(k) => k < n && key_of(bytes@, k as int) == target,
            None => forall|k: int| 0 <= k < n ==> #[trigger] key_of(bytes@, k) != target,
        },
))]
pub(super) fn tail_position(bytes: &[u8; TAIL_BYTES], n: usize, target: u32) -> Option<usize> {
    let mut k = 0;
    // Bound: constant: the tail lies in `TAIL_BYTES` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            4 * n <= TAIL_BYTES,
            forall|j: int| 0 <= j < k ==> #[trigger] key_of(bytes@, j) != target,
        decreases n - k,
    ))]
    while k < n {
        if tail_word(bytes, k) == target {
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
        4 * k + 4 <= TAIL_BYTES,
    ensures
        r == key_of(bytes@, k as int),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline]
fn tail_word(bytes: &[u8; TAIL_BYTES], k: usize) -> u32 {
    let at = k * 4;
    let word = [bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_key(bytes@, k as int, word@);
    }
    le::u32_from(word)
}
