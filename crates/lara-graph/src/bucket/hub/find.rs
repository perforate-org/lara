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

#[cfg(verus_keep_ghost)]
verus! {

/// `spot` is an edge `want` admits to `target` in the hub under `top`.
pub(in crate::bucket) open spec fn found_at<M: Memory>(store: &Store<M>, top: int, width: int, spot: Spot, sought: (u32, Want<'_>)) -> bool {
    match spot {
        Spot::Leaf { directory, entry, leaf, ids, index } => {
            let e = entry_in(store, directory as int, entry as int);
            &&& e.leaf == leaf
            &&& e.ids == ids
            &&& index < e.sorted + e.tail
            &&& sought.1.admits(leaf_edges(store, e, width)[index as int], sought.0)
            &&& exists|i: int| 0 <= i < hub_leaves(store, top).len() && #[trigger] hub_leaves(store, top)[i] == e
            &&& leads_to(store, top, directory, entry)
        },
        Spot::Index(_) => false,
    }
}

/// None of the leaves of the hub under `top` holds an edge `want` admits to `target`.
pub(in crate::bucket) open spec fn none_wanted<M: Memory>(store: &Store<M>, top: int, width: int, target: u32, want: Want<'_>) -> bool {
    forall|i: int| 0 <= i < hub_leaves(store, top).len()
        ==> #[trigger] lacks_wanted(store, hub_leaves(store, top)[i], width, want, target)
}

/// A walk back from leaf `k`, the last `target` may lie in, that found nothing down to leaf
/// `pos`, before which `target` cannot lie, leaves none to find.
proof fn lemma_walked<M: Memory>(store: &Store<M>, t: int, count: int, width: int, k: int, pos: int, target: u32, want: Want<'_>)
    requires
        hub_ok(store, t, count, width),
        leaf_for(hub_fences(store, t), target, k),
        0 <= pos <= k < hub_leaves(store, t).len(),
        pos == 0 || hub_fences(store, t)[pos] != target,
        forall|j: int| pos <= j <= k ==> #[trigger] lacks_wanted(store, hub_leaves(store, t)[j], width, want, target),
    ensures
        none_wanted(store, t, width, target, want),
{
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

} // verus!

/// Where an edge `want` admits to `target` is in the hub under `top`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_ok(store, top as int, count, width),
        want.wide(width),
    ensures
        match r {
            Some(spot) => found_at(store, top as int, width, spot, (target, want)),
            None => none_wanted(store, top as int, width, target, want),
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
    let path = Path::to(store, top, target);
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top as int), Ghost(count), Ghost(width));
    let (spot, _) = walk(store, path, target, want)?;
    Some(spot)
}

/// Where an edge `want` admits to `target` is, as [`find`], but trying first the leaves from
/// `past` before the last that `target` may lie in, and how many before it that leaf is: after
/// most of the many edges to one target went, the leaves passed need not be read again. None
/// found says nothing of the leaves passed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_ok(store, top as int, count, width),
        want.wide(width),
    ensures
        r matches Some(at) ==> found_at(store, top as int, width, at.0, (target, want)),
))]
pub(in crate::bucket) fn find_past<M: Memory>(
    store: &Store<M>,
    top: u64,
    target: u32,
    want: Want<'_>,
    past: u32,
) -> Option<(Spot, u32)> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(width));
    let mut path = Path::to(store, top, target);
    let mut left = past;
    // Bound: argument: the leaves an earlier walk passed.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            hub_ok(store, top as int, count, width),
            path_ok(store, top as int, path),
        decreases left,
    ))]
    while left > 0 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top as int), Ghost(count), Ghost(width));
        let back = path.back(store);
        path = back?;
        left -= 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top as int), Ghost(count), Ghost(width));
    let (spot, more) = walk(store, path, target, want)?;
    Some((spot, past.saturating_add(more)))
}

/// Where an edge `want` admits to `target` is in the leaf at `from` or one before it, as far back
/// as `target` may lie, and how many leaves before it; none is the answer for the whole hub when
/// `from` is the last leaf `target` may lie in.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(t): Ghost<int>, Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        store.wf(),
        hub_ok(store, t, count, width),
        path_ok(store, t, from),
        want.wide(width),
    ensures
        match r {
            Some(at) => found_at(store, t, width, at.0, (target, want)),
            None => leaf_for(hub_fences(store, t), target, path_pos(store, t, from))
                ==> none_wanted(store, t, width, target, want),
        },
))]
#[inline]
fn walk<M: Memory>(
    store: &Store<M>,
    from: Path,
    target: u32,
    want: Want<'_>,
) -> Option<(Spot, u32)> {
    let mut path = from;
    let mut passed = 0_u32;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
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
            k == path_pos(store, t, from),
            path_ok(store, t, path),
            path_pos(store, t, path) < fuel,
            path_pos(store, t, path) <= k < hub_leaves(store, t).len(),
            forall|j: int| path_pos(store, t, path) < j <= k
                ==> #[trigger] lacks_wanted(store, hub_leaves(store, t)[j], width, want, target),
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
            let spot = Spot::Leaf {
                directory: path.directory,
                entry: path.leaf,
                leaf: entry.leaf,
                ids: entry.ids,
                index,
            };
            return Some((spot, passed));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hub_leaves(store, t)[pos] == entry);
            assert(lacks_wanted(store, hub_leaves(store, t)[pos], width, want, target));
            assert(hub_fences(store, t)[pos] == entry.fence);
            if leaf_for(hub_fences(store, t), target, k) && (pos == 0 || entry.fence != target) {
                lemma_walked(store, t, count, width, k, pos, target, want);
            }
        }
        if entry.fence != target {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(count), Ghost(width));
        let back = path.back(store);
        path = back?;
        fuel -= 1;
        passed = passed.saturating_add(1);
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
    if !matches!(want, Want::Target) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width));
        let found = find_edge_in_leaf(store, entry, target, want);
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

/// The index of an edge that `want`, which asks for a value, admits to `target` in the leaf of
/// `entry`, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<int>
    requires
        store.wf(),
        leaf_ok(store, *entry, width),
        !(want is Target),
        want.wide(width),
    ensures
        match r {
            Some(i) => i < entry.sorted + entry.tail && want.admits(leaf_edges(store, *entry, width)[i as int], target),
            None => forall|k: int| 0 <= k < entry.sorted + entry.tail
                ==> !want.admits(#[trigger] leaf_edges(store, *entry, width)[k], target),
        },
))]
fn find_edge_in_leaf<M: Memory>(
    store: &Store<M>,
    entry: &Entry,
    target: u32,
    want: Want<'_>,
) -> Option<u32> {
    let arrays = (entry.leaf, values_of(entry.run(), want.width()));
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
    let tail = (entry.sorted, entry.sorted + entry.tail);
    // One of many is sought from the leaf's last edge back, as the next will be.
    let found = if let Want::Among(_) = want {
        match run::seek_edge(store, run, tail, target, want) {
            Some(k) => Some(k),
            None => run::find_edge(store, run, entry.sorted, target, want),
        }
    } else {
        match run::find_edge(store, run, entry.sorted, target, want) {
            Some(k) => Some(k),
            None => run::seek_edge(store, run, tail, target, want),
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < entry.sorted + entry.tail implies
            #[trigger] leaf_edges(store, *entry, width)[k] == edge_at(store, arrays, k, width, entry.ids) by {}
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
