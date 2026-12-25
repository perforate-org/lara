//! Evening out a full leaf with a neighbour in the same directory that has room: instead of
//! splitting the leaf, edges move across the fence between the two, so leaves stay fuller.

use super::copy_after;
#[cfg(verus_keep_ghost)]
use super::evened::*;
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::fence::leaf_for;
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::model::*;
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::*;
use crate::bucket::hub::{Entry, Path, leaf_cap, merge_tail, value_at, values_of};
#[cfg(verus_keep_ghost)]
use crate::bucket::records_kept;
use crate::bucket::search::nth;
use crate::bucket::{Scratch, index, shift};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
#[cfg(verus_keep_ghost)]
use crate::store::PAGE;
use crate::store::Store;
use crate::store::ids::Ids;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A neighbour takes edges from a full leaf only with this share of its slots free (one in
/// `SPARE_SHARE`): enough that evening out moves many edges, so that the full leaf does not fill
/// again a few inserts later and pay for another merge and evening.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SPARE_SHARE: u32 = 8;

/// Evens out the merged, full leaf of `leaf.0` (whose entry is `leaf.1`) with its next
/// neighbour, if that has room, or else its previous one, and returns the path and entry of the
/// leaf that `target` goes to, which has room; or `None`, changing nothing, when neither has room.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, width as int),
        path_ok(old(store), top, leaf.0),
        leaf.1 == entry_in(old(store), leaf.0.directory as int, leaf.0.leaf as int),
        leaf.1.tail == 0,
        leaf.1.sorted >= leaf_cap_of(width as int, leaf.1.ids),
        leaf_for(hub_fences(old(store), top), target, path_pos(old(store), top, leaf.0)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r is None ==> *final(store) == *old(store),
        r matches Some((p, e)) ==> {
            &&& hub_ok(final(store), top, count, width as int)
            &&& hub_edges(final(store), top, width as int).to_multiset() == hub_edges(old(store), top, width as int).to_multiset()
            &&& hub_frame(final(store), old(store), top)
            &&& hub_pages(final(store), top) == hub_pages(old(store), top)
            &&& path_ok(final(store), top, p)
            &&& e == entry_in(final(store), p.directory as int, p.leaf as int)
            &&& e.ids == leaf.1.ids
            &&& e.sorted + e.tail < leaf_cap_of(width as int, e.ids)
            &&& leaf_for(hub_fences(final(store), top), target, path_pos(final(store), top, p))
        },
))]
pub(in crate::bucket::hub) fn even_out<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    leaf: (Path, Entry),
    target: u32,
    width: usize,
) -> Option<(Path, Entry)> {
    let (path, entry) = leaf;
    let shape = (leaf_cap(entry.ids, width), entry.ids);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost hub = (top, count, width as int);
        let ghost pos = path_pos(&before, top, path);
        lemma_path(&before, top, count, hub.2, path);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count), Ghost(hub.2));
    let found = spare(store, path, path.leaf + 1, shape);
    let (left, pair) = if let Some(right) = found {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top), Ghost(count));
        let pair = merge_and_even(store, scratch, (path, Side::Next), (entry, right), width);
        #[cfg(verus_keep_ghost)]
        proof! {
            let next = Path { leaf: (path.leaf + 1) as u32, ..path };
            lemma_path(&before, top, count, hub.2, next);
            assert(path_pos(&before, top, next) == pos + 1);
            lemma_even_for(hub_fences(&before, top), target, (pos, pos), pair.1.fence);
        }
        (path, pair)
    } else {
        if path.leaf == 0 {
            return None;
        }
        let previous = Path {
            leaf: path.leaf - 1,
            ..path
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_path(&before, top, count, hub.2, previous);
            assert(path_pos(&before, top, previous) == pos - 1);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top), Ghost(count), Ghost(hub.2));
        let left = spare(store, path, path.leaf - 1, shape)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top), Ghost(count));
        let pair = merge_and_even(
            store,
            scratch,
            (previous, Side::Previous),
            (left, entry),
            width,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_even_for(hub_fences(&before, top), target, (pos - 1, pos), pair.1.fence);
        }
        (previous, pair)
    };
    let upper = Path {
        leaf: left.leaf + 1,
        ..left
    };
    Some(if target >= pair.1.fence {
        (upper, pair.1)
    } else {
        (left, pair.0)
    })
}

/// Which neighbour of a full leaf takes some of its edges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Side {
    /// The next leaf takes the full leaf's last edges.
    Next,
    /// The previous leaf takes the full leaf's first edges.
    Previous,
}

/// The entry of leaf `i` of the directory of `path`, if it is one of its leaves with a
/// [`SPARE_SHARE`] of its `shape.0` slots free and targets `shape.1` wide.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(w): Ghost<int>
    requires
        store.wf(),
        hub_ok(store, top, count, w),
        path_ok(store, top, path),
    ensures
        r matches Some(e) ==> {
            &&& i < path.leaves
            &&& e == entry_in(store, path.directory as int, i as int)
            &&& e.ids == shape.1
            &&& e.sorted + e.tail + shape.0 / SPARE_SHARE <= shape.0
        },
))]
fn spare<M: Memory>(store: &Store<M>, path: Path, i: u32, shape: (u32, Ids)) -> Option<Entry> {
    let (cap, ids) = shape;
    if i >= path.leaves {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, Path { leaf: i, ..path });
    }
    let e = Entry::read(store, path.directory, i);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(store, path.directory as int, i as int);
    }
    if e.ids.same(ids) && e.sorted + e.tail + cap / SPARE_SHARE <= cap {
        Some(e)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// A [`SPARE_SHARE`] of a leaf's slots is at least two, so that evening out moves an edge.
proof fn lemma_spare_moves(w: int, ids: Ids)
    requires
        0 <= w <= MAX_WIDTH,
    ensures
        leaf_cap_of(w, ids) / SPARE_SHARE as int >= 2,
{
    let z = ids.size();
    assert(leaf_cap_of(w, ids) >= 112int) by (nonlinear_arith)
        requires leaf_cap_of(w, ids) == 4032int / (z + w), 2 <= z <= 4, 0 <= w <= 32;
}

} // verus!

/// Merges the tail of the neighbour on `at.1` of the full leaf in the pair whose first leaf is
/// that of `at.0` (whose entries are `pair`), then evens the two out; returns their entries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        pair_at(old(store), (top, count, width as int), at.0, pair),
        at.1 is Next ==> pair.0.tail == 0 && pair.0.sorted >= leaf_cap_of(width as int, pair.0.ids)
            && pair.1.sorted + pair.1.tail + leaf_cap_of(width as int, pair.0.ids) / SPARE_SHARE as int <= leaf_cap_of(width as int, pair.0.ids),
        at.1 is Previous ==> pair.1.tail == 0 && pair.1.sorted >= leaf_cap_of(width as int, pair.0.ids)
            && pair.0.sorted + pair.0.tail + leaf_cap_of(width as int, pair.0.ids) / SPARE_SHARE as int <= leaf_cap_of(width as int, pair.0.ids),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        pair_evened(final(store), old(store), (top, count, width as int), at.0, r, pair.0.ids),
))]
fn merge_and_even<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    at: (Path, Side),
    pair: (Entry, Entry),
    width: usize,
) -> (Entry, Entry) {
    let (path, side) = at;
    let mut pair = pair;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost next = Path { leaf: (path.leaf + 1) as u32, ..path };
        lemma_path(&before, top, count, width as int, path);
        lemma_path(&before, top, count, width as int, next);
    }
    match side {
        Side::Next => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(top), Ghost(count), Ghost(next));
            merge_tail(
                store,
                scratch,
                (path.directory, path.leaf + 1),
                &mut pair.1,
                width,
            );
        }
        Side::Previous => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(top), Ghost(count), Ghost(path));
            merge_tail(
                store,
                scratch,
                (path.directory, path.leaf),
                &mut pair.0,
                width,
            );
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost merged = *store;
        lemma_path(&merged, top, count, width as int, path);
        lemma_path(&merged, top, count, width as int, next);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_spare_moves(width as int, pair.0.ids);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count));
    even(store, scratch, (path, side), &mut pair, width);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_frame_twice(store, &merged, &before, top);
    }
    pair
}

/// Evens out the leaf of `path` and the next one (whose entries are `entries`), the full one
/// giving half the difference to the other, and rewrites both entries. To the next leaf
/// ([`Side::Next`]): the leaf's count is cut, then its last edges move to the front of the next
/// leaf, whose entry is written with its fence at its new first target. From it
/// ([`Side::Previous`]): its first edges are copied after the leaf's (whose entry is written as
/// it was), then dropped from it with its fence at its new first target, then the leaf's count
/// takes them in.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        pair_at(old(store), (top, count, width as int), at.0, *old(entries)),
        old(entries).0.tail == 0,
        old(entries).1.tail == 0,
        at.1 is Next ==> old(entries).1.sorted + 2 <= old(entries).0.sorted,
        at.1 is Previous ==> old(entries).0.sorted + 2 <= old(entries).1.sorted,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        pair_evened(final(store), old(store), (top, count, width as int), at.0, *final(entries), old(entries).0.ids),
))]
fn even<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    at: (Path, Side),
    entries: &mut (Entry, Entry),
    width: usize,
) {
    let (path, side) = at;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        lemma_pair_ready(&before, (top, count, width as int), path);
    }
    match side {
        Side::Next => {
            let (n, m) = (entries.0.sorted, entries.1.sorted);
            let k = (n - m) / 2;
            entries.0.sorted = n - k;
            entries.0.write(store, path.directory, path.leaf);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s1 = *store;
            }
            move_right(
                store,
                scratch,
                (entries.0.leaf, entries.1.leaf),
                (n, m, k),
                (width, entries.0.ids),
            );
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost sd = *store;
            }
            entries.1.sorted = m + k;
            entries.1.fence = nth(store, entries.1.leaf, 0, entries.1.ids);
            entries.1.write(store, path.directory, path.leaf + 1);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_right_done(store, &sd, &s1, &before, (top, count, width as int), path, *entries, k as int);
            }
        }
        Side::Previous => {
            let (m, n) = (entries.0.sorted, entries.1.sorted);
            let k = (n - m) / 2;
            copy_after(
                store,
                scratch,
                (entries.0.leaf, entries.1.leaf),
                (m, k),
                (width, entries.0.ids),
            );
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost ma = *store;
            }
            entries.0.write(store, path.directory, path.leaf);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost sa = *store;
            }
            move_down(
                store,
                scratch,
                entries.1.leaf,
                (n, k),
                (width, entries.0.ids),
            );
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost mb = *store;
            }
            entries.1.sorted = n - k;
            entries.1.fence = nth(store, entries.1.leaf, 0, entries.1.ids);
            entries.1.write(store, path.directory, path.leaf + 1);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost sb = *store;
            }
            entries.0.sorted = m + k;
            entries.0.write(store, path.directory, path.leaf);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_left_done((&*store, &sb, &mb, &sa, &ma, &before), (top, count, width as int), path, *entries, k as int);
            }
        }
    }
}

/// Moves the `nmk.1` edges of the leaf at `leaves.1` up by `nmk.2` and copies the last `nmk.2`
/// of the `nmk.0` edges of the leaf at `leaves.0` in front of them, targets `shape.1` wide and values
/// `shape.0` bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        shape.0 <= MAX_WIDTH,
        0 < nmk.2 < leaf_cap_of(shape.0 as int, shape.1),
        nmk.2 <= nmk.0 <= leaf_cap_of(shape.0 as int, shape.1),
        nmk.1 + nmk.2 <= leaf_cap_of(shape.0 as int, shape.1),
        leaves.0 % PAGE == 0,
        leaves.1 % PAGE == 0,
        leaves.0 != leaves.1,
        old(store).owns(leaves.0 as int, PAGE as int),
        old(store).owns(leaves.1 as int, PAGE as int),
        leaves.0 + PAGE <= u64::MAX,
        leaves.1 + PAGE <= u64::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        moved_right(final(store).owned(), old(store).owned(), leaves, (nmk.0 as int, nmk.1 as int, nmk.2 as int), shape.0 as int, shape.1),
))]
fn move_right<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    leaves: (u64, u64),
    nmk: (u32, u32, u32),
    shape: (usize, Ids),
) {
    let (width, ids) = shape;
    let ((from, to), (n, m, k)) = (leaves, nmk);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost s = store.owned();
        lemma_right_owns(&*store, leaves, (n as int, m as int, k as int), w, ids);
    }
    // The next leaf's targets move up to make room in front, then the leaf's last ones go there.
    shift(
        store,
        scratch.one.as_mut_slice(),
        to,
        to + ids.offset(k),
        ids.span(index(m)),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost a = store.owned();
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        from + ids.offset(n - k),
        to,
        ids.span(index(k)),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b = store.owned();
    }
    // Then the values, the same way.
    shift(
        store,
        scratch.one.as_mut_slice(),
        values_of((to, ids), width),
        value_at((to, ids), k, width),
        index(m) * width,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost c = store.owned();
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        value_at((from, ids), n - k, width),
        values_of((to, ids), width),
        index(k) * width,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_right_bytes((s, a, b, c, store.owned()), leaves, (n as int, m as int, k as int), w, ids);
    }
}

/// Moves all but the first `nk.1` of the `nk.0` edges of the leaf at `leaf` to its front, values
/// `width` bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        shape.0 <= MAX_WIDTH,
        0 < nk.1 < leaf_cap_of(shape.0 as int, shape.1),
        nk.1 <= nk.0 <= leaf_cap_of(shape.0 as int, shape.1),
        leaf % PAGE == 0,
        old(store).owns(leaf as int, PAGE as int),
        leaf + PAGE <= u64::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        moved_down(final(store).owned(), old(store).owned(), leaf, (nk.0 as int, nk.1 as int), shape.0 as int, shape.1),
))]
fn move_down<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    leaf: u64,
    nk: (u32, u32),
    shape: (usize, Ids),
) {
    let (width, ids) = shape;
    let (n, k) = nk;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost s = store.owned();
        lemma_down_owns(&*store, leaf, (n as int, k as int), w, ids);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        leaf + ids.offset(k),
        leaf,
        ids.span(index(n - k)),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost a = store.owned();
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        value_at((leaf, ids), k, width),
        values_of((leaf, ids), width),
        index(n - k) * width,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_down_bytes((s, a, store.owned()), leaf, (n as int, k as int), w, ids);
    }
}
