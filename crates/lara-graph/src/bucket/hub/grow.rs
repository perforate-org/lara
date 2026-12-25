//! Growing a hub: inserting an edge, and the room it may take first, a leaf's tail merged,
//! then its directory split, then a leaf appended or split.

use super::join::even::even_out;
#[cfg(verus_keep_ghost)]
use super::join::even::*;
use super::listing::{insert_entry, start_page};
use super::rise::{promote, room};
#[cfg(verus_keep_ghost)]
use super::*;
use super::{
    BODY, DIRECTORY_MAX, Entry, PAGE, Path, TAIL, append_tail, entry_at, index, leaf_cap,
    merge_tail, respell, set_header, shift, value_at, values_of, word,
};
use crate::bucket::Scratch;
use crate::bucket::run;
#[cfg(verus_keep_ghost)]
use crate::bucket::run::{run_edges, run_of};
use crate::bucket::search::nth;
#[cfg(verus_keep_ghost)]
use crate::bucket::search::{lemma_nth_on, lemma_run_bytes, nth_of};
#[cfg(verus_keep_ghost)]
use crate::bucket::{lemma_one_pair, lemma_pairs_last, pairs, sorted};
use crate::store::ids::{self, Ids, Targets};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
#[cfg(verus_keep_ghost)]
use crate::store::lemma_inside;
use crate::store::memory::Memory;
use crate::store::{Class, Store};

/// Inserts `edge` into the hub under `top`, making room first when the leaf it goes to is full
/// ([`insert_in_full`]). Returns the hub's top, or nothing, changing nothing, when that leaf is
/// full and its directory a full nook or extent, which must first move up.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 4,
        old(scratch).ready(),
        hub_ok(old(store), top as int, count, edge.1@.len() as int),
        level_of(word_of(old(store), top as int)) <= 1 || count_of(word_of(old(store), top as int)) < DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 4 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r is None ==> *final(store) == *old(store) && top % PAGE != 0
            && count_of(word_of(old(store), top as int)) == dir_max(top as int),
        r matches Some(t) ==> hub_ok(final(store), t as int, count + 1, edge.1@.len() as int),
        r matches Some(t) ==> hub_edges(final(store), t as int, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top as int, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        r matches Some(t) ==> hub_grown(final(store), old(store), (t as int, top as int)),
        r matches Some(t) ==> (in_extent(t as int) ==> t == top),
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
pub(super) fn insert_in_hub<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    top: u64,
    edge: (u32, &[u8]),
) -> Option<u64> {
    let (target, value) = edge;
    let width = value.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(w));
    let path = Path::to(store, top, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top as int, count, w, path);
        lemma_small_path(store, (top as int, count, w), path);
    }
    let mut entry = Entry::read(store, path.directory, path.leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(leaf_ok(store, entry, w));
    }
    if entry.len() >= leaf_cap(entry.holding(target), width) {
        if path.directory % PAGE != 0 && path.leaves == room(path.directory) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hub_ok(store, top as int, count, w));
            assert(path_ok(store, top as int, path));
            assert(entry == entry_in(store, path.directory as int, path.leaf as int));
            assert(entry.sorted + entry.tail >= leaf_cap_of(w, entry.ids.or_spec(Ids::holding_spec(target))));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count));
        let grown = insert_in_full(store, scratch, (top, path), entry, edge);
        return Some(grown);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t = top as int;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count));
    put_in_tail(store, scratch, path, &mut entry, edge);
    Some(top)
}

/// Inserts `edge` into the hub under `hub.0`, whose leaf at `hub.1` (with entry `entry`) it goes
/// to is full: the tail is merged, then the directory split if that is full, then a leaf of just
/// the edge appended when the leaf is the last and the edge past it, or else the leaf split.
/// Returns the hub's top.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(150))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 4,
        old(scratch).ready(),
        hub_ok(old(store), hub.0 as int, count, edge.1@.len() as int),
        level_of(word_of(old(store), hub.0 as int)) <= 1 || count_of(word_of(old(store), hub.0 as int)) < DIRECTORY_MAX,
        in_extent(hub.0 as int) ==> count_of(word_of(old(store), hub.0 as int)) < dir_max(hub.0 as int),
        path_ok(old(store), hub.0 as int, hub.1),
        leaf_for(hub_fences(old(store), hub.0 as int), edge.0, path_pos(old(store), hub.0 as int, hub.1)),
        entry == entry_in(old(store), hub.1.directory as int, hub.1.leaf as int),
        entry.sorted + entry.tail >= leaf_cap_of(edge.1@.len() as int, entry.ids.or_spec(Ids::holding_spec(edge.0))),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 4 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r as int, count + 1, edge.1@.len() as int),
        hub_edges(final(store), r as int, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), hub.0 as int, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_grown(final(store), old(store), (r as int, hub.0 as int)),
        in_extent(r as int) ==> r == hub.0,
))]
fn insert_in_full<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    hub: (u64, Path),
    entry: Entry,
    edge: (u32, &[u8]),
) -> u64 {
    let (mut top, mut path) = hub;
    let mut entry = entry;
    let (target, value) = edge;
    let width = value.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
        let ghost top0 = top as int;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top0), Ghost(count), Ghost(path));
    merge_tail(
        store,
        scratch,
        (path.directory, path.leaf),
        &mut entry,
        width,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost merged = *store;
        lemma_frame_grown(&merged, &before, top0);
        lemma_extent_roomy(&before, top0, count, w);
        lemma_full_not_extent(store, top0, count, w, path);
        lemma_directory(store, top0, count, w, path_r(store, top0, path));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top0), Ghost(count), Ghost(before));
    let put = put_evened(store, scratch, path, entry, edge);
    if put {
        return top;
    }
    if path.leaves == room(path.directory) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count), Ghost(w));
        let grown = make_room(store, scratch, top, path);
        top = grown.0;
        path = grown.1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_grown_twice(store, &merged, &before, (top as int, top0, top0));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost roomy = *store;
        let ghost t = top as int;
        let ghost pos = path_pos(store, t, path);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_full_leaf(store, (t, count, w), path, entry, entry.ids.or_spec(Ids::holding_spec(target)));
        lemma_directory(store, t, count, w, path_r(store, t, path));
        assert(path.leaves < dir_max(path.directory as int));
    }
    let last = nth(store, entry.leaf, entry.sorted - 1, entry.ids);
    if path.leaf + 1 == path.leaves && target > last {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(count));
        append_one(store, scratch, path, edge);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_grown_twice(store, &roomy, &before, (t, t, top0));
        }
        return top;
    }
    let ids = entry.holding(target);
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count));
    let upper = split_leaf(store, scratch, path, &mut entry, (width, ids));
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_grown_twice(store, &roomy, &before, (t, t, top0));
        lemma_split_for(hub_fences(&roomy, t), target, pos, upper.fence);
        // A target the leaf cannot hold is past all it holds, and so past the fence.
        assert(target < upper.fence ==> entry.ids.or_spec(Ids::holding_spec(target)) == entry.ids);
    }
    path.leaves += 1;
    if target >= upper.fence {
        path.leaf += 1;
        entry = upper;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost split = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count));
    put_in_tail(store, scratch, path, &mut entry, edge);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_grown_twice(store, &split, &before, (t, t, top0));
    }
    top
}

/// Adds a leaf of just `edge` after the last leaf of the directory of `path`, past all of whose
/// targets it is.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        edge.1@.len() <= MAX_WIDTH,
        hub_ok(old(store), top, count, edge.1@.len() as int),
        path_ok(old(store), top, path),
        path.leaf + 1 == path.leaves < dir_max(path.directory as int),
        leaf_for(hub_fences(old(store), top), edge.0, path_pos(old(store), top, path)),
        hub_fences(old(store), top)[path_pos(old(store), top, path)] <= edge.0,
        forall|x: u32| #[trigger] hub_targets(old(store), top, edge.1@.len() as int)[path_pos(old(store), top, path)].contains(x)
            ==> x <= edge.0,
        path_pos(old(store), top, path) + 1 < hub_fences(old(store), top).len()
            ==> edge.0 <= hub_fences(old(store), top)[path_pos(old(store), top, path) + 1],
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count + 1, edge.1@.len() as int),
        hub_edges(final(store), top, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_grown(final(store), old(store), (top, top)),
))]
fn append_one<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    edge: (u32, &[u8]),
) {
    let (target, value) = edge;
    let word = le::u32_to(target);
    let ids = Ids::holding(target);
    let one = Targets::within(&word, 0, 1, ids);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = value@.len() as int;
        let ghost was = hub_edges(store, top, w).to_multiset();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(w, 0, ids);
        ids.lemma_off(1);
        ids.lemma_word(target);
        ids.lemma_one(target);
        assert(one@ =~= seq![target]);
        lemma_one_pair(target, value@, w);
        assert(w * 1 == w);
        assert(ids.holds_all(one@));
        assert(laid(one, 1, ids));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count), Ghost(w));
    append_leaf(store, scratch, path, (one, value), (1, ids));
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(was.add(vstd::multiset::Multiset::singleton((target, value@))) =~= was.insert((target, value@)));
    }
}

/// Puts `edge` into the hub under `top` by evening out the merged, full leaf of `path` (whose
/// entry is `entry`), where it goes, with a neighbour, unless the leaf is the last and the edge
/// past it; returns whether it did, changing nothing if not. The hub grew from `origin` before.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(origin): Ghost<Store<M>>
    requires
        hub_grown(old(store), &origin, (top, top)),
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, edge.1@.len() as int),
        path_ok(old(store), top, path),
        entry == entry_in(old(store), path.directory as int, path.leaf as int),
        entry.tail == 0,
        entry.sorted >= leaf_cap_of(edge.1@.len() as int, entry.ids.or_spec(Ids::holding_spec(edge.0))),
        leaf_for(hub_fences(old(store), top), edge.0, path_pos(old(store), top, path)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        !r ==> *final(store) == *old(store),
        r ==> hub_ok(final(store), top, count + 1, edge.1@.len() as int),
        r ==> hub_edges(final(store), top, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        r ==> hub_grown(final(store), &origin, (top, top)),
))]
fn put_evened<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: Entry,
    edge: (u32, &[u8]),
) -> bool {
    let (target, value) = edge;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        lemma_full_leaf(&before, (top, count, value@.len() as int), path, entry, entry.ids.or_spec(Ids::holding_spec(target)));
    }
    if !entry.ids.same(entry.holding(target)) {
        return false;
    }
    if path.leaf + 1 == path.leaves && target > nth(store, entry.leaf, entry.sorted - 1, entry.ids)
    {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count));
    let evened = even_out(store, scratch, (path, entry), target, value.len());
    let Some((p, mut e)) = evened else {
        return false;
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost even = *store;
        lemma_frame_grown(&even, &before, top);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count));
    put_in_tail(store, scratch, p, &mut e, edge);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_grown_twice(store, &even, &before, (top, top, top));
        lemma_grown_twice(store, &before, &origin, (top, top, top));
    }
    true
}

/// Makes room in the full directory of `path`: a small hub's nook moves to a page of its own, a
/// page splits; returns the hub's top and the path to the same leaf.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 3,
        old(scratch).ready(),
        hub_ok(old(store), top as int, count, width),
        path_ok(old(store), top as int, path),
        path.leaves == dir_max(path.directory as int),
        !in_extent(path.directory as int),
        level_of(word_of(old(store), top as int)) <= 1 || count_of(word_of(old(store), top as int)) < DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 3 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r.0 as int, count, width),
        !in_extent(r.0 as int),
        hub_leaves(final(store), r.0 as int) == hub_leaves(old(store), top as int),
        hub_edges(final(store), r.0 as int, width) == hub_edges(old(store), top as int, width),
        hub_fences(final(store), r.0 as int) == hub_fences(old(store), top as int),
        hub_grown(final(store), old(store), (r.0 as int, top as int)),
        path_ok(final(store), r.0 as int, r.1),
        path_pos(final(store), r.0 as int, r.1) == path_pos(old(store), top as int, path),
        r.1.leaves < dir_max(r.1.directory as int),
        entry_in(final(store), r.1.directory as int, r.1.leaf as int) == entry_in(old(store), path.directory as int, path.leaf as int),
        path_last(path) ==> path_last(r.1) && path_load(r.1) == path_load(path),
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
fn make_room<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    top: u64,
    path: Path,
) -> (u64, Path) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(old(store), top as int, count, width, path);
        lemma_directory(old(store), top as int, count, width, path_r(old(store), top as int, path));
    }
    if path.directory % PAGE == 0 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count), Ghost(width));
        let split = split_full(store, scratch, top, path);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_directory(store, split.0 as int, count, width, path_r(store, split.0 as int, split.1));
        }
        split
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(level_of(word_of(old(store), top as int)) == 0);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count), Ghost(width));
        promote(store, scratch, top, path)
    }
}

/// Makes room in the full directory page of `path` by splitting it, cutting its root first when
/// that is full too; returns the hub's top and the path to the same leaf.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 3,
        old(scratch).ready(),
        hub_ok(old(store), top as int, count, width),
        path_ok(old(store), top as int, path),
        path.leaves == DIRECTORY_MAX,
        level_of(word_of(old(store), top as int)) <= 1 || count_of(word_of(old(store), top as int)) < DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 3 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r.0 as int, count, width),
        hub_leaves(final(store), r.0 as int) == hub_leaves(old(store), top as int),
        hub_edges(final(store), r.0 as int, width) == hub_edges(old(store), top as int, width),
        hub_fences(final(store), r.0 as int) == hub_fences(old(store), top as int),
        hub_grown(final(store), old(store), (r.0 as int, top as int)),
        path_ok(final(store), r.0 as int, r.1),
        path_pos(final(store), r.0 as int, r.1) == path_pos(old(store), top as int, path),
        r.1.leaves < DIRECTORY_MAX,
        r.1.root is Some,
        entry_in(final(store), r.1.directory as int, r.1.leaf as int) == entry_in(old(store), path.directory as int, path.leaf as int),
        path_last(path) ==> path_last(r.1) && path_load(r.1) == path_load(path),
))]
fn split_full<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    top: u64,
    path: Path,
) -> (u64, Path) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost top0 = top as int;
        let ghost path0 = path;
    }
    let full = match path.root {
        Some((_, _, listed)) => listed == DIRECTORY_MAX,
        None => false,
    };
    let lifted = if full {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count), Ghost(width));
        split_root(store, scratch, top, path)
    } else {
        (top, path)
    };
    let path = lifted.1;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
        let ghost t = lifted.0 as int;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if !full {
            lemma_frame_grown(&mid, &before, t);
            lemma_path(&before, t, count, width, path);
            if path.root is Some {
                lemma_root(&before, t, count, width, path_u(path));
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count), Ghost(width));
    let split = split_directory(store, scratch, path);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_grown_twice(store, &mid, &before, (split.0 as int, t, top0));
        if path_last(path0) {
            let h = (DIRECTORY_MAX / 2) as int;
            let (t0, l0) = (path_tops(path0), path_listed(path0));
            if full {
                assert(path_tops(split.1) == t0 + 1 && path_listed(split.1) == DIRECTORY_MAX - h + 1);
                assert(l0 == DIRECTORY_MAX);
            } else {
                assert(path_tops(split.1) == t0 && path_listed(split.1) == l0 + 1);
            }
            assert(split.1.leaves == DIRECTORY_MAX - h && path0.leaves == DIRECTORY_MAX);
        }
    }
    split
}

/// Writes `edge` at the end of the tail of the leaf of `path` (whose entry is `entry`), merging
/// the tail first when it is full.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), top, count, edge.1@.len() as int),
        path_ok(old(store), top, path),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
        old(entry).sorted + old(entry).tail < leaf_cap_of(edge.1@.len() as int, old(entry).ids.or_spec(Ids::holding_spec(edge.0))),
        leaf_for(hub_fences(old(store), top), edge.0, path_pos(old(store), top, path)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count + 1, edge.1@.len() as int),
        hub_edges(final(store), top, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_grown(final(store), old(store), (top, top)),
))]
fn put_in_tail<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: &mut Entry,
    edge: (u32, &[u8]),
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        lemma_leaf(edge.1@.len() as int, 0, Ids::Short);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count), Ghost(path));
    respell(
        store,
        scratch,
        (path.directory, path.leaf),
        entry,
        (edge.1.len(), entry.holding(edge.0)),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost spelled = *store;
        lemma_frame_grown(&spelled, &before, top);
    }
    if entry.tail >= TAIL {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top), Ghost(count), Ghost(path));
        merge_tail(
            store,
            scratch,
            (path.directory, path.leaf),
            entry,
            edge.1.len(),
        );
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_frame_grown(&mid, &spelled, top);
        lemma_grown_twice(&mid, &spelled, &before, (top, top, top));
        lemma_path(&mid, top, count, edge.1@.len() as int, path);
        assert(leaf_ok(&mid, *entry, edge.1@.len() as int));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count));
    append_tail(store, scratch, path, entry, edge);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_frame_grown(store, &mid, top);
        lemma_grown_twice(store, &mid, &before, (top, top, top));
    }
}

/// Moves the upper half of the `n` entries of the directory at `pages.0` to the start of the
/// page at `pages.1`, both then at `level`; returns how many stay.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(scratch).ready(),
        page_ok(old(store), pages.0 as int),
        page_ok(old(store), pages.1 as int),
        pages.0 != pages.1,
        count_of(word_of(old(store), pages.0 as int)) == n,
        2 <= n <= DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r == n / 2,
        table(final(store), pages.0 as int) == table(old(store), pages.0 as int).take(r as int),
        table(final(store), pages.1 as int) == table(old(store), pages.0 as int).skip(r as int),
        level_of(word_of(final(store), pages.0 as int)) == level,
        level_of(word_of(final(store), pages.1 as int)) == level,
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !(pages.0 <= a < pages.0 + PAGE)
            && !(pages.1 <= a < pages.1 + PAGE) ==> final(store).owned()[a] == old(store).owned()[a],
))]
fn cut_directory<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    pages: (u64, u64),
    n: u32,
    level: u8,
) -> u32 {
    let (directory, moved_to) = pages;
    let half = n / 2;
    let moved = n - half;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_place(directory as int, n - 1);
        lemma_entry_place(moved_to as int, moved - 1);
        lemma_entry_place(directory as int, half as int);
        lemma_entry_place(moved_to as int, 0);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        entry_at(directory, half),
        entry_at(moved_to, 0),
        index(moved) * 12,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m1 = store.owned();
    }
    set_header(store, moved_to, moved, level);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m2 = store.owned();
    }
    set_header(store, directory, half, level);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_directory_cut(store, &before, (directory as int, moved_to as int), n as int, (m1, m2), level);
    }
    half
}

/// Makes a root listing the directory at `lower` with fence 0, then `upper`; returns its page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        page_ok(old(store), lower as int),
        entry_fits(*upper),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        fresh_page(final(store), old(store), r as int),
        table(final(store), r as int) == seq![listing(lower as int, 0), *upper],
        level_of(word_of(final(store), r as int)) == 1,
))]
fn make_root<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    lower: u64,
    upper: &Entry,
) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(lower as int, PAGE as int);
    }
    let first = Entry {
        fence: 0,
        leaf: lower,
        sorted: 0,
        tail: 0,
        ids: Ids::Short,
    };
    let root = start_page(store, scratch, 1, &first);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost listed = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(table(store, root as int).len() == count_of(word_of(store, root as int)));
    }
    insert_entry(store, scratch, (root, 1, 1), 1, upper);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fresh_written(store, &listed, &old(store), root as int);
        assert(table(store, root as int) =~= seq![first, *upper]);
    }
    root
}

/// Puts a level-2 top over the root of `path` when the hub has none; returns the hub's top and
/// the path to the same leaf.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        hub_ok(old(store), top as int, count, width),
        path_ok(old(store), top as int, path),
        path.root is Some,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r.0 as int, count, width),
        hub_leaves(final(store), r.0 as int) == hub_leaves(old(store), top as int),
        hub_edges(final(store), r.0 as int, width) == hub_edges(old(store), top as int, width),
        hub_fences(final(store), r.0 as int) == hub_fences(old(store), top as int),
        hub_grown(final(store), old(store), (r.0 as int, top as int)),
        level_of(word_of(final(store), r.0 as int)) == 2,
        level_of(word_of(old(store), top as int)) <= 1 || count_of(word_of(old(store), top as int)) < DIRECTORY_MAX
            ==> count_of(word_of(final(store), r.0 as int)) < DIRECTORY_MAX,
        path_ok(final(store), r.0 as int, r.1),
        path_pos(final(store), r.0 as int, r.1) == path_pos(old(store), top as int, path),
        r.1.upper is Some,
        r.1.root == path.root,
        r.1.directory == path.directory,
        r.1.leaves == path.leaves,
        r.1.leaf == path.leaf,
        entry_in(final(store), r.1.directory as int, r.1.leaf as int) == entry_in(old(store), path.directory as int, path.leaf as int),
        path_last(path) ==> path_last(r.1) && path_load(r.1) == path_load(path),
))]
fn lift_top<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    top: u64,
    path: Path,
) -> (u64, Path) {
    if path.upper.is_some() {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_frame_grown(store, store, top as int);
            lemma_tables(store, top as int, count, width);
        }
        return (top, path);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost hub = (top as int, count, width);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_pages(store, top as int, count, width);
        lemma_page_ok(store, top as int, count, width, 0);
        store.lemma_bounded(top as int, PAGE as int);
    }
    let first = Entry {
        fence: 0,
        leaf: top,
        sorted: 0,
        tail: 0,
        ids: Ids::Short,
    };
    let up = start_page(store, scratch, 2, &first);
    let under = Path {
        upper: Some((up, 0, 1)),
        ..path
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(lifted(store, old(store), hub, up as int));
        lemma_lifted(store, old(store), hub, up as int);
        lemma_lifted_path(store, old(store), hub, up as int, path, under);
    }
    (up, under)
}

/// Cuts the full root of `path` in half, the upper half moving to a new root listed after it in
/// the hub's top, which is put over the root first when there is none; returns the hub's top and
/// the path to the same leaf.
#[cfg_attr(verus_keep_ghost, verifier::rlimit(100))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 2,
        old(scratch).ready(),
        hub_ok(old(store), top as int, count, width),
        path_ok(old(store), top as int, path),
        path.root is Some,
        path.root.unwrap().2 == DIRECTORY_MAX,
        level_of(word_of(old(store), top as int)) <= 1 || count_of(word_of(old(store), top as int)) < DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 2 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r.0 as int, count, width),
        hub_leaves(final(store), r.0 as int) == hub_leaves(old(store), top as int),
        hub_edges(final(store), r.0 as int, width) == hub_edges(old(store), top as int, width),
        hub_fences(final(store), r.0 as int) == hub_fences(old(store), top as int),
        hub_grown(final(store), old(store), (r.0 as int, top as int)),
        level_of(word_of(final(store), r.0 as int)) == 2,
        path_ok(final(store), r.0 as int, r.1),
        path_pos(final(store), r.0 as int, r.1) == path_pos(old(store), top as int, path),
        r.1.root is Some,
        r.1.root.unwrap().2 < DIRECTORY_MAX,
        r.1.leaves == path.leaves,
        entry_in(final(store), r.1.directory as int, r.1.leaf as int) == entry_in(old(store), path.directory as int, path.leaf as int),
        path_last(path) ==> {
            &&& path_last(r.1)
            &&& path_tops(r.1) == path_tops(path) + 1
            &&& path_listed(r.1) == DIRECTORY_MAX - DIRECTORY_MAX / 2
        },
))]
fn split_root<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    top: u64,
    path: Path,
) -> (u64, Path) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost top0 = top as int;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(width));
    let raised = lift_top(store, scratch, top, path);
    let top = raised.0;
    let path = raised.1;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost lifted = *store;
        let ghost hub2 = (top as int, count, width);
        let ghost old_path = path;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(&lifted, top as int, count, width, path);
        lemma_upper(&lifted, top as int, count, width);
        lemma_tables(&lifted, top as int, count, width);
    }
    let Some((root, x, n)) = path.root else {
        return (top, path);
    };
    let Some((_, u, listed)) = path.upper else {
        return (top, path);
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_root(&lifted, top as int, count, width, u as int);
        lemma_pages(&lifted, top as int, count, width);
        assert(hub_pages(&lifted, top as int)[1 + u] == root as int);
        lemma_page_ok(&lifted, top as int, count, width, 1 + u as int);
        store.lemma_bounded(root as int, PAGE as int);
    }
    let m = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(m as int, PAGE as int);
        assert(fresh_page(store, &lifted, m as int));
        assert(lifted.owned().dom().contains(root as nat));
        assert(!lifted.owned().contains_key(m as nat));
        lemma_fresh_kept(store, &lifted, m as int, root as int);
        lemma_directory_kept(store, &lifted, root as int);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost taken = *store;
    }
    let half = cut_directory(store, scratch, (root, m), n, 1);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost cut = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_cut_top(&cut, &taken, &lifted, hub2, u as int, m as int);
        lemma_entry_place(m as int, 0);
    }
    let upper = Entry {
        fence: word(store, entry_at(m, 0)),
        leaf: m,
        sorted: 0,
        tail: 0,
        ids: Ids::Short,
    };
    insert_entry(store, scratch, (top, u + 1, listed), 2, &upper);
    let path = if x < half {
        Path {
            upper: Some((top, u, listed + 1)),
            root: Some((root, x, half)),
            directory: path.directory,
            leaves: path.leaves,
            leaf: path.leaf,
        }
    } else {
        Path {
            upper: Some((top, u + 1, listed + 1)),
            root: Some((m, x - half, n - half)),
            directory: path.directory,
            leaves: path.leaves,
            leaf: path.leaf,
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_root_cut_made(store, &cut, &taken, &lifted, hub2, u as int, m as int);
        lemma_root_cut(store, &lifted, hub2, u as int, m as int);
        lemma_cut_path(store, &lifted, hub2, m as int, old_path, path);
        lemma_grown_twice(store, &lifted, &before, (top as int, top as int, top0));
    }
    (top, path)
}

/// Splits the full directory of `path` in half, the upper half moving to a new directory listed
/// after it in the hub's root, which is made when there is none; returns the hub's top and the
/// path to the same leaf.
#[cfg_attr(verus_keep_ghost, verifier::rlimit(100))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 2 || (path.root is Some && old(store).spare() >= 1),
        old(scratch).ready(),
        hub_ok(old(store), top, count, width),
        path_ok(old(store), top, path),
        path.leaves == DIRECTORY_MAX,
        path.root is None || path.root.unwrap().2 < DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 2 >= old(store).spare(),
        path.root is Some ==> final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r.0 as int, count, width),
        hub_leaves(final(store), r.0 as int) == hub_leaves(old(store), top),
        hub_edges(final(store), r.0 as int, width) == hub_edges(old(store), top, width),
        hub_fences(final(store), r.0 as int) == hub_fences(old(store), top),
        hub_grown(final(store), old(store), (r.0 as int, top)),
        path_ok(final(store), r.0 as int, r.1),
        path_pos(final(store), r.0 as int, r.1) == path_pos(old(store), top, path),
        r.1.leaves < DIRECTORY_MAX,
        r.1.root is Some,
        entry_in(final(store), r.1.directory as int, r.1.leaf as int) == entry_in(old(store), path.directory as int, path.leaf as int),
        path_last(path) ==> {
            &&& path_last(r.1)
            &&& path_tops(r.1) == path_tops(path)
            &&& path_listed(r.1) == path_listed(path) + 1
            &&& r.1.leaves == DIRECTORY_MAX - DIRECTORY_MAX / 2
        },
))]
fn split_directory<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
) -> (u64, Path) {
    let directory = path.directory;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost hub = (top, count, width);
        let ghost d = directory as int;
        let ghost old_path = path;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(&before, top, count, width, path);
        lemma_directory(&before, top, count, width, path_r(&before, top, path));
        store.lemma_bounded(d, PAGE as int);
    }
    let moved_to = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(moved_to as int, PAGE as int);
        assert(fresh_page(store, &before, moved_to as int));
        assert(before.owned().dom().contains(d as nat));
        assert(!before.owned().contains_key(moved_to as nat));
        lemma_fresh_kept(store, &before, moved_to as int, d);
        lemma_directory_kept(store, &before, d);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost taken = *store;
    }
    let half = cut_directory(store, scratch, (directory, moved_to), path.leaves, 0);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost cut = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_cut_frame(&cut, &taken, &before, d, moved_to as int);
        assert(cut_off(&cut, &before, hub, path, moved_to as int));
        lemma_entry_place(moved_to as int, 0);
    }
    let upper = Entry {
        fence: word(store, entry_at(moved_to, 0)),
        leaf: moved_to,
        sorted: 0,
        tail: 0,
        ids: Ids::Short,
    };
    let (root, r, listed) = match path.root {
        None => {
            let root = make_root(store, scratch, directory, &upper);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_root_made(store, &cut, &before, hub, path, moved_to as int, root as int);
            }
            (root, 0, 2)
        }
        Some((root, r, listed)) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_cut_root(&cut, &before, hub, path, moved_to as int);
            }
            insert_entry(store, scratch, (root, r + 1, listed), 1, &upper);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_half_listed(store, &cut, &before, hub, path, moved_to as int);
            }
            (root, r, listed + 1)
        }
    };
    let path = if path.leaf < half {
        Path {
            upper: path.upper,
            root: Some((root, r, listed)),
            directory,
            leaves: half,
            leaf: path.leaf,
        }
    } else {
        Path {
            upper: path.upper,
            root: Some((root, r + 1, listed)),
            directory: moved_to,
            leaves: path.leaves - half,
            leaf: path.leaf - half,
        }
    };
    let top_page = match path.upper {
        Some((upper, _, _)) => upper,
        None => root,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let at = (path_r(&before, top, old_path), half as int);
        assert(table(store, root as int).len() == count_of(word_of(store, root as int)));
        lemma_split_done(store, &before, hub, at, (root as int, moved_to as int), old_path, path);
    }
    (top_page, path)
}

#[cfg(verus_keep_ghost)]
verus! {

/// `run` spells `n` targets that `ids` holds, in that width or a wider one.
pub(in crate::bucket) open spec fn laid(run: Targets<'_>, n: int, ids: Ids) -> bool {
    &&& run@.len() == n
    &&& run.spelled().len() == run.width_spec().off(n)
    &&& ids.holds_all(run@)
    &&& run.width_spec() == ids || run.width_spec() is Long
}

} // verus!

/// Adds a leaf holding the `sizes.0` edges whose targets and values are `run`, sorted and none below
/// any of the hub's, after the last leaf of the hub under `top`, to which `path` leads, splitting
/// the last directory first when it is full. Returns the hub's top and the path to the new leaf,
/// whose `path_load` is one more.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(w): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 4,
        old(scratch).ready(),
        0 <= w <= MAX_WIDTH,
        hub_ok(old(store), at.0 as int, count, w),
        !in_extent(at.0 as int),
        path_ok(old(store), at.0 as int, at.1),
        path_last(at.1),
        path_pos(old(store), at.0 as int, at.1) == hub_leaves(old(store), at.0 as int).len() - 1,
        path_load(at.1) < (DIRECTORY_MAX / 2) * (DIRECTORY_MAX / 2) * DIRECTORY_MAX,
        leaf_edges(old(store), hub_leaves(old(store), at.0 as int).last(), w).len() >= 1,
        1 <= sizes.0 <= leaf_cap_of(w, sizes.1),
        laid(run.0, sizes.0 as int, sizes.1),
        run.1@.len() == w * sizes.0,
        sorted(pairs(run.0@, run.1@, w)),
        forall|e: (u32, Seq<u8>)| #[trigger] hub_edges(old(store), at.0 as int, w).to_multiset().count(e) > 0
            ==> e.0 <= pairs(run.0@, run.1@, w)[0].0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 4 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r.0 as int, count + sizes.0, w),
        !in_extent(r.0 as int),
        hub_edges(final(store), r.0 as int, w).to_multiset()
            == hub_edges(old(store), at.0 as int, w).to_multiset().add(pairs(run.0@, run.1@, w).to_multiset()),
        hub_grown(final(store), old(store), (r.0 as int, at.0 as int)),
        path_ok(final(store), r.0 as int, r.1),
        path_last(r.1),
        path_pos(final(store), r.0 as int, r.1) == hub_leaves(final(store), r.0 as int).len() - 1,
        path_load(r.1) == path_load(at.1) + 1,
        leaf_edges(final(store), hub_leaves(final(store), r.0 as int).last(), w).len() >= 1,
))]
pub(super) fn extend_hub<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    at: (u64, Path),
    run: (Targets<'_>, &[u8]),
    sizes: (u32, Ids),
) -> (u64, Path) {
    let (mut top, mut path) = at;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost top0 = top as int;
        let ghost path0 = path;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top0, count, w, path);
        lemma_frame_grown(store, &before, top0);
        lemma_directory(store, top0, count, w, path_r(store, top0, path));
        if path.upper is Some {
            assert(path_tops(path) < DIRECTORY_MAX);
        }
    }
    if path.leaves == room(path.directory) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count), Ghost(w));
        let grown = make_room(store, scratch, top, path);
        top = grown.0;
        path = grown.1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost roomy = *store;
        let ghost t = top as int;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(hub_edges(store, t, w) == hub_edges(&before, top0, w));
        assert(hub_leaves(store, t) == hub_leaves(&before, top0));
        assert(path_pos(store, t, path) == hub_leaves(store, t).len() - 1);
        lemma_last_room(store, (t, count, w), path, pairs(run.0@, run.1@, w)[0].0);
        lemma_directory(store, t, count, w, path_r(store, t, path));
        assert(path.leaves < dir_max(path.directory as int));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count), Ghost(w));
    append_leaf(store, scratch, path, run, sizes);
    let next = Path {
        leaves: path.leaves + 1,
        leaf: path.leaf + 1,
        ..path
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_grown_twice(store, &roomy, &before, (t, t, top0));
    }
    (top, next)
}

/// Adds a leaf holding the `sizes.0` edges whose targets and values are `run`, sorted, after the
/// last leaf of the directory of `path`, past all of whose targets they are, with targets `sizes.1` wide.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>, Ghost(w): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        0 <= w <= MAX_WIDTH,
        hub_ok(old(store), top, count, w),
        path_ok(old(store), top, path),
        path.leaf + 1 == path.leaves < dir_max(path.directory as int),
        1 <= sizes.0 <= leaf_cap_of(w, sizes.1),
        laid(run.0, sizes.0 as int, sizes.1),
        run.1@.len() == w * sizes.0,
        sorted(pairs(run.0@, run.1@, w)),
        leaf_for(hub_fences(old(store), top), pairs(run.0@, run.1@, w)[0].0, path_pos(old(store), top, path)),
        hub_fences(old(store), top)[path_pos(old(store), top, path)] <= pairs(run.0@, run.1@, w)[0].0,
        forall|x: u32| #[trigger] hub_targets(old(store), top, w)[path_pos(old(store), top, path)].contains(x)
            ==> x <= pairs(run.0@, run.1@, w)[0].0,
        path_pos(old(store), top, path) + 1 < hub_fences(old(store), top).len()
            ==> pairs(run.0@, run.1@, w).last().0 <= hub_fences(old(store), top)[path_pos(old(store), top, path) + 1],
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count + sizes.0, w),
        hub_edges(final(store), top, w).to_multiset()
            == hub_edges(old(store), top, w).to_multiset().add(pairs(run.0@, run.1@, w).to_multiset()),
        hub_grown(final(store), old(store), (top, top)),
        path_pos(old(store), top, path) + 1 == hub_leaves(old(store), top).len()
            ==> leaf_edges(final(store), hub_leaves(final(store), top).last(), w).len() == sizes.0,
        hub_leaves(final(store), top).len() == hub_leaves(old(store), top).len() + 1,
        path_ok(final(store), top, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path }),
        path_pos(final(store), top, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path })
            == path_pos(old(store), top, path) + 1,
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no `u64::from(usize)`; a leaf holds at most 2016 edges"
)]
pub(super) fn append_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    run: (Targets<'_>, &[u8]),
    sizes: (u32, Ids),
) {
    let (n, ids) = sizes;
    let width = run.1.len() / n as usize;
    let last = n as usize - 1;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost es = pairs(run.0@, run.1@, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish(w, n as int);
        assert(w * n == n * w) by (nonlinear_arith);
        assert(width == w);
        assert(last * width == w * (n - 1)) by (nonlinear_arith)
            requires last == n - 1, width == w;
        lemma_leaf(w, n as int, ids);
    }
    let leaf = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m0 = *store;
        let ghost arrays = leaf_arrays(leaf, w, ids);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(leaf as int, PAGE as int);
        assert(w * n >= 0) by (nonlinear_arith) requires w >= 0, n >= 0;
    }
    first_leaf_run(store, scratch, (leaf, ids), run, (last, width));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run_edges(&mid, arrays, n as int, w, ids) == es);
        assert(fresh_page(&mid, &before, leaf as int)) by {
            assert forall|a: nat| #[trigger] before.owned().contains_key(a)
                implies mid.owned().contains_key(a) && mid.owned()[a] == before.owned()[a] by {
                assert(m0.owned().contains_key(a));
                assert(!(leaf <= a < leaf + PAGE));
            }
        }
        lemma_path(&before, top, count, w, path);
        lemma_directory(&before, top, count, w, path_r(&before, top, path));
        lemma_fresh_kept(&mid, &before, leaf as int, path.directory as int);
        lemma_directory_kept(&mid, &before, path.directory as int);
    }
    let entry = Entry {
        fence: run.0.key(0),
        leaf,
        sorted: n,
        tail: 0,
        ids,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(entry.fence == es[0].0);
        assert(entry == Entry { fence: es[0].0, leaf, sorted: es.len() as u32, tail: 0, ids });
    }
    insert_entry(
        store,
        scratch,
        (path.directory, path.leaves, path.leaves),
        0,
        &entry,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_appended(store, &mid, &before, (top, count, w), path, es, (leaf, ids));
    }
}

/// Writes the `at.0 + 1` edges whose targets and values are `run` to the start of the fresh leaf
/// page at `leaf.0`, with targets `leaf.1` wide and values of `at.1` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        at.1 <= MAX_WIDTH,
        leaf.0 % PAGE == 0,
        leaf.0 + PAGE < 0x1000_0000_0000,
        old(store).owns(leaf.0 as int, PAGE as int),
        at.0 + 1 <= leaf_cap_of(at.1 as int, leaf.1),
        laid(run.0, at.0 + 1, leaf.1),
        run.1@.len() == at.1 * (at.0 + 1),
    ensures
        final(store).wf(),
        final(scratch).ready(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !(leaf.0 <= a < leaf.0 + PAGE)
            ==> final(store).owned()[a] == old(store).owned()[a],
        run_edges(final(store), leaf_arrays(leaf.0, at.1 as int, leaf.1), at.0 + 1, at.1 as int, leaf.1)
            == pairs(run.0@, run.1@, at.1 as int),
))]
fn first_leaf_run<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    leaf: (u64, Ids),
    run: (Targets<'_>, &[u8]),
    at: (usize, usize),
) {
    let (words, spelled) = run.0.parts();
    if spelled.same(leaf.1) {
        lay_first(store, leaf, (words, run.1), at);
        return;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(at.1 as int, at.0 + 1, leaf.1);
    }
    let (half, _) = scratch.one.split_at_mut((at.0 + 1) * 2);
    ids::narrow(words, half);
    lay_first(store, leaf, (half, run.1), at);
}

/// [`first_leaf_run`], with the targets spelled as wide as the leaf keeps them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        at.1 <= MAX_WIDTH,
        leaf.0 % PAGE == 0,
        leaf.0 + PAGE < 0x1000_0000_0000,
        old(store).owns(leaf.0 as int, PAGE as int),
        at.0 + 1 <= leaf_cap_of(at.1 as int, leaf.1),
        run.0@.len() == leaf.1.off(at.0 + 1),
        run.1@.len() == at.1 * (at.0 + 1),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !(leaf.0 <= a < leaf.0 + PAGE)
            ==> final(store).owned()[a] == old(store).owned()[a],
        run_edges(final(store), leaf_arrays(leaf.0, at.1 as int, leaf.1), at.0 + 1, at.1 as int, leaf.1)
            == pairs(leaf.1.all(run.0@), run.1@, at.1 as int),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no `u32::try_from(usize)`; a leaf holds at most 2016 edges"
)]
fn lay_first<M: Memory>(
    store: &mut Store<M>,
    leaf: (u64, Ids),
    run: (&[u8], &[u8]),
    at: (usize, usize),
) {
    let ((page, ids), (last, width)) = (leaf, at);
    let words = Targets::new(run.0, ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        let (w, n) = (width as int, last + 1);
        let ts = ids.all(run.0@);
        lemma_leaf(w, n, ids);
        ids.lemma_held(run.0@);
        ids.lemma_part(run.0@, 0, n - 1);
        lemma_pairs_last(ts, run.1@, w, n);
        assert(last * width == w * (n - 1) && w * n >= 0 && 0 <= w * (n - 1) <= w * n) by (nonlinear_arith)
            requires n == last + 1, w == width, w >= 0, n >= 1;
        assert(run.1@.subrange(0, w * (n - 1)) =~= window(run.1@, 0, w * (n - 1)));
        assert(last * width + width == w * n && width * last == last * width) by (nonlinear_arith)
            requires n == last + 1, w == width;
        assert(window(run.1@, (last * width) as int, w).len() == w);
        assert(window(run.1@, 0, (last * width) as int).len() == width * last);
        assert(window(run.1@, (last * width) as int, w) == window(run.1@, w * (n - 1), w));
    }
    run::lay(
        store,
        ((page, values_of(leaf, width)), ids),
        (
            words.part(0, last).parts().0,
            le::slice(run.1, 0, last * width),
        ),
        (last as u32, last as u32),
        (words.key(last), le::slice(run.1, last * width, width)),
    );
}

/// Copies the edges of the leaf of `entry` from `half` on to the start of a new page, with targets
/// `to.1` wide; returns the page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        leaf_ok(old(store), *entry, to.0 as int),
        half < entry.sorted,
        entry.sorted - half <= leaf_cap_of(to.0 as int, to.1),
        to.1 == entry.ids || to.1 is Long,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r % PAGE == 0,
        r + PAGE < 0x1000_0000_0000,
        fresh_page(final(store), old(store), r as int),
        run_of(final(store), r as int, entry.sorted - half, to.1) == run_of(old(store), entry.leaf as int, entry.sorted as int, entry.ids).skip(half as int),
        bytes_of(final(store).owned(), leaf_arrays(r, to.0 as int, to.1).1 as nat, (to.0 * (entry.sorted - half)) as nat)
            == bytes_of(old(store).owned(), (leaf_arrays(entry.leaf, to.0 as int, entry.ids).1 + to.0 * half) as nat, (to.0 * (entry.sorted - half)) as nat),
))]
fn move_upper<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    entry: &Entry,
    half: u32,
    to: (usize, Ids),
) -> u64 {
    let width = to.0;
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width as int;
        let ids = entry.ids;
        let m = entry.sorted - half;
        lemma_leaf(w, entry.sorted as int, ids);
        lemma_leaf(w, m, to.1);
        let (l, r) = (run_of(store, entry.leaf + ids.off(half as int), m, ids), run_of(store, entry.leaf as int, entry.sorted as int, ids).skip(half as int));
        assert forall|k: int| 0 <= k < m implies l[k] == r[k] by {
            lemma_nth_on(store.owned(), entry.leaf as int, half as int, k, ids);
        }
        assert(l =~= r);
        assert(w * (entry.sorted - half) + w * half == w * entry.sorted && 0 <= w * half) by (nonlinear_arith)
            requires 0 <= half <= entry.sorted, 0 <= w;
        assert forall|a: nat| entry.leaf + ids.off(half as int) <= a < entry.leaf + ids.off(half as int) + ids.off(m)
            implies #[trigger] store.owned().dom().contains(a) by {}
        assert forall|a: nat| leaf_arrays(entry.leaf, w, ids).1 + w * half <= a < leaf_arrays(entry.leaf, w, ids).1 + w * half + w * (entry.sorted - half)
            implies #[trigger] store.owned().dom().contains(a) by {}
    }
    copy_run(
        store,
        scratch,
        (
            (entry.at(half), value_at(entry.run(), half, width)),
            (entry.ids, to.1),
        ),
        entry.sorted - half,
        width,
    )
}

/// Makes a hub of one leaf holding the `n` sorted edges whose targets, as wide as `run.1`, are
/// at `run.0.0` and values at `run.0.1`; returns its directory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 2,
        old(scratch).ready(),
        width <= MAX_WIDTH,
        n <= leaf_cap_of(width as int, run.1),
        old(store).owns(run.0.0 as int, run.1.off(n as int)),
        old(store).owns(run.0.1 as int, width * n),
        sorted(run_edges(old(store), run.0, n as int, width as int, run.1)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 2 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r as int, n as int, width as int),
        hub_edges(final(store), r as int, width as int) == run_edges(old(store), run.0, n as int, width as int, run.1),
        level_of(word_of(final(store), r as int)) == 0,
        hub_leaves(final(store), r as int).len() == 1,
        hub_leaves(final(store), r as int)[0].sorted == n,
        hub_leaves(final(store), r as int)[0].ids == run.1,
        hub_leaves(final(store), r as int)[0].tail == 0,
        r % PAGE == BODY,
        forall|a: nat| in_pages(hub_pages(final(store), r as int), a as int)
            ==> !#[trigger] old(store).owned().contains_key(a),
        forall|a: nat| #[trigger] old(store).owned().contains_key(a)
            ==> final(store).owned().contains_key(a) && final(store).owned()[a] == old(store).owned()[a],
        forall|a: nat| #[trigger] final(store).owned().contains_key(a) && !old(store).owned().contains_key(a)
            ==> in_pages(hub_pages(final(store), r as int), a as int),
))]
pub(super) fn new_hub<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    run: ((u64, u64), Ids),
    n: u32,
    width: usize,
) -> u64 {
    let (from, ids) = run;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
    }
    let leaf = copy_run(store, scratch, (from, (ids, ids)), n, width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost copied = *store;
    }
    let directory = list_leaf(store, scratch, (leaf, ids), n);
    #[cfg(verus_keep_ghost)]
    proof! {
        let nw = (n as int, width as int);
        let arrays = leaf_arrays(leaf, width as int, ids);
        assert(run_of(&before, from.0 as int, n as int, ids).skip(0) =~= run_of(&before, from.0 as int, n as int, ids));
        assert(width as int * 0 == 0);
        assert((from.1 + width as int * 0) as nat == from.1 as nat);
        lemma_moved_run(&copied, &before, (from, arrays), (0, n as int), width as int, (ids, ids));
        assert(run_edges(&before, from, n as int, width as int, ids).skip(0) =~= run_edges(&before, from, n as int, width as int, ids));
        lemma_hub_made(store, &copied, &before, run_edges(&before, from, n as int, width as int, ids), nw, (leaf, ids));
    }
    directory
}

/// Makes a hub of one leaf holding the `sizes.0` edges whose targets and values are `run`,
/// sorted, with targets `sizes.1` wide; returns its directory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 2,
        old(scratch).ready(),
        width <= MAX_WIDTH,
        1 <= sizes.0 <= leaf_cap_of(width as int, sizes.1),
        laid(run.0, sizes.0 as int, sizes.1),
        run.1@.len() == width * sizes.0,
        sorted(pairs(run.0@, run.1@, width as int)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 2 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r as int, sizes.0 as int, width as int),
        hub_edges(final(store), r as int, width as int) == pairs(run.0@, run.1@, width as int),
        level_of(word_of(final(store), r as int)) == 0,
        hub_leaves(final(store), r as int).len() == 1,
        !in_extent(r as int),
        forall|a: nat| in_pages(hub_pages(final(store), r as int), a as int)
            ==> !#[trigger] old(store).owned().contains_key(a),
        forall|a: nat| #[trigger] old(store).owned().contains_key(a)
            ==> final(store).owned().contains_key(a) && final(store).owned()[a] == old(store).owned()[a],
        forall|a: nat| #[trigger] final(store).owned().contains_key(a) && !old(store).owned().contains_key(a)
            ==> in_pages(hub_pages(final(store), r as int), a as int),
))]
pub(super) fn start_hub<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    run: (Targets<'_>, &[u8]),
    sizes: (u32, Ids),
    width: usize,
) -> u64 {
    let (n, ids) = sizes;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
    }
    let leaf = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m0 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(leaf as int, PAGE as int);
        lemma_leaf(w, n as int, ids);
    }
    first_leaf_run(store, scratch, (leaf, ids), run, (index(n - 1), width));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost copied = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(fresh_page(&copied, &before, leaf as int)) by {
            assert forall|a: nat| #[trigger] before.owned().contains_key(a)
                implies copied.owned().contains_key(a) && copied.owned()[a] == before.owned()[a] by {
                assert(m0.owned().contains_key(a));
                assert(!(leaf <= a < leaf + PAGE));
            }
        }
    }
    let directory = list_leaf(store, scratch, (leaf, ids), n);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_hub_made(store, &copied, &before, pairs(run.0@, run.1@, w), (n as int, w), (leaf, ids));
        assert(directory % PAGE == BODY) by (nonlinear_arith)
            requires directory == leaf + BODY, leaf % PAGE == 0;
        lemma_not_extent(directory as int);
    }
    directory
}

/// Lists the leaf page at `run.0`, holding `n` edges sorted, with targets as wide as `run.1`, as
/// the only leaf of a small hub, whose directory is the nook at the end of the page; returns the
/// directory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(scratch).ready(),
        run.0 % PAGE == 0,
        run.0 + PAGE < 0x1000_0000_0000,
        old(store).owns(run.0 as int, PAGE as int),
        n <= u16::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r == run.0 + BODY,
        only_page(final(store), old(store), r as int),
        table(final(store), r as int) == seq![Entry { fence: nth_of(old(store), run.0 as int, 0, run.1), leaf: run.0, sorted: n, tail: 0, ids: run.1 }],
        level_of(word_of(final(store), r as int)) == 0,
))]
fn list_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    run: (u64, Ids),
    n: u32,
) -> u64 {
    let (leaf, ids) = run;
    let fence = nth(store, leaf, 0, ids);
    let directory = leaf + BODY;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost d = directory as int;
        assert(d % PAGE as int == BODY) by (nonlinear_arith)
            requires leaf % 4096 == 0, d == leaf + 4032;
        assert forall|a: nat| d <= a < d + (PAGE - BODY) implies #[trigger] store.owned().dom().contains(a) by {}
        assert(nook_ok(store, d));
    }
    set_header(store, directory, 0, 0);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost headed = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_header_only(store, &before, d, header_word(0, 0));
        assert(table(store, d) =~= Seq::<Entry>::empty());
        assert(nook_ok(store, d));
        assert(leaf / PAGE <= u32::MAX) by (nonlinear_arith)
            requires leaf + 4096 < 0x1000_0000_0000;
    }
    let entry = Entry {
        fence,
        leaf,
        sorted: n,
        tail: 0,
        ids,
    };
    insert_entry(store, scratch, (directory, 0, 0), 0, &entry);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_only_twice(store, &headed, &before, d);
        assert(table(store, d) =~= seq![entry]);
    }
    directory
}

/// Copies the `n` edges whose targets, `run.1.0` wide, are at `run.0.0` and values at `run.0.1` to
/// the start of a new page, `run.1.1` wide there; returns the page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        width <= MAX_WIDTH,
        n <= leaf_cap_of(width as int, run.1.1),
        run.1.0 == run.1.1 || run.1.1 is Long,
        old(store).owns(run.0.0 as int, run.1.0.off(n as int)),
        old(store).owns(run.0.1 as int, width * n),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r % PAGE == 0,
        r + PAGE < 0x1000_0000_0000,
        fresh_page(final(store), old(store), r as int),
        run_of(final(store), r as int, n as int, run.1.1) == run_of(old(store), run.0.0 as int, n as int, run.1.0),
        bytes_of(final(store).owned(), leaf_arrays(r, width as int, run.1.1).1 as nat, (width * n) as nat)
            == bytes_of(old(store).owned(), run.0.1 as nat, (width * n) as nat),
))]
fn copy_run<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    run: ((u64, u64), (Ids, Ids)),
    n: u32,
    width: usize,
) -> u64 {
    let (from, ids) = run;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(w, n as int, ids.1);
        lemma_run_bytes(before.owned(), from.0 as int, n as int, ids.0);
    }
    let leaf = store.take(Class::page());
    let len = index(n);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m0 = *store;
        let ghost a2 = leaf_arrays(leaf, w, ids.1);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(leaf as int, PAGE as int);
        assert(len * width == w * n && 0 <= w * n) by (nonlinear_arith)
            requires len == n, w == width, 0 <= n, 0 <= w;
        lemma_owns_grown(store, &before, from.0 as int, ids.0.off(n as int));
        assert(bytes_of(store.owned(), from.0 as nat, ids.0.off(n as int) as nat) =~= bytes_of(before.owned(), from.0 as nat, ids.0.off(n as int) as nat));
        if w > 0 {
            lemma_owns_grown(store, &before, from.1 as int, w * n);
        }
        assert(store.owns(leaf as int, ids.1.off(n as int)));
    }
    match ids {
        (Ids::Short, Ids::Long) => {
            let (words, _) = scratch.one.split_at_mut(len * 4);
            let (_, half) = words.split_at_mut(len * 2);
            store.read(from.0, half);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost short = half@;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(words@.skip(words@.len() as int / 2) =~= short);
            }
            ids::widen(words);
            store.write(leaf, words);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_inside(m0.owned(), leaf as int, words@, 0, words@.len() as int);
                assert(words@.subrange(0, words@.len() as int) =~= words@);
            }
        }
        _ => {
            shift(
                store,
                scratch.one.as_mut_slice(),
                from.0,
                leaf,
                ids.0.span(len),
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                let moved = bytes_of(m0.owned(), from.0 as nat, ids.0.off(n as int) as nat);
                lemma_inside(m0.owned(), leaf as int, moved, 0, moved.len() as int);
                assert(moved.subrange(0, moved.len() as int) =~= moved);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m1 = *store;
        let ghost words = bytes_of(m1.owned(), leaf as nat, ids.1.off(n as int) as nat);
    }
    if width > 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(store.owns(a2.1 as int, w * n));
        }
        shift(
            store,
            scratch.one.as_mut_slice(),
            from.1,
            values_of((leaf, ids.1), width),
            len * width,
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_bytes(before.owned(), from.0 as int, n as int, ids.0);
        assert(ids.1.all(words) =~= run_of(&before, from.0 as int, n as int, ids.0));
        lemma_copied(store, &m1, &m0, &before, (from.0 as int, from.1 as int), leaf, (n as int, w), ids, words);
    }
    leaf
}

/// Splits the merged leaf of `path` (whose entry is `entry`) in half, the upper half moving to a
/// new leaf listed after it with targets `to.1` wide (and, when that is wider than the leaf's, half
/// a leaf of them); `entry` becomes the lower half's, and the upper half's is returned.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        hub_ok(old(store), top, count, to.0 as int),
        path_ok(old(store), top, path),
        path.leaves < dir_max(path.directory as int),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
        old(entry).tail == 0,
        old(entry).sorted >= 2,
        to.1 == old(entry).ids || to.1 is Long && old(entry).sorted >= leaf_cap_of(to.0 as int, to.1),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count, to.0 as int),
        hub_edges(final(store), top, to.0 as int).to_multiset() == hub_edges(old(store), top, to.0 as int).to_multiset(),
        hub_grown(final(store), old(store), (top, top)),
        hub_fences(final(store), top) == hub_fences(old(store), top).insert(path_pos(old(store), top, path) + 1, r.fence),
        *final(entry) == entry_in(final(store), path.directory as int, path.leaf as int),
        r == entry_in(final(store), path.directory as int, path.leaf + 1),
        final(entry).fence == old(entry).fence,
        final(entry).tail == 0 && r.tail == 0,
        final(entry).sorted + r.sorted == old(entry).sorted,
        final(entry).ids == old(entry).ids,
        r.ids == to.1,
        old(entry).ids.holds(r.fence),
        final(entry).sorted < leaf_cap_of(to.0 as int, old(entry).ids),
        r.sorted < leaf_cap_of(to.0 as int, to.1),
        path_ok(final(store), top, Path { leaves: (path.leaves + 1) as u32, ..path }),
        path_pos(final(store), top, Path { leaves: (path.leaves + 1) as u32, ..path }) == path_pos(old(store), top, path),
        path_ok(final(store), top, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path }),
        path_pos(final(store), top, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path })
            == path_pos(old(store), top, path) + 1,
))]
fn split_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    entry: &mut Entry,
    to: (usize, Ids),
) -> Entry {
    let (width, ids) = to;
    let (directory, i, leaves) = (path.directory, path.leaf, path.leaves);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost e0 = *entry;
        let ghost w = width as int;
        let ghost n = e0.sorted as int;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path(store, top, count, w, path);
        lemma_leaf(w, 0, ids);
        lemma_leaf(w, 0, e0.ids);
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(BODY as int, ids.size() + w, 36);
        assert(BODY as int / 36 == 112) by (compute);
        lemma_leaf(w, n, e0.ids);
        assert(leaf_ok(store, e0, w));
    }
    let half = match (entry.ids, ids) {
        (Ids::Short, Ids::Long) => entry.sorted - leaf_cap(ids, width) / 2,
        _ => entry.sorted / 2,
    };
    let moved = entry.sorted - half;
    let leaf = move_upper(store, scratch, entry, half, to);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
        assert(run_of(&mid, leaf as int, moved as int, ids)[0] == run_of(&before, e0.leaf as int, n, e0.ids)[half as int]);
        e0.ids.lemma_spelled();
    }
    let new = Entry {
        fence: nth(store, leaf, 0, ids),
        leaf,
        sorted: moved,
        tail: 0,
        ids,
    };
    entry.sorted = half;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_in_fits(&before, directory as int, i as int);
        lemma_directory(&before, top, count, w, path_r(&before, top, path));
        lemma_fresh_kept(&mid, &before, leaf as int, directory as int);
        assert(*entry == (Entry { sorted: half, ..e0 }));
        lemma_entry_place(directory as int, i as int);
    }
    entry.write(store, directory, i);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost rewritten = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_rewritten(&rewritten, &mid, &before, (top, count, w), path, (*entry, leaf as int));
        assert(new.leaf % PAGE == 0 && new.leaf / PAGE <= u32::MAX);
    }
    insert_entry(store, scratch, (directory, i + 1, leaves), 0, &new);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf_split(store, &rewritten, &mid, &before, (top, count, w), path, (half as int, (leaf, ids)));
        lemma_inserted_shape(store, &before, (top, count, w), path, halves(&mid, e0, (half as int, (leaf, ids))));
        lemma_inserted_paths(store, &before, (top, count, w), path, halves(&mid, e0, (half as int, (leaf, ids))));
        lemma_split_pages(store, &rewritten, &mid, &before, (top, count, w), path, (half as int, (leaf, ids)));
        let t = table(store, directory as int);
        assert(t[i as int] == *entry && t[i + 1] == new);
    }
    new
}
