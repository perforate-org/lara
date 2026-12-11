//! Growing a hub: inserting an edge, and the room it may take first, a leaf's tail merged,
//! then its directory split, then a leaf appended or split.

use super::join::even::even_out;
#[cfg(verus_keep_ghost)]
use super::join::even::*;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{
    BODY, DIRECTORY_MAX, ENTRY, Entry, NOOK_MAX, PAGE, Path, TAIL, append_tail, entry_at, index,
    leaf_cap, merge_tail, set_header, shift, value_at, values_of, word,
};
use crate::bucket::Scratch;
use crate::bucket::run;
#[cfg(verus_keep_ghost)]
use crate::bucket::run::run_edges;
#[cfg(verus_keep_ghost)]
use crate::bucket::{lemma_one_pair, lemma_pairs_last, pairs, sorted};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Class, Store};

/// Lists `entry` as entry `k` of the directory at `directory`, which lists `n` (`place` is the
/// three): the entries from `k` on move one up, and the header counts one more, at `level`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_page_ok(old(store), place.0 as int),
        count_of(word_of(old(store), place.0 as int)) == place.2,
        place.1 <= place.2 < dir_max(place.0 as int),
        entry_fits(*entry),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        only_page(final(store), old(store), place.0 as int),
        table(final(store), place.0 as int) == table(old(store), place.0 as int).insert(place.1 as int, *entry),
        level_of(word_of(final(store), place.0 as int)) == level,
))]
fn insert_entry<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    place: (u64, u32, u32),
    level: u8,
    entry: &Entry,
) {
    let (directory, k, n) = place;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost d = directory as int;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_place(d, n as int);
        lemma_entry_place(d, k as int);
        assert(store.owns(entry_spec(d, k as int), ENTRY * (n - k) + ENTRY));
    }
    let after = entry_at(directory, k);
    shift(
        store,
        scratch.one.as_mut_slice(),
        after,
        after + ENTRY,
        index(n - k) * 12,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m1 = store.owned();
    }
    entry.write(store, directory, k);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m2 = store.owned();
    }
    set_header(store, directory, n + 1, level);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_inserted(store, &before, d, (k as int, n as int), *entry, (m1, m2), header_word((n + 1) as u32, level));
    }
}

/// Inserts `edge` into the hub under `top`, making room first when the leaf it goes to is full
/// ([`insert_in_full`]). Returns the hub's top.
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
        hub_ok(final(store), r as int, count + 1, edge.1@.len() as int),
        hub_edges(final(store), r as int, edge.1@.len() as int).to_multiset()
            == hub_edges(old(store), top as int, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        hub_grown(final(store), old(store), (r as int, top as int)),
))]
pub(super) fn insert_in_hub<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    top: u64,
    edge: (u32, &[u8]),
) -> u64 {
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
    }
    let mut entry = Entry::read(store, path.directory, path.leaf);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(leaf_ok(store, entry, w));
    }
    if entry.len() >= leaf_cap(width) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(hub_ok(store, top as int, count, w));
            assert(path_ok(store, top as int, path));
            assert(entry == entry_in(store, path.directory as int, path.leaf as int));
            assert(entry.sorted + entry.tail >= leaf_cap_of(w));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(count));
        let grown = insert_in_full(store, scratch, (top, path), entry, edge);
        return grown;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t = top as int;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count));
    put_in_tail(store, scratch, path, &mut entry, edge);
    top
}

/// Inserts `edge` into the hub under `hub.0`, whose leaf at `hub.1` (with entry `entry`) it goes
/// to is full: the tail is merged, then the directory split if that is full, then a leaf of just
/// the edge appended when the leaf is the last and the edge past it, or else the leaf split.
/// Returns the hub's top.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 4,
        old(scratch).ready(),
        hub_ok(old(store), hub.0 as int, count, edge.1@.len() as int),
        level_of(word_of(old(store), hub.0 as int)) <= 1 || count_of(word_of(old(store), hub.0 as int)) < DIRECTORY_MAX,
        path_ok(old(store), hub.0 as int, hub.1),
        leaf_for(hub_fences(old(store), hub.0 as int), edge.0, path_pos(old(store), hub.0 as int, hub.1)),
        entry == entry_in(old(store), hub.1.directory as int, hub.1.leaf as int),
        entry.sorted + entry.tail >= leaf_cap_of(edge.1@.len() as int),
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
        lemma_full_leaf(store, (t, count, w), path, entry);
        lemma_directory(store, t, count, w, path_r(store, t, path));
        assert(path.leaves < dir_max(path.directory as int));
    }
    let last = word(store, entry.leaf + u64::from(entry.sorted - 1) * 4);
    if path.leaf + 1 == path.leaves && target > last {
        let bytes = le::u32_to(target);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_one_pair(target, value@, w);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(count), Ghost(w));
        append_leaf(store, scratch, path, (bytes.as_slice(), value), 1);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            let was = hub_edges(&roomy, t, w).to_multiset();
            assert(was.add(vstd::multiset::Multiset::singleton((target, value@))) =~= was.insert((target, value@)));
            lemma_grown_twice(store, &roomy, &before, (t, t, top0));
        }
        return top;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(t), Ghost(count));
    let upper = split_leaf(store, scratch, path, &mut entry, width);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_grown_twice(store, &roomy, &before, (t, t, top0));
        lemma_split_for(hub_fences(&roomy, t), target, pos, upper.fence);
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
        entry.sorted >= leaf_cap_of(edge.1@.len() as int),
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
        lemma_full_leaf(&before, (top, count, value@.len() as int), path, entry);
    }
    if path.leaf + 1 == path.leaves
        && target > word(store, entry.leaf + u64::from(entry.sorted - 1) * 4)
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

/// How many entries the directory at `directory` has room for: a page's worth, or a nook's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r as int == dir_max(directory as int),
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
const fn room(directory: u64) -> u32 {
    if directory % PAGE == 0 {
        DIRECTORY_MAX
    } else {
        NOOK_MAX
    }
}

/// Moves the full directory of a small hub, in the nook at `top`, to a page of its own; returns
/// the page, now the hub's top, and the path to the same leaf.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        hub_ok(old(store), top as int, count, width),
        top % PAGE != 0,
        path_ok(old(store), top as int, path),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r.0 as int, count, width),
        r.0 % PAGE == 0,
        hub_leaves(final(store), r.0 as int) == hub_leaves(old(store), top as int),
        hub_edges(final(store), r.0 as int, width) == hub_edges(old(store), top as int, width),
        hub_fences(final(store), r.0 as int) == hub_fences(old(store), top as int),
        hub_grown(final(store), old(store), (r.0 as int, top as int)),
        r.1 == (Path { directory: r.0, ..path }),
        path_ok(final(store), r.0 as int, r.1),
        path_pos(final(store), r.0 as int, r.1) == path_pos(old(store), top as int, path),
        entry_in(final(store), r.1.directory as int, r.1.leaf as int) == entry_in(old(store), path.directory as int, path.leaf as int),
))]
fn promote<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    top: u64,
    path: Path,
) -> (u64, Path) {
    let n = path.leaves;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost t = top as int;
        let ghost hub = (t, count, width);
        lemma_tables(store, t, count, width);
        lemma_directory(store, t, count, width, 0);
        lemma_entry_in_fits(store, t, 0);
        assert(path.directory == top);
    }
    let first = Entry::read(store, top, 0);
    let page = start_page(store, scratch, 0, &first);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost started = *store;
        lemma_fresh_kept(store, &before, page as int, t);
        lemma_directory_kept(store, &before, t);
        assert(table(store, page as int) =~= table(&before, t).take(1));
    }
    let mut k = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.id() == before.id(),
            store.spare() == started.spare(),
            records_kept(store, &before),
            scratch.ready(),
            1 <= k <= n,
            t == top as int,
            n == count_of(word_of(&before, t)),
            n <= NOOK_MAX,
            t % PAGE as int == BODY,
            forall|l: int| 0 <= l < n ==> {
                &&& before.owns(#[trigger] entry_spec(t, l), ENTRY as int)
                &&& entry_spec(t, l) + ENTRY <= u64::MAX
            },
            fresh_page(store, &before, page as int),
            directory_ok(store, t),
            table(store, t) == table(&before, t),
            table(store, page as int) == table(&before, t).take(k as int),
            level_of(word_of(store, page as int)) == 0,
        decreases n - k,
    ))]
    while k < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: nat| entry_spec(t, k as int) <= a < entry_spec(t, k as int) + ENTRY
                implies #[trigger] store.owned().dom().contains(a) by {
                assert(before.owned().dom().contains(a));
                assert(before.owned().contains_key(a));
            }
            lemma_entry_in_fits(store, t, k as int);
            assert(table(&before, t).len() == n);
            assert(table(store, t).len() == n);
            assert(table(store, t)[k as int] == entry_in(store, t, k as int));
        }
        let e = Entry::read(store, top, k);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(table(store, page as int).len() == k);
        }
        insert_entry(store, scratch, (page, k, k), 0, &e);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_fresh_written(store, &prev, &before, page as int);
            lemma_other_page(store, &prev, page as int, t);
            lemma_directory_kept(store, &prev, t);
            assert(table(store, page as int) =~= table(&before, t).take(k + 1));
        }
        k += 1;
    }
    let promoted = Path {
        directory: page,
        ..path
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(table(store, page as int) =~= table(&before, t));
        lemma_promoted(store, &before, hub, page as int);
        lemma_tables(store, page as int, count, width);
        assert(table(store, page as int)[path.leaf as int] == entry_in(store, page as int, path.leaf as int));
        assert(table(&before, t)[path.leaf as int] == entry_in(&before, t, path.leaf as int));
    }
    (page, promoted)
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
        old(entry).sorted + old(entry).tail < leaf_cap_of(edge.1@.len() as int),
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
    }
    if entry.tail == TAIL {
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
        lemma_frame_grown(&mid, &before, top);
        lemma_path(&mid, top, count, edge.1@.len() as int, path);
        assert(leaf_ok(&mid, *entry, edge.1@.len() as int));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(top), Ghost(count));
    append_tail(store, path, entry, edge);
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

/// Makes a page at `level` listing `first` alone; returns the page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        entry_fits(*first),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        fresh_page(final(store), old(store), r as int),
        table(final(store), r as int) == seq![*first],
        level_of(word_of(final(store), r as int)) == level,
))]
fn start_page<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    level: u8,
    first: &Entry,
) -> u64 {
    let page = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(page as int, PAGE as int);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    set_header(store, page, 0, level);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_header_only(store, &mid, page as int, header_word(0, level));
        assert(table(store, page as int) =~= Seq::<Entry>::empty());
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost headed = *store;
    }
    insert_entry(store, scratch, (page, 0, 0), level, first);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_only_twice(store, &headed, &mid, page as int);
        lemma_fresh_written(store, &mid, &old(store), page as int);
        assert(table(store, page as int) =~= seq![*first]);
    }
    page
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

/// Adds a leaf holding the `n` edges whose targets and values are `run`, sorted and none below
/// any of the hub's, after the last leaf of the hub under `top`, to which `path` leads, splitting
/// the last directory first when it is full. Returns the hub's top and the path to the new leaf,
/// whose `path_load` is one more.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(w): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 4,
        old(scratch).ready(),
        0 <= w <= MAX_WIDTH,
        hub_ok(old(store), at.0 as int, count, w),
        path_ok(old(store), at.0 as int, at.1),
        path_last(at.1),
        path_pos(old(store), at.0 as int, at.1) == hub_leaves(old(store), at.0 as int).len() - 1,
        path_load(at.1) < (DIRECTORY_MAX / 2) * (DIRECTORY_MAX / 2) * DIRECTORY_MAX,
        leaf_edges(old(store), hub_leaves(old(store), at.0 as int).last(), w).len() >= 1,
        1 <= n <= leaf_cap_of(w),
        run.0@.len() == 4 * n,
        run.1@.len() == w * n,
        sorted(pairs(run.0@, run.1@, w)),
        forall|e: (u32, Seq<u8>)| #[trigger] hub_edges(old(store), at.0 as int, w).to_multiset().count(e) > 0
            ==> e.0 <= pairs(run.0@, run.1@, w)[0].0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 4 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r.0 as int, count + n, w),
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
    run: (&[u8], &[u8]),
    n: u32,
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
    append_leaf(store, scratch, path, run, n);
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

/// Adds a leaf holding the `n` edges whose targets and values are `run`, sorted, after the
/// last leaf of the directory of `path`, past all of whose targets they are.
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
        1 <= n <= leaf_cap_of(w),
        run.0@.len() == 4 * n,
        run.1@.len() == w * n,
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
        hub_ok(final(store), top, count + n, w),
        hub_edges(final(store), top, w).to_multiset()
            == hub_edges(old(store), top, w).to_multiset().add(pairs(run.0@, run.1@, w).to_multiset()),
        hub_grown(final(store), old(store), (top, top)),
        path_pos(old(store), top, path) + 1 == hub_leaves(old(store), top).len()
            ==> leaf_edges(final(store), hub_leaves(final(store), top).last(), w).len() == n,
        hub_leaves(final(store), top).len() == hub_leaves(old(store), top).len() + 1,
        path_ok(final(store), top, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path }),
        path_pos(final(store), top, Path { leaves: (path.leaves + 1) as u32, leaf: (path.leaf + 1) as u32, ..path })
            == path_pos(old(store), top, path) + 1,
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no `u64::from(usize)`; a leaf holds at most 1024 edges"
)]
pub(super) fn append_leaf<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    path: Path,
    run: (&[u8], &[u8]),
    n: u32,
) {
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
        lemma_leaf(w, n as int);
    }
    let leaf = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m0 = *store;
        let ghost arrays = leaf_arrays(leaf, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(leaf as int, PAGE as int);
        assert(w * n >= 0) by (nonlinear_arith) requires w >= 0, n >= 0;
        assert(4 * n <= 4096 && w * n <= 4096) by (nonlinear_arith)
            requires 4 * leaf_cap_of(w) + w * n <= PAGE, n <= leaf_cap_of(w), w >= 0;
    }
    first_leaf_run(store, leaf, run, (last, width));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run_edges(&mid, arrays, n as int, w) == es);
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
        fence: le::u32_at(run.0, 0),
        leaf,
        sorted: n,
        tail: 0,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(entry.fence == es[0].0);
        assert(entry == Entry { fence: es[0].0, leaf, sorted: es.len() as u32, tail: 0 });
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
        lemma_leaf_appended(store, &mid, &before, (top, count, w), path, es, leaf);
    }
}

/// Writes the `last + 1` edges whose targets and values are `run` to the start of the fresh
/// leaf page at `leaf`, with values `at.1` bytes wide.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        at.1 <= MAX_WIDTH,
        leaf % PAGE == 0,
        leaf + PAGE < 0x1000_0000_0000,
        old(store).owns(leaf as int, PAGE as int),
        at.0 + 1 <= leaf_cap_of(at.1 as int),
        run.0@.len() == 4 * (at.0 + 1),
        run.1@.len() == at.1 * (at.0 + 1),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !(leaf <= a < leaf + PAGE)
            ==> final(store).owned()[a] == old(store).owned()[a],
        run_edges(final(store), leaf_arrays(leaf, at.1 as int), at.0 + 1, at.1 as int) == pairs(run.0@, run.1@, at.1 as int),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no `u32::try_from(usize)`; a leaf holds at most 1024 edges"
)]
fn first_leaf_run<M: Memory>(
    store: &mut Store<M>,
    leaf: u64,
    run: (&[u8], &[u8]),
    at: (usize, usize),
) {
    let (last, width) = at;
    #[cfg(verus_keep_ghost)]
    proof! {
        let (w, n) = (width as int, last + 1);
        lemma_leaf(w, n);
        lemma_pairs_last(run.0@, run.1@, w, n);
        assert(last * width == w * (n - 1) && w * n >= 0 && 0 <= w * (n - 1) <= w * n) by (nonlinear_arith)
            requires n == last + 1, w == width, w >= 0, n >= 1;
        assert(4 * n <= 4096 && w * n <= 4096) by (nonlinear_arith)
            requires 4 * leaf_cap_of(w) + w * n <= PAGE, n <= leaf_cap_of(w), w >= 0;
        assert(run.0@.subrange(0, 4 * (n - 1)) =~= window(run.0@, 0, 4 * (n - 1)));
        assert(run.1@.subrange(0, w * (n - 1)) =~= window(run.1@, 0, w * (n - 1)));
        assert(last * width + width == w * n && width * last == last * width) by (nonlinear_arith)
            requires n == last + 1, w == width;
        assert(window(run.1@, (last * width) as int, w).len() == w);
        assert(window(run.1@, 0, (last * width) as int).len() == width * last);
        assert(window(run.1@, (last * width) as int, w) == window(run.1@, w * (n - 1), w));
    }
    run::lay(
        store,
        (leaf, values_of(leaf, width)),
        (
            le::slice(run.0, 0, last * 4),
            le::slice(run.1, 0, last * width),
        ),
        (last as u32, last as u32),
        (
            le::u32_at(run.0, last * 4),
            le::slice(run.1, last * width, width),
        ),
    );
}

/// Copies the edges of the leaf of `entry` from `half` on to the start of a new page; returns
/// the page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        leaf_ok(old(store), *entry, width as int),
        half < entry.sorted,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r % PAGE == 0,
        r + PAGE < 0x1000_0000_0000,
        fresh_page(final(store), old(store), r as int),
        bytes_of(final(store).owned(), leaf_arrays(r, width as int).0 as nat, (4 * (entry.sorted - half)) as nat)
            == bytes_of(old(store).owned(), (leaf_arrays(entry.leaf, width as int).0 + 4 * half) as nat, (4 * (entry.sorted - half)) as nat),
        bytes_of(final(store).owned(), leaf_arrays(r, width as int).1 as nat, (width * (entry.sorted - half)) as nat)
            == bytes_of(old(store).owned(), (leaf_arrays(entry.leaf, width as int).1 + width * half) as nat, (width * (entry.sorted - half)) as nat),
))]
fn move_upper<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    entry: &Entry,
    half: u32,
    width: usize,
) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width as int;
        lemma_leaf(w, entry.sorted as int);
        lemma_leaf(w, (entry.sorted - half) as int);
        assert(w * (entry.sorted - half) + w * half == w * entry.sorted && 0 <= w * half) by (nonlinear_arith)
            requires 0 <= half <= entry.sorted, 0 <= w;
        assert forall|a: nat| entry.leaf + 4 * half <= a < entry.leaf + 4 * half + 4 * (entry.sorted - half)
            implies #[trigger] store.owned().dom().contains(a) by {}
        assert forall|a: nat| leaf_arrays(entry.leaf, w).1 + w * half <= a < leaf_arrays(entry.leaf, w).1 + w * half + w * (entry.sorted - half)
            implies #[trigger] store.owned().dom().contains(a) by {}
    }
    copy_run(
        store,
        scratch,
        (
            entry.leaf + u64::from(half) * 4,
            value_at(entry.leaf, half, width),
        ),
        entry.sorted - half,
        width,
    )
}

/// Makes a hub of one leaf holding the `n` sorted edges whose targets are at `from.0` and values
/// at `from.1`; returns its directory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 2,
        old(scratch).ready(),
        width <= MAX_WIDTH,
        n <= leaf_cap_of(width as int),
        old(store).owns(from.0 as int, 4 * n),
        old(store).owns(from.1 as int, width * n),
        sorted(run_edges(old(store), from, n as int, width as int)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 2 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r as int, n as int, width as int),
        hub_edges(final(store), r as int, width as int) == run_edges(old(store), from, n as int, width as int),
        level_of(word_of(final(store), r as int)) == 0,
        hub_leaves(final(store), r as int).len() == 1,
        hub_leaves(final(store), r as int)[0].sorted == n,
        hub_leaves(final(store), r as int)[0].tail == 0,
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
    from: (u64, u64),
    n: u32,
    width: usize,
) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
    }
    let leaf = copy_run(store, scratch, from, n, width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost copied = *store;
    }
    let directory = list_leaf(store, scratch, leaf, n);
    #[cfg(verus_keep_ghost)]
    proof! {
        let nw = (n as int, width as int);
        let arrays = leaf_arrays(leaf, width as int);
        lemma_moved_run(&copied, &before, (from, arrays), (0, n as int), width as int);
        assert(run_edges(&before, from, n as int, width as int).skip(0) =~= run_edges(&before, from, n as int, width as int));
        lemma_hub_made(store, &copied, &before, run_edges(&before, from, n as int, width as int), nw, leaf);
    }
    directory
}

/// Makes a hub of one leaf holding the `n` edges whose targets and values are `run`, sorted;
/// returns its directory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 2,
        old(scratch).ready(),
        width <= MAX_WIDTH,
        1 <= n <= leaf_cap_of(width as int),
        run.0@.len() == 4 * n,
        run.1@.len() == width * n,
        sorted(pairs(run.0@, run.1@, width as int)),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 2 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r as int, n as int, width as int),
        hub_edges(final(store), r as int, width as int) == pairs(run.0@, run.1@, width as int),
        level_of(word_of(final(store), r as int)) == 0,
        hub_leaves(final(store), r as int).len() == 1,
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
    run: (&[u8], &[u8]),
    n: u32,
    width: usize,
) -> u64 {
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
        lemma_leaf(w, n as int);
    }
    first_leaf_run(store, leaf, run, (index(n - 1), width));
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
    let directory = list_leaf(store, scratch, leaf, n);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_hub_made(store, &copied, &before, pairs(run.0@, run.1@, w), (n as int, w), leaf);
    }
    directory
}

/// Lists the leaf page at `leaf`, holding `n` edges sorted, as the only leaf of a small hub,
/// whose directory is the nook at the end of the page; returns the directory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(scratch).ready(),
        leaf % PAGE == 0,
        leaf + PAGE < 0x1000_0000_0000,
        old(store).owns(leaf as int, PAGE as int),
        n <= u16::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r == leaf + BODY,
        only_page(final(store), old(store), r as int),
        table(final(store), r as int) == seq![Entry { fence: word_of(old(store), leaf as int), leaf, sorted: n, tail: 0 }],
        level_of(word_of(final(store), r as int)) == 0,
))]
fn list_leaf<M: Memory>(store: &mut Store<M>, scratch: &mut Scratch, leaf: u64, n: u32) -> u64 {
    let fence = word(store, leaf);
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
    };
    insert_entry(store, scratch, (directory, 0, 0), 0, &entry);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_only_twice(store, &headed, &before, d);
        assert(table(store, d) =~= seq![entry]);
    }
    directory
}

/// Copies the `n` edges whose targets are at `from.0` and values at `from.1` to the start of a
/// new page; returns the page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        width <= MAX_WIDTH,
        n <= leaf_cap_of(width as int),
        old(store).owns(from.0 as int, 4 * n),
        old(store).owns(from.1 as int, width * n),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        r % PAGE == 0,
        r + PAGE < 0x1000_0000_0000,
        fresh_page(final(store), old(store), r as int),
        bytes_of(final(store).owned(), leaf_arrays(r, width as int).0 as nat, (4 * n) as nat)
            == bytes_of(old(store).owned(), from.0 as nat, (4 * n) as nat),
        bytes_of(final(store).owned(), leaf_arrays(r, width as int).1 as nat, (width * n) as nat)
            == bytes_of(old(store).owned(), from.1 as nat, (width * n) as nat),
))]
fn copy_run<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    from: (u64, u64),
    n: u32,
    width: usize,
) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(w, n as int);
    }
    let leaf = store.take(Class::page());
    let len = index(n);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m0 = *store;
        let ghost a2 = leaf_arrays(leaf, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(leaf as int, PAGE as int);
        assert(len * width == w * n && 0 <= w * n) by (nonlinear_arith)
            requires len == n, w == width, 0 <= n, 0 <= w;
        lemma_owns_grown(store, &before, from.0 as int, 4 * n);
        if w > 0 {
            lemma_owns_grown(store, &before, from.1 as int, w * n);
        }
        assert(store.owns(leaf as int, 4 * n));
    }
    shift(store, scratch.one.as_mut_slice(), from.0, leaf, len * 4);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m1 = *store;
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
            values_of(leaf, width),
            len * width,
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_copied(store, &m1, &m0, &before, (from.0 as int, from.1 as int), leaf, (n as int, w));
    }
    leaf
}

/// Splits the merged leaf of `path` (whose entry is `entry`) in half, the upper half moving to a
/// new leaf listed after it; `entry` becomes the lower half's, and the upper half's is returned.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(top): Ghost<int>, Ghost(count): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        hub_ok(old(store), top, count, width as int),
        path_ok(old(store), top, path),
        path.leaves < dir_max(path.directory as int),
        *old(entry) == entry_in(old(store), path.directory as int, path.leaf as int),
        old(entry).tail == 0,
        old(entry).sorted >= 2,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), top, count, width as int),
        hub_edges(final(store), top, width as int).to_multiset() == hub_edges(old(store), top, width as int).to_multiset(),
        hub_grown(final(store), old(store), (top, top)),
        hub_fences(final(store), top) == hub_fences(old(store), top).insert(path_pos(old(store), top, path) + 1, r.fence),
        *final(entry) == entry_in(final(store), path.directory as int, path.leaf as int),
        r == entry_in(final(store), path.directory as int, path.leaf + 1),
        final(entry).fence == old(entry).fence,
        final(entry).tail == 0 && r.tail == 0,
        final(entry).sorted + r.sorted == old(entry).sorted,
        final(entry).sorted == old(entry).sorted / 2,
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
    width: usize,
) -> Entry {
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
        lemma_leaf(w, 0);
        lemma_leaf(w, n);
        assert(leaf_ok(store, e0, w));
    }
    let half = entry.sorted / 2;
    let moved = entry.sorted - half;
    let leaf = move_upper(store, scratch, entry, half, width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    let new = Entry {
        fence: word(store, leaf),
        leaf,
        sorted: moved,
        tail: 0,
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
        lemma_leaf_split(store, &rewritten, &mid, &before, (top, count, w), path, (half as int, leaf));
        lemma_inserted_shape(store, &before, (top, count, w), path, halves(&mid, e0, (half as int, leaf)));
        lemma_inserted_paths(store, &before, (top, count, w), path, halves(&mid, e0, (half as int, leaf)));
        lemma_split_pages(store, &rewritten, &mid, &before, (top, count, w), path, (half as int, leaf));
        let t = table(store, directory as int);
        assert(t[i as int] == *entry && t[i + 1] == new);
    }
    new
}
