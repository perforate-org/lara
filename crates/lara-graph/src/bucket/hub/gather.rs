//! Gathering two directories under a root at a hub's top that joins left far from full: the
//! second's entries go after the first's, the root stops listing the second, and its page goes
//! back to the store.

#[cfg(verus_keep_ghost)]
use super::gathered::*;

#[cfg(verus_keep_ghost)]
use super::joined::{hub_shrunk, lemma_join_done};
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Entry, Path, entry_at, header, index, remove_entry, set_header, shift};
#[cfg(verus_keep_ghost)]
use crate::bucket::records_kept;
use crate::bucket::{DIRECTORY_MAX, Scratch};
use crate::store::memory::Memory;
use crate::store::{Class, Store};

/// Gathers directories `at.1` and `at.1 + 1` of the `at.2` the root at the hub's top `at.0`
/// lists, which list at most a directory of leaves between them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), at.0 as int, count, width),
        level_of(word_of(old(store), at.0 as int)) == 1,
        count_of(word_of(old(store), at.0 as int)) == at.2,
        at.1 + 1 < at.2,
        table(old(store), dirs(old(store), at.0 as int)[at.1 as int]).len()
            + table(old(store), dirs(old(store), at.0 as int)[at.1 + 1]).len() <= DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), at.0 as int, count, width),
        hub_edges(final(store), at.0 as int, width) == hub_edges(old(store), at.0 as int, width),
        hub_shrunk(final(store), old(store), at.0 as int),
))]
fn gather_directories<M: Memory>(store: &mut Store<M>, scratch: &mut Scratch, at: (u64, u32, u32)) {
    let (top, k, n) = at;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost hub = (top as int, count, width);
        let ghost ds = dirs(store, top as int);
        lemma_tables(store, top as int, count, width);
        lemma_pages(store, top as int, count, width);
        lemma_root(store, top as int, count, width, 0);
        lemma_directory(store, top as int, count, width, k as int);
        lemma_directory(store, top as int, count, width, k + 1);
        lemma_entry_place(top as int, k + 1);
        assert(ds =~= listed(store, top as int));
        let ghost pages = hub_pages(store, top as int);
        assert(pages[dir_at(store, top as int, k as int)] == ds[k as int]);
        assert(pages[dir_at(store, top as int, k + 1)] == ds[k + 1]);
        assert(pages[0] == top);
    }
    let first = Entry::read(store, top, k).leaf;
    let second = Entry::read(store, top, k + 1).leaf;
    let a = header(store, first).0;
    let b = header(store, second).0;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_entry_place(first as int, a + b - 1);
        if b > 0 {
            lemma_entry_place(second as int, b - 1);
        }
        lemma_entry_place(first as int, a as int);
        lemma_entry_place(second as int, 0);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        entry_at(second, 0),
        entry_at(first, a),
        index(b) * 12,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost moved = store.owned();
    }
    set_header(store, first, a + b, 0);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        lemma_entries_appended(store, &before, (first as int, second as int), (a as int, b as int), moved);
        let ghost appended = *store;
        lemma_pages_apart(top as int, first as int);
        assert(page_kept(&appended, &before, top as int, Set::empty())) by {
            assert forall|x: nat| top <= x < top + PAGE implies appended.owned().contains_key(x)
                && #[trigger] appended.owned()[x] == before.owned()[x] by {
                assert(before.owned().dom().contains(x));
            }
        }
        lemma_directory_kept(&appended, &before, top as int);
    }
    remove_entry(store, scratch, (top, k + 1, n), 1);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost joined = *store;
        assert(page_kept(&joined, &appended, first as int, Set::empty())) by {
            assert forall|x: nat| first <= x < first + PAGE implies joined.owned().contains_key(x)
                && #[trigger] joined.owned()[x] == appended.owned()[x] by {
                assert(appended.owned().dom().contains(x));
            }
        }
        assert(directory_ok(&appended, first as int)) by {
            assert forall|x: nat| first <= x < first + PAGE implies #[trigger] appended.owned().dom().contains(x) by {
                assert(before.owned().dom().contains(x));
            }
        }
        lemma_directory_kept(&joined, &appended, first as int);
        assert(gathered(&joined, &before, hub, k as int));
        lemma_gathered(&joined, &before, hub, k as int);
    }
    store.give(Class::page(), second);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_join_done(store, &joined, &before, &before, hub, k + 2);
    }
}

/// Gathers the directory where `at.1` belongs in the hub under `at.0`, if the hub's top is a
/// root and the directory lists at most a quarter of a directory, with the one before or after
/// it, when the two list at most half a directory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        hub_ok(old(store), at.0 as int, count, width),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), at.0 as int, count, width),
        hub_edges(final(store), at.0 as int, width) == hub_edges(old(store), at.0 as int, width),
        hub_shrunk(final(store), old(store), at.0 as int),
))]
pub(super) fn gather<M: Memory>(store: &mut Store<M>, scratch: &mut Scratch, at: (u64, u32)) {
    let (top, target) = at;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_tables(store, top as int, count, width);
        hub_shrunk_same(store, top as int);
    }
    let (n, level) = header(store, top);
    if level != 1 {
        return;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(count), Ghost(width));
    let path = Path::to(store, top, target);
    let Some((_, k, _)) = path.root else {
        return;
    };
    let here = path.leaves;
    if here > DIRECTORY_MAX / 4 {
        return;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_root(store, top as int, count, width, 0);
        assert(path_r(store, top as int, path) == k);
        lemma_directory(store, top as int, count, width, k as int);
        assert(dirs(store, top as int) =~= listed(store, top as int));
    }
    let half = DIRECTORY_MAX / 2;
    if k + 1 < n {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_directory(store, top as int, count, width, k + 1);
            lemma_entry_place(top as int, k + 1);
        }
        let next = header(store, Entry::read(store, top, k + 1).leaf).0;
        if here + next <= half {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(count), Ghost(width));
            gather_directories(store, scratch, (top, k, n));
            return;
        }
    }
    if k > 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_directory(store, top as int, count, width, k - 1);
            lemma_entry_place(top as int, k - 1);
        }
        let before = header(store, Entry::read(store, top, k - 1).leaf).0;
        if before + here <= half {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(count), Ghost(width));
            gather_directories(store, scratch, (top, k - 1, n));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// A store is a shrunk hub of itself.
proof fn hub_shrunk_same<M: Memory>(store: &Store<M>, top: int)
    ensures
        hub_shrunk(store, store, top),
{
}

} // verus!
