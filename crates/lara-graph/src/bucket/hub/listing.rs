//! Listing entries in a directory: one more at a place, or a fresh page listing one; and finding
//! the one whose leaf a target goes to, by the fences.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{DIRECTORY_HEADER, ENTRY, Entry, entry_at, index, set_header, shift};
use crate::bucket::Scratch;
use crate::bucket::search::word;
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
pub(super) fn insert_entry<M: Memory>(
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
pub(super) fn start_page<M: Memory>(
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

/// The entry of the `count` (at least one) of the directory at `directory` whose leaf `target`
/// goes to: the last whose fence is not above it, or the first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(directory as int, DIRECTORY_HEADER + ENTRY * count),
        count >= 1,
        directory + DIRECTORY_HEADER + ENTRY * count <= u64::MAX,
        fences_ascend(store, directory as int, count as int),
    ensures
        r < count,
        r == 0 || fence_of(store, directory as int, r as int) <= target,
        forall|j: int| r < j < count ==> #[trigger] fence_of(store, directory as int, j) > target,
))]
pub(super) fn entry_for<M: Memory>(
    store: &Store<M>,
    directory: u64,
    count: u32,
    target: u32,
) -> u32 {
    let (mut low, mut high) = (0, count);
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.owns(directory as int, DIRECTORY_HEADER + ENTRY * count),
            low < high <= count,
            directory + DIRECTORY_HEADER + ENTRY * count <= u64::MAX,
            fences_ascend(store, directory as int, count as int),
            low == 0 || fence_of(store, directory as int, low as int) <= target,
            high == count || fence_of(store, directory as int, high as int) > target,
        decreases high - low,
    ))]
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if word(store, directory + DIRECTORY_HEADER + u64::from(mid) * ENTRY) <= target {
            low = mid;
        } else {
            high = mid;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| low < j < count implies #[trigger] fence_of(store, directory as int, j) > target by {
            assert(fence_of(store, directory as int, high as int) <= fence_of(store, directory as int, j));
        }
    }
    low
}
