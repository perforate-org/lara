//! Listing entries in a directory: one more at a place, or a fresh page listing one.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{ENTRY, Entry, entry_at, index, set_header, shift};
use crate::bucket::Scratch;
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
