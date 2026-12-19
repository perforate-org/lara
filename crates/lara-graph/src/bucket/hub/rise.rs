//! Moving a small hub's directory to a larger place: a full nook or extent rises to the next
//! extent up, 128 bytes, then twice as large up to 2048, and from there (or from an extent past
//! what a page lists) to a page of its own, giving back the extent it leaves.

use super::listing::{insert_entry, start_page};
#[cfg(verus_keep_ghost)]
use super::*;
use super::{BODY, DIRECTORY_MAX, Entry, NOOK_MAX, PAGE, Path, header, set_header};
use crate::bucket::Scratch;
use crate::bucket::seat::{extent_class, extent_room, extent_size, is_extent};
#[cfg(verus_keep_ghost)]
use crate::bucket::seat::{hub_fits, lemma_extent_at};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Head, Place, Tier, in_place, kept_but, span_of};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::range;
use crate::store::{Class, Store};

#[cfg(verus_keep_ghost)]
verus! {

/// Whether inserting into the hub `head` names first moves its directory up ([`rise`]): it is
/// a nook or an extent, and full.
pub(in crate::bucket) open spec fn rises<M: Memory>(store: &Store<M>, head: Head) -> bool {
    head.tier matches Tier::Hub { directory, .. } && {
        &&& directory % PAGE != 0
        &&& count_of(word_of(store, directory as int)) == dir_max(directory as int)
    }
}

/// `mid` is `before` with the page or extent of the directory at `d`, which `before` held none
/// of, taken for the graph and written: every byte `before` holds is as it was.
pub(in crate::bucket) open spec fn fresh_dir<M: Memory>(mid: &Store<M>, before: &Store<M>, d: int) -> bool {
    &&& page_ok(mid, d) || extent_ok(mid, d)
    &&& forall|a: nat| #[trigger] mid.owned().contains_key(a) ==> before.owned().contains_key(a) || page_start(d) <= a < page_end(d)
    &&& forall|a: nat| page_start(d) <= a < page_end(d) ==> !#[trigger] before.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) ==> mid.owned().contains_key(a) && mid.owned()[a] == before.owned()[a]
}

/// `after` holds the graph's bytes `before` holds outside the hub under `tops.1` as they were;
/// any it has that `before` did not are the hub's under `tops.0`, whose bytes are the other's
/// or ones `before` did not hold.
pub(in crate::bucket) open spec fn risen<M: Memory>(after: &Store<M>, before: &Store<M>, tops: (int, int)) -> bool {
    let was = pages_set(hub_pages(before, tops.1));
    let now = pages_set(hub_pages(after, tops.0));
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !was.contains(a)
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) ==> now.contains(a)
    &&& forall|a: nat| #[trigger] now.contains(a) ==> was.contains(a) || !before.owned().contains_key(a)
}

/// The bytes a directory at `d` leaves when it moves: none for a nook, else its page or extent.
pub(in crate::bucket) open spec fn vacated(d: int) -> Set<nat> {
    if d % PAGE as int == BODY { Set::empty() } else { range(page_start(d) as nat, (page_end(d) - page_start(d)) as nat) }
}

/// A path to a leaf of a right hub whose directory or top is not a page of its own leads
/// through the top, its lone directory.
pub(super) proof fn lemma_small_path<M: Memory>(store: &Store<M>, hub: (int, int, int), path: Path)
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        path_ok(store, hub.0, path),
    ensures
        path.directory % PAGE != 0 || hub.0 % PAGE as int != 0 ==> {
            &&& path.directory == hub.0
            &&& path.leaves == count_of(word_of(store, hub.0))
            &&& level_of(word_of(store, hub.0)) == 0
        },
{
    let (top, count, w) = hub;
    let r = path_r(store, top, path);
    lemma_directory(store, top, count, w, r);
    lemma_hub_page_owns(store, top);
    if path.directory % PAGE != 0 || top % PAGE as int != 0 {
        assert(level_of(word_of(store, top)) == 0);
        assert(dirs(store, top) =~= seq![top]);
        assert(r == 0);
    }
}

/// A hub [`risen`] from the one under `tops.1` to the one under `tops.0` changed only the bytes
/// of the pages it had or has, none of them a head's at `place`, and has only bytes of its own or
/// ones `before` did not hold.
pub(in crate::bucket) proof fn lemma_risen_place<M: Memory>(after: &Store<M>, before: &Store<M>, tops: (int, int), place: Place)
    requires
        risen(after, before, tops),
        place_held(before, place),
        forall|x: nat| #[trigger] pages_set(hub_pages(before, tops.1)).contains(x) ==> !in_place(place, x as int),
    ensures
        kept_but(after, before, pages_set(hub_pages(before, tops.1)) + pages_set(hub_pages(after, tops.0)), place),
        place_held(after, place),
        forall|x: nat| #[trigger] pages_set(hub_pages(after, tops.0)).contains(x) ==> !in_place(place, x as int),
        forall|x: nat| #[trigger] pages_set(hub_pages(after, tops.0)).contains(x)
            ==> pages_set(hub_pages(before, tops.1)).contains(x) || !before.owned().contains_key(x),
{
    let was = pages_set(hub_pages(before, tops.1));
    let now = pages_set(hub_pages(after, tops.0));
    if !(place is Record) {
        let (at, len) = span_of(place);
        assert forall|i: nat| at <= i < at + len implies #[trigger] after.owned().dom().contains(i) by {
            assert(before.owned().dom().contains(i));
            assert(before.owned().contains_key(i));
            assert(!was.contains(i));
            assert(after.owned().contains_key(i));
        }
    }
    assert forall|x: nat| #[trigger] now.contains(x) implies !in_place(place, x as int) by {
        if !was.contains(x) && !(place is Record) {
            let (at, len) = span_of(place);
            if at <= x < at + len {
                assert(before.owned().dom().contains(x));
            }
        }
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(was + now).contains(a) && !in_place(place, a as int)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {}
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies (was + now).contains(a) by {}
}

/// A hub that did not move is [`risen`] to itself.
pub(in crate::bucket) proof fn lemma_risen_same<M: Memory>(store: &Store<M>, top: int)
    ensures
        risen(store, store, (top, top)),
{
}

/// A hub [`risen`] from the one under `tops.0` to the one under `tops.1`, then grown to the one
/// under `tops.2`, changed only the bytes of the pages it had or has, none of them a head's at
/// `place`, and has only bytes of its own or ones `before` did not hold.
pub(in crate::bucket) proof fn lemma_risen_grown<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, tops: (int, int, int), place: Place)
    requires
        0 <= tops.0,
        0 <= tops.1,
        0 <= tops.2,
        risen(mid, before, (tops.1, tops.0)),
        hub_grown(after, mid, (tops.2, tops.1)),
        place_held(before, place),
        forall|x: nat| #[trigger] pages_set(hub_pages(before, tops.0)).contains(x) ==> !in_place(place, x as int),
    ensures
        kept_but(after, before, pages_set(hub_pages(before, tops.0)) + pages_set(hub_pages(after, tops.2)), place),
        place_held(after, place),
        forall|x: nat| #[trigger] pages_set(hub_pages(after, tops.2)).contains(x) ==> !in_place(place, x as int),
        forall|x: nat| #[trigger] pages_set(hub_pages(after, tops.2)).contains(x)
            ==> pages_set(hub_pages(before, tops.0)).contains(x) || !before.owned().contains_key(x),
        pages_set(hub_pages(mid, tops.1)).subset_of(pages_set(hub_pages(after, tops.2))),
{
    let h0 = pages_set(hub_pages(before, tops.0));
    let h1 = pages_set(hub_pages(mid, tops.1));
    let h2 = pages_set(hub_pages(after, tops.2));
    assert((tops.1, tops.0).0 == tops.1 && (tops.1, tops.0).1 == tops.0);
    assert((tops.2, tops.1).0 == tops.2 && (tops.2, tops.1).1 == tops.1);
    if !(place is Record) {
        let (at, len) = span_of(place);
        assert forall|i: nat| at <= i < at + len implies #[trigger] mid.owned().dom().contains(i) by {
            assert(before.owned().dom().contains(i));
            assert(before.owned().contains_key(i));
            assert(!h0.contains(i));
            assert(mid.owned().contains_key(i));
        }
        reveal(hub_grown);
        assert forall|i: nat| at <= i < at + len implies #[trigger] after.owned().dom().contains(i) by {
            assert(mid.owned().dom().contains(i));
            assert(mid.owned().contains_key(i));
        }
    }
    assert forall|x: nat| #[trigger] h1.contains(x) implies !in_place(place, x as int) by {
        if !h0.contains(x) && !(place is Record) {
            let (at, len) = span_of(place);
            if at <= x < at + len {
                assert(before.owned().dom().contains(x));
            }
        }
    }
    lemma_grown_place(after, mid, (tops.2, tops.1), place);
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(h0 + h2).contains(a) && !in_place(place, a as int)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(mid.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a)
        implies (h0 + h2).contains(a) by {
        if mid.owned().contains_key(a) {
            assert(h1.contains(a));
        }
    }
    assert forall|x: nat| #[trigger] h2.contains(x) implies h0.contains(x) || !before.owned().contains_key(x) by {
        if !h1.contains(x) && before.owned().contains_key(x) && !h0.contains(x) {
            assert(mid.owned().contains_key(x));
        }
    }
}

/// A fresh page is a fresh directory's.
pub(super) proof fn lemma_fresh_page_dir<M: Memory>(mid: &Store<M>, before: &Store<M>, d: int)
    requires
        fresh_page(mid, before, d),
    ensures
        fresh_dir(mid, before, d),
{
    lemma_not_extent(d);
}

/// A hub page `before` held is kept in `mid` by [`fresh_dir`].
pub(super) proof fn lemma_fresh_dir_kept<M: Memory>(mid: &Store<M>, before: &Store<M>, d: int, p: int)
    requires
        fresh_dir(mid, before, d),
        hub_page_ok(before, p),
    ensures
        page_kept(mid, before, p, Set::empty()),
        hub_page_ok(mid, p),
{
    lemma_hub_page_owns(before, p);
    assert forall|a: nat| page_start(p) <= a < page_end(p) implies #[trigger] mid.owned().dom().contains(a) by {
        assert(before.owned().dom().contains(a));
        assert(before.owned().contains_key(a));
    }
    assert forall|a: nat| p <= a < body_end(p) && !Set::<nat>::empty().contains(a)
        implies #[trigger] mid.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
        assert(before.owned().contains_key(a));
    }
}

/// A fresh directory written only in its page or extent is still fresh.
pub(super) proof fn lemma_fresh_dir_written<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, d: int)
    requires
        fresh_dir(mid, before, d),
        only_page(after, mid, d),
    ensures
        fresh_dir(after, before, d),
{
    lemma_hub_page_owns(mid, d);
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) implies before.owned().contains_key(a) || page_start(d) <= a < page_end(d) by {
        assert(after.owned().dom().contains(a));
        assert(mid.owned().contains_key(a));
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(mid.owned().contains_key(a));
        assert(mid.owned().dom().contains(a));
        assert(!(page_start(d) <= a < page_end(d)));
    }
    if page_ok(mid, d) {
        assert forall|a: nat| d <= a < d + PAGE implies #[trigger] after.owned().dom().contains(a) by {
            assert(mid.owned().dom().contains(a));
        }
    } else {
        assert forall|a: nat| d - d % 16 <= a < d - d % 16 + extent_len(d % 16) implies #[trigger] after.owned().dom().contains(a) by {
            assert(mid.owned().dom().contains(a));
        }
    }
}

/// The body of a hub page `before` holds and that of a fresh directory are apart.
pub(super) proof fn lemma_fresh_dir_apart<M: Memory>(before: &Store<M>, p: int, d: int)
    requires
        hub_page_ok(before, p),
        forall|a: nat| page_start(d) <= a < page_end(d) ==> !#[trigger] before.owned().contains_key(a),
        d % PAGE as int == 0 || in_extent(d),
        0 <= d,
    ensures
        bodies_apart(p, d),
        p != d,
{
    lemma_hub_page_owns(before, p);
    if d % PAGE as int == 0 {
        lemma_not_extent(d);
    } else {
        lemma_extent_apart(d);
    }
    assert forall|a: int| #[trigger] in_body(p, a) implies !in_body(d, a) by {
        if in_body(d, a) {
            assert(before.owned().dom().contains(a as nat));
            assert(before.owned().contains_key(a as nat));
        }
    }
    assert(before.owned().dom().contains(p as nat));
    assert(before.owned().contains_key(p as nat));
}

/// The bytes from `lo` to `hi`, none of which `before` holds, share none with a page it holds
/// whole.
pub(super) proof fn lemma_fresh_off_page<M: Memory>(before: &Store<M>, lo: int, hi: int, leaf: int)
    requires
        0 <= lo < hi,
        0 <= leaf,
        forall|a: nat| lo <= a < hi ==> !#[trigger] before.owned().contains_key(a),
        forall|a: nat| leaf <= a < leaf + PAGE ==> #[trigger] before.owned().contains_key(a),
    ensures
        off_page(lo, hi, leaf),
{
    if !off_page(lo, hi, leaf) {
        let a = if lo < leaf { leaf } else { lo };
        assert(before.owned().contains_key(a as nat));
    }
}

} // verus!

/// How many entries the directory at `directory` has room for: a page's worth, as many as fit
/// its extent, or a nook's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r as int == dir_max(directory as int),
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
pub(super) fn room(directory: u64) -> u32 {
    if directory % PAGE == 0 {
        DIRECTORY_MAX
    } else if is_extent(directory) {
        extent_room(directory % 16)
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
        top % PAGE == BODY,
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
pub(super) fn promote<M: Memory>(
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
    // Bound: constant: a hub's leaves are the low 16 bits of its directory's header.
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

#[cfg(verus_keep_ghost)]
verus! {

/// A leaf page of the hub [`lemma_risen`] moves is kept, an aligned page, off the fresh
/// directory and not it.
#[verifier::spinoff_prover]
proof fn lemma_risen_leaf<M: Memory>(after: &Store<M>, copied: &Store<M>, before: &Store<M>, hub: (int, int, int), to: int, gone: Set<nat>, i: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        level_of(word_of(before, hub.0)) == 0,
        1 <= i < hub_pages(before, hub.0).len(),
        fresh_dir(copied, before, to),
        gone == vacated(hub.0),
        after.owned() == copied.owned().remove_keys(gone),
    ensures
        page_kept(after, before, hub_pages(before, hub.0)[i], Set::empty()),
        hub_pages(before, hub.0)[i] % PAGE as int == 0,
        off_page(page_start(to), page_end(to), hub_pages(before, hub.0)[i]),
        hub_pages(before, hub.0)[i] != to,
{
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    let extent = top % PAGE as int != BODY;
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, 0);
    lemma_hub_page_owns(before, top);
    lemma_hub_page_owns(copied, to);
    assert(level_of(word_of(before, top)) == 0);
    assert(dirs(before, top) =~= seq![top]);
    assert(heads(before, top) =~= Seq::<int>::empty());
    assert forall|a: nat| #[trigger] gone.contains(a) implies page_start(top) <= a < page_end(top) by {}
    lemma_page_ok(before, top, count, w, i);
    lemma_hub_page_owns(before, pages[i]);
    lemma_not_extent(pages[i]);
    assert forall|a: nat| pages[i] <= a < pages[i] + PAGE implies #[trigger] before.owned().contains_key(a) by {
        assert(before.owned().dom().contains(a));
    }
    assert forall|a: nat| page_start(pages[i]) <= a < page_end(pages[i]) implies !#[trigger] gone.contains(a) by {
        if extent && gone.contains(a) {
            if top % PAGE as int == 0 {
                lemma_page_apart(pages[i], top, a as int);
                assert(pages[i] != pages[0]);
            } else {
                let l = (i - 1) as int;
                assert(hub_leaves(before, top)[l].leaf == pages[i]);
                assert(off_page(top - top % 16, page_end(top), hub_leaves(before, top)[l].leaf as int));
            }
        }
    }
    assert forall|a: nat| page_start(pages[i]) <= a < page_end(pages[i]) && before.owned().contains_key(a)
        implies #[trigger] after.owned().contains_key(a) by {
        assert(copied.owned().contains_key(a));
        assert(!gone.contains(a));
    }
    assert(body_end(pages[i]) == pages[i] + BODY && page_start(pages[i]) == pages[i] && page_end(pages[i]) == pages[i] + PAGE);
    assert forall|a: nat| pages[i] <= a < body_end(pages[i]) && !Set::<nat>::empty().contains(a)
        implies #[trigger] after.owned()[a] == before.owned()[a] by {
        assert(pages[i] <= a < pages[i] + PAGE);
        assert(before.owned().contains_key(a));
        assert(copied.owned().contains_key(a) && copied.owned()[a] == before.owned()[a]);
        assert(!gone.contains(a));
        assert(after.owned()[a] == copied.owned()[a]);
    }
    lemma_fresh_off_page(before, page_start(to), page_end(to), pages[i]);
    lemma_fresh_dir_apart(before, pages[i], to);
}

/// A small hub's directory, in the nook or extent at `hub.0`, listed again in the fresh page or
/// extent at `to` (`copied`), the extent it leaves given back (`after`): the hub under `to` is
/// right, with the same leaves and edges, and [`risen`].
#[verifier::rlimit(60)]
pub(super) proof fn lemma_risen<M: Memory>(after: &Store<M>, copied: &Store<M>, before: &Store<M>, hub: (int, int, int), to: int, gone: Set<nat>)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        level_of(word_of(before, hub.0)) == 0,
        fresh_dir(copied, before, to),
        table(copied, to) == table(before, hub.0),
        level_of(word_of(copied, to)) == 0,
        count_of(word_of(before, hub.0)) < dir_max(to),
        in_extent(to) ==> dir_max(to) < DIRECTORY_MAX,
        gone == vacated(hub.0),
        after.owned() == copied.owned().remove_keys(gone),
    ensures
        hub_ok(after, to, hub.1, hub.2),
        hub_leaves(after, to) == hub_leaves(before, hub.0),
        hub_edges(after, to, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_fences(after, to) == hub_fences(before, hub.0),
        word_of(after, to) == word_of(copied, to),
        risen(after, before, (to, hub.0)),
{
    reveal(root_ok);
    let (top, count, w) = hub;
    let pages = hub_pages(before, top);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_directory(before, top, count, w, 0);
    lemma_pages_placed(before, top);
    lemma_hub_page_owns(before, top);
    lemma_hub_page_owns(copied, to);
    if top % PAGE as int != BODY && top % PAGE as int != 0 {
        assert(in_extent(top));
    }
    // What `gone` holds the old directory's page or extent held, and `before` held it all.
    assert forall|a: nat| #[trigger] gone.contains(a) implies page_start(top) <= a < page_end(top) && before.owned().contains_key(a) by {
        assert(before.owned().dom().contains(a));
    }
    // The leaves' pages are kept: `before` held them whole, apart from the old directory's
    // extent and from the fresh directory.
    assert forall|i: int| 1 <= i < pages.len() implies {
        &&& page_kept(after, before, #[trigger] pages[i], Set::empty())
        &&& pages[i] % PAGE as int == 0
        &&& off_page(page_start(to), page_end(to), pages[i])
        &&& pages[i] != to
    } by {
        lemma_risen_leaf(after, copied, before, hub, to, gone, i);
    }
    // The fresh directory is kept: `before` held none of it, so `gone` has none of it.
    assert forall|a: nat| page_start(to) <= a < page_end(to) implies !#[trigger] gone.contains(a) by {}
    assert(page_kept(after, copied, to, Set::empty())) by {
        assert forall|a: nat| page_start(to) <= a < page_end(to) && copied.owned().contains_key(a)
            implies #[trigger] after.owned().contains_key(a) by {
            assert(!gone.contains(a));
        }
        assert forall|a: nat| to <= a < body_end(to) && !Set::<nat>::empty().contains(a)
            implies #[trigger] after.owned()[a] == copied.owned()[a] by {
            assert(!gone.contains(a));
        }
    }
    assert(table(copied, to).len() == table(before, top).len());
    assert(directory_ok(copied, to));
    lemma_directory_kept(after, copied, to);
    if to % PAGE as int == 0 {
        lemma_not_extent(to);
    } else {
        lemma_extent_apart(to);
    }
    // It lists what the old directory did, as the hub's lone directory.
    assert(dirs(after, to) =~= seq![to]);
    assert(dirs(before, top) =~= seq![top]);
    assert(tables(after, to) =~= tables(before, top));
    assert(heads(after, to) =~= Seq::<int>::empty());
    assert(heads(before, top) =~= Seq::<int>::empty());
    let pages2 = hub_pages(after, to);
    assert(pages2 =~= pages.update(0, to));
    assert(root_ok(after, to));
    assert forall|a: int, b: int| 0 <= a < b < pages2.len() implies #[trigger] pages2[a] != #[trigger] pages2[b] by {
        if a > 0 {
            assert(pages[a] != pages[b]);
        }
    }
    assert forall|i: int| 0 <= i < hub_leaves(before, top).len()
        implies page_kept(after, before, #[trigger] hub_leaves(before, top)[i].leaf as int, Set::empty()) by {
        assert(hub_leaves(before, top)[i].leaf == pages[i + 1]);
    }
    if in_extent(to) {
        assert forall|i: int| 0 <= i < hub_leaves(after, to).len()
            implies off_page(to - to % 16, page_end(to), #[trigger] hub_leaves(after, to)[i].leaf as int) by {
            assert(hub_leaves(before, top)[i].leaf == pages[i + 1]);
        }
    }
    lemma_rebuilt(after, before, hub, to);
    // Bytes it gained are the fresh directory's; those it lost were the old one's.
    lemma_pages_placed(after, to);
    let was = pages_set(pages);
    let now = pages_set(pages2);
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !was.contains(a)
        implies after.owned().contains_key(a) && after.owned()[a] == before.owned()[a] by {
        assert(copied.owned().contains_key(a));
        if gone.contains(a) {
            assert(page_start(pages[0]) <= a < page_end(pages[0]));
        }
    }
    assert forall|a: nat| #[trigger] after.owned().contains_key(a) && !before.owned().contains_key(a) implies now.contains(a) by {
        assert(copied.owned().contains_key(a));
        assert(page_start(pages2[0]) <= a < page_end(pages2[0]));
    }
    assert forall|a: nat| #[trigger] now.contains(a) implies was.contains(a) || !before.owned().contains_key(a) by {
        let i = choose|i: int| 0 <= i < pages2.len() && page_start(#[trigger] pages2[i]) <= a < page_end(pages2[i]);
        if i > 0 {
            assert(pages2[i] == pages[i]);
        }
    }
}

} // verus!

/// The tag of the smallest extent smaller than the directory at `top` (one of a smaller extent,
/// any for a page) that lists twice `n` entries and fewer than a page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(t) ==> {
            &&& 1 <= t <= 5
            &&& (extent_len(t as int) - t - 4) / 12 < DIRECTORY_MAX
            &&& 2 * n <= (extent_len(t as int) - t - 4) / 12
        },
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
pub(in crate::bucket) fn smaller(top: u64, n: u32) -> Option<u64> {
    let below = if top % PAGE == 0 { 0 } else { top % 16 };
    let mut tag = 5;
    // Bound: constant: `tag` starts at five.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            tag <= 5,
        decreases tag,
    ))]
    while tag > below {
        let room = extent_room(tag);
        if room < DIRECTORY_MAX && 2 * u64::from(n) <= u64::from(room) {
            return Some(tag);
        }
        tag -= 1;
    }
    None
}

/// Takes an extent of `tag` bytes into (`extent_len`) for a directory, when it lies where a head
/// can name it, and returns the directory's address; gives it back otherwise.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        1 <= tag <= 5,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        records_kept(final(store), old(store)),
        r matches Some(d) ==> {
            &&& fresh_dir(final(store), old(store), d as int)
            &&& hub_fits(d)
            &&& in_extent(d as int)
            &&& d % 16 == tag
            &&& d + PAGE <= u64::MAX
        },
        r is None ==> final(store).owned() == old(store).owned(),
))]
#[expect(
    clippy::manual_is_multiple_of,
    clippy::checked_conversions,
    reason = "Verus has no specification of `is_multiple_of` or `u32::try_from(u64)`"
)]
pub(in crate::bucket) fn take_extent<M: Memory>(store: &mut Store<M>, tag: u64) -> Option<u64> {
    let class = extent_class(tag);
    let size = extent_size(tag);
    let at = store.take(class);
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(at as int, size as int);
    }
    if at % size == 0 && at / size <= u64::from(u32::MAX) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_extent_at(at as int, tag as int);
            let d = at + tag;
            lemma_extent_apart(d as int);
            assert(page_start(d as int) == at && page_end(d as int) == at + size);
            assert(d % PAGE as int != 0);
            assert(d % 16 == tag);
            assert(d - d % 16 == at);
            assert(extent_len(d as int % 16) == size);
            assert(d == (at + tag) as u64);
            assert(hub_fits((at + tag) as u64));
        }
        return Some(at + tag);
    }
    store.give(class, at);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(store.owned() =~= old(store).owned());
    }
    None
}

/// Takes the place a directory goes to next: an extent `tag` bytes into (`extent_len`), or a
/// page when `tag` is 0 or the extent taken does not lie where a head can name it; returns the
/// directory's address.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 2,
        tag <= 5,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 2 >= old(store).spare(),
        records_kept(final(store), old(store)),
        fresh_dir(final(store), old(store), r as int),
        hub_fits(r),
        r % PAGE == 0 || (in_extent(r as int) && r % 16 == tag),
        r + PAGE <= u64::MAX,
))]
fn take_room<M: Memory>(store: &mut Store<M>, tag: u64) -> u64 {
    if tag != 0 {
        let taken = take_extent(store, tag);
        if let Some(d) = taken {
            return d;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = *store;
    }
    let page = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(page as int, PAGE as int);
        lemma_not_extent(page as int);
        assert(page / PAGE <= u32::MAX as u64) by (nonlinear_arith)
            requires page + PAGE < 0x1000_0000_0000;
        assert(mid.owned() == old(store).owned());
    }
    page
}

/// Lists the `n` entries of the directory at `dirs.0` again in the empty directory at `dirs.1`,
/// at level 0, changing only that one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        directory_ok(old(store), dirs.0 as int),
        n == count_of(word_of(old(store), dirs.0 as int)),
        hub_page_ok(old(store), dirs.1 as int),
        bodies_apart(dirs.0 as int, dirs.1 as int),
        dirs.0 != dirs.1,
        n < dir_max(dirs.1 as int),
        table(old(store), dirs.1 as int).len() == 0,
        level_of(word_of(old(store), dirs.1 as int)) == 0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        only_page(final(store), old(store), dirs.1 as int),
        table(final(store), dirs.1 as int) == table(old(store), dirs.0 as int),
        level_of(word_of(final(store), dirs.1 as int)) == 0,
))]
fn copy_entries<M: Memory>(store: &mut Store<M>, scratch: &mut Scratch, dirs: (u64, u64), n: u32) {
    let (from, to) = dirs;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = *store;
        let ghost f = from as int;
        lemma_hub_page_owns(store, f);
        lemma_hub_page_owns(store, to as int);
        assert(only_page(store, store, to as int));
    }
    let mut k = 0;
    // Bound: constant: `n` is the low 16 bits of the directory's header.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.id() == start.id(),
            store.spare() == start.spare(),
            records_kept(store, &start),
            scratch.ready(),
            0 <= k <= n,
            f == from as int,
            n == count_of(word_of(&start, f)),
            n < dir_max(to as int),
            directory_ok(&start, f),
            hub_page_ok(&start, to as int),
            bodies_apart(f, to as int),
            f != to as int,
            only_page(store, &start, to as int),
            table(store, to as int) == table(&start, f).take(k as int),
            level_of(word_of(store, to as int)) == 0,
        decreases n - k,
    ))]
    while k < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_hub_page_owns(&start, f);
            lemma_hub_page_owns(&start, to as int);
            assert(hub_page_ok(store, f) && hub_page_ok(store, to as int));
            lemma_other_page(store, &start, to as int, f);
            lemma_directory_kept(store, &start, f);
            lemma_entry_in_body(f, k as int);
            lemma_hub_page_owns(store, f);
            assert forall|a: nat| entry_spec(f, k as int) <= a < entry_spec(f, k as int) + ENTRY
                implies #[trigger] store.owned().dom().contains(a) by {}
            lemma_entry_in_fits(store, f, k as int);
            assert(table(store, f)[k as int] == entry_in(store, f, k as int));
            assert(table(store, to as int).len() == k);
        }
        let e = Entry::read(store, from, k);
        insert_entry(store, scratch, (to, k, k), 0, &e);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_only_twice(store, &prev, &start, to as int);
            assert(table(store, to as int) =~= table(&start, f).take(k + 1));
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(table(store, to as int) =~= table(&start, f));
    }
}

/// Moves the full directory of a small hub, in the nook or extent at `top`, to the next larger
/// place ([`take_room`]) and gives back the extent it leaves; returns the new top.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(store).spare() >= 2,
        old(scratch).ready(),
        hub_ok(old(store), top as int, count, width),
        top % PAGE != 0,
        count_of(word_of(old(store), top as int)) == dir_max(top as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 2 >= old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        hub_ok(final(store), r as int, count, width),
        hub_fits(r),
        level_of(word_of(final(store), r as int)) == 0,
        count_of(word_of(final(store), r as int)) < dir_max(r as int),
        hub_leaves(final(store), r as int) == hub_leaves(old(store), top as int),
        hub_edges(final(store), r as int, width) == hub_edges(old(store), top as int, width),
        hub_fences(final(store), r as int) == hub_fences(old(store), top as int),
        risen(final(store), old(store), (r as int, top as int)),
))]
pub(super) fn rise<M: Memory>(store: &mut Store<M>, scratch: &mut Scratch, top: u64) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost t = top as int;
        lemma_tables(store, t, count, width);
        lemma_directory(store, t, count, width, 0);
        lemma_hub_page_owns(store, t);
        assert(store.owns(t, 4));
        assert(level_of(word_of(store, t)) == 0);
        let ghost n = count_of(word_of(store, t));
    }
    let nook = top % PAGE == BODY;
    let next = if nook { 5 } else { top % 16 - 1 };
    let tag = if next != 0 && extent_room(next) >= DIRECTORY_MAX {
        0
    } else {
        next
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if !nook {
            assert(in_extent(t));
            lemma_extent_apart(t);
        }
    }
    let to = take_room(store, tag);
    #[cfg(verus_keep_ghost)]
    proof! {
        // The next place lists more than this one.
        lemma_fresh_dir_apart(&before, t, to as int);
        if to % PAGE == 0 {
            lemma_not_extent(to as int);
            assert(dir_max(to as int) == DIRECTORY_MAX);
        } else {
            lemma_extent_apart(to as int);
            assert(to % 16 == tag);
            assert(dir_max(to as int) == (extent_len(tag as int) - tag - 4) / 12);
        }
        assert(n < dir_max(to as int));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(before), Ghost(count), Ghost(width));
    relist(store, scratch, (top, to));
    to
}

/// Lists the directory of a hub at `dirs.0`, a lone one at level 0, again in the fresh page or
/// extent at `dirs.1`, and gives back the page or extent it leaves (a nook stays in its leaf's
/// page).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(before): Ghost<Store<M>>, Ghost(count): Ghost<int>, Ghost(width): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        old(store).id() == before.id(),
        records_kept(old(store), &before),
        hub_ok(&before, dirs.0 as int, count, width),
        level_of(word_of(&before, dirs.0 as int)) == 0,
        fresh_dir(old(store), &before, dirs.1 as int),
        hub_fits(dirs.1),
        dirs.1 % PAGE == 0 || in_extent(dirs.1 as int),
        count_of(word_of(&before, dirs.0 as int)) < dir_max(dirs.1 as int),
        in_extent(dirs.1 as int) ==> dir_max(dirs.1 as int) < DIRECTORY_MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() >= old(store).spare(),
        records_kept(final(store), &before),
        final(scratch).ready(),
        hub_ok(final(store), dirs.1 as int, count, width),
        level_of(word_of(final(store), dirs.1 as int)) == 0,
        count_of(word_of(final(store), dirs.1 as int)) == count_of(word_of(&before, dirs.0 as int)),
        hub_leaves(final(store), dirs.1 as int) == hub_leaves(&before, dirs.0 as int),
        hub_edges(final(store), dirs.1 as int, width) == hub_edges(&before, dirs.0 as int, width),
        hub_fences(final(store), dirs.1 as int) == hub_fences(&before, dirs.0 as int),
        risen(final(store), &before, (dirs.1 as int, dirs.0 as int)),
))]
pub(in crate::bucket) fn relist<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    dirs: (u64, u64),
) {
    let (top, to) = dirs;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost taken = *store;
        let ghost t = top as int;
        lemma_tables(&before, t, count, width);
        lemma_directory(&before, t, count, width, 0);
        lemma_hub_page_owns(&before, t);
        lemma_hub_page_owns(store, to as int);
        lemma_fresh_dir_apart(&before, t, to as int);
        assert(bodies_apart(t, to as int));
        if to % PAGE == 0 {
            lemma_not_extent(to as int);
        } else {
            lemma_extent_apart(to as int);
        }
        lemma_fresh_dir_kept(store, &before, to as int, t);
        lemma_directory_kept(store, &before, t);
    }
    let (n, _) = header(store, top);
    set_header(store, to, 0, 0);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost headed = *store;
        lemma_header_only(store, &taken, to as int, header_word(0, 0));
        lemma_fresh_dir_written(store, &taken, &before, to as int);
        lemma_other_page(store, &taken, to as int, t);
        lemma_directory_kept(store, &taken, t);
        assert(table(store, to as int) =~= Seq::<Entry>::empty());
    }
    copy_entries(store, scratch, (top, to), n);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fresh_dir_written(store, &headed, &before, to as int);
        lemma_other_page(store, &headed, to as int, t);
        lemma_directory_kept(store, &headed, t);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost copied = *store;
        lemma_hub_page_owns(store, t);
    }
    if top % PAGE == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_not_extent(t);
            assert(store.owns(t, PAGE as int));
        }
        store.give(Class::page(), top);
    } else if top % PAGE != BODY {
        let tag = top % 16;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(in_extent(t));
            lemma_extent_apart(t);
            assert(store.owns(t - tag, extent_len(tag as int)));
            lemma_extent_at(t - tag, tag as int);
        }
        store.give(extent_class(tag), top - tag);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let gone = vacated(t);
        if t % PAGE as int == BODY {
            assert(store.owned() =~= copied.owned().remove_keys(gone));
        } else if t % PAGE as int == 0 {
            assert(store.owned() =~= copied.owned().remove_keys(gone));
        } else {
            assert(store.owned() =~= copied.owned().remove_keys(gone));
        }
        lemma_risen(store, &copied, &before, (t, count, width), to as int, gone);
        assert(table(&copied, to as int).len() == n);
    }
}
