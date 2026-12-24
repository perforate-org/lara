//! How a bucket holds a hub: its head names the hub's top and edge count, and the bytes of the
//! hub's pages are the ones an edit of it may change.

use super::model::*;
use super::regroup;
use super::shape::*;
use super::spine;
use super::{Entry, Path};
use crate::bucket::search::word_of;
use crate::bucket::{
    Bucket, DIRECTORY_MAX, Head, Place, Spot, Tier, Want, in_place, kept_but, sits, span_of,
};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{PAGE, Store, bytes_of};
use vstd::prelude::*;

verus! {


broadcast use {lemma_aligned_end, crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

/// The bytes of `pages`.
pub(in crate::bucket) open spec fn pages_set(pages: Seq<int>) -> Set<nat>
    decreases pages.len(),
{
    if pages.len() == 0 {
        Set::empty()
    } else {
        pages_set(pages.drop_last()) + Set::<nat>::range(page_start(pages.last()) as nat, page_end(pages.last()) as nat)
    }
}

/// The bytes of `pages` are those in one of them.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(in crate::bucket) proof fn lemma_pages_set(pages: Seq<int>)
    requires
        forall|i: int| 0 <= i < pages.len() ==> 0 <= #[trigger] pages[i],
    ensures
        forall|a: nat| #[trigger] pages_set(pages).contains(a) <==> in_pages(pages, a as int),
    decreases pages.len(),
{
    if pages.len() > 0 {
        let rest = pages.drop_last();
        let last = Set::<nat>::range(page_start(pages.last()) as nat, page_end(pages.last()) as nat);
        assert(pages_set(pages) == pages_set(rest) + last);
        assert(forall|i: int| 0 <= i < rest.len() ==> rest[i] == pages[i]);
        lemma_pages_set(rest);
        assert forall|a: nat| #[trigger] pages_set(pages).contains(a) <==> in_pages(pages, a as int) by {
            if in_pages(rest, a as int) {
                let i = choose|i: int| 0 <= i < rest.len() && page_start(#[trigger] rest[i]) <= a < page_end(rest[i]);
                assert(pages[i] == rest[i]);
            }
            if in_pages(pages, a as int) {
                let i = choose|i: int| 0 <= i < pages.len() && page_start(#[trigger] pages[i]) <= a < page_end(pages[i]);
                if i < rest.len() {
                    assert(rest[i] == pages[i]);
                }
            }
            if page_start(pages.last()) <= a < page_end(pages.last()) {
                assert(pages[pages.len() - 1] == pages.last());
                assert(last.contains(a));
            }
            if last.contains(a) {
                assert(pages[pages.len() - 1] == pages.last());
            }
        }
    }
}

/// The bytes of the pages of a hub head's hub.
pub(in crate::bucket) open spec fn hub_set<M: Memory>(store: &Store<M>, head: Head) -> Set<nat> {
    match head.tier {
        Tier::Hub { directory, .. } => pages_set(hub_pages(store, directory as int)),
        _ => Set::empty(),
    }
}

/// The pages of a hub under a top at a nonnegative address are at nonnegative addresses.
pub(in crate::bucket) proof fn lemma_pages_placed<M: Memory>(store: &Store<M>, top: int)
    requires
        0 <= top,
    ensures
        forall|i: int| 0 <= i < hub_pages(store, top).len() ==> 0 <= #[trigger] hub_pages(store, top)[i],
        forall|a: nat| #[trigger] pages_set(hub_pages(store, top)).contains(a) <==> in_pages(hub_pages(store, top), a as int),
{
    let pages = hub_pages(store, top);
    let (hs, ds) = (heads(store, top), dirs(store, top));
    let ls = hub_leaves(store, top).map_values(|e: Entry| e.leaf as int);
    assert forall|i: int| 0 <= i < pages.len() implies 0 <= #[trigger] pages[i] by {
        if i < hs.len() {
            assert(pages[i] == hs[i]);
            if level_of(word_of(store, top)) == 2 && i > 0 {
                assert(hs[i] == listed(store, top)[i - 1]);
                assert(hs[i] == table(store, top)[i - 1].leaf as int);
            } else {
                assert(hs[i] == top);
            }
        } else if i < hs.len() + ds.len() {
            let x = ds[i - hs.len()];
            assert(pages[i] == x);
            if level_of(word_of(store, top)) == 2 {
                let gs = groups(store, top);
                assert(ds.contains(x));
                lemma_flat_has(gs, x);
                let u = choose|u: int| 0 <= u < gs.len() && #[trigger] gs[u].contains(x);
                let j = choose|j: int| 0 <= j < gs[u].len() && gs[u][j] == x;
                assert(gs[u] == listed(store, roots(store, top)[u]));
                assert(x == table(store, roots(store, top)[u])[j].leaf as int);
            } else if level_of(word_of(store, top)) == 1 {
                assert(x == table(store, top)[i - hs.len()].leaf as int);
            } else if level_of(word_of(store, top)) == 0 {
                assert(x == top);
            }
        } else {
            assert(pages[i] == ls[i - hs.len() - ds.len()]);
            assert(ls[i - hs.len() - ds.len()] == hub_leaves(store, top)[i - hs.len() - ds.len()].leaf as int);
        }
    }
    lemma_pages_set(pages);
}

/// The bytes of a right hub's pages are the graph's.
pub(in crate::bucket) proof fn lemma_hub_owned<M: Memory>(store: &Store<M>, head: Head, width: int)
    requires
        hub_held(store, head, width),
    ensures
        forall|x: nat| #[trigger] hub_set(store, head).contains(x) ==> store.owned().contains_key(x),
{
    if let Tier::Hub { count, directory } = head.tier {
        let top = directory as int;
        let pages = hub_pages(store, top);
        lemma_pages_placed(store, top);
        assert forall|x: nat| #[trigger] hub_set(store, head).contains(x) implies store.owned().contains_key(x) by {
            assert(in_pages(pages, x as int));
            let i = choose|i: int| 0 <= i < pages.len() && page_start(#[trigger] pages[i]) <= x < page_end(pages[i]);
            lemma_page_ok(store, top, count as int, width, i);
            lemma_hub_page_owns(store, pages[i]);
            assert(store.owned().dom().contains(x));
        }
    }
}

/// A hub head names a hub that is right, holding as many edges as it says, with values of
/// `width` bytes.
pub(in crate::bucket) open spec fn hub_held<M: Memory>(store: &Store<M>, head: Head, width: int) -> bool {
    head.tier matches Tier::Hub { count, directory } && hub_ok(store, directory as int, count as int, width)
}

/// The edges a hub head's hub holds, with values of `width` bytes.
pub(in crate::bucket) open spec fn hub_edges_of<M: Memory>(store: &Store<M>, head: Head, width: int) -> Seq<(u32, Seq<u8>)> {
    match head.tier {
        Tier::Hub { directory, .. } => hub_edges(store, directory as int, width),
        _ => Seq::empty(),
    }
}

/// A hub head can count one edge more, and its hub can take a leaf more: its top is a directory
/// or a root, or a top over roots with room for a root more.
pub(in crate::bucket) open spec fn hub_roomy<M: Memory>(store: &Store<M>, head: Head) -> bool {
    head.tier matches Tier::Hub { count, directory } && {
        &&& count < u32::MAX
        &&& level_of(word_of(store, directory as int)) <= 1 || count_of(word_of(store, directory as int)) < DIRECTORY_MAX
    }
}

/// A spot in a hub head's hub: an edge of a leaf some path leads to.
pub(in crate::bucket) open spec fn hub_spot<M: Memory>(store: &Store<M>, head: Head, spot: Spot) -> bool {
    head.tier matches Tier::Hub { directory: top, .. } && spot matches Spot::Leaf { directory, entry, leaf, index, ids } && {
        let e = entry_in(store, directory as int, entry as int);
        &&& leads_to(store, top as int, directory, entry)
        &&& e.leaf == leaf
        &&& e.ids == ids
        &&& index < e.sorted + e.tail
    }
}

/// The edge at a spot in a hub, with values of `width` bytes.
pub(in crate::bucket) open spec fn spot_edge<M: Memory>(store: &Store<M>, spot: Spot, width: int) -> (u32, Seq<u8>) {
    match spot {
        Spot::Leaf { directory, entry, index, .. } =>
            leaf_edges(store, entry_in(store, directory as int, entry as int), width)[index as int],
        Spot::Index(_) => (0, Seq::empty()),
    }
}

/// The edges of the leaf of a spot in a hub, with values of `width` bytes.
pub(in crate::bucket) open spec fn spot_run<M: Memory>(store: &Store<M>, spot: Spot, width: int) -> Seq<(u32, Seq<u8>)> {
    match spot {
        Spot::Leaf { directory, entry, .. } => leaf_edges(store, entry_in(store, directory as int, entry as int), width),
        Spot::Index(_) => Seq::empty(),
    }
}

/// An edge at a spot [`super::find`] gives is one the hub holds.
pub(in crate::bucket) proof fn lemma_spot_held<M: Memory>(store: &Store<M>, top: int, spot: Spot, width: int)
    requires
        spot matches Spot::Leaf { directory, entry, .. } && {
            let e = entry_in(store, directory as int, entry as int);
            exists|i: int| 0 <= i < hub_leaves(store, top).len() && #[trigger] hub_leaves(store, top)[i] == e
        },
        spot matches Spot::Leaf { directory, entry, index, .. } && {
            let e = entry_in(store, directory as int, entry as int);
            index < e.sorted + e.tail
        },
    ensures
        hub_edges(store, top, width).contains(spot_edge(store, spot, width)),
{
    if let Spot::Leaf { directory, entry, index, .. } = spot {
        let e = entry_in(store, directory as int, entry as int);
        let leaves = hub_leaves(store, top);
        let seqs = leaves.map_values(|f: Entry| leaf_edges(store, f, width));
        let i = choose|i: int| 0 <= i < leaves.len() && #[trigger] leaves[i] == e;
        assert(seqs[i] == leaf_edges(store, e, width));
        assert(seqs[i][index as int] == spot_edge(store, spot, width));
        assert(seqs[i].contains(spot_edge(store, spot, width)));
        lemma_flat_has(seqs, spot_edge(store, spot, width));
    }
}

/// A hub none of whose leaves holds an edge `want` admits for `target` holds none.
pub(in crate::bucket) proof fn lemma_none_held<M: Memory>(store: &Store<M>, top: int, width: int, want: Want<'_>, target: u32)
    requires
        forall|i: int| 0 <= i < hub_leaves(store, top).len()
            ==> #[trigger] lacks_wanted(store, hub_leaves(store, top)[i], width, want, target),
    ensures
        forall|k: int| 0 <= k < hub_edges(store, top, width).len() ==> !want.admits(#[trigger] hub_edges(store, top, width)[k], target),
{
    let leaves = hub_leaves(store, top);
    let seqs = leaves.map_values(|f: Entry| leaf_edges(store, f, width));
    assert forall|k: int| 0 <= k < hub_edges(store, top, width).len() implies !want.admits(#[trigger] hub_edges(store, top, width)[k], target) by {
        let x = hub_edges(store, top, width)[k];
        assert(seqs.flatten().contains(x));
        lemma_flat_has(seqs, x);
        let i = choose|i: int| 0 <= i < seqs.len() && #[trigger] seqs[i].contains(x);
        let j = choose|j: int| 0 <= j < seqs[i].len() && seqs[i][j] == x;
        assert(lacks_wanted(store, leaves[i], width, want, target));
        assert(leaf_edges(store, leaves[i], width)[j] == x);
    }
}

/// A head at `place` takes only bytes `before` holds.
pub(in crate::bucket) open spec fn place_held<M: Memory>(before: &Store<M>, place: Place) -> bool {
    !(place is Record) ==> before.owns(span_of(place).0, span_of(place).1)
}

/// A hub grown from the one under `tops.1` to the one under `tops.0` changed only the bytes of
/// the pages it has now, none of them a head's at `place` when none of the pages it had were.
pub(in crate::bucket) proof fn lemma_grown_place<M: Memory>(after: &Store<M>, before: &Store<M>, tops: (int, int), place: Place)
    requires
        0 <= tops.0,
        0 <= tops.1,
        hub_grown(after, before, tops),
        place_held(before, place),
        forall|x: nat| #[trigger] pages_set(hub_pages(before, tops.1)).contains(x) ==> !in_place(place, x as int),
    ensures
        kept_but(after, before, pages_set(hub_pages(after, tops.0)), place),
        forall|x: nat| #[trigger] pages_set(hub_pages(after, tops.0)).contains(x) ==> !in_place(place, x as int),
        pages_set(hub_pages(before, tops.1)).subset_of(pages_set(hub_pages(after, tops.0))),
        forall|x: nat| #[trigger] pages_set(hub_pages(after, tops.0)).contains(x)
            ==> pages_set(hub_pages(before, tops.1)).contains(x) || !before.owned().contains_key(x),
{
    reveal(hub_grown);
    let old_pages = hub_pages(before, tops.1);
    let pages = hub_pages(after, tops.0);
    lemma_pages_placed(before, tops.1);
    lemma_pages_placed(after, tops.0);
    assert forall|x: nat| #[trigger] before.owned().contains_key(x) && !pages_set(pages).contains(x) && !in_place(place, x as int)
        implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
        if in_pages(old_pages, x as int) {
            let i = choose|i: int| 0 <= i < old_pages.len() && page_start(#[trigger] old_pages[i]) <= x < page_end(old_pages[i]);
            lemma_page_in(pages, old_pages[i], x as int);
        }
    }
    assert forall|x: nat| #[trigger] pages_set(old_pages).contains(x) implies pages_set(pages).contains(x) by {
        let i = choose|i: int| 0 <= i < old_pages.len() && page_start(#[trigger] old_pages[i]) <= x < page_end(old_pages[i]);
        lemma_page_in(pages, old_pages[i], x as int);
    }
    assert forall|x: nat| #[trigger] pages_set(pages).contains(x) && !pages_set(old_pages).contains(x)
        implies !before.owned().contains_key(x) by {
        let i = choose|i: int| 0 <= i < pages.len() && page_start(#[trigger] pages[i]) <= x < page_end(pages[i]);
        lemma_old_or_fresh(before, old_pages, pages[i], x);
    }
    assert forall|x: nat| #[trigger] pages_set(pages).contains(x) implies !in_place(place, x as int) by {
        let i = choose|i: int| 0 <= i < pages.len() && page_start(#[trigger] pages[i]) <= x < page_end(pages[i]);
        lemma_old_or_fresh(before, old_pages, pages[i], x);
        if in_pages(old_pages, x as int) {
            assert(pages_set(old_pages).contains(x));
        } else {
            if !(place is Record) {
                let (at, len) = span_of(place);
                if at <= x < at + len {
                    assert(before.owned().dom().contains(x));
                }
            }
        }
    }
}

/// A right hub stays the same hub through a write that keeps the graph's bytes and the bytes of
/// its pages.
pub(in crate::bucket) proof fn lemma_hub_apart<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int))
    requires
        0 <= hub.0,
        hub_ok(before, hub.0, hub.1, hub.2),
        after.owned().dom() == before.owned().dom(),
        forall|x: nat| #[trigger] pages_set(hub_pages(before, hub.0)).contains(x) && before.owned().contains_key(x)
            ==> after.owned()[x] == before.owned()[x],
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_pages(after, hub.0) == hub_pages(before, hub.0),
        hub_edges(after, hub.0, hub.2) == hub_edges(before, hub.0, hub.2),
        pages_set(hub_pages(after, hub.0)) == pages_set(hub_pages(before, hub.0)),
{
    let pages = hub_pages(before, hub.0);
    lemma_pages_placed(before, hub.0);
    assert forall|i: int| 0 <= i < pages.len() implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, hub.0, hub.1, hub.2, i);
        lemma_hub_page_owns(before, pages[i]);
        assert forall|a: nat| pages[i] <= a < body_end(pages[i]) && !Set::<nat>::empty().contains(a)
            implies #[trigger] after.owned()[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            assert(in_pages(pages, a as int));
            assert(pages_set(pages).contains(a));
        }
    }
    spine::lemma_hub_kept(after, before, hub);
}

/// A right hub stays the same hub when the graph gives back bytes apart from its pages.
pub(in crate::bucket) proof fn lemma_hub_given<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), given: Set<nat>)
    requires
        0 <= hub.0,
        hub_ok(before, hub.0, hub.1, hub.2),
        after.owned() == before.owned().remove_keys(given),
        forall|x: nat| #[trigger] given.contains(x) ==> !pages_set(hub_pages(before, hub.0)).contains(x),
    ensures
        hub_ok(after, hub.0, hub.1, hub.2),
        hub_pages(after, hub.0) == hub_pages(before, hub.0),
        hub_edges(after, hub.0, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_leaves(after, hub.0) == hub_leaves(before, hub.0),
        word_of(after, hub.0) == word_of(before, hub.0),
{
    let pages = hub_pages(before, hub.0);
    lemma_pages_placed(before, hub.0);
    assert forall|i: int| 0 <= i < pages.len() implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
        lemma_page_ok(before, hub.0, hub.1, hub.2, i);
        lemma_hub_page_owns(before, pages[i]);
        assert forall|a: nat| page_start(pages[i]) <= a < page_end(pages[i]) && before.owned().contains_key(a)
            implies #[trigger] after.owned().contains_key(a) by {
            assert(in_pages(pages, a as int));
            assert(pages_set(pages).contains(a));
            assert(!given.contains(a));
        }
        assert forall|a: nat| pages[i] <= a < body_end(pages[i]) && !Set::<nat>::empty().contains(a)
            implies #[trigger] after.owned()[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            assert(in_pages(pages, a as int));
            assert(pages_set(pages).contains(a));
            assert(!given.contains(a));
        }
    }
    spine::lemma_hub_kept(after, before, hub);
}

/// The leaf of a spot in a right hub: a path leads to it, it is right, and the spot's value lies
/// in its page.
pub(super) proof fn lemma_spot_leaf<M: Memory>(store: &Store<M>, head: Head, spot: Spot, width: int) -> (path: Path)
    requires
        hub_held(store, head, width),
        hub_spot(store, head, spot),
    ensures
        head.tier matches Tier::Hub { directory: top, .. } && spot matches Spot::Leaf { directory, entry, leaf, index, ids } && {
            let e = entry_in(store, directory as int, entry as int);
            &&& path_ok(store, top as int, path)
            &&& path.directory == directory
            &&& path.leaf == entry
            &&& leaf_ok(store, e, width)
            &&& leaf == e.leaf
            &&& ids == e.ids
            &&& index < leaf_cap_of(width, ids)
            &&& leaf + PAGE <= u64::MAX
            &&& store.owns((leaf_arrays(leaf, width, ids).1 + width * index) as int, width)
            &&& spot_edge(store, spot, width).1 == bytes_of(store.owned(), (leaf_arrays(leaf, width, ids).1 + width * index) as nat, width as nat)
        },
{
    if let (Tier::Hub { count, directory: top }, Spot::Leaf { directory, entry, leaf, index, ids }) = (head.tier, spot) {
        let path = lemma_path_of(store, top as int, directory, entry);
        lemma_path(store, top as int, count as int, width, path);
        let e = entry_in(store, directory as int, entry as int);
        let n = e.sorted + e.tail;
        lemma_leaf(width, n, ids);
        crate::bucket::run::lemma_item_bounds(leaf_arrays(leaf, width, ids), n, width, index as int);
        let at = leaf_arrays(leaf, width, ids).1 + width * index;
        assert forall|x: nat| at <= x < at + width implies #[trigger] store.owned().dom().contains(x) by {
            assert(leaf <= x < leaf + PAGE);
        }
        path
    } else {
        arbitrary()
    }
}

/// Every value a hub holds is `width` bytes.
pub(in crate::bucket) proof fn lemma_hub_wide<M: Memory>(store: &Store<M>, top: int, width: int)
    requires
        0 <= width,
    ensures
        forall|k: int| 0 <= k < hub_edges(store, top, width).len() ==> (#[trigger] hub_edges(store, top, width)[k]).1.len() == width,
{
    let leaves = hub_leaves(store, top);
    let seqs = leaves.map_values(|f: Entry| leaf_edges(store, f, width));
    assert forall|k: int| 0 <= k < hub_edges(store, top, width).len() implies (#[trigger] hub_edges(store, top, width)[k]).1.len() == width by {
        let x = hub_edges(store, top, width)[k];
        assert(seqs.flatten().contains(x));
        lemma_flat_has(seqs, x);
        let i = choose|i: int| 0 <= i < seqs.len() && #[trigger] seqs[i].contains(x);
        let j = choose|j: int| 0 <= j < seqs[i].len() && seqs[i][j] == x;
        assert(seqs[i] == leaf_edges(store, leaves[i], width));
    }
}

} // verus!

verus! {

/// The edge at a spot of a hub is one the hub holds, its value `width` bytes.
pub(in crate::bucket) proof fn lemma_spot_in<M: Memory>(store: &Store<M>, head: Head, spot: Spot, width: int)
    requires
        hub_held(store, head, width),
        hub_spot(store, head, spot),
    ensures
        hub_edges_of(store, head, width).contains(spot_edge(store, spot, width)),
        spot_edge(store, spot, width).1.len() == width,
{
    let path = lemma_spot_leaf(store, head, spot, width);
    if let (Tier::Hub { count, directory: top }, Spot::Leaf { directory, entry, index, .. }) = (head.tier, spot) {
        lemma_path(store, top as int, count as int, width, path);
        let e = entry_in(store, directory as int, entry as int);
        let i = path_pos(store, top as int, path);
        assert(hub_leaves(store, top as int)[i] == e);
        lemma_spot_held(store, top as int, spot, width);
    }
}

/// A right hub whose pages' bytes are all kept is the same hub, holding the same edges.
#[verifier::spinoff_prover]
pub(in crate::bucket) proof fn lemma_hub_frame<M: Memory>(after: &Store<M>, before: &Store<M>, head: Head, width: int)
    requires
        hub_held(before, head, width),
        forall|x: nat| #[trigger] hub_set(before, head).contains(x)
            ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
    ensures
        hub_held(after, head, width),
        hub_set(after, head) == hub_set(before, head),
        hub_edges_of(after, head, width) == hub_edges_of(before, head, width),
        hub_roomy(after, head) == hub_roomy(before, head),
{
    if let Tier::Hub { count, directory } = head.tier {
        let top = directory as int;
        lemma_pages_placed(before, top);
        assert(hub_pages(before, top)[0] == top);
        lemma_page_ok(before, top, count as int, width, 0);
        lemma_hub_page_owns(before, top);
        assert forall|a: nat| top <= a < top + 4 implies #[trigger] before.owned().contains_key(a)
            && after.owned()[a] == before.owned()[a] by {
            assert(in_pages(hub_pages(before, top), a as int));
            assert(hub_set(before, head).contains(a));
            lemma_hub_owned(before, head, width);
        }
        assert(top >= 0 && top as nat == top);
        assert forall|a: nat| top as nat <= a < top as nat + 4 implies #[trigger] before.owned().contains_key(a)
            && after.owned()[a] == before.owned()[a] by {
            assert(top <= a < top + 4);
        }
        crate::record::lemma_kept(after.owned(), before.owned(), top as nat, 4);
        assert(word_of(after, top) == word_of(before, top));
    }
    if let Tier::Hub { count, directory } = head.tier {
        let top = directory as int;
        let pages = hub_pages(before, top);
        assert forall|x: nat| #[trigger] pages_set(pages).contains(x)
            implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
            assert(hub_set(before, head).contains(x));
        }
        lemma_pages_placed(before, top);
        assert forall|i: int| 0 <= i < pages.len() implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
            assert forall|a: nat| page_start(pages[i]) <= a < page_end(pages[i]) implies #[trigger] pages_set(pages).contains(a) by {
                assert(in_pages(pages, a as int));
            }
            lemma_set_kept(after, before, pages_set(pages), pages[i]);
        }
        spine::lemma_hub_kept(after, before, (top, count as int, width));
    }
}

/// A spot of a right hub whose bytes are all kept is a spot of it still, at the same edge.
pub(in crate::bucket) proof fn lemma_spot_kept<M: Memory>(after: &Store<M>, before: &Store<M>, head: Head, spot: Spot, width: int)
    requires
        hub_held(before, head, width),
        hub_spot(before, head, spot),
        forall|x: nat| #[trigger] hub_set(before, head).contains(x)
            ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
    ensures
        hub_spot(after, head, spot),
        spot_edge(after, spot, width) == spot_edge(before, spot, width),
        spot_run(after, spot, width) == spot_run(before, spot, width),
{
    lemma_hub_frame(after, before, head, width);
    if let (Tier::Hub { count, directory: t }, Spot::Leaf { directory, entry, .. }) = (head.tier, spot) {
        let top = t as int;
        let pages = hub_pages(before, top);
        assert forall|x: nat| #[trigger] pages_set(pages).contains(x)
            implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
            assert(hub_set(before, head).contains(x));
        }
        lemma_pages_placed(before, top);
        lemma_pages(before, top, count as int, width);
        assert forall|i: int| 0 <= i < pages.len() implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
            assert forall|a: nat| page_start(pages[i]) <= a < page_end(pages[i]) implies #[trigger] pages_set(pages).contains(a) by {
                assert(in_pages(pages, a as int));
            }
            lemma_set_kept(after, before, pages_set(pages), pages[i]);
        }
        spine::lemma_hub_kept(after, before, (top, count as int, width));
        let p = lemma_path_of(before, top, directory, entry);
        lemma_path(before, top, count as int, width, p);
        let r = path_r(before, top, p);
        lemma_tables(before, top, count as int, width);
        lemma_directory(before, top, count as int, width, r);
        assert(pages[dir_at(before, top, r)] == directory_of(before, top, r));
        assert(page_kept(after, before, pages[dir_at(before, top, r)], Set::empty()));
        lemma_directory_kept(after, before, directory_of(before, top, r));
        if p.root is Some {
            assert(word_of(after, roots(before, top)[path_u(p)]) == word_of(before, roots(before, top)[path_u(p)]));
        }
        assert(path_ok(after, top, p));
        lemma_leads_to(after, top, p);
        lemma_path(after, top, count as int, width, p);
        assert(path_pos(after, top, p) == path_pos(before, top, p));
        assert(entry_in(after, directory as int, entry as int) == entry_in(before, directory as int, entry as int));
    }
}

/// A leaf a right hub lists, whose bytes are all kept, it lists still.
pub(in crate::bucket) proof fn lemma_leads_kept<M: Memory>(after: &Store<M>, before: &Store<M>, head: Head, at: (u64, u32), width: int)
    requires
        hub_held(before, head, width),
        head.tier matches Tier::Hub { directory: top, .. } && leads_to(before, top as int, at.0, at.1),
        forall|x: nat| #[trigger] hub_set(before, head).contains(x)
            ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
    ensures
        head.tier matches Tier::Hub { directory: top, .. } && leads_to(after, top as int, at.0, at.1),
{
    lemma_hub_frame(after, before, head, width);
    if let Tier::Hub { count, directory: t } = head.tier {
        let top = t as int;
        let pages = hub_pages(before, top);
        lemma_pages_placed(before, top);
        lemma_pages(before, top, count as int, width);
        assert forall|i: int| 0 <= i < pages.len() implies page_kept(after, before, #[trigger] pages[i], Set::empty()) by {
            assert forall|a: nat| page_start(pages[i]) <= a < page_end(pages[i]) implies #[trigger] pages_set(pages).contains(a) by {
                assert(in_pages(pages, a as int));
            }
            assert forall|x: nat| #[trigger] pages_set(pages).contains(x)
                implies after.owned().contains_key(x) && after.owned()[x] == before.owned()[x] by {
                assert(hub_set(before, head).contains(x));
            }
            lemma_set_kept(after, before, pages_set(pages), pages[i]);
        }
        spine::lemma_hub_kept(after, before, (top, count as int, width));
        let p = lemma_path_of(before, top, at.0, at.1);
        lemma_path(before, top, count as int, width, p);
        let r = path_r(before, top, p);
        lemma_tables(before, top, count as int, width);
        lemma_directory(before, top, count as int, width, r);
        assert(pages[dir_at(before, top, r)] == directory_of(before, top, r));
        lemma_directory_kept(after, before, directory_of(before, top, r));
        if p.root is Some {
            assert(word_of(after, roots(before, top)[path_u(p)]) == word_of(before, roots(before, top)[path_u(p)]));
        }
        assert(path_ok(after, top, p));
        lemma_leads_to(after, top, p);
    }
}

/// Two pages that start on a page boundary and share a byte are one.
proof fn lemma_same_page(p: int, q: int, a: int)
    requires
        p % PAGE as int == 0,
        q % PAGE as int == 0,
        p <= a < p + PAGE,
        q <= a < q + PAGE,
    ensures
        p == q,
{
    assert(p == q) by (nonlinear_arith)
        requires
            p % 4096 == 0,
            q % 4096 == 0,
            p <= a < p + 4096,
            q <= a < q + 4096;
}

/// Pages each on a page boundary and no two the same have a page's worth of bytes each.
pub(in crate::bucket) proof fn lemma_whole_pages(pages: Seq<int>)
    requires
        forall|i: int| 0 <= i < pages.len() ==> 0 <= #[trigger] pages[i] && pages[i] % PAGE as int == 0,
        forall|i: int, j: int| 0 <= i < j < pages.len() ==> #[trigger] pages[i] != #[trigger] pages[j],
    ensures
        pages_set(pages).len() == pages.len() * PAGE,
    decreases pages.len(),
{
    broadcast use {vstd::set_lib::range_set_properties, vstd::set_lib::lemma_set_disjoint_lens};
    if pages.len() > 0 {
        let rest = pages.drop_last();
        let p = pages.last();
        assert(pages[pages.len() - 1] == p);
        assert(forall|i: int| 0 <= i < rest.len() ==> rest[i] == pages[i]);
        lemma_whole_pages(rest);
        lemma_pages_set(rest);
        assert(page_start(p) == p && page_end(p) == p + PAGE);
        let last = Set::<nat>::range(p as nat, (p + PAGE) as nat);
        assert(pages_set(pages) == pages_set(rest) + last);
        assert forall|a: nat| pages_set(rest).contains(a) implies !last.contains(a) by {
            assert(in_pages(rest, a as int));
            let i = choose|i: int| 0 <= i < rest.len() && page_start(#[trigger] rest[i]) <= a < page_end(rest[i]);
            assert(pages[i] != pages[pages.len() - 1]);
            if last.contains(a) {
                lemma_same_page(rest[i], p, a as int);
            }
        }
        assert(pages_set(rest).disjoint(last));
        assert(last.len() == PAGE);
    }
}

/// A right hub has no more leaves than its memory has pages: each leaf is a page of its own.
pub(super) proof fn lemma_leaves_few<M: Memory>(store: &Store<M>, top: int, count: int, width: int)
    requires
        hub_ok(store, top, count, width),
        forall|a: nat| #[trigger] store.owned().dom().contains(a) ==> a < store.backed(),
    ensures
        hub_leaves(store, top).len() * PAGE <= store.backed(),
{
    broadcast use vstd::set_lib::range_set_properties;
    let pages = hub_pages(store, top);
    let leaves = hub_leaves(store, top);
    let ls = leaves.map_values(|e: Entry| e.leaf as int);
    let skip = heads(store, top).len() + dirs(store, top).len();
    assert(pages == heads(store, top) + dirs(store, top) + ls);
    assert forall|i: int| 0 <= i < ls.len() implies #[trigger] ls[i] == pages[skip + i] by {}
    assert forall|i: int| 0 <= i < ls.len() implies 0 <= #[trigger] ls[i] && ls[i] % PAGE as int == 0 by {
        assert(leaf_ok(store, leaves[i], width));
    }
    assert forall|i: int, j: int| 0 <= i < j < ls.len() implies #[trigger] ls[i] != #[trigger] ls[j] by {
        assert(pages[skip + i] != pages[skip + j]);
    }
    lemma_whole_pages(ls);
    lemma_pages_placed(store, top);
    lemma_pages_set(ls);
    let all = Set::<nat>::range(0, store.backed());
    assert forall|a: nat| #[trigger] pages_set(ls).contains(a) implies all.contains(a) by {
        let i = choose|i: int| 0 <= i < ls.len() && page_start(#[trigger] ls[i]) <= a < page_end(ls[i]);
        assert(pages[skip + i] == ls[i]);
        lemma_page_ok(store, top, count, width, skip + i);
        lemma_hub_page_owns(store, pages[skip + i]);
        assert(store.owned().dom().contains(a));
    }
    vstd::set_lib::lemma_len_subset(pages_set(ls), all);
}

/// Sequences of at most `most` each flatten to at most `most` for each.
pub(in crate::bucket) proof fn lemma_flat_most<A>(seqs: Seq<Seq<A>>, most: int)
    requires
        forall|i: int| 0 <= i < seqs.len() ==> #[trigger] seqs[i].len() <= most,
    ensures
        seqs.flatten().len() <= seqs.len() * most,
    decreases seqs.len(),
{
    if seqs.len() > 0 {
        let rest = seqs.drop_first();
        assert(forall|i: int| 0 <= i < rest.len() ==> rest[i] == seqs[i + 1]);
        lemma_flat_most(rest, most);
        assert(seqs[0].len() <= most);
        assert(seqs.len() * most == rest.len() * most + most) by (nonlinear_arith)
            requires
                seqs.len() == rest.len() + 1;
    }
}

/// A right hub holds at most half as many edges as its pages have bytes: a leaf holds at
/// most half a page's, and the leaves are pages of their own.
pub(in crate::bucket) proof fn lemma_hub_few<M: Memory>(store: &Store<M>, head: Head, width: int)
    requires
        hub_held(store, head, width),
    ensures
        2 * hub_edges_of(store, head, width).len() <= hub_set(store, head).len(),
{
    if let Tier::Hub { count, directory } = head.tier {
        let top = directory as int;
        let pages = hub_pages(store, top);
        let leaves = hub_leaves(store, top);
        let ls = leaves.map_values(|e: Entry| e.leaf as int);
        let skip = heads(store, top).len() + dirs(store, top).len();
        assert(pages == heads(store, top) + dirs(store, top) + ls);
        assert forall|i: int| 0 <= i < ls.len() implies #[trigger] ls[i] == pages[skip + i] by {}
        assert forall|i: int| 0 <= i < ls.len() implies 0 <= #[trigger] ls[i] && ls[i] % PAGE as int == 0 by {
            assert(leaf_ok(store, leaves[i], width));
        }
        assert forall|i: int, j: int| 0 <= i < j < ls.len() implies #[trigger] ls[i] != #[trigger] ls[j] by {
            assert(pages[skip + i] != pages[skip + j]);
        }
        lemma_whole_pages(ls);
        lemma_pages_placed(store, top);
        lemma_pages_set(ls);
        assert forall|a: nat| #[trigger] pages_set(ls).contains(a) implies hub_set(store, head).contains(a) by {
            let i = choose|i: int| 0 <= i < ls.len() && page_start(#[trigger] ls[i]) <= a < page_end(ls[i]);
            assert(pages[skip + i] == ls[i]);
            assert(in_pages(pages, a as int));
        }
        vstd::set_lib::lemma_len_subset(pages_set(ls), hub_set(store, head));
        let es = leaves.map_values(|e: Entry| leaf_edges(store, e, width));
        assert forall|i: int| 0 <= i < es.len() implies #[trigger] es[i].len() <= 2048 by {
            let e = leaves[i];
            assert(leaf_ok(store, e, width));
            let cap = leaf_cap_of(width, e.ids);
            let z = e.ids.size();
            assert(cap == 4032int / (z + width));
            assert(cap <= 2016) by (nonlinear_arith)
                requires
                    0 <= width,
                    z >= 2,
                    cap == 4032int / (z + width);
            assert(es[i] == leaf_edges(store, e, width));
            assert(es[i].len() == e.sorted + e.tail);
        }
        lemma_flat_most(es, 2048);
    }
}

/// The run of a spot in a hub, its leaf's edges, holds the edge at the spot, lists the spots
/// around it in order, and is a part of what the hub holds.
pub(in crate::bucket) proof fn lemma_spot_run<M: Memory>(store: &Store<M>, head: Head, spot: Spot, width: int)
    requires
        hub_held(store, head, width),
        hub_spot(store, head, spot),
    ensures
        spot.rank() < spot_run(store, spot, width).len() <= hub_edges_of(store, head, width).len(),
        head.tier matches Tier::Hub { count, .. } && hub_edges_of(store, head, width).len() == count,
        forall|k: int| 0 <= k < spot_run(store, spot, width).len() ==> hub_spot(store, head, #[trigger] spot.nth(k))
            && spot_edge(store, spot.nth(k), width) == spot_run(store, spot, width)[k],
        forall|y: (u32, Seq<u8>)| #[trigger] spot_run(store, spot, width).to_multiset().count(y)
            <= hub_edges_of(store, head, width).to_multiset().count(y),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let path = lemma_spot_leaf(store, head, spot, width);
    if let (Tier::Hub { count, directory: top }, Spot::Leaf { directory, entry, .. }) = (head.tier, spot) {
        lemma_path(store, top as int, count as int, width, path);
        let e = entry_in(store, directory as int, entry as int);
        let i = path_pos(store, top as int, path);
        lemma_leaf(width, e.sorted + e.tail, e.ids);
        let ls = hub_leaves(store, top as int).map_values(|e: Entry| leaf_edges(store, e, width));
        let run = spot_run(store, spot, width);
        assert(ls[i] == run);
        assert(run.len() == e.sorted + e.tail);
        lemma_flat_bounds(ls, i);
        let none = Seq::<(u32, Seq<u8>)>::empty();
        lemma_flat_multiset(ls, i, none);
        assert forall|y: (u32, Seq<u8>)| #[trigger] run.to_multiset().count(y)
            <= hub_edges_of(store, head, width).to_multiset().count(y) by {
            assert(ls.update(i, none).flatten().to_multiset().add(run.to_multiset()).count(y)
                == ls.flatten().to_multiset().add(none.to_multiset()).count(y));
        }
    }
}

impl Bucket {
    /// A hub bucket whose hub was edited in its pages alone, and whose count changed, still fits
    /// its place, and its place was not written.
    pub(super) proof fn lemma_hub_edited<M: Memory>(self, mid: &Store<M>, before: &Store<M>, node: int, was: Bucket)
        requires
            self.place_of() == was.place_of(),
            self.head_of().spec_key() == was.head_of().spec_key(),
            was.head_of().tier matches Tier::Hub { directory: top, .. } && self.head_of().tier matches Tier::Hub { directory, .. }
                && directory == top && hub_frame(mid, before, top as int) && hub_pages(mid, top as int) == hub_pages(before, top as int),
            was.head_of().fits(was.place_of().slot_of()),
            sits(before, node, was.place_of()),
            forall|i: int| #[trigger] mid.spec_record_at(i) == before.spec_record_at(i),
            mid.nodes() == before.nodes(),
        ensures
            self.head_of().fits(self.place_of().slot_of()),
            sits(mid, node, self.place_of()),
            hub_set(mid, self.head_of()) == hub_set(before, was.head_of()),
            kept_but(mid, before, hub_set(before, was.head_of()), self.place_of()),
    {
        let slot = self.place_of().slot_of();
        crate::bucket::lemma_fitted(was.head_of(), slot);
        crate::bucket::head::lemma_least(was.head_of());
        was.head_of().lemma_hub(slot);
        self.head_of().lemma_hub(slot);
        let region = hub_set(before, was.head_of());
        if let Tier::Hub { directory: top, .. } = was.head_of().tier {
            lemma_pages_placed(before, top as int);
        }
        assert forall|x: nat| #[trigger] before.owned().contains_key(x) && !region.contains(x) && !in_place(self.place_of(), x as int)
            implies mid.owned().contains_key(x) && mid.owned()[x] == before.owned()[x] by {
            assert(before.owned().dom().contains(x));
        }
        assert forall|x: nat| #[trigger] mid.owned().contains_key(x) && !before.owned().contains_key(x)
            implies region.contains(x) by {
            assert(mid.owned().dom().contains(x));
        }
        if !(self.place_of() is Record) {
            let (at, len) = span_of(self.place_of());
            assert forall|k: nat| at <= k < at + len implies #[trigger] mid.owned().dom().contains(k) by {
                assert(before.owned().dom().contains(k));
            }
        }
    }
}

} // verus!
