//! Taking the edges out of a hub of one leaf under a lone directory, which removals left small
//! enough to move to an array or its head: the leaf's tail is merged, its edges are read whole,
//! and the leaf and directory pages go back to the store.

#[cfg(verus_keep_ghost)]
use super::Path;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Entry, header, merge_tail, values_of};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::{bucket_ok, stored, took_run};
#[cfg(verus_keep_ghost)]
use crate::bucket::run::lemma_pairs_read;
#[cfg(verus_keep_ghost)]
use crate::bucket::search::nth_of;
use crate::bucket::seat::{extent_class, is_extent};
use crate::bucket::{Bucket, Scratch, Tier};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Head, pairs, records_kept, sorted};
use crate::edge::Width;
use crate::store::ids::Ids;
use crate::store::memory::Memory;
use crate::store::{Class, PAGE, Store};

#[cfg(verus_keep_ghost)]
verus! {

/// The hub of `head` has one leaf, under a lone directory.
pub(in crate::bucket) open spec fn lone_hub<M: Memory>(store: &Store<M>, head: Head) -> bool {
    head.tier matches Tier::Hub { directory, .. } && {
        &&& level_of(word_of(store, directory as int)) == 0
        &&& count_of(word_of(store, directory as int)) == 1
    }
}

/// The lone leaf of the hub of `head`, its tail merged (`after`), is `e`: right, sorted whole,
/// holding the hub's edges, as many as the head counts and those `before` held; the hub's pages
/// are its directory's and `e`'s, and nothing outside them changed.
pub(in crate::bucket) open spec fn lone_merged<M: Memory>(after: &Store<M>, before: &Store<M>, head: Head, e: Entry, width: int) -> bool {
    head.tier matches Tier::Hub { count, directory } && {
        &&& leaf_ok(after, e, width)
        &&& e.tail == 0
        &&& e.sorted == count
        &&& leaf_edges(after, e, width).to_multiset() == hub_edges(before, directory as int, width).to_multiset()
        &&& hub_pages(before, directory as int) == seq![directory as int, e.leaf as int]
        &&& hub_page_ok(after, directory as int)
        &&& directory % PAGE == BODY ==> directory == e.leaf + BODY
        &&& in_extent(directory as int) ==> off_page(directory - directory % 16, page_end(directory as int), e.leaf as int)
        &&& directory != e.leaf
        &&& hub_frame(after, before, directory as int)
    }
}

} // verus!

/// How tall a hub bucket stands ([`Bucket::stature`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(in crate::bucket) enum Stature {
    /// One leaf under a lone directory.
    Lone,
    /// Leaves under one directory.
    Flat,
    /// Directories under a root, which may come down to one directory.
    Tall,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// How tall the bucket, a hub, stands: one leaf under a lone directory, other leaves under one
    /// directory, or directories under a root.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            bucket_ok(store, node, *self, width),
            self.head_of().tier is Hub,
        ensures
            (r is Lone) == lone_hub(store, self.head_of()),
    ))]
    pub(in crate::bucket) fn stature<M: Memory>(&self, store: &Store<M>) -> Stature {
        let Tier::Hub { directory, .. } = self.head.tier else {
            return Stature::Flat;
        };
        match header(store, directory) {
            (1, 0) => Stature::Lone,
            (_, 0) => Stature::Flat,
            _ => Stature::Tall,
        }
    }

    /// Merges the tail of the lone leaf of the bucket, a hub with values of `width`, and returns
    /// the leaf's entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            bucket_ok(old(store), node, *self, width),
            stored(old(store), node, *self),
            self.head_of().tier is Hub,
            lone_hub(old(store), self.head_of()),
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() == old(store).spare(),
            records_kept(final(store), old(store)),
            final(scratch).ready(),
            took_run(final(store), old(store), node, (*self, *self), width, Seq::empty()),
            lone_merged(final(store), old(store), self.head_of(), r, width.size() as int),
    ))]
    pub(in crate::bucket) fn merge_lone<M: Memory>(
        &self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        width: Width,
    ) -> Entry {
        let Tier::Hub { directory: top, .. } = self.head.tier else {
            return Entry {
                fence: 0,
                leaf: 0,
                sorted: 0,
                tail: 0,
                ids: Ids::Long,
            };
        };
        let w = width.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost count = match self.head.tier {
                Tier::Hub { count, .. } => count as int,
                _ => 0,
            };
            let ghost wi = w as int;
            let ghost path = Path { upper: None, root: None, directory: top, leaves: 1, leaf: 0 };
            self.lemma_hub_kept(store, node, width);
            lemma_tables(store, top as int, count, wi);
            lemma_directory(store, top as int, count, wi, 0);
            assert(path_ok(store, top as int, path));
            lemma_path(store, top as int, count, wi, path);
        }
        let mut entry = Entry::read(store, top, 0);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(top as int), Ghost(count), Ghost(path));
        merge_tail(store, scratch, (top, 0), &mut entry, w);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lone_merged(store, old(store), (top as int, count, wi), path, entry);
            self.lemma_hub_joined(store, old(store), node, width);
        }
        entry
    }
}

/// Reads the edges of the leaf of `e`, sorted whole, into `targets`, `e.ids` wide, and `values`,
/// `width` bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        leaf_ok(store, e, width as int),
        e.tail == 0,
        old(targets)@.len() == e.ids.off(e.sorted as int),
        old(values)@.len() == width * e.sorted,
    ensures
        pairs(e.ids.all(final(targets)@), final(values)@, width as int) == leaf_edges(store, e, width as int),
        sorted(pairs(e.ids.all(final(targets)@), final(values)@, width as int)),
))]
pub(in crate::bucket) fn read_lone<M: Memory>(
    store: &Store<M>,
    e: Entry,
    targets: &mut [u8],
    values: &mut [u8],
    width: usize,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (w, n) = (width as int, e.sorted as int);
        lemma_leaf(w, n, e.ids);
        assert(w * n == n * w && 0 <= w * n) by (nonlinear_arith) requires 0 <= w, 0 <= n;
    }
    store.read(e.leaf, targets);
    if width > 0 {
        store.read(values_of(e.run(), width), values);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let arrays = leaf_arrays(e.leaf, w, e.ids);
        if w == 0 {
            assert(values@ =~= bytes_of(store.owned(), arrays.1 as nat, 0));
        }
        lemma_pairs_read(store, arrays, n, w, e.ids);
        lemma_leaf_word(store, e, w);
        let ps = pairs(e.ids.all(targets@), values@, w);
        assert forall|a: int, b: int| 0 <= a <= b < ps.len() implies #[trigger] ps[a].0 <= #[trigger] ps[b].0 by {
            assert(ps[a].0 == nth_of(store, e.leaf as int, a, e.ids));
            assert(ps[b].0 == nth_of(store, e.leaf as int, b, e.ids));
        }
    }
}

/// Gives back the pages of the hub of `head` under the directory at `top`, whose lone leaf is
/// at `leaf`: the store then holds what `before` held outside the hub, and nothing more.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(before): Ghost<Store<M>>, Ghost(head): Ghost<Head>
    requires
        old(store).wf(),
        old(store).id() == before.id(),
        records_kept(old(store), &before),
        head.tier matches Tier::Hub { directory, .. } && directory == top,
        hub_pages(&before, top as int) == seq![top as int, leaf as int],
        hub_frame(old(store), &before, top as int),
        hub_page_ok(old(store), top as int),
        top % PAGE == BODY ==> top == leaf + BODY,
        in_extent(top as int) ==> off_page(top - top % 16, page_end(top as int), leaf as int),
        page_ok(old(store), leaf as int),
        top != leaf,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() >= old(store).spare(),
        records_kept(final(store), &before),
        forall|a: nat| #[trigger] before.owned().contains_key(a) && !hub_set(&before, head).contains(a)
            ==> final(store).owned().contains_key(a) && final(store).owned()[a] == before.owned()[a],
        forall|a: nat| #[trigger] final(store).owned().contains_key(a) ==> before.owned().contains_key(a),
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
pub(in crate::bucket) fn give_lone<M: Memory>(store: &mut Store<M>, top: u64, leaf: u64) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_hub_page_owns(old(store), top as int);
        if top % PAGE == 0 {
            lemma_pages_apart(top as int, leaf as int);
        }
    }
    store.give(Class::page(), leaf);
    // A small hub's directory in a nook lies in its leaf's page, given back with it.
    if top % PAGE != 0 && is_extent(top) {
        let tag = top % 16;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: nat| top - tag <= a < top - tag + extent_len(tag as int)
                implies #[trigger] store.owned().dom().contains(a) by {
                assert(old(store).owned().dom().contains(a));
            }
        }
        store.give(extent_class(tag), top - tag);
    } else if top % PAGE == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: nat| top <= a < top + PAGE implies #[trigger] store.owned().dom().contains(a) by {
                assert(old(store).owned().dom().contains(a));
            }
        }
        store.give(Class::page(), top);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let pages = hub_pages(&before, top as int);
        lemma_pages_set(pages);
        assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !hub_set(&before, head).contains(a)
            implies store.owned().contains_key(a) && store.owned()[a] == before.owned()[a] by {
            assert(!in_pages(pages, a as int));
            if page_start(top as int) <= a < page_end(top as int) {
                assert(page_start(pages[0]) <= a < page_end(pages[0]));
            }
            if leaf <= a < leaf + PAGE {
                assert(page_start(pages[1]) <= a < page_end(pages[1]));
            }
            assert(s0.owned().contains_key(a));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// A lone leaf whose tail merged (`after`, entry `e`) is as [`lone_merged`] says.
proof fn lemma_lone_merged<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), path: Path, e: Entry)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        hub_ok(after, hub.0, hub.1, hub.2),
        level_of(word_of(before, hub.0)) == 0,
        count_of(word_of(before, hub.0)) == 1,
        path == (Path { upper: None, root: None, directory: hub.0 as u64, leaves: 1, leaf: 0 }),
        path_ok(after, hub.0, path),
        path_pos(after, hub.0, path) == 0,
        hub_edges(after, hub.0, hub.2).to_multiset() == hub_edges(before, hub.0, hub.2).to_multiset(),
        hub_frame(after, before, hub.0),
        hub_pages(after, hub.0) == hub_pages(before, hub.0),
        e == entry_in(after, hub.0, 0),
        e.tail == 0,
    ensures
        leaf_ok(after, e, hub.2),
        e.sorted == hub.1,
        leaf_edges(after, e, hub.2).to_multiset() == hub_edges(before, hub.0, hub.2).to_multiset(),
        hub_pages(before, hub.0) == seq![hub.0, e.leaf as int],
        hub_page_ok(after, hub.0),
        hub.0 % PAGE as int == BODY ==> hub.0 == e.leaf + BODY,
        in_extent(hub.0) ==> off_page(hub.0 - hub.0 % 16, page_end(hub.0), e.leaf as int),
        hub.0 != e.leaf,
{
    let (top, count, w) = hub;
    lemma_tables(after, top, count, w);
    lemma_directory(after, top, count, w, 0);
    lemma_path(after, top, count, w, path);
    lemma_pages(after, top, count, w);
    lemma_page_ok(after, top, count, w, 0);
    let leaves = hub_leaves(after, top);
    assert(leaves.len() == 1);
    assert(leaves[0] == e);
    assert(leaves.map_values(|x: Entry| leaf_edges(after, x, w)) =~= seq![leaf_edges(after, e, w)]);
    assert(seq![leaf_edges(after, e, w)].flatten() =~= leaf_edges(after, e, w)) by {
        reveal_with_fuel(Seq::flatten, 2);
    }
    assert(hub_pages(after, top) =~= seq![top, e.leaf as int]);
    assert(hub_pages(after, top)[0] != hub_pages(after, top)[1]);
    if in_extent(top) {
        lemma_extent_off(after, top, count, w, 1);
    }
}

} // verus!
