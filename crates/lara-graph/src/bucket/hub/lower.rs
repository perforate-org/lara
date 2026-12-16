//! Lowering a hub whose top lists one page: that page becomes the top, and the old top goes back
//! to the store. Gathering directories brings a root that shrinks down to one.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Entry, header};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::{bucket_edges, bucket_ok, bucket_set, stored, took_run};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::{grew, lemma_changed_sits};
use crate::bucket::{Bucket, Tier};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Place, changed, in_place, kept_but, lemma_changed, lemma_saved_apart, sits};
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::store::memory::Memory;
use crate::store::{Class, Store};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Makes the page the top of the bucket's hub lists the top, when the top is a root or a top
    /// over roots listing one, and gives the old top back.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            bucket_ok(old(store), node, *old(self), width),
            stored(old(store), node, *old(self)),
            old(self).head_of().tier is Hub,
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() >= old(store).spare(),
            took_run(final(store), old(store), node, (*final(self), *old(self)), width, Seq::empty()),
            forall|x: nat| #[trigger] final(store).owned().contains_key(x) ==> old(store).owned().contains_key(x),
            final(self).head_of().tier is Hub,
    ))]
    pub(in crate::bucket) fn lower<M: Memory>(&mut self, store: &mut Store<M>) {
        let Tier::Hub {
            count,
            directory: top,
        } = self.head.tier
        else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost w = width.size() as int;
            let ghost hub = (top as int, count as int, w);
            self.lemma_hub_kept(store, node, width);
        }
        let (n, level) = header(store, top);
        if level == 0 || n != 1 {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_entry_place(top as int, 0);
            lemma_lower_entry(store, hub);
        }
        let below = Entry::read(store, top, 0).leaf;
        store.give(Class::page(), top);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
            lemma_lowered(&mid, old(store), hub, below as int);
            lemma_page_ok(&mid, below as int, count as int, w, 0);
            store.lemma_bounded(below as int, PAGE as int);
            assert(below / PAGE <= u32::MAX) by (nonlinear_arith)
                requires below + 4096 < 0x1000_0000_0000;
        }
        self.head.tier = Tier::Hub {
            count,
            directory: below,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            was.head_of().lemma_hub(slot);
            self.head.lemma_hub(slot);
            lemma_lower_place(&mid, old(store), node, (was, *self), (hub, below as int, width));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            let region = hub_set(&mid, self.head);
            lemma_saved_apart(store, &mid, node, *self, region);
            lemma_hub_apart(store, &mid, (below as int, count as int, w));
            let r = bucket_set(old(store), was) + bucket_set(store, *self);
            assert(hub_set(store, self.head) == region);
            assert(hub_edges_of(store, self.head, w) == hub_edges_of(old(store), was.head, w));
            lemma_changed(store, &mid, old(store), node, *self, r);
            lemma_changed_sits(store, old(store), node, *self, r);
            lemma_lower_took(store, &mid, old(store), node, (*self, was), width);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {


broadcast use {lemma_aligned_end, crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

/// The one entry of a hub's top that is a root or a top over roots is readable.
proof fn lemma_lower_entry<M: Memory>(store: &Store<M>, hub: (int, int, int))
    requires
        hub_ok(store, hub.0, hub.1, hub.2),
        level_of(word_of(store, hub.0)) >= 1,
        count_of(word_of(store, hub.0)) == 1,
    ensures
        store.owns(entry_spec(hub.0, 0), ENTRY as int),
        entry_spec(hub.0, 0) + ENTRY <= u64::MAX,
        entry_spec(hub.0, 0) >= 0,
{
    let (top, count, w) = hub;
    lemma_tables(store, top, count, w);
    if level_of(word_of(store, top)) == 2 {
        lemma_upper(store, top, count, w);
    } else {
        lemma_root(store, top, count, w, 0);
        assert(roots(store, top)[0] == top);
    }
}

/// A right hub whose top is a root or a top over roots listing one page, with the top given back
/// (`after`), is a right hub under that page, holding the same edges and every page but the top.
#[verifier::rlimit(60)]
pub(super) proof fn lemma_lowered<M: Memory>(after: &Store<M>, before: &Store<M>, hub: (int, int, int), below: int)
    requires
        hub_ok(before, hub.0, hub.1, hub.2),
        level_of(word_of(before, hub.0)) >= 1,
        count_of(word_of(before, hub.0)) == 1,
        below == entry_in(before, hub.0, 0).leaf,
        after.owned() == before.owned().remove_keys(Set::<nat>::range(hub.0 as nat, (hub.0 + PAGE) as nat)),
    ensures
        hub_ok(after, below, hub.1, hub.2),
        hub_edges(after, below, hub.2) == hub_edges(before, hub.0, hub.2),
        hub_pages(after, below) == hub_pages(before, hub.0).drop_first(),
        page_ok(before, below),
        below != hub.0,
{
    reveal(root_ok);
    let (top, count, w) = hub;
    let level = level_of(word_of(before, top));
    let pages = hub_pages(before, top);
    let ts = tables(before, top);
    let leaves = hub_leaves(before, top);
    lemma_pages(before, top, count, w);
    lemma_tables(before, top, count, w);
    lemma_page_ok(before, top, count, w, 0);
    assert(pages.len() >= 2);
    lemma_page_ok(before, top, count, w, 1);
    assert(pages[0] != pages[1]);
    assert forall|j: int| 1 <= j < pages.len() implies page_kept(after, before, #[trigger] pages[j], Set::empty()) by {
        lemma_page_ok(before, top, count, w, j);
        assert(pages[j] != pages[0]);
        assert forall|a: nat| pages[j] <= a < body_end(pages[j]) && !Set::<nat>::empty().contains(a)
            implies after.owned().contains_key(a) && #[trigger] after.owned()[a] == before.owned()[a] by {
            if top <= a < top + PAGE {
                lemma_page_apart(pages[j], top, a as int);
            }
            assert(before.owned().dom().contains(a));
        }
    }
    if level == 2 {
        lemma_upper(before, top, count, w);
        lemma_root(before, top, count, w, 0);
        assert(roots(before, top) =~= seq![below]);
        assert(heads(before, top)[1] == below);
        assert(pages[1] == below);
    } else {
        lemma_root(before, top, count, w, 0);
        lemma_directory(before, top, count, w, 0);
        assert(listed(before, top)[0] == below);
        assert(dirs(before, top)[0] == below);
        assert(pages[dir_at(before, top, 0)] == below);
        assert(pages[1] == below);
    }
    lemma_directory_kept(after, before, below);
    // The directories, tables and leaves under `below`.
    let ds = dirs(before, top);
    assert forall|k: int| 0 <= k < ds.len() implies {
        &&& table(after, #[trigger] ds[k]) == table(before, ds[k])
        &&& word_of(after, ds[k]) == word_of(before, ds[k])
        &&& directory_ok(after, ds[k])
    } by {
        lemma_directory(before, top, count, w, k);
        assert(pages[dir_at(before, top, k)] == ds[k]);
        assert(dir_at(before, top, k) >= 1);
        lemma_directory_kept(after, before, ds[k]);
    }
    if level == 2 {
        assert(listed(after, below) =~= listed(before, below));
        assert(roots(after, below) =~= seq![below]);
        assert(groups(before, top) =~= seq![listed(before, below)]);
        assert(seq![listed(before, below)].flatten() =~= listed(before, below)) by {
            reveal_with_fuel(Seq::flatten, 2);
        }
        assert(dirs(after, below) =~= ds);
        assert(heads(after, below) =~= heads(before, top).drop_first());
    } else {
        assert(ds =~= seq![below]);
        assert(dirs(after, below) =~= ds);
        assert(heads(after, below) =~= heads(before, top).drop_first());
    }
    assert(tables(after, below) =~= ts);
    assert(hub_leaves(after, below) == leaves);
    assert forall|i: int| 0 <= i < leaves.len() implies {
        &&& #[trigger] leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w)
        &&& leaf_ok(after, leaves[i], w)
    } by {
        assert(pages[leaf_at(before, top, i)] == leaves[i].leaf);
        assert(leaf_ok(before, leaves[i], w));
        lemma_leaf_kept(after, before, leaves[i], w);
    }
    assert(leaves.map_values(|e: Entry| leaf_edges(after, e, w)) =~= leaves.map_values(|e: Entry| leaf_edges(before, e, w)));
    assert(hub_targets(after, below, w) =~= hub_targets(before, top, w));
    assert(hub_fences(after, below) =~= hub_fences(before, top));
    assert(hub_pages(after, below) =~= pages.drop_first());
    // The roots above the directories.
    assert forall|k: int| 0 <= k < dirs(after, below).len() implies {
        &&& directory_ok(after, #[trigger] dirs(after, below)[k])
        &&& level_of(word_of(after, dirs(after, below)[k])) == 0
    } by {
        assert(dirs(after, below)[k] == ds[k]);
    }
    if level == 2 {
        let n = count_of(word_of(after, below));
        assert(root_fine(before, below, true));
        assert forall|j: int| 0 <= j < n && j > 0
            implies #[trigger] table(after, below)[j].fence == table(after, table(after, below)[j].leaf as int)[0].fence by {
            assert(table(before, below)[j].leaf == ds[j]);
        }
        assert(fences_ascend(after, below, n as int)) by {
            assert forall|a: int, c: int| 0 <= a <= c < n implies
                #[trigger] fence_of(after, below, a) <= #[trigger] fence_of(after, below, c) by {
                assert(fence_of(before, below, a) <= fence_of(before, below, c));
            }
        }
        assert(root_fine(after, below, true));
    }
    assert(root_ok(after, below));
    assert forall|i: int| 0 <= i < leaves.len() implies leaf_ok(after, #[trigger] hub_leaves(after, below)[i], w) by {
        assert(leaf_edges(after, leaves[i], w) == leaf_edges(before, leaves[i], w));
    }
    let pages2 = hub_pages(after, below);
    assert forall|i: int, j: int| 0 <= i < j < pages2.len() implies #[trigger] pages2[i] != #[trigger] pages2[j] by {
        assert(pages2[i] == pages[i + 1] && pages2[j] == pages[j + 1]);
    }
    assert(directory_ok(after, below));
    assert(level_of(word_of(after, below)) <= 2);
    assert(fenced(hub_fences(after, below), hub_targets(after, below, w)));
    assert(count == hub_edges(after, below, w).len());
}

/// A hub lowered as [`lemma_lowered`] says leaves the head's place and the graph's other bytes
/// as they were: only the hub's old pages changed, none of them at the place, and the hub's
/// pages now are among them.
#[verifier::rlimit(40)]
proof fn lemma_lower_place<M: Memory>(mid: &Store<M>, before: &Store<M>, node: int, bs: (Bucket, Bucket), at: ((int, int, int), int, Width))
    requires
        bucket_ok(before, node, bs.0, at.2),
        at.0.2 == at.2.size(),
        bs.0.head_of().tier matches Tier::Hub { count, directory } && directory == at.0.0 && count == at.0.1,
        bs.1.place_of() == bs.0.place_of(),
        bs.1.head_of().tier matches Tier::Hub { count, directory } && directory == at.1 && count == at.0.1,
        hub_ok(before, at.0.0, at.0.1, at.0.2),
        level_of(word_of(before, at.0.0)) >= 1,
        mid.owned() == before.owned().remove_keys(Set::<nat>::range(at.0.0 as nat, (at.0.0 + PAGE) as nat)),
        mid.wf(),
        records_kept(mid, before),
        mid.id() == before.id(),
        hub_pages(mid, at.1) == hub_pages(before, at.0.0).drop_first(),
    ensures
        sits(mid, node, bs.1.place_of()),
        bs.1.place_of() matches Place::Record { .. } ==> mid.record_bytes(node).len() == NODE_RECORD,
        forall|x: nat| #[trigger] hub_set(mid, bs.1.head_of()).contains(x) ==> !in_place(bs.1.place_of(), x as int),
        forall|x: nat| #[trigger] hub_set(mid, bs.1.head_of()).contains(x) ==> hub_set(before, bs.0.head_of()).contains(x),
        kept_but(mid, before, hub_set(before, bs.0.head_of()), bs.1.place_of()),
{
    let (top, count, w) = at.0;
    let (was, now) = bs;
    let (old_pages, pages) = (hub_pages(before, top), hub_pages(mid, at.1));
    lemma_pages_placed(before, top);
    assert(top % PAGE as int == 0);
    lemma_pages_set(old_pages);
    assert forall|i: int| 0 <= i < pages.len() implies 0 <= #[trigger] pages[i] by {
        assert(pages[i] == old_pages[i + 1]);
    }
    lemma_pages_set(pages);
    assert forall|x: nat| #[trigger] hub_set(mid, now.head_of()).contains(x) implies hub_set(before, was.head_of()).contains(x) by {
        let i = choose|i: int| 0 <= i < pages.len() && page_start(#[trigger] pages[i]) <= x < page_end(pages[i]);
        assert(pages[i] == old_pages[i + 1]);
        assert(in_pages(old_pages, x as int));
    }
    assert(old_pages[0] == top) by {
        lemma_pages(before, top, count, w);
    }
    assert forall|x: nat| #[trigger] hub_set(mid, now.head_of()).contains(x) implies !in_place(now.place_of(), x as int) by {
        assert(hub_set(before, was.head_of()).contains(x));
        assert(bucket_set(before, was).contains(x));
    }
    if !(was.place_of() is Record) {
        let (p, len) = crate::bucket::span_of(was.place_of());
        assert forall|x: nat| p <= x < p + len implies #[trigger] mid.owned().dom().contains(x) by {
            assert(before.owned().dom().contains(x));
            assert(in_place(was.place_of(), x as int));
            assert(!bucket_set(before, was).contains(x));
            assert(!in_pages(old_pages, x as int));
            if top <= x < top + PAGE {
                assert(old_pages[0] <= x < old_pages[0] + PAGE);
            }
        }
    }
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !hub_set(before, was.head_of()).contains(a) && !in_place(now.place_of(), a as int)
        implies mid.owned().contains_key(a) && mid.owned()[a] == before.owned()[a] by {
        if top <= a < top + PAGE {
            assert(old_pages[0] <= a < old_pages[0] + PAGE);
        }
    }
}

/// The bucket a lowered or sunk hub's head was saved for took no edges: its pages are its old
/// ones or ones the store did not hold.
pub(in crate::bucket) proof fn lemma_lower_took<M: Memory>(after: &Store<M>, mid: &Store<M>, before: &Store<M>, node: int, bs: (Bucket, Bucket), width: Width)
    requires
        bucket_ok(before, node, bs.1, width),
        bs.0.place_of() == bs.1.place_of(),
        bs.0.head_of().spec_key() == bs.1.head_of().spec_key(),
        bs.0.head_of().fits(bs.0.place_of().slot_of()),
        bs.0.head_of().laid(bs.0.place_of().slot_of(), width),
        bs.1.head_of().tier is Hub,
        bs.0.head_of().tier matches Tier::Hub { count, directory } && {
            &&& hub_ok(after, directory as int, count as int, width.size() as int)
            &&& pages_set(hub_pages(after, directory as int)) == pages_set(hub_pages(mid, directory as int))
        },
        hub_edges_of(after, bs.0.head_of(), width.size() as int) == hub_edges_of(before, bs.1.head_of(), width.size() as int),
        forall|x: nat| #[trigger] hub_set(mid, bs.0.head_of()).contains(x) ==> !in_place(bs.0.place_of(), x as int),
        forall|x: nat| #[trigger] hub_set(mid, bs.0.head_of()).contains(x)
            ==> hub_set(before, bs.1.head_of()).contains(x) || !before.owned().contains_key(x),
        changed(after, before, node, bs.0, bucket_set(before, bs.1) + bucket_set(after, bs.0)),
        sits(after, node, bs.0.place_of()),
        bs.0.place_of() matches Place::Record { .. } ==> after.record_bytes(node).len() == NODE_RECORD,
    ensures
        took_run(after, before, node, bs, width, Seq::empty()),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let (now, was) = bs;
    assert(bucket_set(after, now) == hub_set(mid, now.head_of()));
    assert(bucket_ok(after, node, now, width));
    assert(grew(after, before, now, was));
    let m = bucket_edges(before, was, width).to_multiset();
    assert(bucket_edges(after, now, width) == bucket_edges(before, was, width));
    assert(m.add(Seq::<(u32, Seq<u8>)>::empty().to_multiset()) =~= m);
}

} // verus!
