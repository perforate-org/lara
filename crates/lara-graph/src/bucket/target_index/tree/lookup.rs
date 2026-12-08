//! Reading the tree: rank and selection by count, and walking it whole.
//!
//! [`count_before`] and [`select`] are proved by Verus against the postings under the root
//! (`model`), for a well-formed tree; the leaves' own answers and the reads of a node's fields are
//! trusted.

use super::Root;
#[cfg(verus_keep_ghost)]
use super::model::{
    formed, kid_postings, leaf_of, lemma_descend_before, lemma_descend_picks, lemma_kid,
    lemma_sums, lemma_sums_grow, postings,
};
use super::node::{child_of, children, node_len, page_at, pick_child, read_into, sum_to};
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::counted::{
    before, lemma_before_bound, lemma_picks_bound, picks, units,
};
use crate::bucket::target_index::{Posting, leaf};
use crate::store::memory::Memory;
use crate::store::page_store::{Extent, PageId, PageStore, Pages};
#[cfg(test)]
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The total count of the postings before `key`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        formed(view.spec_bytes(), root.page.spec_get(), root.depth as nat),
        units(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat)) <= u32::MAX,
    ensures
        r as nat == before(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat), key),
))]
pub(crate) fn count_before<M: Memory>(view: &Pages<'_, M>, root: Root, key: (u32, u32)) -> u32 {
    let mut sum = 0;
    let mut page = root.page;
    let mut total = None;
    let mut level = root.depth;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            formed(view.spec_bytes(), page.spec_get(), level as nat),
            sum as nat + before(postings(view.spec_bytes(), page.spec_get(), level as nat), key)
                == before(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat), key),
            sum as nat + units(postings(view.spec_bytes(), page.spec_get(), level as nat)) <= u32::MAX,
            total matches Some(t) ==> t as nat == units(postings(view.spec_bytes(), page.spec_get(), level as nat)),
        decreases
            level,
    ))]
    while level > 0 {
        let n = node_len(view, page);
        let i = child_of(view, page, n, key);
        #[cfg(verus_keep_ghost)]
        proof! {
            let b = view.spec_bytes();
            let d = level as nat;
            lemma_sums(b, page.spec_get(), d, n as nat);
            lemma_sums_grow(b, page.spec_get(), (i + 1) as nat, n as nat);
            lemma_descend_before(b, page.spec_get(), d, key, i as int);
        }
        let (counted, count) = sum_to(view, page, i);
        #[cfg(verus_keep_ghost)]
        proof! {
            let b = view.spec_bytes();
            let d = level as nat;
            lemma_kid(b, page.spec_get(), d, i as int);
        }
        sum += counted;
        total = Some(count);
        page = page_at(view, page, i);
        level -= 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_before_bound(leaf_of(view.spec_bytes(), page.spec_get()), key);
    }
    sum + leaf_before(view, page, key, total)
}

/// The posting holding the `rank`-th unit of count overall (0-based), with the rank within it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        formed(view.spec_bytes(), root.page.spec_get(), root.depth as nat),
        units(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat)) <= u32::MAX,
    ensures
        r is Some <==> (rank as nat) < units(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat)),
        r matches Some((p, within)) ==> picks(
            postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat),
            rank as nat,
            p,
            within as nat,
        ),
))]
pub(crate) fn select<M: Memory>(
    view: &Pages<'_, M>,
    root: Root,
    rank: u32,
) -> Option<(Posting, u32)> {
    let mut left = rank;
    let mut page = root.page;
    let mut total = None;
    let mut level = root.depth;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            formed(view.spec_bytes(), page.spec_get(), level as nat),
            left <= rank,
            units(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat)) <= u32::MAX,
            (rank - left) as nat + units(postings(view.spec_bytes(), page.spec_get(), level as nat))
                <= units(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat)),
            (left as nat) < units(postings(view.spec_bytes(), page.spec_get(), level as nat))
                <==> (rank as nat) < units(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat)),
            forall|p: Posting, w: nat| picks(postings(view.spec_bytes(), page.spec_get(), level as nat), left as nat, p, w)
                ==> picks(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat), rank as nat, p, w),
            total matches Some(t) ==> t as nat == units(postings(view.spec_bytes(), page.spec_get(), level as nat)),
        decreases
            level,
    ))]
    while level > 0 {
        let n = node_len(view, page);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_sums(view.spec_bytes(), page.spec_get(), level as nat, n as nat);
        }
        let (i, within, count) = pick_child(view, page, n, left)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let b = view.spec_bytes();
            let d = level as nat;
            let here = page.spec_get();
            lemma_sums_grow(b, here, (i + 1) as nat, n as nat);
            lemma_kid(b, here, d, i as int);
            assert forall|p: Posting, w: nat| picks(kid_postings(b, here, d, i as int), within as nat, p, w)
                implies picks(postings(b, root.page.spec_get(), root.depth as nat), rank as nat, p, w) by {
                lemma_descend_picks(b, here, d, i as int, within as nat, p, w);
            }
        }
        left = within;
        total = Some(count);
        page = page_at(view, page, i);
        level -= 1;
    }
    leaf_select(view, page, left, total)
}

/// The leaf's count before `key` (`leaf::count_before`, proved against the segments its table
/// lists). Trusted: those segments are `leaf_of`, and the leaf is formed.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        total matches Some(t) ==> t as nat == units(leaf_of(view.spec_bytes(), page.spec_get())),
    ensures
        r as nat == before(leaf_of(view.spec_bytes(), page.spec_get()), key),
))]
pub(super) fn leaf_before<M: Memory>(
    view: &Pages<'_, M>,
    page: PageId,
    key: (u32, u32),
    total: Option<u32>,
) -> u32 {
    let read = |offset, buf: &mut [u8]| read_into(view, page, offset, buf);
    leaf::count_before(&read, key, total)
}

/// The leaf's posting holding unit `rank` (`leaf::select`, proved against the segments its
/// table lists). Trusted: those segments are `leaf_of`, and the leaf is formed.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        total matches Some(t) ==> t as nat == units(leaf_of(view.spec_bytes(), page.spec_get())),
    ensures
        r is Some <==> (rank as nat) < units(leaf_of(view.spec_bytes(), page.spec_get())),
        r matches Some((p, within)) ==> picks(leaf_of(view.spec_bytes(), page.spec_get()), rank as nat, p, within as nat),
))]
pub(super) fn leaf_select<M: Memory>(
    view: &Pages<'_, M>,
    page: PageId,
    rank: u32,
    total: Option<u32>,
) -> Option<(Posting, u32)> {
    let read = |offset, buf: &mut [u8]| read_into(view, page, offset, buf);
    leaf::select(&read, rank, total)
}

/// Releases every page of the tree.
pub(crate) fn release<M: Memory>(store: &mut PageStore<M>, root: Root) {
    if root.depth > 0 {
        for child in children(&store.pages(), root.page) {
            release(
                store,
                Root {
                    page: child.page,
                    depth: root.depth - 1,
                },
            );
        }
    }
    store.release(Extent::whole(root.page));
}

/// Every posting with a count in key order (test checks); postings at zero (a segment's first, a
/// leaf's last, or left by a batch of decrements) are left out.
#[cfg(test)]
pub(crate) fn postings<M: Memory>(view: &Pages<'_, M>, root: Option<Root>) -> Vec<Posting> {
    let Some(root) = root else {
        return Vec::new();
    };
    if root.depth == 0 {
        let read = |offset, buf: &mut [u8]| read_into(view, root.page, offset, buf);
        return leaf::decode(&read)
            .into_iter()
            .filter(|p| p.count > 0)
            .collect();
    }
    children(view, root.page)
        .into_iter()
        .flat_map(|c| {
            let below = Root {
                page: c.page,
                depth: root.depth - 1,
            };
            postings(view, Some(below))
        })
        .collect()
}

/// How many postings of each segment have a count of zero, segment by segment (test checks).
#[cfg(test)]
pub(crate) fn zeros_per_segment<M: Memory>(view: &Pages<'_, M>, root: Option<Root>) -> Vec<usize> {
    let Some(root) = root else {
        return Vec::new();
    };
    if root.depth == 0 {
        let read = |offset, buf: &mut [u8]| read_into(view, root.page, offset, buf);
        return leaf::zeros_per_segment(&read);
    }
    children(view, root.page)
        .into_iter()
        .flat_map(|c| {
            let below = Root {
                page: c.page,
                depth: root.depth - 1,
            };
            zeros_per_segment(view, Some(below))
        })
        .collect()
}

/// Every page of the tree (test checks and measurements).
#[cfg(test)]
pub(crate) fn extents<M: Memory>(view: &Pages<'_, M>, root: Option<Root>) -> Vec<Extent> {
    let Some(root) = root else {
        return Vec::new();
    };
    let mut out = alloc::vec![Extent::whole(root.page)];
    if root.depth > 0 {
        for c in children(view, root.page) {
            let below = Root {
                page: c.page,
                depth: root.depth - 1,
            };
            out.extend(extents(view, Some(below)));
        }
    }
    out
}
