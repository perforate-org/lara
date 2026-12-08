//! A target's postings: the unit of a given rank among them, the units in blocks before a given
//! one, and the last block holding one.
//!
//! Each query walks the target's postings in the leaf where they start, which usually answers it.
//! When they are many, the leaf's segment totals answer it instead (`*_in`); when they may run on
//! into the next leaf, counts from the root do (`*_all`). Both of those are proved by Verus against
//! the tree's postings (`model`): the leaf-local answer is taken only where it equals the whole
//! tree's. The walk itself is not yet.

use super::Root;
use super::lookup::{count_before, leaf_before, leaf_select, select};
#[cfg(verus_keep_ghost)]
use super::model::{
    count_of, formed, leaf_at, leaf_of, lemma_fall, lemma_kid, lemma_path, lemma_sorted, post,
    postings, pre, rightmost,
};
use super::node::{child_of, count_at, node_len, page_at, read_into};
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::counted::{
    all_before, before, below, key, lemma_all_before, lemma_before_add, lemma_before_bound,
    lemma_before_mono, lemma_none_before, lemma_picks_back, lemma_picks_bound, lemma_picks_front,
    lemma_picks_order, lemma_precedes_trans, lemma_some_after, lemma_units_add, none_before, picks,
    precedes, units,
};
use crate::bucket::target_index::{Posting, leaf};
use crate::store::memory::Memory;
use crate::store::page_store::{PageId, Pages};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Where the `k`-th (0-based) unit of count among a target's postings is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Nth {
    /// In this posting, at this rank within it.
    At(Posting, u32),
    /// Past them: the target's postings hold this many units in all.
    Past(u32),
}

/// The `k`-th unit of count among `target`'s postings. Usually one descent: the walk of the leaf
/// where they start, or, for a target with many postings there, the leaf's segment totals; a
/// target whose postings run on into the next leaf is counted from the root.
pub(crate) fn nth<M: Memory>(view: &Pages<'_, M>, root: Root, target: u32, k: u32) -> Nth {
    let mut left = k;
    let mut found = None;
    let walked = walk_target(view, root, target, |p| {
        found = if p.target != target {
            Some(Nth::Past(k - left))
        } else if left < p.count {
            Some(Nth::At(p, left))
        } else {
            left -= p.count;
            None
        };
        found.is_some()
    });
    match (found, walked) {
        (Some(nth), _) => nth,
        (None, Walked::Whole) => Nth::Past(k - left),
        (None, Walked::RanOff) => nth_all(view, root, target, k),
        (None, Walked::Long(leaf)) => nth_in(view, &leaf, target, k),
    }
}

/// The units of count among `target`'s postings in blocks before `block`. Usually one descent, as
/// for [`nth`].
pub(crate) fn rank<M: Memory>(view: &Pages<'_, M>, root: Root, target: u32, block: u32) -> u32 {
    let mut sum = 0;
    let walked = walk_target(view, root, target, |p| {
        let done = (p.target, p.block) >= (target, block);
        if !done {
            sum += p.count;
        }
        done
    });
    match walked {
        Walked::Whole => sum,
        Walked::RanOff => rank_all(view, root, target, block),
        Walked::Long(leaf) => rank_in(view, &leaf, target, block),
    }
}

/// The last block where `target` has a unit of count, if any. Usually one descent, as for
/// [`nth`].
pub(crate) fn last_block<M: Memory>(view: &Pages<'_, M>, root: Root, target: u32) -> Option<u32> {
    let mut last = None;
    let walked = walk_target(view, root, target, |p| {
        if p.target != target {
            return true;
        }
        if p.count > 0 {
            last = Some(p.block);
        }
        false
    });
    match walked {
        Walked::Whole => last,
        Walked::RanOff => last_all(view, root, target),
        Walked::Long(leaf) => last_in(view, &leaf, target),
    }
}

/// Postings a walk decodes before it turns to the leaf's segment totals: a full segment's worth.
/// A target with many postings in a leaf is then found in a few segment reads rather than posting
/// by posting, which cost about 250K instructions to pair an edge of a hub with 64 targets in turn
/// (`counterpart_parallel_*`).
const WALK_POSTINGS: u32 = 48;

/// The leaf where a key falls, in its tree.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct InLeaf {
    root: Root,
    page: PageId,
    /// The node that lists it and its place there, to read its total only if a query needs it
    /// (none for a root leaf).
    parent: Option<(PageId, usize)>,
    after: After,
}

/// What follows a leaf in the tree.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum After {
    /// Nothing: it is the last leaf, so a target's postings end in it.
    End,
    /// More leaves, where a target's postings may go on.
    MoreLeaves,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl After {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self == After::End),
    ))]
    const fn is_end(self) -> bool {
        match self {
            Self::End => true,
            Self::MoreLeaves => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl InLeaf {
    /// The leaf's total, as its parent lists it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(t) ==> self.parent matches Some((node, i))
                && t == count_of(view.spec_bytes(), node.spec_get(), i as int),
            r is None ==> self.parent is None,
    ))]
    #[expect(clippy::manual_map, reason = "Verus follows a match, not a closure")]
    fn total<M: Memory>(&self, view: &Pages<'_, M>) -> Option<u32> {
        match self.parent {
            Some((node, i)) => Some(count_at(view, node, i)),
            None => None,
        }
    }
}

/// How far a walk of a target's postings got.
enum Walked {
    /// `f` stopped it, or the leaf ended and is the last: it saw all it needed.
    Whole,
    /// The leaf ended and is not the last: the postings may go on in the next.
    RanOff,
    /// It passed [`WALK_POSTINGS`] postings first: the leaf's totals answer faster.
    Long(InLeaf),
}

/// Calls `f` with the postings from `target`'s first on, in the leaf where they start, until it
/// returns true or [`WALK_POSTINGS`] have gone by.
fn walk_target<M: Memory>(
    view: &Pages<'_, M>,
    root: Root,
    target: u32,
    mut f: impl FnMut(Posting) -> bool,
) -> Walked {
    let key = (target, 0);
    let at = leaf_for(view, root, key);
    let read = |offset, buf: &mut [u8]| read_into(view, at.page, offset, buf);
    let mut seen = 0;
    let mut long = false;
    let stopped = leaf::walk_from(&read, key, |p| {
        seen += 1;
        long = seen > WALK_POSTINGS;
        long || f(p)
    });
    match (long, stopped || at.after.is_end()) {
        (true, _) => Walked::Long(at),
        (false, true) => Walked::Whole,
        (false, false) => Walked::RanOff,
    }
}

/// The leaf where `key` falls.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        formed(view.spec_bytes(), root.page.spec_get(), root.depth as nat),
    ensures
        leads_to(view.spec_bytes(), root, key, r),
))]
fn leaf_for<M: Memory>(view: &Pages<'_, M>, root: Root, key: (u32, u32)) -> InLeaf {
    let mut page = root.page;
    let mut last = true;
    // Where the leaf's total is listed, read only if a query turns to the leaf's totals.
    let mut parent: Option<(PageId, usize)> = None;
    let mut level = root.depth;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            formed(view.spec_bytes(), page.spec_get(), level as nat),
            leaf_at(view.spec_bytes(), page.spec_get(), level as nat, key)
                == leaf_at(view.spec_bytes(), root.page.spec_get(), root.depth as nat, key),
            last && rightmost(view.spec_bytes(), page.spec_get(), level as nat, key)
                ==> rightmost(view.spec_bytes(), root.page.spec_get(), root.depth as nat, key),
            parent matches Some((node, i)) ==> count_of(view.spec_bytes(), node.spec_get(), i as int) as nat
                == units(postings(view.spec_bytes(), page.spec_get(), level as nat)),
            parent is None ==> last,
        decreases
            level,
    ))]
    while level > 0 {
        let n = node_len(view, page);
        let i = child_of(view, page, n, key);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_kid(view.spec_bytes(), page.spec_get(), level as nat, i as int);
            lemma_fall(view.spec_bytes(), page.spec_get(), key, i as int);
        }
        last = last && i + 1 == n;
        parent = Some((page, i));
        page = page_at(view, page, i);
        level -= 1;
    }
    InLeaf {
        root,
        page,
        parent,
        after: if last { After::End } else { After::MoreLeaves },
    }
}

/// The units among `target`'s postings in blocks before `block`: from the leaf where they start
/// alone when it tells (it is the last leaf, or some of its count lies at or past the key), else
/// from the root.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        formed(view.spec_bytes(), at.root.page.spec_get(), at.root.depth as nat),
        units(postings(view.spec_bytes(), at.root.page.spec_get(), at.root.depth as nat)) <= u32::MAX,
        leads_to(view.spec_bytes(), at.root, (target, 0), *at),
    ensures
        r as nat == rank_spec(
            postings(view.spec_bytes(), at.root.page.spec_get(), at.root.depth as nat),
            target,
            block,
        ),
))]
fn rank_in<M: Memory>(view: &Pages<'_, M>, at: &InLeaf, target: u32, block: u32) -> u32 {
    let total = at.total(view);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(view.spec_bytes(), at.root, target, at);
    }
    let before = leaf_before(view, at.page, (target, block), total);
    // All of a leaf before the key, unless it is the last: the key may lie further on.
    let tells = at.after.is_end()
        || match total {
            Some(t) => t != before,
            None => true,
        };
    if !tells {
        return rank_all(view, at.root, target, block);
    }
    let first = leaf_before(view, at.page, (target, 0), total);
    #[cfg(verus_keep_ghost)]
    proof! {
        let b = view.spec_bytes();
        let l = leaf_of(b, at.page.spec_get());
        let q = post(b, at.root.page.spec_get(), at.root.depth as nat, (target, 0));
        lemma_before_mono(l, (target, 0), (target, block));
        if at.after != After::End {
            lemma_before_bound(l, (target, block));
            let x = lemma_some_after(l, (target, block));
            lemma_past(l, q, (target, block), x);
        } else {
            lemma_none_before(q, (target, block));
        }
        lemma_split(b, at.root, target, (target, block), at.page.spec_get());
    }
    before - first
}

/// The `k`-th unit among `target`'s postings: from the leaf where they start alone when it tells
/// (the unit lies in it, or the target's postings end in it), else from the root.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        formed(view.spec_bytes(), at.root.page.spec_get(), at.root.depth as nat),
        units(postings(view.spec_bytes(), at.root.page.spec_get(), at.root.depth as nat)) <= u32::MAX,
        leads_to(view.spec_bytes(), at.root, (target, 0), *at),
    ensures
        nth_spec(
            postings(view.spec_bytes(), at.root.page.spec_get(), at.root.depth as nat),
            target,
            k,
            r,
        ),
))]
fn nth_in<M: Memory>(view: &Pages<'_, M>, at: &InLeaf, target: u32, k: u32) -> Nth {
    let total = at.total(view);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(view.spec_bytes(), at.root, target, at);
    }
    let first = leaf_before(view, at.page, (target, 0), total);
    let found = match first.checked_add(k) {
        Some(rank) => leaf_select(view, at.page, rank, total),
        None => None,
    };
    let ends = match found {
        Some((p, within)) => {
            if p.target == target {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let b = view.spec_bytes();
                    let l = leaf_of(b, at.page.spec_get());
                    let p0 = pre(b, at.root.page.spec_get(), at.root.depth as nat, (target, 0));
                    let q = post(b, at.root.page.spec_get(), at.root.depth as nat, (target, 0));
                    lemma_split(b, at.root, target, (target, 0), at.page.spec_get());
                    lemma_picks_back(p0, l, (first + k) as nat, p, within as nat);
                    lemma_picks_front(p0 + l, q, (units(p0) + first + k) as nat, p, within as nat);
                }
                return Nth::At(p, within);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let b = view.spec_bytes();
                let l = leaf_of(b, at.page.spec_get());
                let q = post(b, at.root.page.spec_get(), at.root.depth as nat, (target, 0));
                let rank = (first + k) as nat;
                lemma_picks_order(l, rank, p, within as nat, (target, 0));
                lemma_picks_order(l, rank, p, within as nat, (target, u32::MAX));
                let x = choose|x: int| 0 <= x < l.len() && #[trigger] l[x] == p && units(l.take(x)) + within as nat == rank && (within as nat) < p.count;
                lemma_past(l, q, (target, u32::MAX), x);
            }
            true
        }
        None => {
            #[cfg(verus_keep_ghost)]
            proof! {
                if at.after == After::End {
                    let b = view.spec_bytes();
                    let q = post(b, at.root.page.spec_get(), at.root.depth as nat, (target, 0));
                    lemma_none_before(q, (target, u32::MAX));
                    lemma_before_bound(leaf_of(b, at.page.spec_get()), (target, u32::MAX));
                }
            }
            at.after.is_end()
        }
    };
    if !ends {
        return nth_all(view, at.root, target, k);
    }
    let end = leaf_before(view, at.page, (target, u32::MAX), total);
    #[cfg(verus_keep_ghost)]
    proof! {
        let b = view.spec_bytes();
        lemma_before_mono(leaf_of(b, at.page.spec_get()), (target, 0), (target, u32::MAX));
        lemma_split(b, at.root, target, (target, u32::MAX), at.page.spec_get());
    }
    Nth::Past(end - first)
}

/// The last block where `target` has a unit: from the leaf where its postings start alone when it
/// tells (it is the last leaf, or some of its count lies past the target), else from the root.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        formed(view.spec_bytes(), at.root.page.spec_get(), at.root.depth as nat),
        units(postings(view.spec_bytes(), at.root.page.spec_get(), at.root.depth as nat)) <= u32::MAX,
        leads_to(view.spec_bytes(), at.root, (target, 0), *at),
    ensures
        last_spec(
            postings(view.spec_bytes(), at.root.page.spec_get(), at.root.depth as nat),
            target,
            r,
        ),
))]
#[expect(clippy::manual_map, reason = "Verus follows a match, not a closure")]
fn last_in<M: Memory>(view: &Pages<'_, M>, at: &InLeaf, target: u32) -> Option<u32> {
    let total = at.total(view);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(view.spec_bytes(), at.root, target, at);
    }
    let end = leaf_before(view, at.page, (target, u32::MAX), total);
    // All of a leaf before the target's end, unless it is the last: it may go on.
    let tells = at.after.is_end()
        || match total {
            Some(t) => t != end,
            None => true,
        };
    if !tells {
        return last_all(view, at.root, target);
    }
    let first = leaf_before(view, at.page, (target, 0), total);
    #[cfg(verus_keep_ghost)]
    proof! {
        let b = view.spec_bytes();
        let l = leaf_of(b, at.page.spec_get());
        let q = post(b, at.root.page.spec_get(), at.root.depth as nat, (target, 0));
        lemma_before_mono(l, (target, 0), (target, u32::MAX));
        lemma_before_bound(l, (target, u32::MAX));
        if at.after != After::End {
            let x = lemma_some_after(l, (target, u32::MAX));
            lemma_past(l, q, (target, u32::MAX), x);
        } else {
            lemma_none_before(q, (target, u32::MAX));
        }
        lemma_split(b, at.root, target, (target, u32::MAX), at.page.spec_get());
    }
    if end <= first {
        return None;
    }
    let found = leaf_select(view, at.page, end - 1, total);
    match found {
        Some((p, _within)) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                let within = _within;
                let b = view.spec_bytes();
                let l = leaf_of(b, at.page.spec_get());
                let p0 = pre(b, at.root.page.spec_get(), at.root.depth as nat, (target, 0));
                let q = post(b, at.root.page.spec_get(), at.root.depth as nat, (target, 0));
                let rank = (end - 1) as nat;
                lemma_picks_order(l, rank, p, within as nat, (target, 0));
                lemma_picks_order(l, rank, p, within as nat, (target, u32::MAX));
                lemma_picks_back(p0, l, rank, p, within as nat);
                lemma_picks_front(p0 + l, q, (units(p0) + rank) as nat, p, within as nat);
                let s = postings(b, at.root.page.spec_get(), at.root.depth as nat);
                assert(p.target == target);
                assert(picks(s, (before(s, (target, u32::MAX)) - 1) as nat, p, within as nat));
            }
            Some(p.block)
        }
        None => None,
    }
}

/// [`rank`] from the root: the units before the target's block less those before the target.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        formed(view.spec_bytes(), root.page.spec_get(), root.depth as nat),
        units(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat)) <= u32::MAX,
    ensures
        r as nat == rank_spec(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat), target, block),
))]
fn rank_all<M: Memory>(view: &Pages<'_, M>, root: Root, target: u32, block: u32) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat);
        lemma_before_mono(s, (target, 0), (target, block));
    }
    count_before(view, root, (target, block)) - count_before(view, root, (target, 0))
}

/// [`nth`] from the root: the unit as many past the count before the target.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        formed(view.spec_bytes(), root.page.spec_get(), root.depth as nat),
        units(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat)) <= u32::MAX,
    ensures
        nth_spec(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat), target, k, r),
))]
fn nth_all<M: Memory>(view: &Pages<'_, M>, root: Root, target: u32, k: u32) -> Nth {
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat);
        lemma_sorted(view.spec_bytes(), root.page.spec_get(), root.depth as nat);
        lemma_before_mono(s, (target, 0), (target, u32::MAX));
        lemma_before_bound(s, (target, u32::MAX));
    }
    let first = count_before(view, root, (target, 0));
    let found = match first.checked_add(k) {
        Some(rank) => select(view, root, rank),
        None => None,
    };
    if let Some((p, within)) = found {
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat);
            lemma_picks_order(s, (first + k) as nat, p, within as nat, (target, 0));
            lemma_picks_order(s, (first + k) as nat, p, within as nat, (target, u32::MAX));
        }
        if p.target == target {
            return Nth::At(p, within);
        }
    }
    Nth::Past(count_before(view, root, (target, u32::MAX)) - first)
}

/// [`last_block`] from the root: the posting holding the unit before the target's end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        formed(view.spec_bytes(), root.page.spec_get(), root.depth as nat),
        units(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat)) <= u32::MAX,
    ensures
        last_spec(postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat), target, r),
))]
fn last_all<M: Memory>(view: &Pages<'_, M>, root: Root, target: u32) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat);
        lemma_sorted(view.spec_bytes(), root.page.spec_get(), root.depth as nat);
        lemma_before_mono(s, (target, 0), (target, u32::MAX));
        lemma_before_bound(s, (target, u32::MAX));
    }
    let end = count_before(view, root, (target, u32::MAX));
    if end <= count_before(view, root, (target, 0)) {
        return None;
    }
    let (p, _within) = select(view, root, end - 1)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        let within = _within;
        let s = postings(view.spec_bytes(), root.page.spec_get(), root.depth as nat);
        lemma_picks_order(s, (end - 1) as nat, p, within as nat, (target, 0));
        lemma_picks_order(s, (end - 1) as nat, p, within as nat, (target, u32::MAX));
    }
    Some(p.block)
}

#[cfg(verus_keep_ghost)]
verus! {

/// `leaf` is where `k` falls under `root`: its page, its total as its parent lists it, and
/// whether it is the last.
spec fn leads_to(b: spec_fn(int) -> u8, root: Root, k: (u32, u32), leaf: InLeaf) -> bool {
    let (page, depth) = (root.page.spec_get(), root.depth as nat);
    &&& leaf.page.spec_get() == leaf_at(b, page, depth, k)
    &&& leaf.parent matches Some((node, i)) ==> count_of(b, node.spec_get(), i as int) as nat
        == units(leaf_of(b, leaf.page.spec_get()))
    &&& leaf.after == After::End ==> rightmost(b, page, depth, k)
    &&& leaf.parent is None ==> leaf.after == After::End
}

/// The units among target `t`'s postings in blocks before `block`.
pub(crate) open spec fn rank_spec(s: Seq<Posting>, t: u32, block: u32) -> nat {
    (before(s, (t, block)) - before(s, (t, 0))) as nat
}

/// `n` tells where unit `k` among target `t`'s postings is: the posting holding it, or, past
/// them, how many units they hold (those in blocks below the largest).
pub(crate) open spec fn nth_spec(s: Seq<Posting>, t: u32, k: u32, n: Nth) -> bool {
    let first = before(s, (t, 0));
    let end = before(s, (t, u32::MAX));
    match n {
        Nth::At(p, within) => p.target == t && picks(s, (first + k) as nat, p, within as nat),
        Nth::Past(held) => held as nat + first == end && first + k >= end,
    }
}

/// `last` is the block of target `t`'s last unit (below the largest block), or none when it has
/// none.
pub(crate) open spec fn last_spec(s: Seq<Posting>, t: u32, last: Option<u32>) -> bool {
    let first = before(s, (t, 0));
    let end = before(s, (t, u32::MAX));
    match last {
        None => end == first,
        Some(block) => exists|p: Posting, w: nat|
            #[trigger] picks(s, (end - 1) as nat, p, w) && p.target == t && p.block == block,
    }
}

/// The leaf where `t`'s postings start: in key order, within the whole's count, and its total.
proof fn lemma_leaf(b: spec_fn(int) -> u8, root: Root, t: u32, at: &InLeaf)
    requires
        formed(b, root.page.spec_get(), root.depth as nat),
        units(postings(b, root.page.spec_get(), root.depth as nat)) <= u32::MAX,
        leads_to(b, root, (t, 0), *at),
    ensures
        units(leaf_of(b, at.page.spec_get())) <= u32::MAX,
        crate::bucket::target_index::counted::sorted(leaf_of(b, at.page.spec_get())),
        at.after == After::End ==> post(b, root.page.spec_get(), root.depth as nat, (t, 0)).len() == 0,
        below(leaf_of(b, at.page.spec_get()), post(b, root.page.spec_get(), root.depth as nat, (t, 0))),
        postings(b, root.page.spec_get(), root.depth as nat) == pre(b, root.page.spec_get(), root.depth as nat, (t, 0))
            + leaf_of(b, at.page.spec_get()) + post(b, root.page.spec_get(), root.depth as nat, (t, 0)),
{
    let (page, depth) = (root.page.spec_get(), root.depth as nat);
    let k = (t, 0u32);
    lemma_path(b, page, depth, k);
    let p0 = pre(b, page, depth, k);
    let l = leaf_of(b, at.page.spec_get());
    let q = post(b, page, depth, k);
    lemma_units_add(p0 + l, q);
    lemma_units_add(p0, l);
}

/// Before key `k` of target `t`, the whole counts all before the leaf where `t`'s postings start,
/// the leaf's count before `k`, and none after it if the leaf has some at or past `k`.
proof fn lemma_split(b: spec_fn(int) -> u8, root: Root, t: u32, k: (u32, u32), leaf: u32)
    requires
        formed(b, root.page.spec_get(), root.depth as nat),
        leaf == leaf_at(b, root.page.spec_get(), root.depth as nat, (t, 0)),
        k.0 == t,
    ensures
        before(postings(b, root.page.spec_get(), root.depth as nat), k) == units(
            pre(b, root.page.spec_get(), root.depth as nat, (t, 0)),
        ) + before(leaf_of(b, leaf), k) + before(post(b, root.page.spec_get(), root.depth as nat, (t, 0)), k),
        before(postings(b, root.page.spec_get(), root.depth as nat), (t, 0)) == units(
            pre(b, root.page.spec_get(), root.depth as nat, (t, 0)),
        ) + before(leaf_of(b, leaf), (t, 0)),
{
    let (page, depth) = (root.page.spec_get(), root.depth as nat);
    let k0 = (t, 0u32);
    lemma_path(b, page, depth, k0);
    let p0 = pre(b, page, depth, k0);
    let l = leaf_of(b, leaf);
    let q = post(b, page, depth, k0);
    for_both(p0, l, q, k);
    for_both(p0, l, q, k0);
    assert(all_before(p0, k)) by {
        assert forall|x: int| 0 <= x < p0.len() implies precedes(key(#[trigger] p0[x]), k) by {
            lemma_precedes_trans(key(p0[x]), k0, k);
        }
    }
    lemma_all_before(p0, k);
    lemma_all_before(p0, k0);
    lemma_none_before(q, k0);
}

/// Counts before `k` add up over three runs.
proof fn for_both(a: Seq<Posting>, l: Seq<Posting>, q: Seq<Posting>, k: (u32, u32))
    ensures
        before(a + l + q, k) == before(a, k) + before(l, k) + before(q, k),
{
    lemma_before_add(a + l, q, k);
    lemma_before_add(a, l, k);
}

/// Nothing after a leaf comes before `k` when the leaf holds a key at or past it.
proof fn lemma_past(l: Seq<Posting>, q: Seq<Posting>, k: (u32, u32), x: int)
    requires
        below(l, q),
        0 <= x < l.len(),
        !precedes(key(l[x]), k),
    ensures
        before(q, k) == 0,
{
    assert(none_before(q, k)) by {
        assert forall|y: int| 0 <= y < q.len() implies !precedes(key(#[trigger] q[y]), k) by {
            assert(precedes(key(l[x]), key(q[y])));
        }
    }
    lemma_none_before(q, k);
}

} // verus!
