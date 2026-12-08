//! The tree as the proofs see it: what a node's fields say (as `node`'s reads decode them), the
//! postings under a node, and the shape every lookup relies on. Nothing here runs.

#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::Posting;
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::counted::{
    all_before, before, below, key, lemma_all_before, lemma_before_add, lemma_none_before,
    lemma_picks_back, lemma_picks_front, lemma_precedes_trans, lemma_sorted_add, lemma_units_add,
    none_before, picks, precedes, sorted, units,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// How many children node `page` lists. Trusted: what `node_len` reads.
pub(crate) uninterp spec fn len_of(b: spec_fn(int) -> u8, page: u32) -> nat;

/// Child `i`'s first key. Trusted: what `key_at` reads.
pub(crate) uninterp spec fn first_of(b: spec_fn(int) -> u8, page: u32, i: int) -> (u32, u32);

/// Child `i`'s page. Trusted: what `page_at` reads.
pub(crate) uninterp spec fn kid_of(b: spec_fn(int) -> u8, page: u32, i: int) -> u32;

/// Child `i`'s count. Trusted: what `count_at` and `read_counts` read.
pub(crate) uninterp spec fn count_of(b: spec_fn(int) -> u8, page: u32, i: int) -> u32;

/// The postings of leaf `page` in order, zero counts included. Trusted: what the leaf's code
/// holds, as `leaf` decodes it.
pub(crate) uninterp spec fn leaf_of(b: spec_fn(int) -> u8, page: u32) -> Seq<Posting>;

/// The postings under the first `j` children of node `page`, `depth` levels above the leaves
/// (under leaf `page` when `depth` is 0).
pub(crate) open spec fn under(b: spec_fn(int) -> u8, page: u32, depth: nat, j: nat) -> Seq<Posting>
    decreases depth, j,
{
    if depth == 0 {
        leaf_of(b, page)
    } else if j == 0 {
        Seq::empty()
    } else {
        let kid = kid_of(b, page, j - 1);
        under(b, page, depth, (j - 1) as nat) + under(b, kid, (depth - 1) as nat, len_of(b, kid))
    }
}

/// The postings under `page`, `depth` levels above the leaves.
pub(crate) open spec fn postings(b: spec_fn(int) -> u8, page: u32, depth: nat) -> Seq<Posting> {
    under(b, page, depth, len_of(b, page))
}

/// The postings under child `i` of `page`.
pub(crate) open spec fn kid_postings(b: spec_fn(int) -> u8, page: u32, depth: nat, i: int) -> Seq<Posting> {
    postings(b, kid_of(b, page, i), (depth - 1) as nat)
}

/// The counts of the first `j` children of `page`.
pub(crate) open spec fn sums(b: spec_fn(int) -> u8, page: u32, j: nat) -> nat
    decreases j,
{
    if j == 0 {
        0
    } else {
        sums(b, page, (j - 1) as nat) + count_of(b, page, j - 1) as nat
    }
}

/// Node `page` lists a child, and its children's first keys increase.
pub(crate) open spec fn ordered(b: spec_fn(int) -> u8, page: u32) -> bool {
    &&& 1 <= len_of(b, page)
    &&& forall|i: int, j: int| 0 <= i < j < len_of(b, page) ==> precedes(#[trigger] first_of(b, page, i), #[trigger] first_of(b, page, j))
}

/// Node `page` and those below it are well formed: each lists its children's counts and first
/// keys, in increasing order, and each child's postings lie from its first key up to the next
/// child's; a leaf's postings are in key order (trusted: the leaf code keeps them so).
pub(crate) open spec fn formed(b: spec_fn(int) -> u8, page: u32, depth: nat) -> bool
    decreases depth,
{
    if depth == 0 {
        sorted(leaf_of(b, page))
    } else {
        let n = len_of(b, page);
        &&& ordered(b, page)
        &&& forall|i: int| 0 <= i < n ==> formed(b, #[trigger] kid_of(b, page, i), (depth - 1) as nat)
        &&& forall|i: int| 0 <= i < n ==> #[trigger] count_of(b, page, i) as nat == units(kid_postings(b, page, depth, i))
        &&& forall|i: int| 0 < i < n ==> none_before(#[trigger] kid_postings(b, page, depth, i), first_of(b, page, i))
        &&& forall|i: int| 0 <= i && i + 1 < n ==> all_before(#[trigger] kid_postings(b, page, depth, i), first_of(b, page, i + 1))
    }
}

/// A well-formed node's children are well formed, and count what is under them.
pub(crate) proof fn lemma_kid(b: spec_fn(int) -> u8, page: u32, depth: nat, i: int)
    requires
        depth > 0,
        formed(b, page, depth),
        0 <= i < len_of(b, page),
    ensures
        formed(b, kid_of(b, page, i), (depth - 1) as nat),
        count_of(b, page, i) as nat == units(kid_postings(b, page, depth, i)),
        ordered(b, page),
{
    // Names the child, which instantiates what `formed` says of each.
    assert(kid_of(b, page, i) == kid_of(b, page, i));
}

/// `i` is the child a key falls in: the last whose first key is at or below it, or the first.
pub(crate) open spec fn falls_in(b: spec_fn(int) -> u8, page: u32, k: (u32, u32), i: int) -> bool {
    &&& 0 <= i < len_of(b, page)
    &&& i > 0 ==> !precedes(k, first_of(b, page, i))
    &&& forall|j: int| i < j < len_of(b, page) ==> precedes(k, #[trigger] first_of(b, page, j))
}

/// The postings under the first `j` children count as many units as those children's counts.
pub(crate) proof fn lemma_sums(b: spec_fn(int) -> u8, page: u32, depth: nat, j: nat)
    requires
        depth > 0,
        formed(b, page, depth),
        j <= len_of(b, page),
    ensures
        units(under(b, page, depth, j)) == sums(b, page, j),
    decreases j,
{
    if j > 0 {
        lemma_sums(b, page, depth, (j - 1) as nat);
        let kid = kid_of(b, page, j - 1);
        lemma_units_add(under(b, page, depth, (j - 1) as nat), postings(b, kid, (depth - 1) as nat));
        assert(count_of(b, page, j - 1) as nat == units(kid_postings(b, page, depth, j - 1)));
    }
}

/// The counts of the first `i` children are at most those of the first `j`.
pub(crate) proof fn lemma_sums_grow(b: spec_fn(int) -> u8, page: u32, i: nat, j: nat)
    requires
        i <= j,
    ensures
        sums(b, page, i) <= sums(b, page, j),
    decreases j,
{
    if i < j {
        lemma_sums_grow(b, page, i, (j - 1) as nat);
    }
}

/// Before a key, the postings under the first `j` children count those children's counts up to
/// the child the key falls in, and that child's postings before the key.
proof fn lemma_under_before(b: spec_fn(int) -> u8, page: u32, depth: nat, k: (u32, u32), i: int, j: nat)
    requires
        depth > 0,
        formed(b, page, depth),
        falls_in(b, page, k, i),
        j <= len_of(b, page),
    ensures
        j <= i ==> before(under(b, page, depth, j), k) == sums(b, page, j),
        j > i ==> before(under(b, page, depth, j), k) == sums(b, page, i as nat) + before(
            kid_postings(b, page, depth, i),
            k,
        ),
    decreases j,
{
    if j > 0 {
        let m = j - 1;
        lemma_under_before(b, page, depth, k, i, m as nat);
        let kid = kid_postings(b, page, depth, m);
        lemma_before_add(under(b, page, depth, m as nat), kid, k);
        if m < i {
            assert(all_before(kid, k)) by {
                assert(all_before(kid, first_of(b, page, m + 1)));
                if m + 1 < i {
                    assert(precedes(first_of(b, page, m + 1), first_of(b, page, i)));
                }
            }
            lemma_all_before(kid, k);
            assert(count_of(b, page, m) as nat == units(kid));
        } else if m > i {
            assert(none_before(kid, k)) by {
                assert(none_before(kid, first_of(b, page, m)));
                assert(precedes(k, first_of(b, page, m)));
            }
            lemma_none_before(kid, k);
        }
    }
}

/// Before a key, a node's postings count the counts of the children before the one the key falls
/// in, and that child's postings before the key.
pub(crate) proof fn lemma_descend_before(b: spec_fn(int) -> u8, page: u32, depth: nat, k: (u32, u32), i: int)
    requires
        depth > 0,
        formed(b, page, depth),
        falls_in(b, page, k, i),
    ensures
        before(postings(b, page, depth), k) == sums(b, page, i as nat) + before(
            kid_postings(b, page, depth, i),
            k,
        ),
{
    lemma_under_before(b, page, depth, k, i, len_of(b, page));
}

/// A unit a child picks, its node picks counted on from the counts of the children before it.
proof fn lemma_under_picks(
    b: spec_fn(int) -> u8,
    page: u32,
    depth: nat,
    i: int,
    j: nat,
    rank: nat,
    p: Posting,
    within: nat,
)
    requires
        depth > 0,
        formed(b, page, depth),
        0 <= i < j <= len_of(b, page),
        picks(kid_postings(b, page, depth, i), rank, p, within),
    ensures
        picks(under(b, page, depth, j), sums(b, page, i as nat) + rank, p, within),
    decreases j,
{
    let m = j - 1;
    let kid = kid_postings(b, page, depth, m);
    if m == i {
        lemma_sums(b, page, depth, i as nat);
        lemma_picks_back(under(b, page, depth, m as nat), kid, rank, p, within);
    } else {
        lemma_under_picks(b, page, depth, i, m as nat, rank, p, within);
        lemma_picks_front(under(b, page, depth, m as nat), kid, sums(b, page, i as nat) + rank, p, within);
    }
}

/// A unit child `i` picks, the node picks counted on from the counts of the children before it.
pub(crate) proof fn lemma_descend_picks(
    b: spec_fn(int) -> u8,
    page: u32,
    depth: nat,
    i: int,
    rank: nat,
    p: Posting,
    within: nat,
)
    requires
        depth > 0,
        formed(b, page, depth),
        0 <= i < len_of(b, page),
        picks(kid_postings(b, page, depth, i), rank, p, within),
    ensures
        picks(postings(b, page, depth), sums(b, page, i as nat) + rank, p, within),
{
    lemma_under_picks(b, page, depth, i, len_of(b, page), rank, p, within);
}

/// The postings under the first `i` children begin those under the first `j`.
pub(crate) proof fn lemma_under_prefix(b: spec_fn(int) -> u8, page: u32, depth: nat, i: nat, j: nat)
    requires
        depth > 0,
        i <= j,
    ensures
        under(b, page, depth, i).len() <= under(b, page, depth, j).len(),
        under(b, page, depth, j).take(under(b, page, depth, i).len() as int) =~= under(b, page, depth, i),
    decreases j,
{
    if i < j {
        lemma_under_prefix(b, page, depth, i, (j - 1) as nat);
        let m = under(b, page, depth, (j - 1) as nat);
        let kid = kid_postings(b, page, depth, j - 1);
        assert((m + kid).take(m.len() as int) =~= m);
    }
}

/// The postings under a well-formed node are in key order.
pub(crate) proof fn lemma_sorted(b: spec_fn(int) -> u8, page: u32, depth: nat)
    requires
        formed(b, page, depth),
    ensures
        sorted(postings(b, page, depth)),
    decreases depth, len_of(b, page) + 2,
{
    if depth > 0 {
        lemma_sorted_under(b, page, depth, len_of(b, page));
    }
}

/// The postings under the first `j` children of a well-formed node are in key order, and below
/// child `j`'s first key.
proof fn lemma_sorted_under(b: spec_fn(int) -> u8, page: u32, depth: nat, j: nat)
    requires
        depth > 0,
        formed(b, page, depth),
        j <= len_of(b, page),
    ensures
        sorted(under(b, page, depth, j)),
        j > 0 && j < len_of(b, page) ==> all_before(under(b, page, depth, j), first_of(b, page, j as int)),
    decreases depth, j + 1,
{
    if j > 0 {
        let m = (j - 1) as nat;
        lemma_sorted_under(b, page, depth, m);
        lemma_kid(b, page, depth, m as int);
        lemma_sorted(b, kid_of(b, page, m as int), (depth - 1) as nat);
        let head = under(b, page, depth, m);
        let kid = kid_postings(b, page, depth, m as int);
        if m > 0 {
            assert(below(head, kid)) by {
                assert forall|x: int, y: int| 0 <= x < head.len() && 0 <= y < kid.len() implies precedes(key(#[trigger] head[x]), key(#[trigger] kid[y])) by {
                    assert(precedes(key(head[x]), first_of(b, page, m as int)));
                    assert(!precedes(key(kid[y]), first_of(b, page, m as int)));
                    lemma_precedes_trans(key(head[x]), first_of(b, page, m as int), key(kid[y]));
                }
            }
        } else {
            assert(head.len() == 0);
        }
        lemma_sorted_add(head, kid);
        if j < len_of(b, page) {
            assert(all_before(head + kid, first_of(b, page, j as int))) by {
                assert forall|x: int| 0 <= x < (head + kid).len() implies precedes(key(#[trigger] (head + kid)[x]), first_of(b, page, j as int)) by {
                    if x < head.len() {
                        assert(precedes(key(head[x]), first_of(b, page, m as int)));
                        assert(precedes(first_of(b, page, m as int), first_of(b, page, j as int)));
                    } else {
                        assert(precedes(key(kid[x - head.len()]), first_of(b, page, j as int)));
                    }
                }
            }
        }
    }
}

/// The child a key falls in.
pub(crate) open spec fn fall(b: spec_fn(int) -> u8, page: u32, k: (u32, u32)) -> int {
    choose|i: int| falls_in(b, page, k, i)
}

/// Only one child is where a key falls.
pub(crate) proof fn lemma_fall(b: spec_fn(int) -> u8, page: u32, k: (u32, u32), i: int)
    requires
        falls_in(b, page, k, i),
    ensures
        fall(b, page, k) == i,
{
    let j = fall(b, page, k);
    assert(falls_in(b, page, k, j));
    if j < i {
        assert(precedes(k, first_of(b, page, i)));
    } else if i < j {
        assert(precedes(k, first_of(b, page, j)));
    }
}

/// The leaf a key falls in, under `page`.
pub(crate) open spec fn leaf_at(b: spec_fn(int) -> u8, page: u32, depth: nat, k: (u32, u32)) -> u32
    decreases depth,
{
    if depth == 0 {
        page
    } else {
        leaf_at(b, kid_of(b, page, fall(b, page, k)), (depth - 1) as nat, k)
    }
}

/// The postings under `page` before the leaf a key falls in.
pub(crate) open spec fn pre(b: spec_fn(int) -> u8, page: u32, depth: nat, k: (u32, u32)) -> Seq<Posting>
    decreases depth,
{
    if depth == 0 {
        Seq::empty()
    } else {
        let i = fall(b, page, k);
        under(b, page, depth, i as nat) + pre(b, kid_of(b, page, i), (depth - 1) as nat, k)
    }
}

/// The postings under `page` after the leaf a key falls in.
pub(crate) open spec fn post(b: spec_fn(int) -> u8, page: u32, depth: nat, k: (u32, u32)) -> Seq<Posting>
    decreases depth,
{
    if depth == 0 {
        Seq::empty()
    } else {
        let i = fall(b, page, k);
        post(b, kid_of(b, page, i), (depth - 1) as nat, k) + postings(b, page, depth).skip(
            under(b, page, depth, (i + 1) as nat).len() as int,
        )
    }
}

/// The leaf a key falls in under `page` is its last.
pub(crate) open spec fn rightmost(b: spec_fn(int) -> u8, page: u32, depth: nat, k: (u32, u32)) -> bool
    decreases depth,
{
    depth == 0 || {
        let i = fall(b, page, k);
        i + 1 == len_of(b, page) && rightmost(b, kid_of(b, page, i), (depth - 1) as nat, k)
    }
}

/// The postings under a well-formed node are those before the leaf a key falls in, which all come
/// before the key, then the leaf's, then those after it, which all come after the leaf's and none
/// before the key; none come after the last leaf.
pub(crate) proof fn lemma_path(b: spec_fn(int) -> u8, page: u32, depth: nat, k: (u32, u32))
    requires
        formed(b, page, depth),
    ensures
        postings(b, page, depth) =~= pre(b, page, depth, k) + leaf_of(b, leaf_at(b, page, depth, k)) + post(b, page, depth, k),
        all_before(pre(b, page, depth, k), k),
        none_before(post(b, page, depth, k), k),
        below(leaf_of(b, leaf_at(b, page, depth, k)), post(b, page, depth, k)),
        rightmost(b, page, depth, k) ==> post(b, page, depth, k).len() == 0,
        sorted(leaf_of(b, leaf_at(b, page, depth, k))),
    decreases depth,
{
    if depth > 0 {
        let n = len_of(b, page);
        let i = fall(b, page, k);
        assert(falls_in(b, page, k, i)) by {
            assert(exists|j: int| falls_in(b, page, k, j)) by {
                lemma_falls(b, page, k);
            }
        }
        let kid = kid_of(b, page, i);
        let d = (depth - 1) as nat;
        lemma_kid(b, page, depth, i);
        lemma_path(b, kid, d, k);
        let head = under(b, page, depth, i as nat);
        let mid = kid_postings(b, page, depth, i);
        let all = postings(b, page, depth);
        let upto = under(b, page, depth, (i + 1) as nat);
        lemma_under_prefix(b, page, depth, (i + 1) as nat, n);
        let rest = all.skip(upto.len() as int);
        assert(all =~= upto + rest);
        assert(upto =~= head + mid);
        let leaf = leaf_of(b, leaf_at(b, kid, d, k));
        // Children before `i` lie below its first key, which is at or below the key.
        assert(all_before(head, k)) by {
            if i > 0 {
                lemma_sorted_under(b, page, depth, i as nat);
                assert forall|x: int| 0 <= x < head.len() implies precedes(key(#[trigger] head[x]), k) by {
                    lemma_precedes_trans(key(head[x]), first_of(b, page, i), k);
                }
            }
        }
        // Children after `i` lie at or above the next first key, which is above the key and every
        // posting of child `i`.
        lemma_rest(b, page, depth, (i + 1) as nat);
        assert(none_before(rest, k)) by {
            assert forall|x: int| 0 <= x < rest.len() implies !precedes(key(#[trigger] rest[x]), k) by {
                assert(!precedes(key(rest[x]), first_of(b, page, i + 1)));
                assert(precedes(k, first_of(b, page, i + 1)));
            }
        }
        assert(below(leaf, rest)) by {
            assert forall|x: int, y: int| 0 <= x < leaf.len() && 0 <= y < rest.len() implies precedes(key(#[trigger] leaf[x]), key(#[trigger] rest[y])) by {
                let inner = pre(b, kid, d, k);
                assert(mid[inner.len() + x] == leaf[x]);
                assert(precedes(key(mid[inner.len() + x]), first_of(b, page, i + 1)));
                assert(!precedes(key(rest[y]), first_of(b, page, i + 1)));
                lemma_precedes_trans(key(leaf[x]), first_of(b, page, i + 1), key(rest[y]));
            }
        }
        if i + 1 == n {
            assert(rest.len() == 0);
        }
    }
}

/// Some child is where a key falls.
proof fn lemma_falls(b: spec_fn(int) -> u8, page: u32, k: (u32, u32))
    requires
        ordered(b, page),
    ensures
        exists|i: int| falls_in(b, page, k, i),
{
    let i = lemma_falls_from(b, page, k, 0);
    assert(falls_in(b, page, k, i));
}

/// From child `i`, at or below the key unless it is the first, the child the key falls in.
proof fn lemma_falls_from(b: spec_fn(int) -> u8, page: u32, k: (u32, u32), i: int) -> (r: int)
    requires
        ordered(b, page),
        0 <= i < len_of(b, page),
        i > 0 ==> !precedes(k, first_of(b, page, i)),
    ensures
        falls_in(b, page, k, r),
    decreases len_of(b, page) - i,
{
    let n = len_of(b, page) as int;
    if i + 1 < n && !precedes(k, first_of(b, page, i + 1)) {
        lemma_falls_from(b, page, k, i + 1)
    } else {
        assert forall|j: int| i < j < n implies precedes(k, #[trigger] first_of(b, page, j)) by {
            assert(precedes(k, first_of(b, page, i + 1)));
            if j > i + 1 {
                assert(precedes(first_of(b, page, i + 1), first_of(b, page, j)));
            }
        }
        i
    }
}

/// The postings after the first `j` children of a well-formed node lie at or above child `j`'s
/// first key.
proof fn lemma_rest(b: spec_fn(int) -> u8, page: u32, depth: nat, j: nat)
    requires
        depth > 0,
        formed(b, page, depth),
        0 < j <= len_of(b, page),
    ensures
        j < len_of(b, page) ==> none_before(
            postings(b, page, depth).skip(under(b, page, depth, j).len() as int),
            first_of(b, page, j as int),
        ),
{
    if j < len_of(b, page) {
        lemma_rest_upto(b, page, depth, j, len_of(b, page));
    }
}

/// The postings under children `j..m` lie at or above child `j`'s first key.
proof fn lemma_rest_upto(b: spec_fn(int) -> u8, page: u32, depth: nat, j: nat, m: nat)
    requires
        depth > 0,
        formed(b, page, depth),
        0 < j <= m <= len_of(b, page),
        j < len_of(b, page),
    ensures
        under(b, page, depth, j).len() <= under(b, page, depth, m).len(),
        none_before(under(b, page, depth, m).skip(under(b, page, depth, j).len() as int), first_of(b, page, j as int)),
    decreases m,
{
    let head = under(b, page, depth, j);
    if m == j {
        assert(under(b, page, depth, m).skip(head.len() as int).len() == 0);
    } else {
        let l = (m - 1) as nat;
        lemma_rest_upto(b, page, depth, j, l);
        let kid = kid_postings(b, page, depth, l as int);
        let before_kid = under(b, page, depth, l);
        assert(under(b, page, depth, m).skip(head.len() as int) =~= before_kid.skip(head.len() as int) + kid);
        assert forall|x: int| 0 <= x < kid.len() implies !precedes(key(#[trigger] kid[x]), first_of(b, page, j as int)) by {
            assert(!precedes(key(kid[x]), first_of(b, page, l as int)));
            if l > j {
                assert(precedes(first_of(b, page, j as int), first_of(b, page, l as int)));
            }
        }
    }
}

} // verus!
