//! Checking the tree a record names, for an open that takes nothing on trust.

#[cfg(verus_keep_ghost)]
use super::model::*;
use super::{LEAVES, Memory, PAGE, Store};
use crate::record::MOST;
use crate::store::Marks;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::owned;
use alloc::vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Leaf `k`, whose page's units were free in `was` and are taken in `now`, is apart from the
/// leaves before it, and the units of all of them were free in `before` and are taken in `now`.
proof fn lemma_leaf_taken(d: Seq<u8>, k: int, before: Marks, was: Marks, now: Marks)
    requires
        0 <= k,
        leaf_base(d, k) % PAGE as int == 0,
        0 <= leaf_base(d, k),
        leaf_base(d, k) + PAGE <= was.len(),
        was.grew(&before),
        forall|j: int, a: int| 0 <= j < k && #[trigger] leaf_base(d, j) <= a < leaf_base(d, j) + PAGE
            ==> !before.taken(a / 16) && #[trigger] was.taken(a / 16),
        forall|j: int| 0 <= j < k ==> #[trigger] leaf_base(d, j) + PAGE <= before.len(),
        forall|u: int| leaf_base(d, k) / 16 <= u < (leaf_base(d, k) + PAGE) / 16 ==> !#[trigger] was.taken(u),
        forall|u: int| 0 <= u < was.len() / 16 ==>
            #[trigger] now.taken(u) == (was.taken(u) || leaf_base(d, k) / 16 <= u < (leaf_base(d, k) + PAGE) / 16),
    ensures
        forall|j: int| 0 <= j < k ==> #[trigger] leaf_base(d, j) != leaf_base(d, k),
        forall|j: int, a: int| 0 <= j <= k && #[trigger] leaf_base(d, j) <= a < leaf_base(d, j) + PAGE
            ==> !before.taken(a / 16) && #[trigger] now.taken(a / 16),
{
    let base = leaf_base(d, k);
    assert forall|j: int| 0 <= j < k implies #[trigger] leaf_base(d, j) != leaf_base(d, k) by {
        if leaf_base(d, j) == base {
            let a = base;
            assert(leaf_base(d, j) <= a < leaf_base(d, j) + PAGE);
            assert(was.taken(a / 16));
            assert(base / 16 <= a / 16 < (base + PAGE) / 16);
        }
    }
    assert forall|j: int, a: int| 0 <= j <= k && #[trigger] leaf_base(d, j) <= a < leaf_base(d, j) + PAGE
        implies !before.taken(a / 16) && #[trigger] now.taken(a / 16) by {
        if j == k {
            assert(base / 16 <= a / 16 < (base + PAGE) / 16) by (nonlinear_arith)
                requires base <= a < base + 4096, base % 4096 == 0;
            assert(!was.taken(a / 16));
            was.lemma_len();
            assert(a / 16 < was.len() / 16) by (nonlinear_arith)
                requires a < was.len(), was.len() % 16 == 0;
        } else {
            assert(was.taken(a / 16));
            was.lemma_len();
            assert(a / 16 < was.len() / 16) by (nonlinear_arith)
                requires a < was.len(), was.len() % 16 == 0;
        }
    }
}

} // verus!

/// How many heads the tree at `dir` of `leaves` leaves holds, if it is right in `store`, its
/// directory and leaves taken in `marks`: none when one of its pages is not one the graph owns
/// apart from all taken before, or a leaf holds none or more than a list can.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
    ensures
        final(marks).spares(store.owned()),
        final(marks).grew(old(marks)),
        r matches Some(n) ==> {
            &&& dir_ok(store, dir as int, leaves as int)
            &&& n as int == start(dir_bytes(store.owned(), dir as int), leaves as int)
            &&& forall|a: int| #[trigger] in_tree(store.owned(), dir as int, leaves as int, a)
                ==> !old(marks).taken(a / 16) && final(marks).taken(a / 16)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::manual_is_multiple_of,
    reason = "a leaf's index and a page's size widen; Verus has no specification of `is_multiple_of`"
)]
pub(in crate::record) fn checked<M: Memory>(
    store: &Store<M>,
    marks: &mut Marks,
    dir: u64,
    leaves: u16,
) -> Option<u32> {
    if dir % PAGE != 0 || leaves == 0 || leaves > LEAVES {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost map = store.owned();
        let ghost before = *marks;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(map));
    let taken = marks.mark(dir, PAGE);
    if !taken {
        return None;
    }
    let mut page = vec![0u8; PAGE as usize];
    store.read(dir, &mut page);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost d = dir_bytes(map, dir as int);
        assert(page@ == d);
    }
    let mut sum: u32 = 0;
    let mut k: u16 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= leaves,
            leaves <= LEAVES,
            page@ == d,
            d.len() == PAGE,
            sum as int == start(d, k as int),
            sum <= k * 164,
            marks.spares(map),
            marks.grew(&before),
            forall|a: int| dir <= a < dir + PAGE ==> !before.taken(a / 16) && #[trigger] marks.taken(a / 16),
            forall|j: int| 0 <= j < k ==> {
                &&& 1 <= #[trigger] leaf_count(d, j) <= MOST
                &&& leaf_base(d, j) != dir
                &&& owned(map, leaf_base(d, j), PAGE as int)
            },
            forall|j: int, a: int| 0 <= j < k && #[trigger] leaf_base(d, j) <= a < leaf_base(d, j) + PAGE
                ==> !before.taken(a / 16) && #[trigger] marks.taken(a / 16),
            forall|i: int, j: int| 0 <= i < j < k ==> #[trigger] leaf_base(d, i) != #[trigger] leaf_base(d, j),
            forall|j: int| 0 <= j < k ==> #[trigger] leaf_base(d, j) + PAGE <= before.len(),
        decreases leaves - k,
    ))]
    while k < leaves {
        let at = 8 * k as usize;
        let word = le::u32_at(&page, at);
        let number = le::u32_at(&page, at + 4);
        let count = word >> 24;
        if count == 0 || count > u32::from(MOST) {
            return None;
        }
        let base = u64::from(number) * PAGE;
        if base == dir {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *marks;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(map));
        let taken = marks.mark(base, PAGE);
        if !taken {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(word == leaf_word(d, k as int));
            assert(number == leaf_page(d, k as int));
            assert(base as int == leaf_base(d, k as int));
            lemma_leaf_taken(d, k as int, before, was, *marks);
        }
        sum += count;
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: int| #[trigger] in_tree(map, dir as int, leaves as int, a)
            implies !before.taken(a / 16) && marks.taken(a / 16) by {
            if !(dir <= a < dir + PAGE) {
                let j = choose|j: int| 0 <= j < leaves && #[trigger] leaf_base(d, j) <= a < leaf_base(d, j) + PAGE;
            }
        }
    }
    Some(sum)
}
