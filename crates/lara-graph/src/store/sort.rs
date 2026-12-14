//! Ordering offsets in place, for the slabs to find the pages all of whose extents are free.
//!
//! A heap sort: no allocation and no recursion, and at most `2 n log n` comparisons. The
//! proofs need of it only that it moves the values it is given, never that it orders them: a
//! list left out of order only leaves pages unfound.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// `after` holds `before`'s values, each at some index: as many, each one of `before`'s, and
/// distinct where those are.
pub(crate) open spec fn reordered(after: Seq<u64>, before: Seq<u64>) -> bool {
    &&& after.len() == before.len()
    &&& forall|i: int| 0 <= i < after.len() ==> before.contains(#[trigger] after[i])
    &&& before.no_duplicates() ==> after.no_duplicates()
}

/// Values reordered twice are reordered once.
proof fn lemma_reordered_twice(a: Seq<u64>, b: Seq<u64>, c: Seq<u64>)
    requires
        reordered(a, b),
        reordered(b, c),
    ensures
        reordered(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies c.contains(#[trigger] a[i]) by {
        assert(b.contains(a[i]));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
        assert(c.contains(b[j]));
    }
}

/// Two values swapped are values reordered.
proof fn lemma_swapped(v: Seq<u64>, i: int, j: int)
    requires
        0 <= i < v.len(),
        0 <= j < v.len(),
    ensures
        reordered(v.update(i, v[j]).update(j, v[i]), v),
{
    let w = v.update(i, v[j]).update(j, v[i]);
    assert forall|k: int| 0 <= k < w.len() implies v.contains(#[trigger] w[k]) by {
        if k == j {
            assert(v[i] == w[k]);
        } else if k == i {
            assert(v[j] == w[k]);
        } else {
            assert(v[k] == w[k]);
        }
    }
    if v.no_duplicates() {
        assert forall|a: int, b: int| 0 <= a < w.len() && 0 <= b < w.len() && a != b implies w[a] != w[b] by {
            let ia = if a == j { i } else if a == i { j } else { a };
            let ib = if b == j { i } else if b == i { j } else { b };
            assert(w[a] == v[ia]);
            assert(w[b] == v[ib]);
        }
    }
}

} // verus!

/// Orders `items`, least first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        reordered(final(items)@, old(items)@),
))]
pub(crate) fn sort(items: &mut [u64]) {
    let len = items.len();
    sort_first(items, len);
}

/// Orders the first `len` of `items`, least first, and leaves the rest where they are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        len <= old(items)@.len(),
    ensures
        reordered(final(items)@, old(items)@),
))]
pub(crate) fn sort_first(items: &mut [u64], len: usize) {
    let mut start = len / 2;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len <= items@.len(),
            start <= len,
            reordered(items@, old(items)@),
        decreases start,
    ))]
    while start > 0 {
        start -= 1;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = items@;
        }
        sift(items, start, len);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_reordered_twice(items@, before, old(items)@);
        }
    }
    let mut end = len;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len <= items@.len(),
            end <= len,
            reordered(items@, old(items)@),
        decreases end,
    ))]
    while end > 1 {
        end -= 1;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = items@;
        }
        swap(items, 0, end);
        sift(items, 0, end);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_reordered_twice(items@, before, old(items)@);
        }
    }
}

/// Moves the value at `root` down the heap that the first `end` items make, until it is no
/// less than the values below it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        end <= old(items)@.len(),
    ensures
        reordered(final(items)@, old(items)@),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
fn sift(items: &mut [u64], root: usize, end: usize) {
    let mut at = root;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(reordered(items@, items@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            end <= items@.len(),
            reordered(items@, old(items)@),
        decreases end - at,
    ))]
    while at < end / 2 {
        let mut child = 2 * at + 1;
        if child + 1 < end && items[child] < items[child + 1] {
            child += 1;
        }
        if items[at] >= items[child] {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = items@;
        }
        swap(items, at, child);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_reordered_twice(items@, before, old(items)@);
        }
        at = child;
    }
}

/// Swaps the items at `i` and `j`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        i < old(items)@.len(),
        j < old(items)@.len(),
    ensures
        final(items)@ == old(items)@.update(i as int, old(items)@[j as int]).update(j as int, old(items)@[i as int]),
        reordered(final(items)@, old(items)@),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
pub(crate) fn swap(items: &mut [u64], i: usize, j: usize) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_swapped(items@, i as int, j as int);
    }
    let a = items[i];
    let b = items[j];
    items[i] = b;
    items[j] = a;
}

#[cfg(test)]
mod tests {
    use super::{sort, sort_first};
    use alloc::vec;
    use alloc::vec::Vec;

    #[test]
    fn orders_any_list() {
        for len in 0..40_u64 {
            let mut items: Vec<u64> = (0..len).map(|i| (i * 7919) % 41).collect();
            let mut want = items.clone();
            want.sort_unstable();
            sort(&mut items);
            assert_eq!(items, want);
        }
        let mut same = vec![3, 3, 1, 3];
        sort(&mut same);
        assert_eq!(same, vec![1, 3, 3, 3]);
    }

    #[test]
    fn orders_the_first_and_leaves_the_rest() {
        for len in 0..40_u64 {
            for first in 0..=usize::try_from(len).unwrap() {
                let mut items: Vec<u64> = (0..len).map(|i| (i * 7919) % 41).collect();
                let mut want = items.clone();
                want[..first].sort_unstable();
                sort_first(&mut items, first);
                assert_eq!(items, want);
            }
        }
    }
}
