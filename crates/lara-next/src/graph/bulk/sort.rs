//! Sorting the halves of the edges to load: halves already in order stay as they are; others
//! spread by the high bits of their node into groups that fit in the cache (an MSD radix pass),
//! and each group then sorts by stable counting passes on the other end, the key's rank and the
//! node (an LSD radix sort), 11 bits at a time.

mod spread;

use super::Half;
#[cfg(verus_keep_ghost)]
use super::*;
use crate::record::rank;
use alloc::vec::Vec;
use spread::{Digit, Field, Part, same, spread, top_of};

/// The most values a pass counts by: 11 bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FEW: usize = 1 << 11;

/// The most values two passes count by: 22 bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WIDE: usize = 1 << 22;

/// `halves` in order: by node, the rank of the key, then the other end; none if sorting did not
/// put them in order, which it does. The order the passes make is checked, not proved: what is
/// proved is that they keep the halves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(s) ==> s@.to_multiset() == halves@.to_multiset() && in_order(seen_all(s@)),
))]
pub(super) fn sorted_halves(halves: Vec<Half<'_>>) -> Option<Vec<Half<'_>>> {
    let bounds = runs_of(&halves);
    if bounds.len() <= 2 {
        return Some(halves);
    }
    let node = Digit {
        field: Field::Node,
        part: Part::Whole,
    };
    let top = top_of(&halves, node)?;
    let mut shift: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            shift <= 21,
        decreases 21 - shift,
    ))]
    while shift < 21 && (top >> shift) > FEW {
        shift += 1;
    }
    let coarse = Digit {
        field: Field::Node,
        part: Part::Above(shift),
    };
    let groups = top_of(&halves, coarse)?;
    let mut grouped = Vec::new();
    let ends = spread(&halves, coarse, groups, &mut grouped);
    let mut a = halves;
    let mut b = Vec::new();
    sort_groups(&mut grouped, &ends, &mut a, &mut b)?;
    if in_order_all(&grouped) {
        Some(grouped)
    } else {
        None
    }
}

/// `halves` with each group of them, which ends at the next of `ends`, sorted in place, `a` and
/// `b` buffers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some ==> final(halves)@.to_multiset() == old(halves)@.to_multiset(),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn sort_groups<'a>(
    halves: &mut Vec<Half<'a>>,
    ends: &[usize],
    a: &mut Vec<Half<'a>>,
    b: &mut Vec<Half<'a>>,
) -> Option<()> {
    let mut lo: usize = 0;
    let mut g: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = halves@;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            g <= ends@.len(),
            lo <= halves@.len(),
            halves@.to_multiset() == all.to_multiset(),
        decreases ends@.len() - g,
    ))]
    while g < ends.len() {
        let hi = ends[g];
        if hi < lo || hi > halves.len() {
            return None;
        }
        if hi - lo > 1 {
            take(halves, (lo, hi), a);
            sort_group(a, b)?;
            put(halves, (lo, hi), a);
        }
        lo = hi;
        g += 1;
    }
    Some(())
}

/// `a` sorted stably by the node, the key's rank and the other end, `b` a buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some ==> final(a)@.to_multiset() == old(a)@.to_multiset(),
))]
fn sort_group<'a>(a: &mut Vec<Half<'a>>, b: &mut Vec<Half<'a>>) -> Option<()> {
    sort_by(a, b, Field::Other)?;
    sort_by(a, b, Field::Rank)?;
    sort_by(a, b, Field::Node)
}

/// Sets `to` to the halves of `from` from `run.0` up to `run.1`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        run.0 <= run.1 <= from@.len(),
    ensures
        final(to)@ == from@.subrange(run.0 as int, run.1 as int),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn take<'a>(from: &[Half<'a>], run: (usize, usize), to: &mut Vec<Half<'a>>) {
    let (lo, hi) = run;
    to.clear();
    let mut i = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= hi <= from@.len(),
            to@ == from@.subrange(lo as int, i as int),
        decreases hi - i,
    ))]
    while i < hi {
        to.push(from[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(from@.subrange(lo as int, i + 1) =~= from@.subrange(lo as int, i as int).push(from@[i as int]));
        }
        i += 1;
    }
}

/// Puts the halves of `group`, as many as there are from `run.0` to `run.1`, in their place:
/// `halves` keeps its halves when `group` has those it had there.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        run.0 <= run.1 <= old(halves)@.len(),
        group@.to_multiset() == old(halves)@.subrange(run.0 as int, run.1 as int).to_multiset(),
    ensures
        final(halves)@.to_multiset() == old(halves)@.to_multiset(),
        final(halves)@.len() == old(halves)@.len(),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn put<'a>(halves: &mut [Half<'a>], run: (usize, usize), group: &[Half<'a>]) {
    let lo = run.0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        let ghost was = halves@;
        let ghost part = was.subrange(lo as int, run.1 as int);
        assert(group@.len() == part.len()) by {
            assert(group@.to_multiset().len() == part.to_multiset().len());
        }
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= run.1 <= was.len(),
            group@.len() == run.1 - lo,
            k <= group@.len(),
            halves@.len() == was.len(),
            halves@ == was.take(lo as int) + group@.take(k as int) + was.skip(lo + k),
        decreases group@.len() - k,
    ))]
    while k < group.len() {
        halves[lo + k] = group[k];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(halves@ =~= was.take(lo as int) + group@.take(k + 1) + was.skip(lo + k + 1));
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::lemma_multiset_commutative;
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(group@.take(k as int) =~= group@);
        assert(was =~= was.take(lo as int) + part + was.skip(run.1 as int));
        assert(halves@ =~= was.take(lo as int) + group@ + was.skip(run.1 as int));
    }
}

/// `from` sorted stably by `field`, `to` a buffer: by the whole value in one pass when there are
/// few enough values, else 11 bits at a time, skipping bits every half shares.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some ==> final(from)@.to_multiset() == old(from)@.to_multiset(),
))]
fn sort_by<'a>(from: &mut Vec<Half<'a>>, to: &mut Vec<Half<'a>>, field: Field) -> Option<()> {
    let whole = Digit {
        field,
        part: Part::Whole,
    };
    let top = top_of(from, whole);
    match top {
        Some(top) if top <= FEW => return pass(from, to, whole),
        _ => {}
    }
    pass(
        from,
        to,
        Digit {
            field,
            part: Part::Low,
        },
    )?;
    pass(
        from,
        to,
        Digit {
            field,
            part: Part::Middle,
        },
    )?;
    match top {
        Some(top) if top <= WIDE => Some(()),
        _ => pass(
            from,
            to,
            Digit {
                field,
                part: Part::High,
            },
        ),
    }
}

/// `from` sorted stably by `digit`, `to` a buffer; left as it is when every half has the same
/// value of it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some ==> final(from)@.to_multiset() == old(from)@.to_multiset(),
))]
fn pass<'a>(from: &mut Vec<Half<'a>>, to: &mut Vec<Half<'a>>, digit: Digit) -> Option<()> {
    if same(from, digit) {
        return Some(());
    }
    let top = top_of(from, digit)?;
    let _ends = spread(from, digit, top, to);
    core::mem::swap(from, to);
    Some(())
}

#[cfg(verus_keep_ghost)]
verus! {

/// `b` cuts `0..n` into runs: it rises strictly from 0 to `n`.
spec fn bounded(b: Seq<usize>, n: int) -> bool {
    &&& b.len() >= 1
    &&& b[0] == 0
    &&& b.last() == n
    &&& forall|i: int, j: int| 0 <= i < j < b.len() ==> #[trigger] b[i] < #[trigger] b[j]
}

} // verus!

/// Where the runs of `halves` already in order start, and their end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        bounded(r@, halves@.len() as int),
        r@.len() <= 2 ==> in_order(seen_all(halves@)),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn runs_of(halves: &[Half<'_>]) -> Vec<usize> {
    let mut bounds = Vec::new();
    bounds.push(0);
    let mut i: usize = 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(seen_all(halves@.take(1)).len() == 1);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            i <= halves@.len() || halves@.len() == 0 && i == 1 && bounds@.len() == 1,
            bounds@.len() >= 1,
            bounds@[0] == 0,
            bounds@.last() < i,
            forall|a: int, b: int| 0 <= a < b < bounds@.len() ==> #[trigger] bounds@[a] < #[trigger] bounds@[b],
            bounds@.len() == 1 && halves@.len() > 0 ==> in_order(seen_all(halves@.take(i as int))),
        decreases halves@.len() - i,
    ))]
    while i < halves.len() {
        if in_turn(&halves[i - 1], &halves[i]) {
            #[cfg(verus_keep_ghost)]
            proof! {
                if bounds@.len() == 1 {
                    lemma_in_order_push(halves@, i as int);
                }
            }
        } else {
            bounds.push(i);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(halves@.take(halves@.len() as int) =~= halves@);
        } else {
            assert(seen_all(halves@).len() == 0);
        }
    }
    if !halves.is_empty() {
        bounds.push(halves.len());
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bounds@.last() == halves@.len());
    }
    bounds
}

#[cfg(verus_keep_ghost)]
verus! {

/// Halves in order up to `k`, and half `k` after half `k - 1`, are in order up to `k + 1`.
proof fn lemma_in_order_push<'a>(halves: Seq<Half<'a>>, k: int)
    requires
        1 <= k < halves.len(),
        in_order(seen_all(halves.take(k))),
        sorts_before(halves[k - 1].seen(), halves[k].seen()),
    ensures
        in_order(seen_all(halves.take(k + 1))),
{
    let was = seen_all(halves.take(k));
    let s = seen_all(halves.take(k + 1));
    assert forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a <= b < s.len() implies sorts_before(s[a], s[b]) by {
        if b == k && a < k {
            assert(was[a] == s[a] && was[k - 1] == s[k - 1]);
            assert(sorts_before(s[a], s[k - 1]));
        } else if b < k {
            assert(was[a] == s[a] && was[b] == s[b]);
        }
    }
}

} // verus!

/// Whether `halves` are in order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r ==> in_order(seen_all(halves@)),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn in_order_all(halves: &[Half<'_>]) -> bool {
    let mut k: usize = 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(seen_all(halves@.take(1)).len() == 1);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= k,
            k <= halves@.len() || halves@.len() == 0,
            halves@.len() > 0 ==> in_order(seen_all(halves@.take(k as int))),
        decreases halves@.len() - k,
    ))]
    while k < halves.len() {
        if !in_turn(&halves[k - 1], &halves[k]) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_in_order_push(halves@, k as int);
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(halves@.take(halves@.len() as int) =~= halves@);
        } else {
            assert(seen_all(halves@).len() == 0);
        }
    }
    true
}

/// Whether half `a` sorts no later than `b`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == sorts_before(a.seen(), b.seen()),
))]
fn in_turn(a: &Half<'_>, b: &Half<'_>) -> bool {
    let (ra, rb) = (rank(a.key), rank(b.key));
    if a.node != b.node {
        a.node < b.node
    } else if ra != rb {
        ra < rb
    } else {
        a.other <= b.other
    }
}
