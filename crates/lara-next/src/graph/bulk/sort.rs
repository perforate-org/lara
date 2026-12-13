//! Sorting the halves of the edges to load: halves already in order stay as they are; others
//! sort by stable counting passes on the other end, the key's rank and then the node (an LSD radix
//! sort), each pass a read and a write of every half, whatever their order.

mod spread;

use super::Half;
#[cfg(verus_keep_ghost)]
use super::*;
use crate::record::rank;
use alloc::vec::Vec;
use spread::{Digit, Field, Part, spread, top_of};

/// The most values a pass counts by its whole value, past one per two halves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FEW: usize = 1 << 16;

/// `halves` in order: by node, the rank of the key, then the other end; none if sorting did not
/// put them in order, which it does. The order of the passes is checked, not proved: what is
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
    let mut from = halves;
    let mut to = Vec::with_capacity(from.len());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = from@;
    }
    sort_by(&mut from, &mut to, Field::Other)?;
    sort_by(&mut from, &mut to, Field::Rank)?;
    sort_by(&mut from, &mut to, Field::Node)?;
    if in_order_all(&from) {
        Some(from)
    } else {
        None
    }
}

/// `from` sorted stably by `field`, `to` a buffer: by the whole value in one pass when there are
/// few enough values, else by its low and then its high 16 bits.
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
    match top_of(from, whole) {
        Some(top) if top <= FEW || top <= from.len() / 2 => {
            spread(from, whole, top, to);
            core::mem::swap(from, to);
            return Some(());
        }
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
            part: Part::High,
        },
    )
}

/// `from` sorted stably by `digit`, `to` a buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some ==> final(from)@.to_multiset() == old(from)@.to_multiset(),
))]
fn pass<'a>(from: &mut Vec<Half<'a>>, to: &mut Vec<Half<'a>>, digit: Digit) -> Option<()> {
    let top = top_of(from, digit)?;
    spread(from, digit, top, to);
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
