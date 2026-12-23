//! Whether the values a head marks lie between the bounds it keeps, for [`super::bodies`]: an
//! extent's values at a time.

#[cfg(verus_keep_ghost)]
use super::super::{be_at, bounded, floor_at, halved, joined_values, stretch, value_at};
#[cfg(verus_keep_ghost)]
use crate::node::aside::bit_in;
use crate::store::spell::Number;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Whether each value `w` wide of `vals`, those of the node offsets from `lo` to `hi`, that the
/// bitmap of `head` marks lies between the head's bounds.
pub(super) open spec fn bounded_over(head: Seq<u8>, vals: Seq<u8>, w: int, lo: int, hi: int) -> bool {
    forall|x: int| lo <= x < hi && #[trigger] bit_in(head, x) ==> {
        &&& be_at(head, floor_at(w), w) <= be_at(vals, value_at(w, x - lo), w)
        &&& be_at(vals, value_at(w, x - lo), w) <= be_at(head, floor_at(w) + w, w)
    }
}

/// A prefix `head` of a head and the prefixes `one` and `two` of its extents of values, holding
/// the bitmap, bounds and values, bound the values, an extent's at a time, just when the whole
/// does, as [`bounded`] asks.
pub(super) proof fn lemma_bounded_prefix(head: Seq<u8>, body: Seq<u8>, one: Seq<u8>, two: Seq<u8>, first: Seq<u8>, second: Seq<u8>, w: int)
    requires
        1 <= w <= 32,
        floor_at(w) + 2 * w <= body.len(),
        head == body.subrange(0, floor_at(w) + 2 * w),
        stretch(w) * w <= first.len(),
        one == first.subrange(0, stretch(w) * w),
        halved(w) ==> stretch(w) * w <= second.len() && two == second.subrange(0, stretch(w) * w),
    ensures
        bounded(body, joined_values(w, first, second), w)
            == (bounded_over(head, one, w, 0, stretch(w)) && (halved(w) ==> bounded_over(head, two, w, 128, 256))),
{
    let f = floor_at(w);
    let vals = joined_values(w, first, second);
    assert(head.subrange(f, f + w) =~= body.subrange(f, f + w));
    assert(head.subrange(f + w, f + 2 * w) =~= body.subrange(f + w, f + 2 * w));
    assert forall|x: int| #![trigger bit_in(body, x)] #![trigger bit_in(head, x)] 0 <= x < 256
        implies bit_in(body, x) == bit_in(head, x)
        && (x < stretch(w) ==> be_at(one, value_at(w, x - 0), w) == be_at(vals, value_at(w, x), w))
        && (x >= stretch(w) ==> be_at(two, value_at(w, x - 128), w) == be_at(vals, value_at(w, x), w)) by {
        assert(head[x / 8] == body[x / 8]);
        let q = if x < stretch(w) { x } else { x - 128 };
        assert(0 <= q * w && q * w + w <= stretch(w) * w) by (nonlinear_arith)
            requires 0 <= q < stretch(w), 1 <= w;
        assert(x * w == q * w + if x < stretch(w) { 0 } else { 128 * w }) by (nonlinear_arith)
            requires q == if x < stretch(w) { x } else { x - 128 };
        if x < stretch(w) {
            assert(one.subrange(x * w, x * w + w) =~= vals.subrange(x * w, x * w + w));
        } else {
            assert(two.subrange(q * w, q * w + w) =~= vals.subrange(x * w, x * w + w));
        }
    }
    if bounded(body, vals, w) {
        assert forall|x: int| 0 <= x < stretch(w) && #[trigger] bit_in(head, x) implies {
            &&& be_at(head, floor_at(w), w) <= be_at(one, value_at(w, x - 0), w)
            &&& be_at(one, value_at(w, x - 0), w) <= be_at(head, floor_at(w) + w, w)
        } by {
            assert(bit_in(body, x));
        }
        assert forall|x: int| halved(w) && 128 <= x < 256 && #[trigger] bit_in(head, x) implies {
            &&& be_at(head, floor_at(w), w) <= be_at(two, value_at(w, x - 128), w)
            &&& be_at(two, value_at(w, x - 128), w) <= be_at(head, floor_at(w) + w, w)
        } by {
            assert(bit_in(body, x));
        }
    } else {
        let x = choose|x: int| 0 <= x < 256 && #[trigger] bit_in(body, x) && !{
            &&& be_at(body, floor_at(w), w) <= be_at(vals, value_at(w, x), w)
            &&& be_at(vals, value_at(w, x), w) <= be_at(body, floor_at(w) + w, w)
        };
        assert(bit_in(head, x));
    }
}

} // verus!

/// Whether each value of `vals`, of `width` bytes, those of the node offsets from `lo` on, that
/// `head`'s bitmap marks lies between the bounds `head` ends with.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(hi): Ghost<int>
    requires
        1 <= width <= 32,
        head@.len() == floor_at(width as int) + 2 * width,
        lo <= hi <= 256,
        vals@.len() == (hi - lo) * width,
    ensures
        r == bounded_over(head@, vals@, width as int, lo as int, hi),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    reason = "below 4096 (proved); Verus has no `usize::try_from`, and proves the index in bounds"
)]
pub(super) fn values_bounded(head: &[u8], vals: &[u8], width: u64, lo: u64) -> bool {
    let (_, bounds) = head.split_at(head.len() - 2 * width as usize);
    let (floor, ceiling) = bounds.split_at(width as usize);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(floor@ =~= head@.subrange(floor_at(width as int), floor_at(width as int) + width));
        assert(ceiling@ =~= head@.subrange(floor_at(width as int) + width, floor_at(width as int) + 2 * width));
    }
    let (floor, ceiling) = (Number::of(floor), Number::of(ceiling));
    let (mut x, mut rest) = (lo, vals);
    // Bound: slice: each step takes a value, of a byte or more, from those `vals` holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= x <= hi,
            rest@ == vals@.subrange((x - lo) * width, vals@.len() as int),
            rest@.len() == (hi - x) * width,
            0 <= (x - lo) * width,
            floor.value() == be_at(head@, floor_at(width as int), width as int),
            ceiling.value() == be_at(head@, floor_at(width as int) + width, width as int),
            forall|y: int| lo <= y < x && #[trigger] bit_in(head@, y) ==> {
                &&& be_at(head@, floor_at(width as int), width as int) <= be_at(vals@, value_at(width as int, y - lo), width as int)
                &&& be_at(vals@, value_at(width as int, y - lo), width as int) <= be_at(head@, floor_at(width as int) + width, width as int)
            },
        decreases hi - x,
    ))]
    while !rest.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! {
            if x == hi {
                assert((hi - x) * width == 0) by (nonlinear_arith) requires x == hi;
            }
            assert(width <= (hi - x) * width && (hi - x) * width - width == (hi - (x + 1)) * width) by (nonlinear_arith)
                requires x < hi, 1 <= width;
            assert((x - lo) * width + width == (x + 1 - lo) * width) by (nonlinear_arith);
            assert((x - lo) * width + (hi - x) * width == (hi - lo) * width) by (nonlinear_arith);
        }
        let (value, past) = rest.split_at(width as usize);
        let b = head[(x / 8) as usize];
        let s = (x % 8) as u8;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bit_in(head@, x as int) == ((b >> s) & 1 == 1));
            assert(value@ =~= vals@.subrange((x - lo) * width, (x - lo) * width + width));
            assert(past@ =~= vals@.subrange((x + 1 - lo) * width, vals@.len() as int));
        }
        if (b >> s) & 1 == 1 {
            let v = Number::of(value);
            if !floor.at_most(&v) || !v.at_most(&ceiling) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(bit_in(head@, x as int));
                }
                return false;
            }
        }
        rest = past;
        x += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if x < hi {
            assert((hi - x) * width >= 1) by (nonlinear_arith) requires x < hi, 1 <= width;
        }
    }
    true
}
