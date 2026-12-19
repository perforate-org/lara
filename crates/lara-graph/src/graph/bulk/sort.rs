//! Sorting the halves of the edges to load: halves already in order stay as they are; others
//! spread by the high bits of their node into groups that fit in the cache (an MSD radix pass),
//! and each group then sorts by stable counting passes on the other end, the key's rank and the
//! node (an LSD radix sort), 11 bits at a time.
//!
//! # Proof
//!
//! Checked by Verus: each stable pass stacks its digit above the order the halves had (`stacked`),
//! so the passes of a group leave it rising by the node, the rank and the other end (`full`),
//! and the groups follow one another by the high bits of the node. The halves come out in order
//! without a check at run time.

mod few;
mod spread;

use super::Half;
#[cfg(verus_keep_ghost)]
use super::*;
use crate::record::rank;
use alloc::vec::Vec;
use spread::{Digit, Field, Part, fixed_top, spread, top_of};
#[cfg(verus_keep_ghost)]
use spread::{
    Order, field_of, lemma_kept, lemma_lex, lemma_stacked, run_start, runs_of, sorted_by, stacked,
    value_of,
};

/// The most values a pass counts by: 11 bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FEW: usize = 1 << 11;

/// The most halves sorted by insertion: more are counted by their digits, which costs as much
/// for a few as for these.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SMALL: usize = 96;

/// The most values two passes count by: 22 bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WIDE: usize = 1 << 22;

/// `halves` in order: by node, the rank of the key, then the other end; none only when a value
/// is too large to count by, which none is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(s) ==> s@.to_multiset() == halves@.to_multiset() && in_order(seen_all(s@)),
))]
pub(super) fn sorted_halves(halves: Vec<Half>) -> Option<Vec<Half>> {
    if in_order_all(&halves) {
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
    sort_groups(&mut grouped, (&ends, shift), &mut a, &mut b)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_full_in_order(grouped@);
    }
    Some(grouped)
}

/// `halves` with each group of them, which ends at the next of `groups.0` and whose nodes agree
/// from bit `groups.1` up, sorted in place, `a` and `b` buffers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        groups.1 <= 21,
        runs_of(old(halves)@, coarse_by(groups.1), groups.0@),
        groups.0@.len() == 0 ==> old(halves)@.len() == 0,
        groups.0@.len() > 0 ==> groups.0@[groups.0@.len() - 1] == old(halves)@.len(),
    ensures
        r is Some ==> final(halves)@.to_multiset() == old(halves)@.to_multiset()
            && sorted_by(final(halves)@, |h: Half| full(h)),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn sort_groups(
    halves: &mut [Half],
    groups: (&[usize], u32),
    a: &mut Vec<Half>,
    b: &mut Vec<Half>,
) -> Option<()> {
    let (ends, shift) = groups;
    let mut lo: usize = 0;
    let mut g: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = halves@;
        let ghost coarse = coarse_by(shift);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            g <= ends@.len(),
            lo <= halves@.len() == all.len(),
            lo == run_start(ends@, g as int),
            shift <= 21,
            coarse == coarse_by(shift),
            runs_of(all, coarse, ends@),
            halves@.to_multiset() == all.to_multiset(),
            forall|k: int| lo <= k < all.len() ==> #[trigger] halves@[k] == all[k],
            done(halves@, lo as int, coarse, g as int),
        decreases ends@.len() - g,
    ))]
    while g < ends.len() {
        let hi = ends[g];
        if hi < lo || hi > halves.len() {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = halves@;
            assert forall|k: int| lo <= k < hi implies #[trigger] value_of(was[k], coarse) == g as int by {
                assert(was[k] == all[k]);
                assert(value_of(all[k], coarse) == g);
            }
        }
        if hi - lo > 1 {
            take(halves, (lo, hi), a);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: int| 0 <= k < a@.len() implies #[trigger] value_of(a@[k], coarse) == g as int by {
                    assert(a@[k] == was[lo + k]);
                }
            }
            if hi - lo <= SMALL {
                few::sort_few(a);
            } else {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(g as int));
                sort_group(a, b, shift)?;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let has = |h: Half| value_of(h, coarse) == g as int;
                assert forall|k: int| 0 <= k < was.subrange(lo as int, hi as int).len() implies #[trigger] has(was.subrange(lo as int, hi as int)[k]) by {
                    assert(was.subrange(lo as int, hi as int)[k] == was[lo + k]);
                }
                lemma_kept(was.subrange(lo as int, hi as int), a@, has);
                assert forall|k: int| 0 <= k < a@.len() implies #[trigger] value_of(a@[k], coarse) == g as int by {
                    assert(has(a@[k]));
                }
            }
            put(halves, (lo, hi), a);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_done_group(was, halves@, a@, lo as int, hi as int, shift, g as int);
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_done_one(halves@, lo as int, hi as int, shift, g as int);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| hi <= k < all.len() implies #[trigger] halves@[k] == all[k] by {
                assert(halves@[k] == was[k]);
            }
        }
        lo = hi;
        g += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(lo == all.len());
        assert forall|p: int, q: int| #![trigger halves@[p], halves@[q]] 0 <= p <= q < halves@.len()
            implies (|h: Half| full(h))(halves@[p]) <= (|h: Half| full(h))(halves@[q]) by {
            assert(full(halves@[p]) <= full(halves@[q]));
        }
    }
    Some(())
}

/// `a` sorted stably by the node, the key's rank and the other end, `b` a buffer; its nodes agree
/// from bit `shift` up, so only the bits below it order them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(g): Ghost<int>
    requires
        shift <= 21,
        forall|k: int| 0 <= k < old(a)@.len() ==> #[trigger] value_of(old(a)@[k], coarse_by(shift)) == g,
    ensures
        r is Some ==> final(a)@.to_multiset() == old(a)@.to_multiset() && sorted_by(final(a)@, |h: Half| full(h)),
))]
fn sort_group(a: &mut Vec<Half>, b: &mut Vec<Half>, shift: u32) -> Option<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = a@;
        let ghost none = |h: Half| 0int;
        let ghost by_other = stacked(whole_of(Field::Other), none, 1);
        let ghost by_rank = stacked(whole_of(Field::Rank), by_other, two32());
        assert(sorted_by(a@, none));
        assert forall|h: Half| 0 <= #[trigger] by_other(h) < two32() by {}
        assert forall|h: Half| 0 <= #[trigger] by_rank(h) < two64() by {
            lemma_stack_bound(field_of(h, Field::Rank) as int, by_other(h), two32(), two32());
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(none), Ghost(1int));
    sort_by(a, b, Field::Other)?;
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(by_other), Ghost(two32()));
    sort_by(a, b, Field::Rank)?;
    if shift <= 11 {
        let under = Digit {
            field: Field::Node,
            part: Part::Under(shift),
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(by_rank), Ghost(two64()));
        pass(a, b, under)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let has = |h: Half| value_of(h, coarse_by(shift)) == g;
            lemma_kept(was, a@, has);
            assert forall|k: int| 0 <= k < a@.len() implies #[trigger] value_of(a@[k], coarse_by(shift)) == g by {
                assert(has(a@[k]));
            }
            lemma_group_under(a@, shift, g, by_rank);
        }
    } else {
        let low = Digit {
            field: Field::Node,
            part: Part::Low,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost by_low = stacked(low, by_rank, two64());
            assert forall|h: Half| 0 <= #[trigger] by_low(h) < 2048 * two64() by {
                lemma_digits(h.node);
                lemma_stack_bound(value_of(h, low), by_rank(h), 2048, two64());
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(by_rank), Ghost(two64()));
        pass(a, b, low)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(by_low), Ghost(2048 * two64()));
        pass(
            a,
            b,
            Digit {
                field: Field::Node,
                part: Part::Middle,
            },
        )?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let has = |h: Half| value_of(h, coarse_by(shift)) == g;
            lemma_kept(was, a@, has);
            assert forall|k: int| 0 <= k < a@.len() implies #[trigger] value_of(a@[k], coarse_by(shift)) == g by {
                assert(has(a@[k]));
            }
            lemma_group_wide(a@, shift, g, by_rank);
        }
    }
    Some(())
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
fn take(from: &[Half], run: (usize, usize), to: &mut Vec<Half>) {
    let (lo, hi) = run;
    to.clear();
    let mut i = lo;
    // Bound: slice: the run lies in `from`.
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
        final(halves)@ == old(halves)@.take(run.0 as int) + group@ + old(halves)@.skip(run.1 as int),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn put(halves: &mut [Half], run: (usize, usize), group: &[Half]) {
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
/// few enough values, else 11 bits at a time, skipping bits every half shares. Halves that rise
/// by `key`, each below `bound`, then rise by the field and then by `key`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(key): Ghost<Order>, Ghost(bound): Ghost<int>
    requires
        sorted_by(old(from)@, key),
        forall|h: Half| 0 <= #[trigger] key(h) < bound,
    ensures
        r is Some ==> final(from)@.to_multiset() == old(from)@.to_multiset()
            && sorted_by(final(from)@, stacked(whole_of(field), key, bound)),
))]
fn sort_by(from: &mut Vec<Half>, to: &mut Vec<Half>, field: Field) -> Option<()> {
    let whole = Digit {
        field,
        part: Part::Whole,
    };
    let top = top_of(from, whole);
    match top {
        Some(top) if top <= FEW => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(key), Ghost(bound));
            let passed = pass(from, to, whole);
            return passed;
        }
        _ => {}
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = from@;
        let ghost low = Digit { field, part: Part::Low };
        let ghost middle = Digit { field, part: Part::Middle };
        let ghost by_low = stacked(low, key, bound);
        let ghost by_middle = stacked(middle, by_low, 2048 * bound);
        assert forall|h: Half| 0 <= #[trigger] by_low(h) < 2048 * bound by {
            lemma_digits(field_of(h, field));
            lemma_stack_bound(value_of(h, low), key(h), 2048, bound);
        }
        assert forall|h: Half| 0 <= #[trigger] by_middle(h) < 4194304 * bound by {
            lemma_digits(field_of(h, field));
            lemma_stack_bound(value_of(h, middle), by_low(h), 2048, 2048 * bound);
            assert(2048 * (2048 * bound) == 4194304 * bound) by (nonlinear_arith);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(key), Ghost(bound));
    pass(
        from,
        to,
        Digit {
            field,
            part: Part::Low,
        },
    )?;
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(by_low), Ghost(2048 * bound));
    pass(
        from,
        to,
        Digit {
            field,
            part: Part::Middle,
        },
    )?;
    match top {
        Some(top) if top <= WIDE => {
            #[cfg(verus_keep_ghost)]
            proof! {
                let fits = |h: Half| (field_of(h, field) as int) < top;
                assert forall|k: int| 0 <= k < was.len() implies #[trigger] fits(was[k]) by {
                    assert(value_of(was[k], whole) < top);
                }
                lemma_kept(was, from@, fits);
                assert forall|k: int| 0 <= k < from@.len()
                    implies #[trigger] by_middle(from@[k]) == stacked(whole_of(field), key, bound)(from@[k]) by {
                    assert(fits(from@[k]));
                    assert(WIDE == 4194304) by (compute_only);
                    assert(field_of(from@[k], field) < 4194304);
                    lemma_digits(field_of(from@[k], field));
                    assert(by_middle(from@[k]) == value_of(from@[k], middle) * (2048 * bound) + (value_of(from@[k], low) * bound + key(from@[k])));
                    lemma_digits_stack(field_of(from@[k], field), key(from@[k]), bound);
                }
                lemma_same_key(from@, by_middle, stacked(whole_of(field), key, bound));
            }
            Some(())
        }
        _ => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(by_middle), Ghost(4194304 * bound));
            pass(
                from,
                to,
                Digit {
                    field,
                    part: Part::High,
                },
            )?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let high = Digit { field, part: Part::High };
                assert forall|k: int| 0 <= k < from@.len() implies
                    #[trigger] stacked(high, by_middle, 4194304 * bound)(from@[k]) == stacked(whole_of(field), key, bound)(from@[k]) by {
                    lemma_digits(field_of(from@[k], field));
                    lemma_digits_stack(field_of(from@[k], field), key(from@[k]), bound);
                }
                lemma_same_key(from@, stacked(high, by_middle, 4194304 * bound), stacked(whole_of(field), key, bound));
            }
            Some(())
        }
    }
}

/// `from` sorted stably by `digit`, `to` a buffer; left as it is when every half has the same
/// value of it. Halves that rise by `key`, each below `bound`, then rise by the digit and then
/// by `key`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(key): Ghost<Order>, Ghost(bound): Ghost<int>
    requires
        sorted_by(old(from)@, key),
        forall|h: Half| 0 <= #[trigger] key(h) < bound,
    ensures
        r is Some ==> final(from)@.to_multiset() == old(from)@.to_multiset()
            && sorted_by(final(from)@, stacked(digit, key, bound)),
))]
fn pass(from: &mut Vec<Half>, to: &mut Vec<Half>, digit: Digit) -> Option<()> {
    let top = match fixed_top(digit) {
        Some(top) => top,
        None => top_of(from, digit)?,
    };
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(key));
    spread::sort_pass(from, to, digit, top);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_stacked(from@, digit, key, bound);
    }
    Some(())
}

#[cfg(verus_keep_ghost)]
verus! {

/// 2 to the 32.
spec fn two32() -> int {
    0x1_0000_0000
}

/// 2 to the 64.
spec fn two64() -> int {
    0x1_0000_0000_0000_0000
}

/// The digit of the whole value of `field`.
spec fn whole_of(field: Field) -> Digit {
    Digit { field, part: Part::Whole }
}

/// The digit of a node's bits from `shift` up, which groups the halves.
spec fn coarse_by(shift: u32) -> Digit {
    Digit { field: Field::Node, part: Part::Above(shift) }
}

/// What orders the halves of a node: the rank of the key above the other end.
spec fn rest(h: Half) -> int {
    rank_of(h.key) * two32() + h.other as int
}

/// What orders the halves: the node above the rank of the key above the other end.
spec fn full(h: Half) -> int {
    h.node as int * two64() + rest(h)
}

/// The halves before `lo` are in order, each in a group before `g`.
spec fn done(s: Seq<Half>, lo: int, coarse: Digit, g: int) -> bool {
    &&& forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < lo ==> full(s[p]) <= full(s[q])
    &&& forall|p: int| 0 <= p < lo ==> #[trigger] value_of(s[p], coarse) < g
}

/// A key's rank fits in 32 bits.
proof fn lemma_rank_fits(key: Key)
    ensures
        0 <= rank_of(key) < 0x4_0000,
{
}

/// What orders the halves of a node is below 2 to the 64.
proof fn lemma_rest(h: Half)
    ensures
        0 <= rest(h) < two64(),
{
    lemma_rank_fits(h.key);
    lemma_stack_bound(rank_of(h.key), h.other as int, two32(), two32());
}

/// A number below `top` stacked over a key below `bound` is below `top * bound`.
proof fn lemma_stack_bound(x: int, k: int, top: int, bound: int)
    requires
        0 <= x < top,
        0 <= k < bound,
    ensures
        0 <= x * bound + k < top * bound,
{
    assert(0 <= x * bound + k < top * bound) by (nonlinear_arith)
        requires
            0 <= x < top,
            0 <= k < bound;
}

/// The 11-bit digits of a value and how they make it up.
proof fn lemma_digits(v: u32)
    ensures
        (v & 0x7ff) < 2048,
        ((v >> 11u32) & 0x7ff) < 2048,
        (v >> 22u32) < 1024,
        (v & 0x7ff) as int + ((v >> 11u32) & 0x7ff) as int * 2048 == (v & 0x3fffff) as int,
        (v & 0x3fffff) as int + (v >> 22u32) as int * 4194304 == v as int,
        v < 4194304 ==> (v & 0x3fffff) == v,
{
    assert((v & 0x7ff) < 2048) by (bit_vector);
    assert(((v >> 11u32) & 0x7ff) < 2048) by (bit_vector);
    assert((v >> 22u32) < 1024) by (bit_vector);
    assert((v & 0x7ff) + ((v >> 11u32) & 0x7ff) * 2048 == (v & 0x3fffff)) by (bit_vector);
    assert((v & 0x3fffff) + (v >> 22u32) * 4194304 == v) by (bit_vector);
    assert(v < 4194304 ==> (v & 0x3fffff) == v) by (bit_vector);
}

/// The digits of a value stacked over a key make the value stacked over it.
proof fn lemma_digits_stack(v: u32, k: int, bound: int)
    ensures
        ((v >> 11u32) & 0x7ff) as int * (2048 * bound) + ((v & 0x7ff) as int * bound + k)
            == (v & 0x3fffff) as int * bound + k,
        (v >> 22u32) as int * (4194304 * bound) + (((v >> 11u32) & 0x7ff) as int * (2048 * bound) + ((v & 0x7ff) as int * bound + k))
            == v as int * bound + k,
{
    lemma_digits(v);
    let (low, mid, high, wide) = ((v & 0x7ff) as int, ((v >> 11u32) & 0x7ff) as int, (v >> 22u32) as int, (v & 0x3fffff) as int);
    assert(mid * (2048 * bound) + (low * bound + k) == (low + mid * 2048) * bound + k) by (nonlinear_arith);
    assert(high * (4194304 * bound) + (wide * bound + k) == (wide + high * 4194304) * bound + k) by (nonlinear_arith);
}

/// Halves that rise by one key rise by another that agrees with it on each of them.
proof fn lemma_same_key(s: Seq<Half>, a: spec_fn(Half) -> int, b: spec_fn(Half) -> int)
    requires
        sorted_by(s, a),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] a(s[k]) == b(s[k]),
    ensures
        sorted_by(s, b),
{
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len() implies b(s[p]) <= b(s[q]) by {
        assert(a(s[p]) == b(s[p]) && a(s[q]) == b(s[q]));
    }
}

/// Nodes whose bits from `shift` up agree compare as their low bits do.
proof fn lemma_masks(x: u32, y: u32, shift: u32)
    requires
        x >> shift == y >> shift,
        shift <= 21,
    ensures
        ((x & 0x3fffff) < (y & 0x3fffff)) == (x < y),
        ((x & 0x3fffff) == (y & 0x3fffff)) == (x == y),
        ((x & sub(1u32 << shift, 1)) < (y & sub(1u32 << shift, 1))) == (x < y),
        ((x & sub(1u32 << shift, 1)) == (y & sub(1u32 << shift, 1))) == (x == y),
{
    assert(((x & 0x3fffff) < (y & 0x3fffff)) == (x < y)) by (bit_vector)
        requires
            x >> shift == y >> shift,
            shift <= 21;
    assert(((x & 0x3fffff) == (y & 0x3fffff)) == (x == y)) by (bit_vector)
        requires
            x >> shift == y >> shift,
            shift <= 21;
    assert(((x & sub(1u32 << shift, 1)) < (y & sub(1u32 << shift, 1))) == (x < y)) by (bit_vector)
        requires
            x >> shift == y >> shift,
            shift <= 21;
    assert(((x & sub(1u32 << shift, 1)) == (y & sub(1u32 << shift, 1))) == (x == y)) by (bit_vector)
        requires
            x >> shift == y >> shift,
            shift <= 21;
}

/// A half whose node's low bits, stacked over the rest, come no later than another's, when
/// their low bits compare as their nodes, comes no later.
proof fn lemma_pair(x: Half, y: Half, mx: int, my: int)
    requires
        (mx < my) == (x.node < y.node),
        (mx == my) == (x.node == y.node),
        mx * two64() + rest(x) <= my * two64() + rest(y),
    ensures
        full(x) <= full(y),
{
    lemma_rest(x);
    lemma_rest(y);
    lemma_lex(mx, rest(x), my, rest(y), two64());
    lemma_lex(x.node as int, rest(x), y.node as int, rest(y), two64());
}

/// What sorting by the rank above the other end, starting from no order, sorts by.
proof fn lemma_by_rank(h: Half)
    ensures
        stacked(whole_of(Field::Rank), stacked(whole_of(Field::Other), |h: Half| 0int, 1), two32())(h) == rest(h),
{
    lemma_rank_fits(h.key);
}

/// A group whose nodes agree from bit `shift` up, at most 11, sorted by the bits below it and
/// then by the rest, is in order.
proof fn lemma_group_under(s: Seq<Half>, shift: u32, g: int, by_rank: spec_fn(Half) -> int)
    requires
        shift <= 11,
        by_rank == stacked(whole_of(Field::Rank), stacked(whole_of(Field::Other), |h: Half| 0int, 1), two32()),
        sorted_by(s, stacked(Digit { field: Field::Node, part: Part::Under(shift) }, by_rank, two64())),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] value_of(s[k], coarse_by(shift)) == g,
    ensures
        sorted_by(s, |h: Half| full(h)),
{
    let under = Digit { field: Field::Node, part: Part::Under(shift) };
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len()
        implies (|h: Half| full(h))(s[p]) <= (|h: Half| full(h))(s[q]) by {
        let (x, y) = (s[p].node, s[q].node);
        assert(value_of(s[p], coarse_by(shift)) == g && value_of(s[q], coarse_by(shift)) == g);
        assert(x >> shift == y >> shift);
        lemma_masks(x, y, shift);
        lemma_by_rank(s[p]);
        lemma_by_rank(s[q]);
        lemma_pair(s[p], s[q], value_of(s[p], under), value_of(s[q], under));
    }
}

/// A group whose nodes agree from bit `shift` up sorted by the low and then the middle 11 bits
/// of the node, after the rest, is in order.
proof fn lemma_group_wide(s: Seq<Half>, shift: u32, g: int, by_rank: spec_fn(Half) -> int)
    requires
        shift <= 21,
        by_rank == stacked(whole_of(Field::Rank), stacked(whole_of(Field::Other), |h: Half| 0int, 1), two32()),
        sorted_by(s, stacked(Digit { field: Field::Node, part: Part::Middle },
            stacked(Digit { field: Field::Node, part: Part::Low }, by_rank, two64()), 2048 * two64())),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] value_of(s[k], coarse_by(shift)) == g,
    ensures
        sorted_by(s, |h: Half| full(h)),
{
    let key = stacked(Digit { field: Field::Node, part: Part::Middle },
        stacked(Digit { field: Field::Node, part: Part::Low }, by_rank, two64()), 2048 * two64());
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len()
        implies (|h: Half| full(h))(s[p]) <= (|h: Half| full(h))(s[q]) by {
        let (x, y) = (s[p].node, s[q].node);
        assert(value_of(s[p], coarse_by(shift)) == g && value_of(s[q], coarse_by(shift)) == g);
        assert(x >> shift == y >> shift);
        lemma_masks(x, y, shift);
        lemma_by_rank(s[p]);
        lemma_by_rank(s[q]);
        lemma_digits_stack(x, rest(s[p]), two64());
        lemma_digits_stack(y, rest(s[q]), two64());
        assert(key(s[p]) == (x & 0x3fffff) as int * two64() + rest(s[p]));
        assert(key(s[q]) == (y & 0x3fffff) as int * two64() + rest(s[q]));
        lemma_pair(s[p], s[q], (x & 0x3fffff) as int, (y & 0x3fffff) as int);
    }
}

/// A half in an earlier group comes before one in a later group.
proof fn lemma_groups_apart(x: Half, y: Half, shift: u32)
    requires
        shift <= 21,
        value_of(x, coarse_by(shift)) < value_of(y, coarse_by(shift)),
    ensures
        full(x) < full(y),
{
    let (a, b) = (x.node, y.node);
    assert((a >> shift) < (b >> shift) ==> a < b) by (bit_vector);
    lemma_rest(x);
    lemma_rest(y);
    lemma_lex(a as int, rest(x), b as int, rest(y), two64());
}

/// Sorting the group from `lo` to `hi` into `a` extends the halves in order up to `hi`.
proof fn lemma_done_group(was: Seq<Half>, s: Seq<Half>, a: Seq<Half>, lo: int, hi: int, shift: u32, g: int)
    requires
        0 <= lo <= hi <= was.len(),
        shift <= 21,
        done(was, lo, coarse_by(shift), g),
        s.len() == was.len(),
        s == was.take(lo) + a + was.skip(hi),
        sorted_by(a, |h: Half| full(h)),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] value_of(a[k], coarse_by(shift)) == g,
    ensures
        done(s, hi, coarse_by(shift), g + 1),
        forall|k: int| hi <= k < s.len() ==> #[trigger] s[k] == was[k],
{
    assert(a.len() == hi - lo);
    assert forall|k: int| 0 <= k < lo implies #[trigger] s[k] == was[k] by {}
    assert forall|k: int| lo <= k < hi implies #[trigger] s[k] == a[k - lo] by {}
    assert forall|k: int| hi <= k < s.len() implies #[trigger] s[k] == was[k] by {}
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < hi implies full(s[p]) <= full(s[q]) by {
        if q < lo {
            assert(full(was[p]) <= full(was[q]));
        } else if p >= lo {
            assert(s[p] == a[p - lo] && s[q] == a[q - lo]);
            assert((|h: Half| full(h))(a[p - lo]) <= (|h: Half| full(h))(a[q - lo]));
        } else {
            assert(value_of(was[p], coarse_by(shift)) < g);
            assert(value_of(a[q - lo], coarse_by(shift)) == g);
            lemma_groups_apart(s[p], s[q], shift);
        }
    }
    assert forall|p: int| 0 <= p < hi implies #[trigger] value_of(s[p], coarse_by(shift)) < g + 1 by {
        if p < lo {
            assert(value_of(was[p], coarse_by(shift)) < g);
        } else {
            assert(value_of(a[p - lo], coarse_by(shift)) == g);
        }
    }
}

/// A group of at most one half from `lo` extends the halves in order up to its end.
proof fn lemma_done_one(s: Seq<Half>, lo: int, hi: int, shift: u32, g: int)
    requires
        0 <= lo <= hi <= s.len(),
        hi <= lo + 1,
        shift <= 21,
        done(s, lo, coarse_by(shift), g),
        forall|k: int| lo <= k < hi ==> #[trigger] value_of(s[k], coarse_by(shift)) == g,
    ensures
        done(s, hi, coarse_by(shift), g + 1),
{
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < hi implies full(s[p]) <= full(s[q]) by {
        if q >= lo && p < q {
            lemma_groups_apart(s[p], s[q], shift);
        }
    }
    assert forall|p: int| 0 <= p < hi implies #[trigger] value_of(s[p], coarse_by(shift)) < g + 1 by {}
}

/// Halves that rise by what orders them are in order.
proof fn lemma_full_in_order(s: Seq<Half>)
    requires
        sorted_by(s, |h: Half| full(h)),
    ensures
        in_order(seen_all(s)),
{
    let v = seen_all(s);
    assert forall|a: int, b: int| #![trigger v[a], v[b]] 0 <= a <= b < v.len() implies sorts_before(v[a], v[b]) by {
        let (x, y) = (s[a], s[b]);
        assert((|h: Half| full(h))(x) <= (|h: Half| full(h))(y));
        lemma_rest(x);
        lemma_rest(y);
        lemma_rank_fits(x.key);
        lemma_rank_fits(y.key);
        lemma_lex(x.node as int, rest(x), y.node as int, rest(y), two64());
        lemma_lex(rank_of(x.key), x.other as int, rank_of(y.key), y.other as int, two32());
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// Halves in order up to `k`, and half `k` after half `k - 1`, are in order up to `k + 1`.
proof fn lemma_in_order_push(halves: Seq<Half>, k: int)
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
fn in_order_all(halves: &[Half]) -> bool {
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
fn in_turn(a: &Half, b: &Half) -> bool {
    let (ra, rb) = (rank(a.key), rank(b.key));
    if a.node != b.node {
        a.node < b.node
    } else if ra != rb {
        ra < rb
    } else {
        a.other <= b.other
    }
}
