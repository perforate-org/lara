//! Sorting numbers a group at a time: spread by their highest bits into groups that fit in the
//! cache, each then sorted by the bits below as its turn comes, so that its numbers can be used
//! while the cache still holds them.
//!
//! # Proof
//!
//! Checked by Verus: the numbers of a group share the bits above those it is sorted by
//! (`Groups::wf`), so rising by the bits below they rise (`lemma_rises`).

use super::digit::{Digit, Word};
#[cfg(verus_keep_ghost)]
use super::digit::{Item, Order, two, upto, value_of};
use super::few::sort_few_numbers;
use super::shape::{bits_of, groups_for};
#[cfg(verus_keep_ghost)]
use super::source::Listed;
use super::source::Source;
use super::spread::{Side, spread};
#[cfg(verus_keep_ghost)]
use super::spread::{lemma_kept, rising, run_start, runs_of, sorted_by};
use super::{LARGE, SMALL};
#[cfg(verus_keep_ghost)]
use super::{lemma_put, on};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Numbers spread into groups, the groups in ascending order, and each sorted when its turn
/// comes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::graph::bulk) struct Groups {
    numbers: Vec<u64>,
    /// Where each group ends.
    ends: Vec<usize>,
    /// The bits that group the numbers.
    digit: Digit,
    /// The group whose turn is next, and where it starts.
    turn: usize,
    at: usize,
    /// Buffers of a sort.
    spare: Vec<u64>,
    counts: Vec<usize>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The numbers never fall.
pub(in crate::graph::bulk) open spec fn ascending(s: Seq<u64>) -> bool {
    forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len() ==> s[p] <= s[q]
}

impl Groups {
    /// The numbers, those of the groups that had their turn sorted.
    pub(in crate::graph::bulk) closed spec fn all(self) -> Seq<u64> {
        self.numbers@
    }

    /// How many numbers are in groups that had their turn.
    pub(in crate::graph::bulk) closed spec fn done(self) -> int {
        self.at as int
    }

    /// How many groups have their turn to come.
    pub(in crate::graph::bulk) closed spec fn left(self) -> int {
        self.ends@.len() - self.turn
    }

    /// The groups follow one another up to the last number, and a number in one still to come has
    /// its bits.
    pub(in crate::graph::bulk) closed spec fn wf(self) -> bool {
        &&& self.digit.fine()
        &&& self.digit.word is Other
        &&& self.digit.low + self.digit.bits <= 63
        &&& self.turn <= self.ends@.len()
        &&& self.at == run_start(self.ends@, self.turn as int)
        &&& self.at <= self.numbers@.len()
        &&& rising(self.ends@)
        &&& self.ends@.len() == 0 ==> self.numbers@.len() == 0
        &&& self.ends@.len() > 0 ==> self.ends@[self.ends@.len() - 1] == self.numbers@.len()
        &&& forall|u: int, p: int| #![trigger self.ends@[u], self.numbers@[p]]
            self.turn <= u < self.ends@.len() && run_start(self.ends@, u) <= p < self.ends@[u]
                ==> value_of(self.numbers@[p], self.digit) == u
        &&& forall|k: int| 0 <= k < self.numbers@.len()
            ==> (#[trigger] self.numbers@[k]) < two(self.digit.low + self.digit.bits)
    }
}

impl Groups {
    /// The group whose turn is next lies among the numbers, which share the digit's value there.
    proof fn lemma_turn(&self)
        requires
            self.wf(),
            self.turn < self.ends@.len(),
        ensures
            self.at <= self.ends@[self.turn as int] <= self.numbers@.len(),
            forall|k: int| self.at <= k < self.ends@[self.turn as int]
                ==> #[trigger] self.numbers@[k] as int / two(self.digit.low as int) == self.turn,
    {
        let (ends, g) = (self.ends@, self.turn as int);
        assert(ends[g] <= ends[ends.len() - 1]);
        if g > 0 {
            assert(ends[g - 1] <= ends[g]);
        }
        assert forall|k: int| self.at <= k < ends[g]
            implies #[trigger] self.numbers@[k] as int / two(self.digit.low as int) == g by {
            assert(value_of(self.numbers@[k], self.digit) == g);
            lemma_top(self.numbers@[k], self.digit);
        }
    }

    /// The group whose turn was next in `before` sorted, the groups are right for the next turn.
    proof fn lemma_turned(&self, before: &Self)
        requires
            before.wf(),
            before.turn < before.ends@.len(),
            before.at <= before.ends@[before.turn as int] <= before.numbers@.len(),
            self.ends == before.ends,
            self.digit == before.digit,
            self.turn == before.turn + 1,
            self.at == before.ends@[before.turn as int],
            self.numbers@.len() == before.numbers@.len(),
            self.numbers@.to_multiset() == before.numbers@.to_multiset(),
            forall|k: int| self.at <= k < self.numbers@.len() ==> #[trigger] self.numbers@[k] == before.numbers@[k],
        ensures
            self.wf(),
    {
        let (ends, now, was, digit) = (self.ends@, self.numbers@, before.numbers@, self.digit);
        let bound = two(digit.low + digit.bits);
        let small = |x: u64| x < bound;
        assert forall|k: int| 0 <= k < was.len() implies #[trigger] small(was[k]) by {}
        lemma_kept(was, now, small);
        assert forall|k: int| 0 <= k < now.len() implies (#[trigger] now[k]) < bound by {
            assert(small(now[k]));
        }
        assert forall|u: int, p: int| #![trigger ends[u], now[p]]
            self.turn <= u < ends.len() && run_start(ends, u) <= p < ends[u]
            implies value_of(now[p], digit) == u by {
            assert(ends[before.turn as int] <= ends[u - 1]);
            assert(ends[u] <= ends[ends.len() - 1]);
            assert(now[p] == was[p]);
        }
    }
}

/// The numbers `part` of `now` from `lo` on are among those of `was`, which holds the same.
proof fn lemma_from(was: Seq<u64>, now: Seq<u64>, part: Seq<u64>, lo: int)
    requires
        was.to_multiset() == now.to_multiset(),
        0 <= lo <= lo + part.len() <= now.len(),
        part == now.subrange(lo, lo + part.len()),
    ensures
        forall|k: int| 0 <= k < part.len() ==> was.contains(#[trigger] part[k]),
{
    now.to_multiset_ensures();
    was.to_multiset_ensures();
    assert forall|k: int| 0 <= k < part.len() implies was.contains(#[trigger] part[k]) by {
        assert(now[lo + k] == part[k]);
        assert(now.contains(part[k]));
        assert(now.to_multiset().count(part[k]) > 0);
        assert(was.to_multiset().count(part[k]) > 0);
    }
}

/// A number below 2 to the end of a digit is all the digit has above its lowest bit.
proof fn lemma_top(x: u64, digit: Digit)
    requires
        digit.fine(),
        x < two(digit.low + digit.bits),
    ensures
        value_of(x, digit) == x as int / two(digit.low as int),
{
    vstd::arithmetic::power2::lemma_pow2_adds(digit.low as nat, digit.bits as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(digit.low as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(digit.bits as nat);
    let (l, b, n) = (two(digit.low as int), two(digit.bits as int), x as int);
    assert(0 <= n / l < b) by (nonlinear_arith)
        requires
            0 <= n < l * b,
            l > 0;
    vstd::arithmetic::div_mod::lemma_small_mod((n / l) as nat, b as nat);
}

/// Numbers that share the bits above `total` and rise by those below rise.
proof fn lemma_rises(s: Seq<u64>, total: int, g: int)
    requires
        total >= 0,
        sorted_by(s, upto(Word::Other, total, |h: u64| 0int, 1)),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] as int / two(total) == g,
    ensures
        ascending(s),
{
    let t = two(total);
    let key: Order<u64> = upto(Word::Other, total, |h: u64| 0int, 1);
    vstd::arithmetic::power2::lemma_pow2_pos(total as nat);
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len() implies s[p] <= s[q] by {
        let (x, y) = (s[p] as int, s[q] as int);
        assert(key(s[p]) <= key(s[q]));
        assert(x % t <= y % t);
        assert(s[p] as int / t == g && s[q] as int / t == g);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, t);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y, t);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Groups {
    /// The numbers of `from`, each below 2 to the `total`, spread into groups by at most their
    /// `top` highest bits, none sorted yet.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            from.ready(),
            top <= total <= 63,
            forall|k: int| 0 <= k < from.listed().len() ==> (#[trigger] from.listed()[k]) < two(total as int),
        ensures
            r.wf(),
            r.done() == 0,
            r.all().to_multiset() == from.listed().to_multiset(),
    ))]
    pub(in crate::graph::bulk) fn of<F: Source<u64> + ?Sized>(
        from: &F,
        total: u32,
        top: u32,
    ) -> Self {
        let wanted = bits_of(groups_for(from.count()));
        let most = if top < wanted { top } else { wanted };
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::arithmetic::power2::lemma2_to64();
            if wanted > 11 {
                if wanted > 12 {
                    vstd::arithmetic::power2::lemma_pow2_strictly_increases(11, (wanted - 1) as nat);
                }
            }
        }
        let digit = Digit {
            word: Word::Other,
            low: total - most,
            bits: most,
        };
        let mut numbers = Vec::new();
        let ends = spread(from, digit, &mut numbers);
        #[cfg(verus_keep_ghost)]
        proof! {
            let small = |x: u64| x < two(total as int);
            assert forall|k: int| 0 <= k < from.listed().len() implies #[trigger] small(from.listed()[k]) by {}
            lemma_kept(from.listed(), numbers@, small);
            assert forall|k: int| 0 <= k < numbers@.len() implies (#[trigger] numbers@[k]) < two(total as int) by {
                assert(small(numbers@[k]));
            }
        }
        Self {
            numbers,
            ends,
            digit,
            turn: 0,
            at: 0,
            spare: Vec::new(),
            counts: Vec::new(),
        }
    }

    /// The next group's numbers, sorted, or none when every group had its turn.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).all().to_multiset() == old(self).all().to_multiset(),
            final(self).all().len() == old(self).all().len(),
            0 <= old(self).done() <= final(self).done() <= final(self).all().len(),
            final(self).all().take(old(self).done()) == old(self).all().take(old(self).done()),
            r is None ==> old(self).done() == old(self).all().len() && final(self).all() == old(self).all(),
            r matches Some(group) ==> {
                &&& group@ == final(self).all().subrange(old(self).done(), final(self).done())
                &&& ascending(group@)
                &&& final(self).left() < old(self).left()
                &&& forall|k: int| 0 <= k < group@.len() ==> old(self).all().contains(#[trigger] group@[k])
            },
            final(self).left() >= 0,
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves the indices in bounds"
    )]
    pub(in crate::graph::bulk) fn next(&mut self) -> Option<&[u64]> {
        if self.turn >= self.ends.len() {
            return None;
        }
        let (lo, hi) = (self.at, self.ends[self.turn]);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost g = self.turn as int;
            before.lemma_turn();
        }
        self.spare.clear();
        self.spare.resize(hi - lo, 0);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g));
        sort_part(
            self.numbers.as_mut_slice(),
            (lo, hi),
            self.spare.as_mut_slice(),
            &mut self.counts,
            self.digit.low,
        );
        self.turn += 1;
        self.at = hi;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_turned(&before);
        }
        let (_, from) = self.numbers.split_at(lo);
        let (group, _) = from.split_at(hi - lo);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(group@ =~= self.numbers@.subrange(lo as int, hi as int));
            lemma_from(before.numbers@, self.numbers@, group@, lo as int);
        }
        Some(group)
    }
}

/// The numbers from `run.0` up to `run.1`, which share the bits from `total` up, sorted in place,
/// `spare` a buffer as long as they are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(g): Ghost<int>
    requires
        total <= 63,
        run.0 <= run.1 <= old(numbers)@.len(),
        old(spare)@.len() == run.1 - run.0,
        forall|k: int| run.0 <= k < run.1 ==> #[trigger] old(numbers)@[k] as int / two(total as int) == g,
    ensures
        final(numbers)@.len() == old(numbers)@.len(),
        final(numbers)@.to_multiset() == old(numbers)@.to_multiset(),
        final(numbers)@.take(run.0 as int) == old(numbers)@.take(run.0 as int),
        forall|k: int| run.1 <= k < old(numbers)@.len() ==> #[trigger] final(numbers)@[k] == old(numbers)@[k],
        ascending(final(numbers)@.subrange(run.0 as int, run.1 as int)),
))]
fn sort_part(
    numbers: &mut [u64],
    run: (usize, usize),
    spare: &mut [u64],
    counts: &mut Vec<usize>,
    total: u32,
) {
    let (lo, hi) = run;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = numbers@;
        let ghost part = was.subrange(lo as int, hi as int);
    }
    let (_, from) = numbers.split_at_mut(lo);
    let (group, _) = from.split_at_mut(hi - lo);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(group@ =~= part);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(g));
    sort_numbers(group, spare, counts, total);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost made = group@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(numbers@ =~= was.take(lo as int) + made + was.skip(hi as int));
        assert(numbers@.subrange(lo as int, hi as int) =~= made);
        lemma_put(was, numbers@, lo as int, hi as int);
        assert(numbers@.take(lo as int) =~= was.take(lo as int));
    }
}

/// `a` sorted, its numbers sharing the bits from `total` up, `b` a buffer as long.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(g): Ghost<int>
    requires
        total <= 63,
        old(b)@.len() == old(a)@.len(),
        forall|k: int| 0 <= k < old(a)@.len() ==> #[trigger] old(a)@[k] as int / two(total as int) == g,
    ensures
        final(a)@.len() == old(a)@.len(),
        final(b)@.len() == old(b)@.len(),
        final(a)@.to_multiset() == old(a)@.to_multiset(),
        ascending(final(a)@),
))]
fn sort_numbers(a: &mut [u64], b: &mut [u64], counts: &mut Vec<usize>, total: u32) {
    if a.len() <= SMALL {
        sort_few_numbers(a);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::seq_lib::to_multiset_len(a@);
            vstd::seq_lib::to_multiset_len(old(a)@);
        }
        return;
    }
    let widest = if a.len() < LARGE { 8 } else { 11 };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = a@;
        let ghost none: Order<u64> = |h: u64| 0int;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(none), Ghost(1int));
    let side = super::sort_word(a, b, counts, (Word::Other, total, widest), Side::Here);
    if matches!(side, Side::There) {
        a.copy_from_slice(b);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let t = two(total as int);
        let shares = |x: u64| x as int / t == g;
        assert forall|k: int| 0 <= k < was.len() implies #[trigger] shares(was[k]) by {
            assert(was[k] as int / t == g);
        }
        lemma_kept(was, a@, shares);
        assert forall|k: int| 0 <= k < a@.len() implies #[trigger] a@[k] as int / t == g by {
            assert(shares(a@[k]));
        }
        lemma_rises(a@, total as int, g);
    }
}
