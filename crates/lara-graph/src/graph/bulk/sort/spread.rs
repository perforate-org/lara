//! A counting sort pass: the halves spread by one digit into a run per value of it, in the order
//! they come within each run, so that passes by the other end, the key's rank and then the node
//! put them in order.
//!
//! # Proof
//!
//! Checked by Verus: a pass keeps the halves (as a multiset). The runs start where the halves
//! with a smaller value end (`below`), each run gets as many halves as have its value
//! (`count`), and a half written at the end of its run is outside every other run. A pass is
//! stable: halves that rise by some key come out rising by the digit and then by that key
//! (`spread_by`), each run holding just the halves of its value (`runs_of`).

use super::super::Half;
#[cfg(verus_keep_ghost)]
use super::super::*;
use crate::record::rank;
use alloc::vec;
use alloc::vec::Vec;

/// The field of a half a pass spreads the halves by.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) enum Field {
    /// The node at the other end.
    Other,
    /// The rank of the key.
    Rank,
    /// The node the half is kept at.
    Node,
}

/// The part of a field's value a pass counts by: the whole value when there are few enough of
/// them to count, else 11 bits at a time, so that the counts stay in the cache.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) enum Part {
    /// The whole value.
    Whole,
    /// Bits 0 to 10.
    Low,
    /// Bits 11 to 21.
    Middle,
    /// Bits 22 to 31.
    High,
    /// The bits from this one up (none past 31).
    Above(u32),
    /// The bits below this one (all of them from 32 up).
    Under(u32),
}

/// What a pass spreads the halves by: a part of the value of a field.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) struct Digit {
    /// The field.
    pub(super) field: Field,
    /// The part of its value.
    pub(super) part: Part,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The value of `field` of half `h`.
pub(super) open spec fn field_of(h: Half, field: Field) -> u32 {
    match field {
        Field::Other => h.other,
        Field::Rank => rank_of(h.key) as u32,
        Field::Node => h.node,
    }
}

/// The value of `digit` of half `h`.
pub(super) open spec fn value_of(h: Half, digit: Digit) -> int {
    let v = field_of(h, digit.field);
    match digit.part {
        Part::Whole => v as int,
        Part::Low => (v & 0x7ff) as int,
        Part::Middle => ((v >> 11u32) & 0x7ff) as int,
        Part::High => (v >> 22u32) as int,
        Part::Above(shift) => if shift < 32 { (v >> shift) as int } else { 0 },
        Part::Under(shift) => if shift < 32 { (v & sub(1u32 << shift, 1)) as int } else { v as int },
    }
}

/// How many of `s` have the value `v` of `digit`.
pub(super) open spec fn count(s: Seq<Half>, digit: Digit, v: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count(s.drop_last(), digit, v) + if value_of(s.last(), digit) == v { 1int } else { 0int }
    }
}

/// How many of `s` have a value of `digit` below `v`.
pub(super) open spec fn below(s: Seq<Half>, digit: Digit, v: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        below(s.drop_last(), digit, v) + if value_of(s.last(), digit) < v { 1int } else { 0int }
    }
}

/// The halves of `to` in the runs `0..m`: run `k` from `start[k]` up to `pos[k]`.
pub(super) open spec fn runs(to: Seq<Half>, start: Seq<usize>, pos: Seq<usize>, m: int) -> Multiset<Half>
    decreases m,
{
    if m <= 0 {
        Multiset::empty()
    } else {
        runs(to, start, pos, m - 1).add(to.subrange(start[m - 1] as int, pos[m - 1] as int).to_multiset())
    }
}

/// Counts are never negative, and those of a prefix are no more than those of the whole.
proof fn lemma_count_prefix(s: Seq<Half>, digit: Digit, v: int, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        0 <= count(s.take(i), digit, v) <= count(s, digit, v),
    decreases s.len() - i,
{
    lemma_count_nonneg(s.take(i), digit, v);
    if i < s.len() {
        lemma_count_prefix(s, digit, v, i + 1);
        assert(s.take(i + 1).drop_last() =~= s.take(i));
        assert(count(s.take(i + 1), digit, v) >= count(s.take(i), digit, v));
    } else {
        assert(s.take(i) =~= s);
    }
}

/// Counts are never negative.
proof fn lemma_count_nonneg(s: Seq<Half>, digit: Digit, v: int)
    ensures
        count(s, digit, v) >= 0,
        below(s, digit, v) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_nonneg(s.drop_last(), digit, v);
    }
}

/// No more of `s` have a value than there are of `s`.
proof fn lemma_count_len(s: Seq<Half>, digit: Digit, v: int)
    ensures
        count(s, digit, v) <= s.len(),
        0 <= below(s, digit, v) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_len(s.drop_last(), digit, v);
    }
}

/// Those below `v + 1` are those below `v` and those at `v`.
proof fn lemma_below_step(s: Seq<Half>, digit: Digit, v: int)
    ensures
        below(s, digit, v + 1) == below(s, digit, v) + count(s, digit, v),
        count(s, digit, v) >= 0,
    decreases s.len(),
{
    lemma_count_nonneg(s, digit, v);
    if s.len() > 0 {
        lemma_below_step(s.drop_last(), digit, v);
    }
}

/// None is below 0 when no value is negative, and all are below a value above all of them.
proof fn lemma_below_ends(s: Seq<Half>, digit: Digit, top: int)
    requires
        forall|k: int| 0 <= k < s.len() ==> 0 <= #[trigger] value_of(s[k], digit) < top,
    ensures
        below(s, digit, 0) == 0,
        below(s, digit, top) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|k: int| 0 <= k < t.len() implies 0 <= #[trigger] value_of(t[k], digit) < top by {
            assert(t[k] == s[k]);
        }
        lemma_below_ends(t, digit, top);
        assert(value_of(s[s.len() - 1], digit) < top);
    }
}

/// Runs below `m` that miss position `q = pos[w]` keep their halves when `q` is written, and the
/// run `w` ending at `q` gains the half written there when it grows over it.
proof fn lemma_runs_write(to: Seq<Half>, start: Seq<usize>, pos: Seq<usize>, w: int, h: Half, m: int)
    requires
        0 <= m <= start.len(),
        m <= pos.len(),
        0 <= w < start.len(),
        w < pos.len(),
        start[w] <= pos[w] < to.len(),
        pos[w] < usize::MAX,
        forall|k: int| 0 <= k < m ==> #[trigger] start[k] <= pos[k] <= to.len(),
        forall|k: int| 0 <= k < m && k != w ==> #[trigger] pos[k] <= pos[w] as int || start[k] > pos[w] as int,
    ensures
        runs(to.update(pos[w] as int, h), start, pos.update(w, (pos[w] + 1) as usize), m)
            == if w < m { runs(to, start, pos, m).insert(h) } else { runs(to, start, pos, m) },
    decreases m,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    if m > 0 {
        lemma_runs_write(to, start, pos, w, h, m - 1);
        let k = m - 1;
        let q = pos[w] as int;
        let to2 = to.update(q, h);
        let pos2 = pos.update(w, (pos[w] + 1) as usize);
        if k == w {
            assert(to2.subrange(start[k] as int, pos2[k] as int) =~= to.subrange(start[k] as int, pos[k] as int).push(h));
        } else {
            assert(pos2[k] == pos[k]);
            assert(to2.subrange(start[k] as int, pos2[k] as int) =~= to.subrange(start[k] as int, pos[k] as int));
        }
    }
}

/// Runs below `m` that each end where the next starts, the first at 0, hold the halves of `to`
/// up to where the last ends.
proof fn lemma_runs_full(to: Seq<Half>, start: Seq<usize>, pos: Seq<usize>, m: int)
    requires
        0 <= m < start.len(),
        m <= pos.len(),
        start[0] == 0,
        forall|k: int| 0 <= k < m ==> #[trigger] pos[k] == start[k + 1],
        forall|a: int, b: int| 0 <= a <= b <= m ==> #[trigger] start[a] <= #[trigger] start[b],
        start[m] <= to.len(),
    ensures
        runs(to, start, pos, m) == to.subrange(0, start[m] as int).to_multiset(),
    decreases m,
{
    if m == 0 {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(to.subrange(0, 0) =~= Seq::<Half>::empty());
    } else {
        assert(start[m - 1] <= start[m]);
        lemma_runs_full(to, start, pos, m - 1);
        let (a, b) = (start[m - 1] as int, start[m] as int);
        assert(pos[m - 1] == start[m]);
        assert(to.subrange(0, a) + to.subrange(a, b) =~= to.subrange(0, b));
        vstd::seq_lib::lemma_multiset_commutative(to.subrange(0, a), to.subrange(a, b));
    }
}

/// Runs below `m` that start where they end are empty.
proof fn lemma_runs_empty(to: Seq<Half>, start: Seq<usize>, pos: Seq<usize>, m: int)
    requires
        0 <= m <= start.len(),
        m <= pos.len(),
        forall|k: int| 0 <= k < m ==> #[trigger] start[k] == pos[k] && pos[k] <= to.len(),
    ensures
        runs(to, start, pos, m) == Multiset::<Half>::empty(),
    decreases m,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    if m > 0 {
        lemma_runs_empty(to, start, pos, m - 1);
        assert(to.subrange(start[m - 1] as int, pos[m - 1] as int) =~= Seq::<Half>::empty());
    }
}

/// Starts that rise between neighbours rise between any two.
proof fn lemma_starts_rise_all(start: Seq<usize>, top: int)
    requires
        start.len() == top + 1,
        forall|u: int| 0 <= u < top ==> #[trigger] start[u + 1] >= start[u],
    ensures
        forall|a: int, b: int| 0 <= a <= b <= top ==> #[trigger] start[a] <= #[trigger] start[b],
{
    assert forall|a: int, b: int| 0 <= a <= b <= top implies #[trigger] start[a] <= #[trigger] start[b] by {
        lemma_starts_order(start, top, a, b);
    }
}

/// [`lemma_starts_rise_all`] for one pair.
proof fn lemma_starts_order(start: Seq<usize>, top: int, a: int, b: int)
    requires
        start.len() == top + 1,
        0 <= a <= b <= top,
        forall|u: int| 0 <= u < top ==> #[trigger] start[u + 1] >= start[u],
    ensures
        start[a] <= start[b],
    decreases b - a,
{
    if a < b {
        lemma_starts_order(start, top, a + 1, b);
        assert(start[a + 1] >= start[a]);
    }
}

/// An order of halves: by a number each has.
pub(super) type Order = spec_fn(Half) -> int;

/// The halves rise by `key`.
pub(super) open spec fn sorted_by(s: Seq<Half>, key: spec_fn(Half) -> int) -> bool {
    forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len() ==> key(s[p]) <= key(s[q])
}

/// The halves rise by the value of `digit`, and those with the same value by `key`.
pub(super) open spec fn spread_by(s: Seq<Half>, digit: Digit, key: spec_fn(Half) -> int) -> bool {
    forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len() ==> {
        ||| value_of(s[p], digit) < value_of(s[q], digit)
        ||| value_of(s[p], digit) == value_of(s[q], digit) && key(s[p]) <= key(s[q])
    }
}

/// The key of halves spread by `digit` after `key`, each key below `bound`: the value of the
/// digit above the key.
pub(super) open spec fn stacked(digit: Digit, key: spec_fn(Half) -> int, bound: int) -> spec_fn(Half) -> int {
    |h: Half| value_of(h, digit) * bound + key(h)
}

/// The start of run `u` of runs that end at `ends`.
pub(super) open spec fn run_start(ends: Seq<usize>, u: int) -> int {
    if u == 0 { 0 } else { ends[u - 1] as int }
}

/// Each run `u` of `s`, from the end of the one before to `ends[u]`, holds halves whose value of
/// `digit` is `u`.
pub(super) open spec fn runs_of(s: Seq<Half>, digit: Digit, ends: Seq<usize>) -> bool {
    forall|u: int, p: int| #![trigger ends[u], s[p]] 0 <= u < ends.len() && run_start(ends, u) <= p < ends[u]
        ==> value_of(s[p], digit) == u
}

/// Numbers stacked over keys below `bound` compare as the numbers, then the keys.
pub(super) proof fn lemma_lex(x: int, k: int, y: int, l: int, bound: int)
    requires
        0 <= k < bound,
        0 <= l < bound,
    ensures
        x * bound + k <= y * bound + l <==> (x < y || x == y && k <= l),
        x * bound + k < y * bound + l <==> (x < y || x == y && k < l),
{
    if x < y {
        assert(x * bound + bound <= y * bound) by (nonlinear_arith)
            requires
                x < y,
                bound > 0;
    } else if x > y {
        assert(y * bound + bound <= x * bound) by (nonlinear_arith)
            requires
                y < x,
                bound > 0;
    }
}

/// Halves spread by `digit` after `key`, each key below `bound`, rise by the stacked key.
pub(super) proof fn lemma_stacked(s: Seq<Half>, digit: Digit, key: spec_fn(Half) -> int, bound: int)
    requires
        spread_by(s, digit, key),
        forall|h: Half| 0 <= #[trigger] key(h) < bound,
    ensures
        sorted_by(s, stacked(digit, key, bound)),
{
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len()
        implies stacked(digit, key, bound)(s[p]) <= stacked(digit, key, bound)(s[q]) by {
        lemma_lex(value_of(s[p], digit), key(s[p]), value_of(s[q], digit), key(s[q]), bound);
    }
}

/// Halves that all have one value of `digit` and rise by `key` are spread by it after `key`.
proof fn lemma_same_spread(s: Seq<Half>, digit: Digit, key: spec_fn(Half) -> int, v: int)
    requires
        sorted_by(s, key),
        count(s, digit, v) == s.len(),
    ensures
        spread_by(s, digit, key),
{
    lemma_count_all(s, digit, v);
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len() implies {
        ||| value_of(s[p], digit) < value_of(s[q], digit)
        ||| value_of(s[p], digit) == value_of(s[q], digit) && key(s[p]) <= key(s[q])
    } by {
        assert(value_of(s[p], digit) == v && value_of(s[q], digit) == v);
    }
}

/// When all of `s` have the value `v`, each has it.
proof fn lemma_count_all(s: Seq<Half>, digit: Digit, v: int)
    requires
        count(s, digit, v) == s.len(),
    ensures
        forall|k: int| 0 <= k < s.len() ==> #[trigger] value_of(s[k], digit) == v,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        lemma_count_len(t, digit, v);
        lemma_count_all(t, digit, v);
        assert forall|k: int| 0 <= k < s.len() implies #[trigger] value_of(s[k], digit) == v by {
            if k < t.len() {
                assert(t[k] == s[k]);
            }
        }
    }
}

/// A position below where the run `m` starts lies in one of the runs before it.
proof fn lemma_find_run(begin: Seq<usize>, m: int, p: int) -> (u: int)
    requires
        0 <= m < begin.len(),
        begin[0] == 0,
        0 <= p < begin[m],
        forall|a: int, b: int| 0 <= a <= b <= m ==> #[trigger] begin[a] <= #[trigger] begin[b],
    ensures
        0 <= u < m,
        begin[u] <= p < begin[u + 1],
    decreases m,
{
    if p >= begin[m - 1] {
        m - 1
    } else {
        assert forall|a: int, b: int| 0 <= a <= b <= m - 1 implies #[trigger] begin[a] <= #[trigger] begin[b] by {
            assert(begin[a] <= begin[b]);
        }
        lemma_find_run(begin, m - 1, p)
    }
}

/// What every half of `a` has, every half of `b` has, when they hold the same halves.
pub(super) proof fn lemma_kept(a: Seq<Half>, b: Seq<Half>, has: spec_fn(Half) -> bool)
    requires
        a.to_multiset() == b.to_multiset(),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] has(a[k]),
    ensures
        forall|k: int| 0 <= k < b.len() ==> #[trigger] has(b[k]),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert forall|k: int| 0 <= k < b.len() implies #[trigger] has(b[k]) by {
        a.to_multiset_ensures();
        b.to_multiset_ensures();
        assert(b.contains(b[k]));
        assert(b.to_multiset().count(b[k]) > 0);
        assert(a.contains(b[k]));
        let j = choose|j: int| 0 <= j < a.len() && a[j] == b[k];
        assert(has(a[j]));
    }
}

} // verus!

/// The value of `digit` of `h`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r as int == value_of(*h, digit),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `usize::try_from(u32)`; usize has at least 32 bits"
)]
fn value(h: &Half, digit: Digit) -> usize {
    let v = match digit.field {
        Field::Other => h.other,
        Field::Rank => rank(h.key),
        Field::Node => h.node,
    };
    let part = match digit.part {
        Part::Whole => v,
        Part::Low => v & 0x7ff,
        Part::Middle => (v >> 11u32) & 0x7ff,
        Part::High => v >> 22u32,
        Part::Above(shift) => {
            if shift < 32 {
                v >> shift
            } else {
                0
            }
        }
        Part::Under(shift) => {
            if shift < 32 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(1u32 << shift >= 1) by (bit_vector)
                        requires
                            shift < 32;
                }
                v & ((1u32 << shift) - 1)
            } else {
                v
            }
        }
    };
    part as usize
}

/// One more than the largest value of `digit` among `halves`, or none when that is too large to
/// count by.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(top) ==> top < usize::MAX
            && forall|k: int| 0 <= k < halves@.len() ==> 0 <= #[trigger] value_of(halves@[k], digit) < top,
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
pub(super) fn top_of(halves: &[Half], digit: Digit) -> Option<usize> {
    let mut top: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= halves@.len(),
            forall|k: int| 0 <= k < i ==> 0 <= #[trigger] value_of(halves@[k], digit) < top,
        decreases halves@.len() - i,
    ))]
    while i < halves.len() {
        let v = value(&halves[i], digit);
        if v >= top {
            top = v.checked_add(1)?;
        }
        i += 1;
    }
    if top < usize::MAX { Some(top) } else { None }
}

/// The halves of `from` spread into `to` by the value of `digit`, each below `top`: a run per
/// value, in ascending order of value, each in the order the halves come in. Returns where each
/// run ends.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        top < usize::MAX,
        forall|k: int| 0 <= k < from@.len() ==> 0 <= #[trigger] value_of(from@[k], digit) < top,
    ensures
        final(to)@.to_multiset() == from@.to_multiset(),
        final(to)@.len() == from@.len(),
        runs_of(final(to)@, digit, r@),
        r@.len() == 0 ==> from@.len() == 0,
        r@.len() > 0 ==> r@[r@.len() - 1] == from@.len(),
))]
pub(super) fn spread(from: &[Half], digit: Digit, top: usize, to: &mut Vec<Half>) -> Vec<usize> {
    to.clear();
    let Some(&first) = from.first() else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(to@ =~= from@);
        }
        return Vec::new();
    };
    let mut start = starts(from, digit, top);
    to.resize(from.len(), first);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost none = |h: Half| 0int;
        assert(sorted_by(from@, none));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(none));
    scatter(from, digit, &mut start, to);
    start
}

/// `from` spread stably by the value of `digit`, each below `top`, with `to` a buffer; left as
/// it is when every half has the same value, so that spreading would change nothing. Halves that
/// rise by `key` are spread by the digit after it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(key): Ghost<Order>
    requires
        top < usize::MAX,
        forall|k: int| 0 <= k < old(from)@.len() ==> 0 <= #[trigger] value_of(old(from)@[k], digit) < top,
        sorted_by(old(from)@, key),
    ensures
        final(from)@.to_multiset() == old(from)@.to_multiset(),
        spread_by(final(from)@, digit, key),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
pub(super) fn sort_pass(from: &mut Vec<Half>, to: &mut Vec<Half>, digit: Digit, top: usize) {
    let Some(&first) = from.first() else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spread_by(from@, digit, key));
        }
        return;
    };
    let mut start = starts(from, digit, top);
    let v = value(&first, digit);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(value_of(from@[0], digit) == v);
        lemma_below_step(from@, digit, v as int);
    }
    if start[v + 1] - start[v] == from.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_same_spread(from@, digit, key, v as int);
        }
        return;
    }
    to.clear();
    to.resize(from.len(), first);
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(key));
    scatter(from, digit, &mut start, to);
    core::mem::swap(from, to);
}

/// The most values `digit` can take, when its part is at most 11 bits wide.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(top) ==> top < usize::MAX
            && forall|h: Half| 0 <= #[trigger] value_of(h, digit) < top,
))]
pub(super) fn fixed_top(digit: Digit) -> Option<usize> {
    match digit.part {
        Part::Low | Part::Middle => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|h: Half| 0 <= #[trigger] value_of(h, digit) < 2048 by {
                    lemma_eleven(field_of(h, digit.field));
                }
            }
            Some(2048)
        }
        Part::Under(shift) => {
            if shift <= 11 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|h: Half| 0 <= #[trigger] value_of(h, digit) < 2048 by {
                        lemma_under(field_of(h, digit.field), shift);
                    }
                }
                Some(2048)
            } else {
                None
            }
        }
        Part::Whole | Part::High | Part::Above(_) => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Eleven bits of a value are below 2048.
proof fn lemma_eleven(v: u32)
    ensures
        (v & 0x7ff) < 2048,
        ((v >> 11u32) & 0x7ff) < 2048,
{
    assert((v & 0x7ff) < 2048) by (bit_vector);
    assert(((v >> 11u32) & 0x7ff) < 2048) by (bit_vector);
}

/// The bits of a value below bit `shift`, at most 11 of them, are below 2048.
proof fn lemma_under(v: u32, shift: u32)
    requires
        shift <= 11,
    ensures
        (v & sub(1u32 << shift, 1)) < 2048,
{
    assert((v & sub(1u32 << shift, 1)) < 2048) by (bit_vector)
        requires
            shift <= 11;
}

} // verus!

/// Where the run of each value of `digit` below `top` starts in `from` spread by it, and the end
/// of the last.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        top < usize::MAX,
        forall|k: int| 0 <= k < from@.len() ==> 0 <= #[trigger] value_of(from@[k], digit) < top,
    ensures
        r@.len() == top + 1,
        forall|u: int| 0 <= u <= top ==> #[trigger] r@[u] == below(from@, digit, u),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn starts(from: &[Half], digit: Digit, top: usize) -> Vec<usize> {
    let n = from.len();
    let mut start: Vec<usize> = vec![0; top + 1];
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(from@.take(0) =~= Seq::<Half>::empty());
    }
    // How many halves have each value, one place on.
    // Bound: slice: `n` is the halves' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n == from@.len(),
            start@.len() == top + 1,
            top < usize::MAX,
            forall|k: int| 0 <= k < from@.len() ==> 0 <= #[trigger] value_of(from@[k], digit) < top,
            start@[0] == 0,
            forall|u: int| 1 <= u <= top ==> #[trigger] start@[u] == count(from@.take(i as int), digit, u - 1),
        decreases n - i,
    ))]
    while i < n {
        let v = value(&from[i], digit);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(from@.take(i + 1).drop_last() =~= from@.take(i as int));
            assert(from@[i as int] == from@.take(i + 1).last());
            lemma_count_len(from@.take(i + 1), digit, v as int);
            assert(start@[v + 1] == count(from@.take(i as int), digit, v as int));
        }
        start[v + 1] += 1;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(from@.take(n as int) =~= from@);
        lemma_below_ends(from@, digit, top as int);
    }
    // Then how many have a smaller value.
    let mut v = 0;
    // Bound: slice: `start` holds `top + 1` entries.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            v <= top,
            start@.len() == top + 1,
            n == from@.len(),
            top < usize::MAX,
            forall|u: int| 0 <= u <= v ==> #[trigger] start@[u] == below(from@, digit, u),
            forall|u: int| v < u <= top ==> #[trigger] start@[u] == count(from@, digit, u - 1),
        decreases top - v,
    ))]
    while v < top {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_below_step(from@, digit, v as int);
            lemma_count_len(from@, digit, v as int + 1);
            assert(start@[v + 1] == count(from@, digit, v as int));
        }
        start[v + 1] += start[v];
        v += 1;
    }
    start
}

/// Writes each half of `from` into `to` at the end of the run of its value of `digit`, the runs
/// starting at `start`, which ends up where they end. The runs keep the order the halves come
/// in, so halves that rise by `key` are spread by the digit after it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(key): Ghost<Order>
    requires
        old(start)@.len() >= 1,
        old(start)@.len() - 1 < usize::MAX,
        old(to)@.len() == from@.len(),
        forall|k: int| 0 <= k < from@.len() ==> 0 <= #[trigger] value_of(from@[k], digit) < old(start)@.len() - 1,
        forall|u: int| 0 <= u < old(start)@.len() ==> #[trigger] old(start)@[u] == below(from@, digit, u),
        sorted_by(from@, key),
    ensures
        final(to)@.to_multiset() == from@.to_multiset(),
        final(to)@.len() == from@.len(),
        spread_by(final(to)@, digit, key),
        final(start)@.len() == old(start)@.len(),
        final(start)@[final(start)@.len() - 1] == from@.len(),
        runs_of(final(to)@, digit, final(start)@),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn scatter(from: &[Half], digit: Digit, start: &mut [usize], to: &mut [Half]) {
    let n = from.len();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost top = start@.len() - 1;
        let ghost begin = start@;
        lemma_below_ends(from@, digit, top);
        assert forall|u: int| 0 <= u < top implies #[trigger] begin[u + 1] == begin[u] + count(from@, digit, u)
            && begin[u + 1] >= begin[u] by {
            lemma_below_step(from@, digit, u);
        }
        lemma_starts_rise_all(begin, top);
        assert(from@.take(0) =~= Seq::<Half>::empty());
        assert forall|u: int| 0 <= u < top implies #[trigger] start@[u] == begin[u] + count(from@.take(0), digit, u) && start@[u] <= to@.len() by {
            assert(begin[u] <= begin[top]);
        }
        assert(runs(to@, begin, start@, top) =~= Multiset::empty()) by {
            lemma_runs_empty(to@, begin, start@, top);
        }
        assert(from@.take(0).to_multiset() =~= Multiset::empty()) by {
            broadcast use vstd::multiset::group_multiset_axioms;
            Seq::<Half>::empty().to_multiset_ensures();
            vstd::multiset::lemma_multiset_empty_len(Seq::<Half>::empty().to_multiset());
        }
    }
    // Bound: slice: `n` is the halves' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n == from@.len(),
            to@.len() == n,
            start@.len() == top + 1 && begin.len() == top + 1,
            top < usize::MAX,
            forall|k: int| 0 <= k < from@.len() ==> 0 <= #[trigger] value_of(from@[k], digit) < top,
            begin[0] == 0 && begin[top] == n,
            start@[top] == n,
            forall|a: int, b: int| 0 <= a <= b <= top ==> #[trigger] begin[a] <= #[trigger] begin[b],
            forall|u: int| 0 <= u < top ==> #[trigger] begin[u + 1] == begin[u] + count(from@, digit, u),
            forall|u: int| 0 <= u < top ==> #[trigger] start@[u] == begin[u] + count(from@.take(i as int), digit, u),
            runs(to@, begin, start@, top) == from@.take(i as int).to_multiset(),
            sorted_by(from@, key),
            filled(to@, digit, key, begin, start@, top),
            i < n ==> below_next(to@, key, begin, start@, top, from@[i as int]),
        decreases n - i,
    ))]
    while i < n {
        let h = from[i];
        let w = value(&h, digit);
        let at = start[w];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = to@;
            let ghost was = start@;
            assert(from@.take(i + 1).drop_last() =~= from@.take(i as int));
            assert(from@.take(i + 1).last() == h);
            lemma_count_prefix(from@, digit, w as int, i + 1);
            assert(at < begin[w + 1]);
            assert(begin[w + 1] <= begin[top]);
            assert forall|k: int| 0 <= k < top implies #[trigger] begin[k] <= was[k] <= before.len() by {
                lemma_count_prefix(from@, digit, k, i as int);
                assert(begin[k + 1] <= begin[top]);
            }
            assert forall|k: int| 0 <= k < top && k != w implies #[trigger] was[k] <= was[w as int] as int || begin[k] > was[w as int] as int by {
                lemma_count_prefix(from@, digit, k, i as int);
                if k < w {
                    assert(begin[k + 1] <= begin[w as int]);
                } else {
                    assert(begin[w + 1] <= begin[k]);
                }
            }
            lemma_runs_write(before, begin, was, w as int, h, top);
        }
        to[at] = h;
        start[w] = at + 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert(start@ =~= was.update(w as int, (was[w as int] + 1) as usize));
            assert(to@ =~= before.update(at as int, h));
            assert(from@.take(i + 1) =~= from@.take(i as int).push(h));
            let next = if i + 1 < n { from@[i + 1] } else { h };
            assert(key(h) <= key(next));
            lemma_filled_write(before, digit, key, begin, was, top, w as int, h, next);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(from@.take(n as int) =~= from@);
        assert forall|k: int| 0 <= k < top implies #[trigger] start@[k] == begin[k + 1] by {}
        lemma_runs_full(to@, begin, start@, top);
        assert(to@.subrange(0, n as int) =~= to@);
        lemma_filled_end(to@, digit, key, begin, start@, top);
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The halves written so far: each in its run has the run's value of `digit`, and those of a run
/// rise by `key`.
spec fn filled(to: Seq<Half>, digit: Digit, key: spec_fn(Half) -> int, begin: Seq<usize>, pos: Seq<usize>, top: int) -> bool {
    &&& forall|u: int, p: int| #![trigger pos[u], to[p]] 0 <= u < top && begin[u] <= p < pos[u]
        ==> value_of(to[p], digit) == u
    &&& forall|u: int, p: int, q: int| #![trigger pos[u], to[p], to[q]]
        0 <= u < top && begin[u] <= p <= q < pos[u] ==> key(to[p]) <= key(to[q])
}

/// The halves written so far have keys no larger than that of `h`.
spec fn below_next(to: Seq<Half>, key: spec_fn(Half) -> int, begin: Seq<usize>, pos: Seq<usize>, top: int, h: Half) -> bool {
    forall|u: int, p: int| #![trigger pos[u], to[p]] 0 <= u < top && begin[u] <= p < pos[u] ==> key(to[p]) <= key(h)
}

/// Writing `h`, of value `w`, at the end of its run keeps the runs filled, and their keys below
/// that of `next` when `h`'s is.
proof fn lemma_filled_write(
    to: Seq<Half>,
    digit: Digit,
    key: spec_fn(Half) -> int,
    begin: Seq<usize>,
    pos: Seq<usize>,
    top: int,
    w: int,
    h: Half,
    next: Half,
)
    requires
        0 <= w < top,
        begin.len() == top + 1,
        pos.len() == top + 1,
        begin[w] <= pos[w] < begin[w + 1] <= to.len(),
        value_of(h, digit) == w,
        key(h) <= key(next),
        forall|k: int| 0 <= k < top ==> #[trigger] begin[k] <= pos[k],
        forall|k: int| 0 <= k < top && k != w ==> #[trigger] pos[k] <= pos[w] as int || begin[k] > pos[w] as int,
        filled(to, digit, key, begin, pos, top),
        below_next(to, key, begin, pos, top, h),
    ensures
        filled(to.update(pos[w] as int, h), digit, key, begin, pos.update(w, (pos[w] + 1) as usize), top),
        below_next(to.update(pos[w] as int, h), key, begin, pos.update(w, (pos[w] + 1) as usize), top, next),
{
    let at = pos[w] as int;
    let t = to.update(at, h);
    let q2 = pos.update(w, (pos[w] + 1) as usize);
    assert forall|u: int, p: int| #![trigger q2[u], t[p]] 0 <= u < top && begin[u] <= p < q2[u]
        implies value_of(t[p], digit) == u && key(t[p]) <= key(next) by {
        if p == at {
            if u != w {
                assert(pos[u] <= at || begin[u] > at);
            }
        } else {
            assert(t[p] == to[p]);
            if u == w {
                assert(pos[u] == at);
            }
            assert(pos[u] == q2[u] || u == w);
            assert(value_of(to[p], digit) == u && key(to[p]) <= key(h));
        }
    }
    assert forall|u: int, p: int, q: int| #![trigger q2[u], t[p], t[q]]
        0 <= u < top && begin[u] <= p <= q < q2[u] implies key(t[p]) <= key(t[q]) by {
        if u == w {
            if q == at {
                if p != at {
                    assert(t[p] == to[p] && pos[u] == at);
                    assert(key(to[p]) <= key(h));
                }
            } else {
                assert(t[p] == to[p] && t[q] == to[q]);
                assert(key(to[p]) <= key(to[q]));
            }
        } else {
            assert(q2[u] == pos[u]);
            assert(pos[u] <= at || begin[u] > at);
            assert(t[p] == to[p] && t[q] == to[q]);
            assert(key(to[p]) <= key(to[q]));
        }
    }
}

/// Runs filled up to where the next starts leave the halves spread by `digit` after `key`.
proof fn lemma_filled_end(to: Seq<Half>, digit: Digit, key: spec_fn(Half) -> int, begin: Seq<usize>, pos: Seq<usize>, top: int)
    requires
        top >= 0,
        begin.len() == top + 1,
        pos.len() == top + 1,
        begin[0] == 0,
        begin[top] == to.len(),
        pos[top] == to.len(),
        forall|a: int, b: int| 0 <= a <= b <= top ==> #[trigger] begin[a] <= #[trigger] begin[b],
        forall|k: int| 0 <= k < top ==> #[trigger] pos[k] == begin[k + 1],
        filled(to, digit, key, begin, pos, top),
    ensures
        spread_by(to, digit, key),
        runs_of(to, digit, pos),
{
    assert forall|p: int, q: int| #![trigger to[p], to[q]] 0 <= p <= q < to.len() implies {
        ||| value_of(to[p], digit) < value_of(to[q], digit)
        ||| value_of(to[p], digit) == value_of(to[q], digit) && key(to[p]) <= key(to[q])
    } by {
        let u = lemma_find_run(begin, top, p);
        let v = lemma_find_run(begin, top, q);
        assert(pos[u] == begin[u + 1] && pos[v] == begin[v + 1]);
        assert(value_of(to[p], digit) == u && value_of(to[q], digit) == v);
        if v < u {
            assert(begin[v + 1] <= begin[u]);
        } else if u == v {
            assert(key(to[p]) <= key(to[q]));
        }
    }
    assert forall|u: int, p: int| #![trigger pos[u], to[p]] 0 <= u < pos.len() && run_start(pos, u) <= p < pos[u]
        implies value_of(to[p], digit) == u by {
        if u < top {
            if u > 0 {
                assert(pos[u - 1] == begin[u]);
            }
        } else if top > 0 {
            assert(begin[top - 1] <= begin[top]);
            assert(pos[top - 1] == begin[top]);
        }
    }
}

} // verus!
