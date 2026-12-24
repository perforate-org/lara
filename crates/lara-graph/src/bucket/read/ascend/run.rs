//! Handing out a run of edges whose targets ascend, from a target on, until the caller stops.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Halt, Until, Walk};
use crate::bucket::merge;
use crate::store::ids::{Ids, Targets};
use crate::store::le;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Calls `f` with each of the `n` edges of `words` and `values` (of `sizes.0` bytes each) to
/// `sizes.1` or above, until it breaks: those of `part`, which ascend between `bounds`, after
/// those of `log`, none above the lower bound.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        words@.len() == part.len(),
        values@.len() == sizes.0 * part.len(),
        part.len() <= 2048,
        sizes.0 <= 32,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(sizes.0 * k, sizes.0 * k + sizes.0)),
        ordered(targets(part)),
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        ordered(targets(old(walk).noted())),
        forall|i: int| 0 <= i < old(walk).noted().len() ==> sizes.1 <= #[trigger] old(walk).noted()[i].0 <= bounds.0,
        old(walk).ok(),
        bounds.1 <= old(walk).till(),
    ensures
        ordered(targets(final(walk).noted())),
        forall|i: int| 0 <= i < final(walk).noted().len() ==> sizes.1 <= #[trigger] final(walk).noted()[i].0 <= bounds.1,
        r is None ==> forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e),
        r is Some ==> final(walk).noted().len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            <= old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)
            && (e.0 < final(walk).noted().last().0 ==> final(walk).noted().to_multiset().count(e)
                == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
))]
#[expect(
    clippy::inline_always,
    reason = "each width of targets has its walk laid out with the width known"
)]
#[inline(always)]
pub(super) fn emit_run<B, S: Until<B>>(
    words: Targets<'_>,
    values: &[u8],
    sizes: (usize, u32),
    walk: &mut Walk<S>,
) -> Option<B> {
    let (width, from) = sizes;
    let mut left = words;
    let mut rest = values;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = walk.noted();
        let ghost n = part.len() as int;
        let ghost mut i: int = 0;
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(part.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
        assert(words@.skip(0) =~= words@);
        assert(values@.subrange(0, width * n) =~= values@);
        assert(width * 0 == 0) by (nonlinear_arith);
    }
    // Bound: slice: the part lies in `words`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        0 <= i <= n <= 2048 && width <= 32 && n == part.len() && width == sizes.0 && from == sizes.1,
        bounds.0 <= bounds.1 && log0 == old(walk).noted() && ordered(targets(part)) && ordered(targets(walk.noted())),
        words@.len() == n && values@.len() == width * n,
        left@ == words@.skip(i) && rest@ == values@.subrange(width * i, width * n),
        forall|k: int| 0 <= k < n ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(width * k, width * k + width)),
        forall|k: int| 0 <= k < n ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        forall|j: int| 0 <= j < walk.noted().len() ==> from <= #[trigger] walk.noted()[j].0 <= bounds.1,
        forall|j: int, k: int| 0 <= j < walk.noted().len() && i <= k < n ==> #[trigger] walk.noted()[j].0 <= #[trigger] part[k].0,
        forall|e: (u32, Seq<u8>)| #[trigger] walk.noted().to_multiset().count(e)
            == log0.to_multiset().count(e) + kept(part.take(i), from as int, e),
        walk.ok(),
        walk.till() == old(walk).till() && bounds.1 <= walk.till(),
    ensures
        i == n,
    decreases n - i,
    ))]
    #[expect(clippy::while_let_loop, reason = "Verus has no while let")]
    loop {
        let Some((t, others)) = left.split_first() else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(width * i + width <= width * n) by (nonlinear_arith)
                requires i < n, width >= 0;
            assert(width * (i + 1) == width * i + width) by (nonlinear_arith);
        }
        let (value, later) = le::split(rest, width);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = walk.noted();
            assert(t == words@[i]);
            assert(value@ =~= values@.subrange(width * i, width * i + width));
            assert(part[i] == (t, value@));
            assert(part.take(i + 1) =~= part.take(i).push(part[i]));
            lemma_kept_push(part.take(i), part.take(i + 1), part[i], from as int);
        }
        let flow = if t >= from {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_pushed(walk.noted(), part, i);
                assert(part[i].0 <= bounds.1);
                assert(t <= walk.till());
            }
            walk.take(t, value)
        } else {
            ControlFlow::Continue(())
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert forall|e: (u32, Seq<u8>)| #[trigger] walk.noted().to_multiset().count(e)
                == log0.to_multiset().count(e) + kept(part.take(i + 1), from as int, e) by {
                assert(before.to_multiset().count(e) == log0.to_multiset().count(e) + kept(part.take(i), from as int, e));
            }
            assert(others@ =~= words@.skip(i + 1));
            assert(later@ =~= values@.subrange(width * (i + 1), width * n));
            i = i + 1;
        }
        left = others;
        rest = later;
        if let ControlFlow::Break(stop) = flow {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(walk.noted() == before.push(part[i - 1]));
                lemma_emit_stopped(before, log0, part, i, from as int);
            }
            return Some(stop);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(part.take(n) =~= part);
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {

/// An edge `x` coming out after `seen`: [`kept`] gains it, if its target is `from` or above.
proof fn lemma_kept_push(seen: Seq<(u32, Seq<u8>)>, now: Seq<(u32, Seq<u8>)>, x: (u32, Seq<u8>), from: int)
    requires
        now == seen.push(x),
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept(now, from, e)
            == kept(seen, from, e) + if e == x && e.0 >= from { 1nat } else { 0nat },
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(now.to_multiset() =~= seen.to_multiset().insert(x));
    assert forall|e: (u32, Seq<u8>)| #[trigger] kept(now, from, e)
        == kept(seen, from, e) + if e == x && e.0 >= from { 1nat } else { 0nat } by {
        if e == x {
            assert(now.to_multiset().count(e) == seen.to_multiset().count(e) + 1);
        } else {
            assert(now.to_multiset().count(e) == seen.to_multiset().count(e));
        }
    }
}

/// `log`, none of whose targets is above those of `part` from `i` on, with edge `i` of `part`
/// after it: it still ascends, and none of its targets is above those of `part` after `i`.
pub(super) proof fn lemma_pushed(log: Seq<(u32, Seq<u8>)>, part: Seq<(u32, Seq<u8>)>, i: int)
    requires
        0 <= i < part.len(),
        ordered(targets(log)),
        ordered(targets(part)),
        forall|j: int, k: int| 0 <= j < log.len() && i <= k < part.len() ==> #[trigger] log[j].0 <= #[trigger] part[k].0,
    ensures
        ordered(targets(log.push(part[i]))),
        forall|j: int, k: int| 0 <= j <= log.len() && i + 1 <= k < part.len()
            ==> #[trigger] log.push(part[i])[j].0 <= #[trigger] part[k].0,
{
    let after = log.push(part[i]);
    assert forall|a: int, b: int| 0 <= a <= b < after.len() implies #[trigger] targets(after)[a] <= #[trigger] targets(after)[b] by {
        if b < log.len() {
            assert(targets(log)[a] <= targets(log)[b]);
        } else if a < b {
            assert(log[a].0 <= part[i].0);
        }
    }
    assert forall|j: int, k: int| 0 <= j <= log.len() && i + 1 <= k < part.len() implies #[trigger] after[j].0 <= #[trigger] part[k].0 by {
        if j < log.len() {
            assert(log[j].0 <= part[k].0);
        } else {
            assert(targets(part)[i] <= targets(part)[k]);
        }
    }
}

/// The walk stopped after edge `i - 1` of `part` came out after `before`: none has come out
/// more often than `part` holds it after `log0`, and those below its target as often.
pub(super) proof fn lemma_emit_stopped(before: Seq<(u32, Seq<u8>)>, log0: Seq<(u32, Seq<u8>)>, part: Seq<(u32, Seq<u8>)>, i: int, from: int)
    requires
        0 < i <= part.len(),
        ordered(targets(part)),
        part[i - 1].0 >= from,
        forall|e: (u32, Seq<u8>)| #[trigger] before.to_multiset().count(e)
            == log0.to_multiset().count(e) + kept(part.take(i - 1), from, e),
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] before.push(part[i - 1]).to_multiset().count(e)
            <= log0.to_multiset().count(e) + kept(part, from, e)
            && (e.0 < part[i - 1].0 ==> before.push(part[i - 1]).to_multiset().count(e)
                == log0.to_multiset().count(e) + kept(part, from, e)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (seen, now) = (part.take(i - 1), part.take(i));
    assert(now =~= seen.push(part[i - 1]));
    lemma_kept_push(seen, now, part[i - 1], from);
    lemma_stopped(part, i, from, part[i - 1]);
    let log = before.push(part[i - 1]);
    assert forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e)
        == log0.to_multiset().count(e) + kept(now, from, e) by {
        assert(kept(now, from, e) == kept(seen, from, e) + if e == part[i - 1] && e.0 >= from { 1nat } else { 0nat });
    }
}

/// Once the edges of `part`, which ascend, have come out up to `i`, the last one `last`, those
/// below its target have all come out, and none has more than all.
proof fn lemma_stopped(part: Seq<(u32, Seq<u8>)>, i: int, from: int, last: (u32, Seq<u8>))
    requires
        0 < i <= part.len(),
        ordered(targets(part)),
        last == part[i - 1],
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept(part.take(i), from, e) <= kept(part, from, e)
            && (e.0 < last.0 ==> kept(part.take(i), from, e) == kept(part, from, e)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (head, tail) = (part.take(i), part.skip(i));
    assert(part =~= head + tail);
    assert forall|e: (u32, Seq<u8>)| e.0 < last.0 implies #[trigger] tail.to_multiset().count(e) == 0 by {
        if tail.to_multiset().count(e) > 0 {
            assert(tail.contains(e));
            let j = choose|j: int| 0 <= j < tail.len() && tail[j] == e;
            assert(targets(part)[i - 1] <= targets(part)[i + j]);
        }
    }
}

} // verus!

/// How many of the ascending `words` are `till` or below, asking the last of them first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        forall|a: int, b: int| 0 <= a <= b < words@.len() ==> #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b),
    ensures
        r <= words@.len(),
        forall|k: int| 0 <= k < r ==> #[trigger] key_of(words@, k) <= till,
        forall|k: int| r <= k < words@.len() ==> #[trigger] key_of(words@, k) > till,
))]
#[inline]
fn up_to(words: Targets<'_>, till: u32) -> usize {
    let n = words.len();
    if n > 0 && words.key(n - 1) > till {
        let m = merge::first_above(words, n, till);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| m <= k < n implies #[trigger] key_of(words@, k) > till by {
                assert(key_of(words@, m as int) <= key_of(words@, k));
            }
        }
        m
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int| 0 <= a < n implies #[trigger] key_of(words@, a) <= till by {
                assert(key_of(words@, a) <= key_of(words@, n - 1));
            }
        }
        n
    }
}

/// Calls `f` with each of the edges of `words` and `values` (of `sizes.0` bytes each) from
/// `sizes.1` to `sizes.2`, until it breaks or comes to one past `sizes.2`: those of `part`,
/// which ascend between `bounds`, after those of `log`, none above the lower bound. The edges
/// up to `sizes.2` are found first, so the walk through them compares no target with it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        words@.len() == part.len(),
        values@.len() == sizes.0 * part.len(),
        part.len() <= 2048,
        sizes.0 <= 32,
        sizes.1 <= sizes.2,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(sizes.0 * k, sizes.0 * k + sizes.0)),
        ordered(targets(part)),
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        ordered(targets(old(walk).noted())),
        forall|i: int| 0 <= i < old(walk).noted().len() ==> sizes.1 <= #[trigger] old(walk).noted()[i].0 <= bounds.0,
        beneath(old(walk).noted(), sizes.2 as int),
        old(walk).ok(),
        old(walk).till() == sizes.2,
    ensures
        ordered(targets(final(walk).noted())),
        forall|i: int| 0 <= i < final(walk).noted().len() ==> sizes.1 <= #[trigger] final(walk).noted()[i].0 <= bounds.1,
        r is None ==> forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e),
        r is Some ==> final(walk).noted().len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            <= old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)
            && (e.0 < final(walk).noted().last().0 ==> final(walk).noted().to_multiset().count(e)
                == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that each edge is handed out once, in order"
)]
pub(crate) fn emit<B, S: Until<B>>(
    words: Targets<'_>,
    values: &[u8],
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    let (width, from, till) = sizes;
    let n = words.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = walk.noted();
        let ghost w = width as int;
        assert(n == part.len());
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
            assert(targets(part)[a] <= targets(part)[b]);
        }
    }
    let m = up_to(words, till);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_kept_prefix(part, m as int, from as int);
        assert(part.take(n as int) =~= part);
        assert(w * m <= w * n) by (nonlinear_arith)
            requires 0 <= w, m <= n;
        assert(width * m <= 32 * 2048) by (nonlinear_arith)
            requires width <= 32, m <= 2048;
        assert(m > 0 ==> key_of(words@, m - 1) <= till);
    }
    if m > 0 {
        let s = if words.key(0) >= from {
            0
        } else {
            merge::first_above(words, m, from - 1)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(width * s <= width * m && 0 <= width * s) by (nonlinear_arith)
                requires 0 <= s <= m, width >= 0;
            assert(width * (m - s) == width * m - width * s) by (nonlinear_arith);
        }
        let head = (
            words.part(s, m - s),
            le::slice(values, width * s, width * (m - s)),
        );
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost these = part.subrange(s as int, m as int);
            lemma_run_slices(part, (words@, values@), (head.0@, head.1@), w, (s as int, m as int));
            assert(these =~= part.take(m as int).skip(s as int));
            assert forall|k: int| 0 <= k < s implies #[trigger] part.take(m as int)[k].0 < from by {
                assert(key_of(words@, k) < from);
            }
            lemma_kept_below(part.take(m as int), s as int, from as int);
            assert(key_of(words@, m - 1) == part[m - 1].0);
        }
        let (bytes, ids) = head.0.parts();
        let r = match ids {
            Ids::Short => {
                let short = Targets::new(bytes, Ids::Short);
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(these), Ghost((bounds.0, key_of(words@, m - 1) as int)));
                emit_run(short, head.1, (width, from), walk)
            }
            Ids::Long => {
                let long = Targets::new(bytes, Ids::Long);
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(these), Ghost((bounds.0, key_of(words@, m - 1) as int)));
                emit_run(long, head.1, (width, from), walk)
            }
        };
        if let Some(stop) = r {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(walk.noted().last() == walk.noted()[walk.noted().len() - 1]);
            }
            return Some(Halt::Broke(stop));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert forall|e: (u32, Seq<u8>)| #[trigger] walk.noted().to_multiset().count(e)
            == log0.to_multiset().count(e) + kept(part.take(m as int), from as int, e) by {
            if m == 0 {
                assert(part.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
            }
        }
        assert(beneath(walk.noted(), till as int));
    }
    if m < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = walk.noted();
            assert(key_of(words@, m as int) == part[m as int].0);
            assert forall|j: int, k: int| 0 <= j < before.len() && m <= k < part.len() implies #[trigger] before[j].0 <= #[trigger] part[k].0 by {
                assert(targets(part)[m as int] <= targets(part)[k]);
            }
            lemma_pushed(before, part, m as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part[m as int]));
        walk.passed();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(walk.noted().drop_last() =~= before);
            assert(part.take(m + 1) =~= part.take(m as int).push(part[m as int]));
            lemma_emit_stopped(before, log0, part, m + 1, from as int);
        }
        return Some(Halt::Past);
    }
    None
}
