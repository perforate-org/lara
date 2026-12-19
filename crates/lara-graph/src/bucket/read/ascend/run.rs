//! Handing out a run of edges whose targets ascend, from a target on, until the caller stops.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Until, Walk};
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
        words@.len() == 4 * part.len(),
        values@.len() == sizes.0 * part.len(),
        part.len() <= 1024,
        sizes.0 <= 16,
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
pub(super) fn emit_run<B, S: Until<B>>(
    words: &[u8],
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
        assert(words@.subrange(0, 4 * n) =~= words@);
        assert(values@.subrange(0, width * n) =~= values@);
        assert(width * 0 == 0) by (nonlinear_arith);
    }
    // Bound: slice: the part lies in `words`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        0 <= i <= n <= 1024 && width <= 16 && n == part.len() && width == sizes.0 && from == sizes.1,
        bounds.0 <= bounds.1 && log0 == old(walk).noted() && ordered(targets(part)) && ordered(targets(walk.noted())),
        words@.len() == 4 * n && values@.len() == width * n,
        left@ == words@.subrange(4 * i, 4 * n) && rest@ == values@.subrange(width * i, width * n),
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
    loop {
        if left.len() < 4 {
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(width * i + width <= width * n) by (nonlinear_arith)
                requires i < n, width >= 0;
            assert(width * (i + 1) == width * i + width) by (nonlinear_arith);
        }
        let (word, others) = left.split_at(4);
        let (value, later) = le::split(rest, width);
        let t = le::u32_at(word, 0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = walk.noted();
            lemma_key_of(words@, i);
            assert(word@ =~= words@.subrange(4 * i, 4 * i + 4));
            assert(window(word@, 0, 4) =~= word@);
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
            assert(others@ =~= words@.subrange(4 * (i + 1), 4 * n));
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
