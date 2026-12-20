//! A hub leaf's edges walked in descending order of target, where a memory lends them or from
//! the read buffer.

use super::super::ascend::Halt;
#[cfg(verus_keep_ghost)]
use super::super::ascend::{kept_in, lemma_lent_pairs};
use super::super::sink::Until;
use super::super::spot::lent;
#[cfg(verus_keep_ghost)]
use super::super::*;
use super::super::{TARGETS, VALUES, Values, read_run};
use super::chunk;
#[cfg(verus_keep_ghost)]
use super::falling;
#[cfg(verus_keep_ghost)]
use crate::bucket::TAIL_ROOM;
use crate::bucket::hub::{self, Entry};
use crate::bucket::index;
#[cfg(verus_keep_ghost)]
use crate::bucket::merge::{key_of, lemma_key_of};
#[cfg(verus_keep_ghost)]
use crate::bucket::run::arrays_wf;
use crate::store::memory::Memory;
use crate::store::{Store, le};
use alloc::vec::Vec;

/// Calls the sink with each of the hub leaf `entry`'s edges from `span.1` down to `span.0`, in
/// descending order of target, until it breaks or comes to one below `span.0`: those of `part`,
/// whose sorted ones ascend and whose targets lie between `bounds`, after those the sink holds,
/// none below `bounds.1`. The edges are walked where they lie when the memory lends them, and
/// read into the buffer's chunk area otherwise.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        store.wf(),
        leaf_ok(store, entry, width as int),
        part == leaf_edges(store, entry, width as int),
        entry.sorted + entry.tail == part.len(),
        forall|a: int, b: int| 0 <= a <= b < entry.sorted ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        old(buffer)@.len() == BUFFER,
        width <= 16,
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        old(sink).ok(),
        falling(targets(old(sink)@)),
        forall|i: int| 0 <= i < old(sink)@.len() ==> span.0 <= #[trigger] old(sink)@[i].0 <= span.1,
        old(sink)@.len() > 0 ==> old(sink)@.last().0 >= bounds.1,
    ensures
        final(buffer)@.len() == BUFFER,
        final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int),
        final(sink).ok(),
        falling(targets(final(sink)@)),
        forall|i: int| 0 <= i < final(sink)@.len() ==> span.0 <= #[trigger] final(sink)@[i].0 <= span.1,
        final(sink)@.len() > 0 ==> final(sink)@.last().0 >= bounds.0,
        !(r matches Some(Halt::Broke(_))) ==> forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            == old(sink)@.to_multiset().count(e) + kept_in(part, (span.0 as int, span.1 as int), e),
        r matches Some(Halt::Past) ==> bounds.0 < span.0,
        r matches Some(Halt::Broke(_)) ==> final(sink)@.len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            <= old(sink)@.to_multiset().count(e) + kept_in(part, (span.0 as int, span.1 as int), e)
            && (e.0 > final(sink)@.last().0 ==> final(sink)@.to_multiset().count(e)
                == old(sink)@.to_multiset().count(e) + kept_in(part, (span.0 as int, span.1 as int), e)),
))]
pub(super) fn leaf_down<M: Memory, B, S: Until<B>>(
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    entry: Entry,
    width: usize,
    span: (u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width as int;
        lemma_leaf_arrays(store, entry, w);
        lemma_leaf(w, entry.sorted + entry.tail);
    }
    let n = index(entry.len());
    let arrays = (entry.leaf, hub::value_at(entry.leaf, 0, width));
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(part), Ghost(bounds));
    run_down(
        store,
        buffer,
        arrays,
        (n, index(entry.sorted)),
        width,
        span,
        sink,
    )
}

/// [`leaf_down`] for the run of `n_sorted.0` edges at `arrays`, the first `n_sorted.1` of them
/// ascending: a hub leaf's, or the start of an array's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        store.wf(),
        arrays_wf(store, arrays, n_sorted.0 as int, width as int),
        part == run_edges(store, arrays, n_sorted.0 as int, width as int),
        n_sorted.0 <= 1024,
        n_sorted.1 <= n_sorted.0,
        n_sorted.0 - n_sorted.1 <= TAIL_ROOM,
        width * n_sorted.0 <= PAGE,
        forall|a: int, b: int| 0 <= a <= b < n_sorted.1 ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        old(buffer)@.len() == BUFFER,
        width <= 16,
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        old(sink).ok(),
        falling(targets(old(sink)@)),
        forall|i: int| 0 <= i < old(sink)@.len() ==> span.0 <= #[trigger] old(sink)@[i].0 <= span.1,
        old(sink)@.len() > 0 ==> old(sink)@.last().0 >= bounds.1,
    ensures
        final(buffer)@.len() == BUFFER,
        final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int),
        final(sink).ok(),
        falling(targets(final(sink)@)),
        forall|i: int| 0 <= i < final(sink)@.len() ==> span.0 <= #[trigger] final(sink)@[i].0 <= span.1,
        final(sink)@.len() > 0 ==> final(sink)@.last().0 >= bounds.0,
        !(r matches Some(Halt::Broke(_))) ==> forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            == old(sink)@.to_multiset().count(e) + kept_in(part, (span.0 as int, span.1 as int), e),
        r matches Some(Halt::Past) ==> bounds.0 < span.0,
        r matches Some(Halt::Broke(_)) ==> final(sink)@.len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            <= old(sink)@.to_multiset().count(e) + kept_in(part, (span.0 as int, span.1 as int), e)
            && (e.0 > final(sink)@.last().0 ==> final(sink)@.to_multiset().count(e)
                == old(sink)@.to_multiset().count(e) + kept_in(part, (span.0 as int, span.1 as int), e)),
))]
pub(super) fn run_down<M: Memory, B, S: Until<B>>(
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    arrays: (u64, u64),
    n_sorted: (usize, usize),
    width: usize,
    span: (u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    let (n, sorted) = n_sorted;
    if let Some((words, values)) = lent(store, arrays, n, width) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent_pairs(store, arrays, n as int, width as int, words@, values@);
            assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
                assert(part[a].0 == key_of(words@, a));
                assert(part[b].0 == key_of(words@, b));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part), Ghost(bounds));
        let r = chunk::emit_down(words, values, (n, sorted), width, span, sink);
        return r;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(n * width == width * n) by (nonlinear_arith);
        if width == 0 {
            assert(width * n == 0) by (nonlinear_arith)
                requires width == 0;
        }
    }
    read_run(store, arrays, n, Values::Read(width), buffer);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_read(store, buffer@, arrays, arrays.1, n as int, width as int, Values::Read(width));
    }
    let words = le::slice(buffer.as_slice(), TARGETS, n * 4);
    let values = le::slice(buffer.as_slice(), VALUES, n * width);
    #[cfg(verus_keep_ghost)]
    proof! {
        let (w, buf) = (width as int, buffer@);
        assert forall|k: int| 0 <= k < n implies #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            lemma_key_of(words@, k);
            assert(target_at(buf, k) == part[k].0);
            assert(words@.subrange(4 * k, 4 * k + 4) =~= buf.subrange(TARGETS + 4 * k, TARGETS + 4 * k + 4));
            assert(w * k + w <= w * n && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(value_at(buf, k, w) == part[k].1);
            assert(values@.subrange(w * k, w * k + w) =~= buf.subrange(VALUES + w * k, VALUES + w * k + w));
        }
        assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
            assert(part[a].0 == key_of(words@, a));
            assert(part[b].0 == key_of(words@, b));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(part), Ghost(bounds));
    chunk::emit_down(words, values, (n, sorted), width, span, sink)
}
