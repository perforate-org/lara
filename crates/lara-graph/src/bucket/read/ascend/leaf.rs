//! A hub leaf's edges walked in ascending order of target, where a memory lends them or from
//! the read buffer.

use super::super::sink::Until;
use super::super::spot::lent;
#[cfg(verus_keep_ghost)]
use super::super::*;
use super::super::{Chunk, Values, read_run};
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Halt, Walk, emit_chunk, emit_part};
use crate::bucket::hub::Entry;
use crate::bucket::index;
use crate::store::Store;
use crate::store::memory::Memory;
use alloc::vec::Vec;

/// Calls `f` with each of the hub leaf `entry`'s edges to `from` or above, in ascending order
/// of target, until it breaks: those of `part`, whose sorted ones ascend and whose targets lie
/// between `bounds`, after those of `log`, none above the lower bound. The edges are walked where
/// they lie when the memory lends them, and read into the buffer's chunk area otherwise.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        store.wf(),
        leaf_ok(store, entry, sizes.0 as int),
        part == leaf_edges(store, entry, sizes.0 as int),
        entry.sorted + entry.tail == part.len(),
        forall|a: int, b: int| 0 <= a <= b < entry.sorted ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        sizes.1 <= sizes.2,
        old(buffer)@.len() == BUFFER,
        sizes.0 <= 32,
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        ordered(targets(old(walk).noted())),
        forall|i: int| 0 <= i < old(walk).noted().len() ==> sizes.1 <= #[trigger] old(walk).noted()[i].0 <= bounds.0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
        beneath(old(walk).noted(), sizes.2 as int),
    ensures
        final(buffer)@.len() == BUFFER,
        final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int),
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
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
))]
pub(super) fn emit_leaf<M: Memory, B, S: Until<B>>(
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    entry: Entry,
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    let width = sizes.0;
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width as int;
        lemma_leaf_arrays(store, entry, w);
        lemma_leaf(w, entry.sorted + entry.tail, entry.ids);
    }
    let n = index(entry.len());
    let arrays = (
        entry.leaf,
        crate::bucket::hub::value_at(entry.run(), 0, width),
    );
    let sorted = index(entry.sorted);
    if let Some((words, values)) = lent(store, arrays, n, width, entry.ids) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent_pairs(store, arrays, n as int, width as int, words.spelled(), values@, entry.ids);
            assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
                assert(part[a].0 == key_of(words@, a));
                assert(part[b].0 == key_of(words@, b));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part), Ghost(bounds));
        let r = emit_part(words, values, (n, sorted), sizes, walk);
        return r;
    }
    read_run(store, (arrays, entry.ids), n, Values::Read(width), buffer);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_read(store, buffer@, arrays, arrays.1, n as int, width as int, Values::Read(width), entry.ids);
        assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] target_at(buffer@, a, entry.ids) <= #[trigger] target_at(buffer@, b, entry.ids) by {
            assert(target_at(buffer@, a, entry.ids) == part[a].0);
            assert(target_at(buffer@, b, entry.ids) == part[b].0);
        }
        assert forall|k: int| 0 <= k < n implies bounds.0 <= #[trigger] target_at(buffer@, k, entry.ids) <= bounds.1 by {
            assert(target_at(buffer@, k, entry.ids) == part[k].0);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(part), Ghost(bounds));
    emit_chunk(
        buffer.as_slice(),
        Chunk {
            len: n,
            sorted,
            ids: entry.ids,
        },
        sizes,
        walk,
    )
}

#[cfg(verus_keep_ghost)]
verus! {

/// A buffer whose directory area is as it was still holds what it held below `e` there.
pub(super) proof fn lemma_prefix_kept(before: Seq<u8>, after: Seq<u8>, e: int)
    requires
        0 <= e <= TARGETS,
        TARGETS <= before.len(),
        TARGETS <= after.len(),
        after.subrange(0, TARGETS as int) == before.subrange(0, TARGETS as int),
    ensures
        after.subrange(0, e) == before.subrange(0, e),
{
    assert(after.subrange(0, e) =~= after.subrange(0, TARGETS as int).subrange(0, e));
    assert(before.subrange(0, e) =~= before.subrange(0, TARGETS as int).subrange(0, e));
}

} // verus!
