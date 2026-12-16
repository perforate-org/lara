//! Checking every node's labels, for a graph opened with nothing saved: each word that names an
//! extent names one of a class, the extent is taken from the graph's own bytes and held aside,
//! and the labels rise.

use super::inline;
use super::spill;
#[cfg(verus_keep_ghost)]
use crate::graph::model::{labels_at, labels_rise, tail_of, word_of};
#[cfg(verus_keep_ghost)]
use crate::node::label::label_numbers;
use crate::node::label::{NodeLabel, rises};
#[cfg(verus_keep_ghost)]
use crate::node::listed::lemma_listed_prefix;
use crate::record::MARK;
use crate::store::memory::Memory;
use crate::store::{Class, Marks, PAGE, SLAB_CLASSES, Store, le};
#[cfg(verus_keep_ghost)]
use crate::store::{Span, same_but_owned, shrunk};
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The extents of the first `n` nodes' labels are in `spills`, and none other.
pub(in crate::graph) open spec fn spilled_to<M: Memory>(store: &Store<M>, spills: Map<int, Span>, n: int) -> bool {
    &&& forall|k: int| #[trigger] spills.contains_key(k) ==> 0 <= k < n
    &&& forall|m: int| 0 <= m < n ==> #[trigger] labels_at(store, spills, m)
}

} // verus!

/// Whether every node's labels are right, taking the extents that hold them from `store`'s own
/// bytes into `spills`, keyed by node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(spills): Tracked<&mut Map<int, Span>>
    requires
        old(store).wf(),
        old(marks).spares(old(store).owned()),
        *old(spills) == Map::<int, Span>::empty(),
    ensures
        final(store).wf(),
        same_but_owned(final(store), old(store)),
        shrunk(final(store), old(store)),
        final(marks).spares(final(store).owned()),
        final(marks).grew(old(marks)),
        r ==> labels_rise(final(store), *final(spills)),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(in crate::graph) fn spills_checked<M: Memory>(store: &mut Store<M>, marks: &mut Marks) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost first = *marks;
    }
    let count = store.node_count();
    let mut n: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            same_but_owned(store, &before),
            shrunk(store, &before),
            marks.spares(store.owned()),
            marks.grew(&first),
            count == store.nodes(),
            n <= count,
            spilled_to(store, *spills, n as int),
        decreases count - n,
    ))]
    while n < count {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost was = *spills;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut *spills));
        let ok = node_checked(store, marks, n);
        if !ok {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| #[trigger] spills.contains_key(k) implies 0 <= k < n + 1 by {
                if k != n {
                    assert(was.contains_key(k));
                }
            }
            assert forall|m: int| 0 <= m < n + 1 implies #[trigger] labels_at(store, *spills, m) by {
                if m < n {
                    assert(labels_at(&s0, was, m));
                    assert(word_of(store, m) == word_of(&s0, m));
                    assert(!spills.contains_key(m) || was.contains_key(m));
                }
            }
            assert forall|a: nat| #[trigger] store.owned().dom().contains(a) implies before.owned().dom().contains(a)
                && store.owned()[a] == before.owned()[a] by {
                assert(s0.owned().dom().contains(a));
            }
            assert(marks.grew(&first)) by {
                assert forall|u: int| 0 <= u < first.len() / 16 && #[trigger] first.taken(u) implies marks.taken(u) by {
                    assert(m0.taken(u));
                }
            }
        }
        n += 1;
    }
    true
}

/// Whether node `n`'s labels are right, taking the extent that holds them, if any, into `spills`
/// under `n`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(spills): Tracked<&mut Map<int, Span>>
    requires
        old(store).wf(),
        old(marks).spares(old(store).owned()),
        n < old(store).nodes(),
        !old(spills).contains_key(n as int),
    ensures
        final(store).wf(),
        same_but_owned(final(store), old(store)),
        shrunk(final(store), old(store)),
        final(marks).spares(final(store).owned()),
        final(marks).grew(old(marks)),
        forall|k: int| k != n ==> #[trigger] final(spills).contains_key(k) == old(spills).contains_key(k),
        forall|k: int| k != n && old(spills).contains_key(k) ==> #[trigger] final(spills)[k] == old(spills)[k],
        r ==> labels_at(final(store), *final(spills), n as int),
))]
fn node_checked<M: Memory>(store: &mut Store<M>, marks: &mut Marks, n: u64) -> bool {
    let at = store.record_at(n);
    let mut bytes = [0; 8];
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(n));
    store.read_record(at, MARK, &mut bytes);
    let word = le::u64_from([
        bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], 0,
    ]);
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_record_len(n as int);
        assert(bytes@ == tail_of(store, n as int));
        assert([bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], 0u8]@
            =~= tail_of(store, n as int).subrange(1, 8).push(0));
        assert(word == word_of(store, n as int));
    }
    let mut ls: Vec<NodeLabel> = Vec::new();
    let Some((class, count, from)) = spill::fields(word) else {
        inline::unpack(word, &mut ls);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(label_numbers(Seq::<NodeLabel>::empty()) + inline::unpacked(word) =~= inline::unpacked(word));
        }
        return rises(&ls);
    };
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "four bits (proved); Verus has no `u8::try_from`"
    )]
    let Some(kind) = Class::of(class as u8) else {
        return false;
    };
    let size = kind.bytes();
    if 2 * count > size || (class == u64::from(SLAB_CLASSES) && from % PAGE != 0) {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *spills), Ghost(n as int));
    let taken = store.set_aside(marks, from, size);
    if !taken {
        return false;
    }
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "at most 2 * 2047 (proved); Verus has no `usize::try_from`"
    )]
    let count = count as usize;
    let mut held = vec![0; 2 * count];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(spills.tracked_borrow(n as int)));
    store.read_aside(from, &mut held);
    #[cfg(verus_keep_ghost)]
    proof! {
        let span = spills[n as int];
        assert(held@ =~= span.bytes().subrange(0, 2 * count as int));
        lemma_listed_prefix(span.bytes(), count as nat);
        assert(label_numbers(Seq::<NodeLabel>::empty()) + crate::node::listed::listed(span.bytes(), count as nat)
            =~= crate::node::listed::listed(span.bytes(), count as nat));
    }
    spill::decode(&held, count, &mut ls);
    rises(&ls)
}
