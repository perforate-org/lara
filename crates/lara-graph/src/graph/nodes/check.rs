//! Checking every node's labels, for a graph opened with nothing saved: each word that names an
//! extent names one of a class, the extent is taken from the graph's own bytes and held aside,
//! and the labels rise.

use super::inline;
use super::spill;
#[cfg(verus_keep_ghost)]
use super::{class_of, is_inline, spilled_at};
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
use crate::store::{Span, agrees, same_but_owned, shrunk, size_of};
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


/// Unit `u` lies in the extent that holds node `n`'s labels.
pub(in crate::graph) open spec fn in_spill<M: Memory>(store: &Store<M>, n: int, u: int) -> bool {
    let w = word_of(store, n);
    &&& !is_inline(w)
    &&& spilled_at(w) / 16 <= u < (spilled_at(w) + size_of(class_of(w))) / 16
}

/// Unit `u` lies in the extent that holds some node's labels.
pub(in crate::graph) open spec fn in_spills<M: Memory>(store: &Store<M>, u: int) -> bool {
    exists|n: int| 0 <= n < store.nodes() && #[trigger] in_spill(store, n, u)
}

/// Node `n`'s labels are as `kept` holds them, and, where they are spilled, their extent is
/// untaken in `marks` and holds in memory bytes `contents` what `kept` does: what a checked open
/// needs to read them back.
pub(in crate::graph) open spec fn node_left<M: Memory>(store: &Store<M>, kept: Map<int, Span>, n: int, marks: Marks, contents: Seq<u8>) -> bool {
    let w = word_of(store, n);
    &&& labels_at(store, kept, n)
    &&& !is_inline(w) ==> {
        &&& marks.fits(spilled_at(w), size_of(class_of(w)) as int)
        &&& spilled_at(w) + size_of(class_of(w)) <= contents.len()
        &&& kept[n].bytes() == contents.subrange(spilled_at(w), spilled_at(w) + size_of(class_of(w)))
    }
}

/// Every node's labels are left as `kept` holds them, and no two nodes' extents share a unit.
pub(in crate::graph) open spec fn spills_left<M: Memory>(store: &Store<M>, kept: Map<int, Span>, marks: Marks, contents: Seq<u8>) -> bool {
    &&& forall|n: int| 0 <= n < store.nodes() ==> #[trigger] node_left(store, kept, n, marks, contents)
    &&& forall|n: int, m: int, u: int| 0 <= n < store.nodes() && 0 <= m < store.nodes() && n != m
        && #[trigger] in_spill(store, n, u) ==> !#[trigger] in_spill(store, m, u)
}

} // verus!

/// Whether every node's labels are right, taking the extents that hold them from `store`'s own
/// bytes into `spills`, keyed by node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(spills): Tracked<&mut Map<int, Span>>,
    Ghost(kept): Ghost<Map<int, Span>>, Ghost(contents): Ghost<Seq<u8>>
    requires
        old(store).wf(),
        old(marks).spares(old(store).owned()),
        *old(spills) == Map::<int, Span>::empty(),
        agrees(old(store).owned(), contents),
    ensures
        final(store).wf(),
        same_but_owned(final(store), old(store)),
        shrunk(final(store), old(store)),
        final(marks).spares(final(store).owned()),
        final(marks).grew(old(marks)),
        r ==> labels_rise(final(store), *final(spills)),
        forall|u: int| 0 <= u < old(marks).len() / 16 && #[trigger] final(marks).taken(u)
            ==> old(marks).taken(u) || in_spills(old(store), u),
        spills_left(old(store), kept, *old(marks), contents) ==> r && forall|n: int| 0 <= n < old(store).nodes()
            && !is_inline(#[trigger] word_of(old(store), n)) ==> final(spills)[n].bytes() == kept[n].bytes(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that the labels a graph left are read back"
)]
pub(in crate::graph) fn spills_checked<M: Memory>(store: &mut Store<M>, marks: &mut Marks) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost first = *marks;
    }
    let count = store.node_count();
    let mut n: u64 = 0;
    // Bound: nodes: once a node.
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
            agrees(store.owned(), contents),
            forall|u: int| 0 <= u < first.len() / 16 && #[trigger] marks.taken(u)
                ==> first.taken(u) || in_spills(&before, u),
            spills_left(&before, kept, first, contents) ==> forall|m: int| n <= m < count
                ==> #[trigger] node_left(&before, kept, m, *marks, contents),
            spills_left(&before, kept, first, contents) ==> forall|m: int| 0 <= m < n
                && !is_inline(#[trigger] word_of(&before, m)) ==> spills[m].bytes() == kept[m].bytes(),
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
        proof! {
            assert(word_of(store, n as int) == word_of(&before, n as int));
            if spills_left(&before, kept, first, contents) {
                assert(node_left(&before, kept, n as int, *marks, contents));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut *spills), Ghost(kept), Ghost(contents));
        let ok = node_checked(store, marks, n);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(word_of(&s0, n as int) == word_of(&before, n as int));
            assert forall|u: int| 0 <= u < first.len() / 16 && #[trigger] marks.taken(u)
                implies first.taken(u) || in_spills(&before, u) by {
                if !m0.taken(u) {
                    assert(in_spill(&before, n as int, u));
                }
            }
        }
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
            m0.lemma_len();
            if spills_left(&before, kept, first, contents) {
                assert forall|m: int| n + 1 <= m < count implies #[trigger] node_left(&before, kept, m, *marks, contents) by {
                    assert(node_left(&before, kept, m, m0, contents));
                    let w = word_of(&before, m);
                    if !is_inline(w) {
                        let (at, len) = (spilled_at(w), size_of(class_of(w)) as int);
                        assert forall|u: int| at / 16 <= u < (at + len) / 16 implies !#[trigger] marks.taken(u) by {
                            assert(in_spill(&before, m, u));
                            assert(!in_spill(&before, n as int, u));
                            assert(u < m0.len() / 16) by (nonlinear_arith)
                                requires u < (at + len) / 16, at + len <= m0.len(), m0.len() % 16 == 0;
                        }
                    }
                }
                assert forall|m: int| 0 <= m < n + 1 && !is_inline(#[trigger] word_of(&before, m))
                    implies spills[m].bytes() == kept[m].bytes() by {
                    if m < n {
                        assert(labels_at(&s0, was, m));
                        assert(word_of(&s0, m) == word_of(&before, m));
                        assert(was[m] == spills[m]);
                    }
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
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(spills): Tracked<&mut Map<int, Span>>,
    Ghost(kept): Ghost<Map<int, Span>>, Ghost(contents): Ghost<Seq<u8>>
    requires
        old(store).wf(),
        old(marks).spares(old(store).owned()),
        n < old(store).nodes(),
        !old(spills).contains_key(n as int),
        agrees(old(store).owned(), contents),
    ensures
        forall|u: int| 0 <= u < old(marks).len() / 16 && #[trigger] final(marks).taken(u)
            ==> old(marks).taken(u) || in_spill(old(store), n as int, u),
        node_left(old(store), kept, n as int, *old(marks), contents) ==> r && (!is_inline(word_of(old(store), n as int))
            ==> final(spills)[n as int].bytes() == kept[n as int].bytes()),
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
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m_start = *marks;
    }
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
    proof_decl! {
        let ghost s0 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *spills), Ghost(n as int));
    let taken = store.set_aside(marks, from, size);
    if !taken {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let b = spills[n as int].bytes();
        assert(s0.owned().dom().contains((from + size - 1) as nat));
        assert forall|i: int| 0 <= i < size implies #[trigger] b[i] == contents[from + i] by {
            assert(s0.owned().dom().contains((from + i) as nat));
        }
        if node_left(&s0, kept, n as int, m_start, contents) {
            assert(b =~= kept[n as int].bytes());
        }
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
