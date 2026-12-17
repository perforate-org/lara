//! Checking a bucket's edges where its head says they are, for an open that takes nothing on
//! trust.

use crate::bucket::array::cap;
#[cfg(verus_keep_ghost)]
use crate::bucket::array::{array_edges, array_ok, arrays_of, cap_of, extent_set, room_of};
use crate::bucket::hub::hub_checked;
#[cfg(verus_keep_ghost)]
use crate::bucket::model::bucket_set;
use crate::bucket::search::ascends;
#[cfg(verus_keep_ghost)]
use crate::bucket::search::{run_ascending, word_of};
use crate::bucket::{Bucket, Tier};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Place, in_place, pairs, sits, sorted};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::Width;
#[cfg(verus_keep_ghost)]
use crate::store::NODE_RECORD;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u32_of, window};
use crate::store::memory::Memory;
use crate::store::{Marks, PAGE, SLAB_CLASSES, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{anew, owned, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Whether the bucket, its head sitting at its place in node `node`, fitting it and laid
    /// out for `width`, is right, its bytes the graph's apart from all taken in `marks`, which
    /// takes them, and from those of its place, which `marks` has taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>
        requires
            store.wf(),
            width.size() <= MAX_WIDTH,
            sits(store, node, self.place_of()),
            self.place_of() matches Place::Record { .. } ==> store.record_bytes(node).len() == NODE_RECORD,
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            old(marks).spares(store.owned()),
            forall|x: int| #[trigger] in_place(self.place_of(), x) ==> old(marks).taken(x / 16),
        ensures
            final(marks).spares(store.owned()),
            final(marks).grew(old(marks)),
            r ==> {
                &&& self.ok(store, node, width)
                &&& forall|x: nat| #[trigger] self.set_in(store).contains(x)
                    ==> !old(marks).taken(x as int / 16) && final(marks).taken(x as int / 16)
            },
            self.ok(store, node, width)
                && (forall|x: nat| #[trigger] self.set_in(store).contains(x) ==> old(marks).free_at(x as int))
                ==> r && forall|x: int| #[trigger] anew(*old(marks), *final(marks), x)
                    ==> self.set_in(store).contains(x as nat),
    ))]
    pub(crate) fn checked<M: Memory>(
        &self,
        store: &Store<M>,
        width: Width,
        marks: &mut Marks,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
        }
        match self.head.tier {
            Tier::Inline { .. } => self.inline_ascends(width),
            Tier::Array { .. } => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost before = *marks;
                }
                let r = self.array_checked(store, width, marks);
                #[cfg(verus_keep_ghost)]
                proof! {
                    if r {
                        assert forall|x: nat| #[trigger] bucket_set(store, *self).contains(x) implies !in_place(self.place_of(), x as int) by {
                            if in_place(self.place_of(), x as int) {
                                assert(before.taken(x as int / 16));
                            }
                        }
                    }
                }
                r
            }
            Tier::Hub { count, directory } => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost before = *marks;
                }
                let r = hub_checked(store, directory, count, width, marks);
                #[cfg(verus_keep_ghost)]
                proof! {
                    if r {
                        assert(self.head_of() == self.head);
                        assert forall|x: nat| #[trigger] bucket_set(store, *self).contains(x) implies !in_place(self.place_of(), x as int) by {
                            if in_place(self.place_of(), x as int) {
                                assert(before.taken(x as int / 16));
                            }
                        }
                    }
                }
                r
            }
        }
    }

    /// Whether an inline bucket's edges ascend by target, its head laid out for `width`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            self.head_of().tier is Inline,
        ensures
            r == sorted(self.edges_of(width)),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs name the width")
    )]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn inline_ascends(&self, width: Width) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.head_of() == self.head && self.place_of() == self.place);
            self.head.lemma_checked(self.place.slot_of(), width);
        }
        let Tier::Inline { count, data } = self.head.tier else {
            return true;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost edges = self.edges_of(width);
            assert(self.head.tier == Tier::Inline { count, data });
            assert(edges == self.head.held(self.place.slot_of(), width).edges(width.size() as int));
            assert(edges.len() == count);
        }
        let count = usize::from(count);
        if count == 0 {
            return true;
        }
        let mut prev = le::u32_at(&data, 0);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(data@, 0, 4) == data@.subrange(0, 4));
        }
        let mut k: usize = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= k <= count,
                4 * count <= 20,
                prev == u32_of(data@.subrange(4 * (k - 1), 4 * (k - 1) + 4)),
                forall|a: int, b: int| 0 <= a <= b < k ==> #[trigger] u32_of(data@.subrange(4 * a, 4 * a + 4)) <= #[trigger] u32_of(data@.subrange(4 * b, 4 * b + 4)),
            decreases count - k,
        ))]
        while k < count {
            let w = le::u32_at(&data, 4 * k);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(window(data@, 4 * k as int, 4) == data@.subrange(4 * k as int, 4 * k + 4));
            }
            if w < prev {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(edges.len() == count);
                    assert(edges[k - 1].0 == u32_of(data@.subrange(4 * (k - 1), 4 * (k - 1) + 4)));
                    assert(edges[k as int].0 == u32_of(data@.subrange(4 * k as int, 4 * k + 4)));
                    assert(!(edges[k - 1].0 <= edges[k as int].0));
                }
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|a: int, b: int| 0 <= a <= b < k + 1 implies #[trigger] u32_of(data@.subrange(4 * a, 4 * a + 4)) <= #[trigger] u32_of(data@.subrange(4 * b, 4 * b + 4)) by {
                    if b == k as int && a < k {
                        assert(u32_of(data@.subrange(4 * a, 4 * a + 4)) <= u32_of(data@.subrange(4 * (k - 1), 4 * (k - 1) + 4)));
                    }
                }
            }
            prev = w;
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int| 0 <= a <= b < edges.len() implies #[trigger] edges[a].0 <= #[trigger] edges[b].0 by {
                assert(u32_of(data@.subrange(4 * a, 4 * a + 4)) <= u32_of(data@.subrange(4 * b, 4 * b + 4)));
            }
        }
        true
    }

    /// Whether an array bucket's head names an extent of the graph's apart from all taken in
    /// `marks`, which takes it, holding as many edges as it can, ascending by target.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            width.size() <= MAX_WIDTH,
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            self.head_of().tier is Array,
            old(marks).spares(store.owned()),
        ensures
            final(marks).spares(store.owned()),
            final(marks).grew(old(marks)),
            r ==> {
                &&& array_ok(store, self.head_of(), width.size() as int)
                &&& forall|x: nat| #[trigger] bucket_set(store, *self).contains(x)
                    ==> !old(marks).taken(x as int / 16) && final(marks).taken(x as int / 16)
            },
            array_ok(store, self.head_of(), width.size() as int)
                && (forall|x: nat| #[trigger] bucket_set(store, *self).contains(x) ==> old(marks).free_at(x as int))
                ==> r,
            forall|x: int| #[trigger] anew(*old(marks), *final(marks), x) ==> bucket_set(store, *self).contains(x as nat),
    ))]
    fn array_checked<M: Memory>(&self, store: &Store<M>, width: Width, marks: &mut Marks) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_checked(self.place.slot_of(), width);
        }
        let Tier::Array { count, class, at } = self.head.tier else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost m0 = *marks;
            let ghost left = array_ok(store, self.head_of(), width.size() as int)
                && (forall|x: nat| #[trigger] bucket_set(store, *self).contains(x) ==> marks.free_at(x as int));
            assert(self.head_of() == self.head);
            class.lemma_valid();
            if left {
                let size = size_of(class.id()) as int;
                assert forall|a: int| at <= a < at + size implies #[trigger] marks.free_at(a) by {
                    assert(extent_set(self.head_of()).contains(a as nat));
                    assert(bucket_set(store, *self).contains(a as nat));
                }
                store.lemma_bounded(at as int, size);
                marks.lemma_fits(at as int, size);
            }
        }
        if class.index() == SLAB_CLASSES && at % PAGE != 0 {
            return false;
        }
        let size = class.bytes();
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(store.owned()));
        let taken = marks.mark(at, size);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            class.lemma_valid();
            store.lemma_bounded(at as int, size as int);
            m0.lemma_len();
            assert forall|x: int| #[trigger] anew(m0, *marks, x) implies bucket_set(store, *self).contains(x as nat) by {
                assert(0 <= x / 16 < m0.len() / 16) by (nonlinear_arith)
                    requires 0 <= x < m0.len(), m0.len() % 16 == 0;
                assert(at as int / 16 <= x / 16 < (at + size) as int / 16);
                assert(at <= x < at + size) by (nonlinear_arith)
                    requires at % 16 == 0, size % 16 == 0, at as int / 16 <= x / 16 < (at + size) as int / 16, 0 <= x;
            }
        }
        if u32::from(count) > cap(class, width.len()) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let (w, c) = (width.size() as int, count as int);
            assert(4 * c <= size) by (nonlinear_arith)
                requires c <= cap_of(class.id(), w), cap_of(class.id(), w) == room_of(class.id()) / (4 + w),
                    room_of(class.id()) <= size, 0 <= w;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                let w = width.size() as int;
                let edges = array_edges(store, self.head_of(), w);
                assert(arrays_of(self.head_of(), w).0 == at);
                assert forall|a: int, b: int| 0 <= a <= b < count implies #[trigger] word_of(store, at + 4 * a) <= #[trigger] word_of(store, at + 4 * b) by {
                    assert(edges[a].0 == word_of(store, at + 4 * a) && edges[b].0 == word_of(store, at + 4 * b));
                }
            }
        }
        let r = ascends(store, at, u32::from(count));
        #[cfg(verus_keep_ghost)]
        proof! {
            let head = self.head_of();
            let w = width.size() as int;
            assert(arrays_of(head, w).0 == at);
            let edges = array_edges(store, head, w);
            if r {
                assert forall|a: int, b: int| 0 <= a <= b < edges.len() implies #[trigger] edges[a].0 <= #[trigger] edges[b].0 by {
                    assert(edges[a].0 == word_of(store, at + 4 * a) && edges[b].0 == word_of(store, at + 4 * b));
                }
                assert forall|x: nat| #[trigger] bucket_set(store, *self).contains(x)
                    implies !old(marks).taken(x as int / 16) && marks.taken(x as int / 16) by {
                    let a = x as int;
                    assert(at <= a < at + size);
                    assert(at as int / 16 <= a / 16 < (at + size) as int / 16) by (nonlinear_arith)
                        requires at <= a < at + size, at % 16 == 0, size % 16 == 0;
                }
            }
        }
        r
    }
}
