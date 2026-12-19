//! Checking a node's record and its heads, for an open that takes nothing on trust.

use super::extent::rank;
use super::packed::{List, checked_list};
use super::tree::{TREE, checked_tree};
#[cfg(verus_keep_ghost)]
use super::tree::{leaf_count, lemma_start};
#[cfg(verus_keep_ghost)]
use super::*;
use super::{HINTS, LIST, Record};
use crate::bucket::Head;
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::store::anew;
use crate::store::le;
use crate::store::memory::Memory;
use crate::store::{Marks, Store};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// A tidy node holds, at each of its places, the bucket of its head there.
proof fn lemma_held_at<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int)
    requires
        store.wf(),
        tidy(store, labels, node, heads),
        0 <= i < heads.len(),
    ensures
        held(store, node, Bucket::of(places(store, node)[i], heads[i])),
{
    lemma_place(store, labels, node, heads, i);
    store.lemma_record_len(node);
    assert(entry_ok(store, labels, node, heads, i));
    let place = places(store, node)[i];
    Bucket::lemma_of(place, heads[i]);
    if !(place is Record) {
        let (at, len) = span_of(place);
        assert forall|a: nat| at <= a < at + len implies #[trigger] store.owned().dom().contains(a) by {
            assert(in_place(place, a as int));
        }
    }
}

} // verus!

/// Where a right record's heads are: in a packed list, or not.
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Laid {
    /// In the packed list.
    Packed(List),
    /// In the record or a tree.
    Unpacked,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// The node's heads, if its record names a list or tree the graph owns apart from all
    /// taken before in `marks`, which takes it, and heads there laid out for their labels'
    /// widths, rising by key, as the list's hints or the tree's directory name them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            old(marks).spares(store.owned()),
        ensures
            final(marks).spares(store.owned()),
            final(marks).grew(old(marks)),
            r matches Some(heads) ==> {
                &&& tidy(store, labels, self.node_of(), heads@)
                &&& forall|a: int| #[trigger] in_list(store.owned(), store.record_bytes(self.node_of()), a)
                    ==> !old(marks).taken(a / 16) && final(marks).taken(a / 16)
            },
            tidy(store, labels, self.node_of(), kept)
                && (forall|a: int| #[trigger] in_list(store.owned(), store.record_bytes(self.node_of()), a)
                    ==> old(marks).free_at(a))
                ==> (r matches Some(heads) && heads@ == kept),
            r is Some ==> forall|a: int| #[trigger] anew(*old(marks), *final(marks), a)
                ==> in_list(store.owned(), store.record_bytes(self.node_of()), a),
    ))]
    pub(crate) fn checked<M: Memory>(
        &self,
        store: &Store<M>,
        labels: &Labels,
        marks: &mut Marks,
    ) -> Option<Vec<Head>> {
        let list = self.checked_lists(store, marks)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(kept));
        let heads = self.checked_heads(store, labels)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
        }
        let tree = self.shape() == LIST && self.bytes[2] == TREE;
        if tree {
            self.checked_ranks(store, &heads)?;
        }
        if let Laid::Packed(listed) = list {
            self.checked_hints(store, listed, &heads)?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
            lemma_tidy(store, labels, self.node_of(), heads@);
        }
        Some(heads)
    }

    /// Takes the list or tree the record names in `marks`, if it is right: the packed list, if
    /// that is what it names.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            old(marks).spares(store.owned()),
        ensures
            final(marks).spares(store.owned()),
            final(marks).grew(old(marks)),
            r matches Some(list) ==> {
                &&& self.lists_owned(store)
                &&& list_ok(store, store.record_bytes(self.node_of()))
                &&& forall|a: int| #[trigger] in_list(store.owned(), store.record_bytes(self.node_of()), a)
                    ==> !old(marks).taken(a / 16) && final(marks).taken(a / 16)
                &&& (list matches Laid::Packed(l) ==> {
                    &&& is_packed(self.bytes@)
                    &&& list_ext(store.owned(), self.bytes@) == l.ext(store)
                    &&& len_of(self.bytes@) == l.count as int
                    &&& l.right(store)
                    &&& forall|j: int| 0 <= j < l.count ==> #[trigger] hint_in(self.bytes@, list_ext(store.owned(), self.bytes@), len_of(self.bytes@), j) == l.hint_of(store, j)
                })
                &&& (list is Unpacked ==> !is_packed(self.bytes@))
            },
            list_ok(store, store.record_bytes(self.node_of()))
                && (forall|a: int| #[trigger] in_list(store.owned(), store.record_bytes(self.node_of()), a)
                    ==> old(marks).free_at(a))
                ==> r is Some,
            r is Some ==> forall|a: int| #[trigger] anew(*old(marks), *final(marks), a)
                ==> in_list(store.owned(), store.record_bytes(self.node_of()), a),
    ))]
    fn checked_lists<M: Memory>(&self, store: &Store<M>, marks: &mut Marks) -> Option<Laid> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
        }
        let shape = self.shape();
        if shape != LIST {
            return Some(Laid::Unpacked);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost rb = store.record_bytes(self.node_of());
            let ghost left = list_ok(store, rb)
                && (forall|a: int| #[trigger] in_list(store.owned(), rb, a) ==> marks.free_at(a));
            if left {
                assert forall|a: int| #[trigger] in_list(store.owned(), self.bytes@, a) implies marks.free_at(a) by {
                    assert(in_list(store.owned(), rb, a));
                }
            }
        }
        if self.bytes[2] == TREE {
            #[cfg(verus_keep_ghost)]
            proof! {
                if left {
                    assert(is_tree(rb));
                    assert forall|a: int| #[trigger] in_tree(store.owned(), base_of(rb), leaves_of(rb), a)
                        implies marks.free_at(a) by {
                        assert(in_list(store.owned(), rb, a));
                    }
                }
            }
            let n = checked_tree(store, marks, self.dir(), self.leaves())?;
            if n != self.total() {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let rb = store.record_bytes(self.node_of());
                assert(is_tree(rb));
                assert(dir_of(store.owned(), rb) == dir_bytes(store.owned(), base_of(rb)));
                assert(list_ok(store, rb));
                assert(list_ok(store, self.bytes@));
                assert forall|a: int| #[trigger] in_list(store.owned(), rb, a)
                    implies !old(marks).taken(a / 16) && marks.taken(a / 16) by {
                    assert(in_tree(store.owned(), base_of(rb), leaves_of(rb), a));
                }
                assert forall|a: int| #[trigger] anew(*old(marks), *marks, a) implies in_list(store.owned(), rb, a) by {
                    assert(in_tree(store.owned(), base_of(rb), leaves_of(rb), a));
                }
            }
            return Some(Laid::Unpacked);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                assert forall|a: int| list_base(self.bytes@) <= a < list_base(self.bytes@) + size_of(self.bytes@[2] as int)
                    implies #[trigger] marks.free_at(a) by {
                    assert(in_list(store.owned(), self.bytes@, a));
                }
            }
        }
        let listed = checked_list(store, marks, &self.bytes)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_named_ok(store, listed, self.bytes@, self.at);
            let (base, size) = (listed.base as int, size_of(listed.class.id()) as int);
            assert forall|a: int| #[trigger] in_list(store.owned(), self.bytes@, a)
                implies base / 16 <= a / 16 < (base + size) / 16 by {
                assert(base / 16 <= a / 16 < (base + size) / 16) by (nonlinear_arith)
                    requires base <= a < base + size, base % 16 == 0, size % 16 == 0;
            }
            let rb = store.record_bytes(self.node_of());
            assert(list_ok(store, rb));
            assert(self.lists_owned(store));
            assert forall|a: int| #[trigger] in_list(store.owned(), rb, a)
                implies !old(marks).taken(a / 16) && marks.taken(a / 16) by {
                assert(in_list(store.owned(), self.bytes@, a));
                assert(base / 16 <= a / 16 < (base + size) / 16);
                let len = old(marks).len() as int;
                assert((base + size) / 16 <= len / 16) by (nonlinear_arith)
                    requires base + size <= len;
            }
            old(marks).lemma_len();
            assert forall|a: int| #[trigger] anew(*old(marks), *marks, a) implies in_list(store.owned(), rb, a) by {
                let len = old(marks).len() as int;
                assert(a / 16 < len / 16) by (nonlinear_arith)
                    requires 0 <= a < len, len % 16 == 0;
                assert(base <= a < base + size) by (nonlinear_arith)
                    requires base % 16 == 0, size % 16 == 0, base / 16 <= a / 16 < (base + size) / 16, 0 <= a;
                assert(in_list(store.owned(), self.bytes@, a));
            }
        }
        Some(Laid::Packed(listed))
    }

    /// The heads at the record's places, if each is laid out for its label's width and they
    /// rise by key.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
        ensures
            tidy(store, labels, self.node_of(), kept) ==> (r matches Some(heads) && heads@ == kept),
            r matches Some(heads) ==> {
                &&& heads@.len() == places(store, self.node_of()).len()
                &&& forall|j: int| 0 <= j < heads@.len() ==> #[trigger] entry_ok(store, labels, self.node_of(), heads@, j)
                &&& ordered(heads@)
                &&& is_tree(self.bytes@) ==> heads@.len() == total_of(self.bytes@)
                &&& is_packed(self.bytes@) ==> heads@.len() == len_of(self.bytes@)
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the check takes what was saved"
    )]
    fn checked_heads<M: Memory>(&self, store: &Store<M>, labels: &Labels) -> Option<Vec<Head>> {
        let count = self.len();
        let mut heads: Vec<Head> = Vec::new();
        let mut i: u32 = 0;
        let mut last: u32 = 0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost node = self.node_of();
            let ghost left = tidy(store, labels, node, kept);
            self.lemma_read(store);
            if left {
                self.lemma_count(store);
            }
        }
        // Bound: constant: as in `edge_labels_inner`, a record's heads are a u8 of a list or a
        // tree's u16 leaves of a byte's count each.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf(),
                self.read_from(store),
                self.lists_owned(store),
                i <= count,
                count as int == self.count(),
                heads@.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] entry_ok(store, labels, self.node_of(), heads@, j),
                ordered(heads@),
                i > 0 ==> last as int == rank_of(heads@[i - 1].spec_key()),
                left ==> heads@ == kept.subrange(0, i as int),
                left ==> kept.len() == count,
            decreases count - i,
        ))]
        while i < count {
            #[cfg(verus_keep_ghost)]
            proof! {
                if left {
                    lemma_held_at(store, labels, node, kept, i as int);
                    Bucket::lemma_of(places(store, node)[i as int], kept[i as int]);
                }
            }
            let b = self.nth(store, i)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if left {
                    let place = places(store, node)[i as int];
                    assert(entry_ok(store, labels, node, kept, i as int));
                    Head::lemma_unique(b.head_of(), kept[i as int], place.slot_of(), bytes_at(store, node, place));
                    if i > 0 {
                        assert(heads@[i - 1] == kept[i - 1]);
                    }
                }
            }
            let key = b.key();
            let width = labels.width(key.label());
            if !b.laid(width) {
                return None;
            }
            let r = rank(key);
            if i > 0 && r <= last {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = heads@;
            }
            heads.push(b.head());
            #[cfg(verus_keep_ghost)]
            proof! {
                let node = self.node_of();
                assert(heads@ == before.push(b.head_of()));
                assert forall|j: int| 0 <= j <= i implies #[trigger] entry_ok(store, labels, node, heads@, j) by {
                    if j < i {
                        assert(heads@[j] == before[j]);
                        assert(entry_ok(store, labels, node, before, j));
                    } else {
                        assert(heads@[j] == b.head_of());
                        assert(places(store, node)[j] == b.place_of());
                    }
                }
                assert forall|x: int, y: int| 0 <= x < y < heads@.len()
                    implies #[trigger] rank_of(heads@[x].spec_key()) < #[trigger] rank_of(heads@[y].spec_key()) by {
                    if y < i {
                        assert(heads@[x] == before[x] && heads@[y] == before[y]);
                    } else if x < i - 1 {
                        assert(heads@[x] == before[x] && heads@[i - 1] == before[i - 1]);
                        assert(rank_of(before[x].spec_key()) < rank_of(before[i - 1].spec_key()));
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if left {
                    assert(heads@ =~= kept.subrange(0, i + 1));
                }
            }
            last = r;
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
            let rb = store.record_bytes(self.node_of());
            if is_tree(rb) {
                lemma_start(dir_of(store.owned(), rb), leaves_of(rb), leaves_of(rb));
            }
            if left {
                assert(heads@ =~= kept);
            }
        }
        Some(heads)
    }

    /// Whether the tree's directory names the rank of each leaf's first head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            is_tree(self.bytes@),
            list_ok(store, store.record_bytes(self.node_of())),
            heads@.len() == total_of(self.bytes@),
        ensures
            r is Some ==> ranks_named(store, self.node_of(), heads@),
            ranks_named(store, self.node_of(), heads@) ==> r is Some,
    ))]
    #[expect(clippy::as_conversions, reason = "a leaf's count, a byte, widens")]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn checked_ranks<M: Memory>(&self, store: &Store<M>, heads: &[Head]) -> Option<()> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
        }
        let dir = self.dir();
        let leaves = self.leaves();
        let mut k: u16 = 0;
        let mut s: usize = 0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost left = ranks_named(store, self.node_of(), heads@);
            let ghost rb = store.record_bytes(self.node_of());
            lemma_start(dir_bytes(store.owned(), dir as int), leaves as int, leaves as int);
        }
        // Bound: constant: a tree's leaves are a u16.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf(),
                k <= leaves,
                dir as int == base_of(self.bytes@),
                leaves as int == leaves_of(self.bytes@),
                dir_ok(store, dir as int, leaves as int),
                s as int == start(dir_bytes(store.owned(), dir as int), k as int),
                forall|q: int| 0 <= q < k ==> #[trigger] leaf_rank(dir_bytes(store.owned(), dir as int), q)
                    == rank_of(heads@[start(dir_bytes(store.owned(), dir as int), q)].spec_key()),
                heads@.len() == start(dir_bytes(store.owned(), dir as int), leaves as int),
            decreases leaves - k,
        ))]
        while k < leaves {
            let mut w = [0u8; 4];
            #[cfg(verus_keep_ghost)]
            proof! {
                let d = dir_bytes(store.owned(), dir as int);
                lemma_start(d, k as int, k as int + 1);
            }
            store.read(dir + 8 * u64::from(k), &mut w);
            let word = le::u32_at(&w, 0);
            #[cfg(verus_keep_ghost)]
            proof! {
                let d = dir_bytes(store.owned(), dir as int);
                assert(1 <= leaf_count(d, k as int));
                lemma_start(d, k as int + 1, leaves as int);
                assert(w@ =~= window(d, 8 * k as int, 4));
                assert(window(w@, 0, 4) =~= w@);
                assert((word & 0xFF_FFFF) as int == leaf_rank(d, k as int));
                assert((word >> 24) as int == leaf_count(d, k as int));
                if left {
                    assert(dir_of(store.owned(), rb) == d);
                    assert(leaf_rank(d, k as int) == rank_of(heads@[start(d, k as int)].spec_key()));
                }
            }
            let h = heads.get(s)?;
            if word & 0xFF_FFFF != rank(h.key()) {
                return None;
            }
            s = s.checked_add((word >> 24) as usize)?;
            k += 1;
        }
        Some(())
    }

    /// Whether the packed list's hints are those of the heads' ranks.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            is_packed(self.bytes@),
            list_ext(store.owned(), self.bytes@) == listed.ext(store),
            len_of(self.bytes@) == listed.count as int,
            listed.right(store),
            forall|j: int| 0 <= j < listed.count ==> #[trigger] hint_in(self.bytes@, list_ext(store.owned(), self.bytes@), len_of(self.bytes@), j) == listed.hint_of(store, j),
            heads@.len() == listed.count as int,
        ensures
            r is Some ==> ranks_named(store, self.node_of(), heads@),
            ranks_named(store, self.node_of(), heads@) ==> r is Some,
    ))]
    #[expect(clippy::as_conversions, reason = "a rank's and a hint word's low byte")]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::unused_self, reason = "only the proofs read the record")
    )]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn checked_hints<M: Memory>(
        &self,
        store: &Store<M>,
        listed: List,
        heads: &[Head],
    ) -> Option<()> {
        let count = usize::from(listed.count);
        let mut j: usize = 0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost left = ranks_named(store, self.node_of(), heads@);
            self.lemma_read(store);
            lemma_offset_grows(listed.ext(store), count as int, count as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf(),
                j <= count,
                count == heads@.len(),
                count == listed.count as int,
                listed.right(store),
                forall|q: int| 0 <= q < j ==> #[trigger] listed.hint_of(store, q) == hint_of(heads@[q].spec_key()),
            decreases count - j,
        ))]
        while j < count {
            let h = heads.get(j)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if left {
                    let rb = store.record_bytes(self.node_of());
                    assert(hint_in(rb, list_ext(store.owned(), rb), len_of(rb), j as int) == hint_of(heads@[j as int].spec_key()));
                    assert(hint_in(self.bytes@, list_ext(store.owned(), self.bytes@), len_of(self.bytes@), j as int) == listed.hint_of(store, j as int));
                    if j < HINTS {
                        assert(record_hint(self.bytes@, j as int) == record_hint(rb, j as int));
                    }
                }
            }
            let r = rank(h.key());
            let want = (r & 0xff) as u8;
            let have = if j < HINTS {
                ((listed.hints >> (8 * j as u64)) & 0xff) as u8
            } else {
                let at = count + j - HINTS;
                if at >= usize::from(listed.used) {
                    return None;
                }
                let mut one = [0u8; 1];
                store.read(listed.base + at as u64, &mut one);
                one[0]
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(r & 0xff == r % 256) by (bit_vector);
                assert(heads@[j as int] == *h);
                assert(want == hint_of(heads@[j as int].spec_key()));
                if j < HINTS {
                    assert(have == listed.hint_at(j as int));
                } else {
                    assert(have == listed.ext(store)[count + j - HINTS]);
                }
                assert(listed.hint_of(store, j as int) == have);
            }
            if have != want {
                return None;
            }
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
            let rb = store.record_bytes(self.node_of());
            assert forall|j: int| 0 <= j < len_of(rb)
                implies #[trigger] hint_in(rb, list_ext(store.owned(), rb), len_of(rb), j) == hint_of(heads@[j].spec_key()) by {
                assert(hint_in(self.bytes@, list_ext(store.owned(), self.bytes@), len_of(self.bytes@), j) == listed.hint_of(store, j));
                if j < HINTS {
                    assert(record_hint(self.bytes@, j) == record_hint(rb, j));
                }
            }
        }
        Some(())
    }
}
