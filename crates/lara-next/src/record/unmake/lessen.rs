//! A list left a quarter full or less moves to an extent of the next smaller class.

#[cfg(verus_keep_ghost)]
use super::super::{
    LIST, MOST, NODE_RECORD, RECORD, base_of, bytes_at, contents, entry_at, entry_ok, fresh_list,
    in_list, is_tree, kept_apart, lemma_entries_moved, lemma_tidy, len_of, list_ok, places,
    shape_of, tidy,
};
use super::super::{Record, STRIDE, extent};
#[cfg(verus_keep_ghost)]
use crate::bucket::{FULL, Head};
use crate::labels::Labels;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u64_bytes, window};
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, bytes_of, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The class of the smallest list: the one a list starts in.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const LEAST: u8 = 3;

#[cfg(verus_keep_ghost)]
verus! {

/// A node's list, moved whole to another extent its record now names, names the same heads,
/// holding the same.
proof fn lemma_relisted<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>)
    requires
        tidy(before, labels, node, heads),
        shape_of(before.record_bytes(node)) == LIST,
        !is_tree(before.record_bytes(node)),
        after.nodes() == before.nodes(),
        after.spec_record_at(node) == before.spec_record_at(node),
        after.record_bytes(node).len() == NODE_RECORD,
        shape_of(after.record_bytes(node)) == LIST,
        !is_tree(after.record_bytes(node)),
        len_of(after.record_bytes(node)) == len_of(before.record_bytes(node)),
        list_ok(after, after.record_bytes(node)),
        forall|i: int| 0 <= i < heads.len()
            ==> #[trigger] bytes_of(after.owned(), (base_of(after.record_bytes(node)) + STRIDE * i) as nat, FULL as nat)
            == bytes_of(before.owned(), (base_of(before.record_bytes(node)) + STRIDE * i) as nat, FULL as nat),
    ensures
        tidy(after, labels, node, heads),
        contents(after, labels, node, heads) == contents(before, labels, node, heads),
{
    let to = base_of(after.record_bytes(node));
    let from = base_of(before.record_bytes(node));
    assert(list_ok(before, before.record_bytes(node)));
    assert forall|i: int| 0 <= i < heads.len() implies #[trigger] entry_ok(after, labels, node, heads, i) by {
        assert(entry_ok(before, labels, node, heads, i));
        assert(places(after, node)[i] == entry_at(to, i));
        assert(places(before, node)[i] == entry_at(from, i));
        assert(STRIDE * i <= STRIDE * heads.len()) by (nonlinear_arith)
            requires 0 <= i < heads.len();
        assert(bytes_at(after, node, entry_at(to, i)) == bytes_of(after.owned(), (to + STRIDE * i) as nat, FULL as nat));
        assert(bytes_at(before, node, entry_at(from, i)) == bytes_of(before.owned(), (from + STRIDE * i) as nat, FULL as nat));
    }
    lemma_tidy(after, labels, node, heads);
    assert(contents(after, labels, node, heads) =~= contents(before, labels, node, heads)) by {
        assert forall|i: int| 0 <= i < heads.len()
            implies #[trigger] contents(after, labels, node, heads)[i] == contents(before, labels, node, heads)[i] by {
            assert(places(after, node)[i] == entry_at(to, i));
            assert(places(before, node)[i] == entry_at(from, i));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Moves the node's list of `list.0` heads, of class `list.1` at `list.2`, to an extent of the
    /// next smaller class once they fill no more than half of one, down to the class lists start
    /// in.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == LIST,
            !is_tree(self.bytes@),
            list.0 as int == len_of(self.bytes@),
            list.1 == self.bytes@[2],
            list.2 as int == base_of(self.bytes@),
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).nodes() == old(store).nodes(),
            final(store).spare() + 1 >= old(store).spare(),
            forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
            forall|i: int| 0 <= i < old(store).nodes() && i != self.node_of()
                ==> #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
            final(store).record_bytes(self.node_of()).subrange(RECORD as int, NODE_RECORD as int)
                == old(store).record_bytes(self.node_of()).subrange(RECORD as int, NODE_RECORD as int),
            tidy(final(store), labels, self.node_of(), heads),
            contents(final(store), labels, self.node_of(), heads) == contents(old(store), labels, self.node_of(), heads),
            kept_apart(final(store).owned(), old(store).owned(), old(store).record_bytes(self.node_of())),
            fresh_list(final(store).owned(), final(store).record_bytes(self.node_of()),
                old(store).owned(), old(store).record_bytes(self.node_of())),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    pub(super) fn lessen<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        list: (u8, u8, u64),
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            let ghost rb = before.record_bytes(node);
            self.lemma_read(store);
            assert(list_ok(store, rb));
            assert(heads.len() == len_of(rb));
        }
        let Some((class, smaller)) = classes(list.0, list.1) else {
            return;
        };
        if store.ensure(1).is_err() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(list_ok(store, rb));
                assert(places(store, node) == places(&before, node));
                assert forall|i: int| 0 <= i < heads.len() implies #[trigger] entry_ok(store, labels, node, heads, i) by {
                    assert(entry_ok(&before, labels, node, heads, i));
                }
                lemma_tidy(store, labels, node, heads);
                assert(contents(store, labels, node, heads) =~= contents(&before, labels, node, heads));
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ensured = *store;
            assert(list_ok(store, rb));
            assert(smaller.id() < SLAB_CLASSES);
            store.lemma_bounded(list.2 as int, size_of(class.id()) as int);
        }
        let Some(to) = extent::move_list(store, (list.2, class), list.0, smaller) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(places(store, node) == places(&before, node));
                assert forall|i: int| 0 <= i < heads.len() implies #[trigger] entry_ok(store, labels, node, heads, i) by {
                    assert(entry_ok(&before, labels, node, heads, i));
                }
                lemma_tidy(store, labels, node, heads);
                assert(contents(store, labels, node, heads) =~= contents(&before, labels, node, heads));
            }
            return;
        };
        let mut bytes = self.bytes;
        bytes[2] = smaller.index();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost named = bytes@;
            let ghost moved = *store;
        }
        le::put_u64(&mut bytes, 8, to);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            le::lemma_u64();
            let after = store.record_bytes(node);
            assert(after.subrange(0, 25) =~= bytes@);
            assert(after[0] == rb[0] && after[1] == rb[1] && after[2] == smaller.id());
            assert(window(bytes@, 8, 8) =~= u64_bytes(to));
            assert(window(after, 8, 8) =~= window(bytes@, 8, 8));
            assert(base_of(after) == to);
            assert(shape_of(after) == LIST && !is_tree(after));
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int)) by {
                assert forall|k: int| RECORD <= k < NODE_RECORD implies after[k] == rb[k] by {
                    if k < 25 {
                        assert(bytes@[k] == named[k]);
                        assert(named[k] == self.bytes@[k]);
                    }
                }
            }
            let n = heads.len() as int;
            assert(STRIDE * n <= size_of(smaller.id()));
            assert(list_ok(store, after));
            lemma_entries_moved(store.owned(), before.owned(), to as int, list.2 as int, n);
            lemma_relisted(store, &before, labels, node, heads);
            assert(kept_apart(store.owned(), before.owned(), rb)) by {
                assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(before.owned(), rb, a as int)
                    implies store.owned().contains_key(a) && store.owned()[a] == before.owned()[a] by {
                    assert(ensured.owned().contains_key(a));
                }
            }
            assert(fresh_list(store.owned(), after, before.owned(), rb)) by {
                assert forall|a: int| #[trigger] in_list(store.owned(), after, a)
                    implies in_list(before.owned(), rb, a) || !before.owned().contains_key(a as nat) by {
                    assert(!ensured.owned().contains_key(a as nat));
                }
            }
        }
    }
}

/// The class of a list of `len` heads in class `class`, and the one below it, when the heads fit
/// in half of that and it is not the least a list takes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some((c, s)) ==> c.id() == class as int && c.valid()
            && s.id() == class - 1 && s.valid()
            && 2 * STRIDE * len <= size_of(s.id())
            && STRIDE * len <= size_of(s.id()),
))]
fn classes(len: u8, class: u8) -> Option<(Class, Class)> {
    if class <= LEAST {
        return None;
    }
    let (Some(at), Some(smaller)) = (Class::of(class), Class::of(class - 1)) else {
        return None;
    };
    if 2 * STRIDE * u64::from(len) > smaller.bytes() {
        return None;
    }
    Some((at, smaller))
}
