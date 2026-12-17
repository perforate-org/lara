//! Lemmas on a record's places: what a rewritten head, a moved list and a kept front leave of
//! the node's buckets.

use super::*;
pub(crate) use crate::record::tree::lemma_submap;
use crate::record::tree::{dir_bytes, leaf_base, leaf_count, leaves_ok};
use vstd::prelude::*;

verus! {

broadcast use crate::bucket::lemma_fitted;

/// A node's head `i` rewritten at its place by `b`, of the same key, fitting there and laid out
/// for its label's width: the node stays tidy with only that head changed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_saved<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int, b: Bucket)
    requires
        tidy(before, labels, node, heads),
        0 <= i < heads.len(),
        b.place_of() == places(before, node)[i],
        b.head_of().spec_key() == heads[i].spec_key(),
        b.head_of().fits(b.place_of().slot_of()),
        b.head_of().laid(b.place_of().slot_of(), width_for(labels, b.head_of())),
        saved(after, before, node, b),
    ensures
        places(after, node) == places(before, node),
        tidy(after, labels, node, heads.update(i, b.head_of())),
        contents(after, labels, node, heads.update(i, b.head_of())) == contents(before, labels, node, heads).update(
            i,
            b.head_of().held(b.place_of().slot_of(), width_for(labels, b.head_of())),
        ),
{
    let bytes = choose|bytes: Seq<u8>| {
        &&& bytes.len() == b.place_of().slot_of().size()
        &&& b.head_of().written(b.place_of().slot_of(), bytes)
        &&& #[trigger] rewrote(after, before, node, b.place_of(), bytes)
    };
    let later = heads.update(i, b.head_of());
    let rb = before.record_bytes(node);
    let named = places(before, node);
    lemma_place(before, labels, node, heads, i);
    match b.place_of() {
        Place::Record { from, slot, .. } => {
            lemma_written_outside(rb, from as int, bytes, 0, 1);
            assert(after.record_bytes(node)[0] == rb.subrange(0, 1)[0]);
            assert(places(after, node) =~= named);
            assert forall|j: int| 0 <= j < later.len() implies #[trigger] entry_ok(after, labels, node, later, j) by {
                assert(entry_ok(before, labels, node, heads, j));
                if j == i {
                    lemma_written_inside(rb, from as int, bytes);
                } else if let Place::Record { from: f, slot: s, .. } = named[j] {
                    lemma_written_outside(rb, from as int, bytes, f as int, s.size());
                }
            }
        },
        Place::Listed { at } => {
            assert(bytes.len() == FULL);
            assert(after.record_bytes(node) == rb);
            assert(after.owned().dom() =~= before.owned().dom());
            lemma_place(before, labels, node, heads, i);
            assert(in_place(named[i], at as int));
            assert(is_tree(rb));
            if is_tree(rb) {
                let dir = base_of(rb);
                tree::lemma_tree_place(before, labels, node, heads, i);
                let (now, was) = (after.owned(), before.owned());
                assert forall|a: nat| dir <= a < dir + PAGE
                    implies #[trigger] now.contains_key(a) && now[a] == was[a] by {
                    assert(!in_place(named[i], a as int));
                    assert(was.dom().contains(a));
                    assert(now.dom().contains(a));
                }
                tree::lemma_dir_same(now, was, dir);
                assert(dir_of(after.owned(), rb) == dir_of(before.owned(), rb));
            }
            assert(places(after, node) =~= named);
            assert(list_ok(after, rb));
            assert forall|j: int| 0 <= j < later.len() implies #[trigger] entry_ok(after, labels, node, later, j) by {
                assert(entry_ok(before, labels, node, heads, j));
                lemma_place(before, labels, node, heads, j);
                lemma_listed_slot(before, labels, node, heads, j);
                if let Place::Listed { at: aj } = named[j] {
                    assert(in_place(named[j], aj as int));
                    assert(owned(before.owned(), aj as int, FULL as int)) by {
                        assert forall|x: nat| aj <= x < aj + FULL implies #[trigger] before.owned().dom().contains(x) by {
                            assert(in_place(named[j], x as int));
                        }
                    }
                    if j == i {
                        lemma_inside(before.owned(), at as int, bytes, 0, FULL as int);
                        assert(bytes_of(after.owned(), at as nat, FULL as nat) =~= bytes);
                    } else {
                        lemma_spans_apart(before, labels, node, heads, i, j);
                        lemma_outside(before.owned(), at as int, bytes, aj as int, FULL as int);
                        assert(later[j] == heads[j]);
                    }
                } else {
                    assert(false);
                }
            }
        },
        Place::Packed { .. } => {
            lemma_saved_packed(after, before, labels, node, heads, i, b, bytes);
            assert(!is_tree(rb));
        },
    }
    assert(is_tree(rb) ==> dir_of(after.owned(), rb) == dir_of(before.owned(), rb));
    assert forall|j: int, k: int| 0 <= j < k < later.len() implies #[trigger] later[j].spec_key() != #[trigger] later[k].spec_key() by {
        assert(heads[j].spec_key() != heads[k].spec_key());
    }
    assert(ranks_named(after, node, later)) by {
        if is_tree(rb) {
            let d = dir_of(after.owned(), rb);
            assert forall|k: int| 0 <= k < leaves_of(rb)
                implies #[trigger] leaf_rank(d, k) == rank_of(later[start(d, k)].spec_key()) by {
                assert(leaf_rank(d, k) == rank_of(heads[start(d, k)].spec_key()));
                if start(d, k) == i {
                    assert(later[i].spec_key() == heads[i].spec_key());
                }
            }
        }
        if is_packed(rb) {
            let count = len_of(rb);
            assert forall|j: int| 0 <= j < count
                implies #[trigger] hint_in(rb, list_ext(after.owned(), rb), count, j) == hint_of(later[j].spec_key()) by {
                assert(hint_in(rb, list_ext(before.owned(), rb), count, j) == hint_of(heads[j].spec_key()));
            }
        }
    }
    lemma_tidy(after, labels, node, later);
    assert(contents(after, labels, node, later) =~= contents(before, labels, node, heads).update(
        i,
        b.head_of().held(b.place_of().slot_of(), width_for(labels, b.head_of())),
    ));
}

/// [`lemma_saved`] for a head of a packed list: the list's front, all its record and places
/// read, stays, and every other head with it.
pub(super) proof fn lemma_saved_packed<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int, b: Bucket, bytes: Seq<u8>)
    requires
        tidy(before, labels, node, heads),
        0 <= i < heads.len(),
        b.place_of() == places(before, node)[i],
        b.place_of() is Packed,
        b.head_of().spec_key() == heads[i].spec_key(),
        b.head_of().fits(b.place_of().slot_of()),
        b.head_of().laid(b.place_of().slot_of(), width_for(labels, b.head_of())),
        bytes.len() == b.place_of().slot_of().size(),
        b.head_of().written(b.place_of().slot_of(), bytes),
        rewrote(after, before, node, b.place_of(), bytes),
    ensures
        places(after, node) == places(before, node),
        list_ok(after, before.record_bytes(node)),
        after.record_bytes(node) == before.record_bytes(node),
        forall|j: int| 0 <= j < heads.len() ==> #[trigger] entry_ok(after, labels, node, heads.update(i, b.head_of()), j),
        forall|j: int| 0 <= j < len_of(before.record_bytes(node)) ==> #[trigger] hint_in(before.record_bytes(node), list_ext(after.owned(), before.record_bytes(node)), len_of(before.record_bytes(node)), j)
            == hint_in(before.record_bytes(node), list_ext(before.owned(), before.record_bytes(node)), len_of(before.record_bytes(node)), j),
{
    let later = heads.update(i, b.head_of());
    let rb = before.record_bytes(node);
    let named = places(before, node);
    lemma_place(before, labels, node, heads, i);
    let (at, size) = match b.place_of() {
        Place::Packed { at, size, .. } => (at, size),
        _ => (0u64, 0u8),
    };
    assert(bytes.len() == size);
    assert(after.record_bytes(node) == rb);
    assert(after.owned().dom() =~= before.owned().dom());
    assert(is_packed(rb));
    let (base, count) = (list_base(rb), len_of(rb));
    lemma_entry_owned(before, rb, i);
    lemma_offsets(list_ext(before.owned(), rb), count, 0, count);
    assert forall|a: nat| base <= a < base + prefix_of(count) implies #[trigger] after.owned()[a] == before.owned()[a] by {
        assert(before.owned().dom().contains(a));
    }
    lemma_front_kept(after.owned(), before.owned(), rb);
    assert(places(after, node) =~= named);
    assert(list_ok(after, rb));
    assert forall|j: int| 0 <= j < later.len() implies #[trigger] entry_ok(after, labels, node, later, j) by {
        assert(entry_ok(before, labels, node, heads, j));
        lemma_entry_owned(before, rb, j);
        if let Place::Packed { at: aj, size: sj, .. } = named[j] {
            if j == i {
                lemma_inside(before.owned(), at as int, bytes, 0, size as int);
                assert(bytes_of(after.owned(), at as nat, size as nat) =~= bytes);
            } else {
                lemma_spans_apart(before, labels, node, heads, i, j);
                lemma_outside(before.owned(), at as int, bytes, aj as int, sj as int);
                assert(later[j] == heads[j]);
            }
        } else {
            assert(false);
        }
    }
}

/// Head `i` of the packed list a right record's bytes `rb` name lies past the list's front, in
/// the bytes it uses, which the graph owns.
pub(crate) proof fn lemma_entry_owned<M: Memory>(store: &Store<M>, rb: Seq<u8>, i: int)
    requires
        is_packed(rb),
        list_ok(store, rb),
        0 <= i < len_of(rb),
    ensures
        packed_at(list_base(rb), list_ext(store.owned(), rb), len_of(rb), i) matches Place::Packed { at, size, .. } && {
            &&& list_base(rb) + prefix_of(len_of(rb)) <= at
            &&& at + size <= list_base(rb) + used_of(rb)
            &&& used_of(rb) <= size_of(rb[2] as int)
            &&& NAME <= size <= FULL
            &&& store.owns(at as int, size as int)
            &&& at == list_base(rb) + offset_in(list_ext(store.owned(), rb), len_of(rb), i)
            &&& size == list_ext(store.owned(), rb)[i]
        },
{
    let ext = list_ext(store.owned(), rb);
    lemma_offsets(ext, len_of(rb), i, len_of(rb));
}

/// What a tidy node's place `i` is: a slot of its record past the shape byte, in a record that
/// names no list, or an entry of its list, of bytes the graph owns.
pub(crate) proof fn lemma_place<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int)
    requires
        tidy(store, labels, node, heads),
        0 <= i < heads.len(),
    ensures
        places(store, node)[i] matches Place::Record { from, slot, .. } ==> {
            &&& 1 <= from
            &&& from + slot.size() <= RECORD
            &&& shape_of(store.record_bytes(node)) != LIST
        },
        forall|x: int| #[trigger] in_place(places(store, node)[i], x)
            ==> in_list(store.owned(), store.record_bytes(node), x) && store.owned().contains_key(x as nat),
        is_tree(store.record_bytes(node)) ==> forall|x: int| #[trigger] in_place(places(store, node)[i], x)
            ==> !(base_of(store.record_bytes(node)) <= x < base_of(store.record_bytes(node)) + PAGE),
        is_packed(store.record_bytes(node)) ==> (places(store, node)[i] matches Place::Packed { at, size, .. } && {
            let rb = store.record_bytes(node);
            &&& list_base(rb) + prefix_of(len_of(rb)) <= at
            &&& at + size <= list_base(rb) + used_of(rb)
        }),
        places(store, node)[i] is Listed ==> is_tree(store.record_bytes(node)),
        places(store, node)[i] is Packed ==> is_packed(store.record_bytes(node)),
{
    let rb = store.record_bytes(node);
    if is_tree(rb) {
        tree::lemma_tree_place(store, labels, node, heads, i);
        lemma_listed_slot(store, labels, node, heads, i);
    } else if shape_of(rb) == LIST {
        lemma_entry_owned(store, rb, i);
        assert forall|x: int| #[trigger] in_place(places(store, node)[i], x)
            implies in_list(store.owned(), rb, x) && store.owned().contains_key(x as nat) by {
            assert(store.owned().dom().contains(x as nat));
        }
    }
}

/// Two of a node's heads outside its record take bytes apart.
pub(crate) proof fn lemma_spans_apart<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int, j: int)
    requires
        tidy(store, labels, node, heads),
        0 <= i < heads.len(),
        0 <= j < heads.len(),
        i != j,
        !(places(store, node)[i] is Record),
        !(places(store, node)[j] is Record),
        span_of(places(store, node)[i]).1 > 0,
        span_of(places(store, node)[j]).1 > 0,
    ensures
        ({
            let (a, l) = span_of(places(store, node)[i]);
            let (b, m) = span_of(places(store, node)[j]);
            b + m <= a || a + l <= b
        }),
{
    lemma_places_apart(store, labels, node, heads, i, j);
    let (p, q) = (places(store, node)[i], places(store, node)[j]);
    let (a, l) = span_of(p);
    let (b, m) = span_of(q);
    if !(b + m <= a || a + l <= b) {
        let x = if a <= b { b } else { a };
        assert(in_place(p, x) && in_place(q, x));
    }
}

/// Two places of a tidy node share no byte: two slots of its record, or two entries of its list.
pub(crate) proof fn lemma_places_apart<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int, j: int)
    requires
        tidy(store, labels, node, heads),
        0 <= i < heads.len(),
        0 <= j < heads.len(),
        i != j,
    ensures
        match (places(store, node)[i], places(store, node)[j]) {
            (Place::Record { from: a, slot: s, .. }, Place::Record { from: b, slot: t, .. }) => a + s.size() <= b || b + t.size() <= a,
            _ => true,
        },
        forall|x: int| !(#[trigger] in_place(places(store, node)[i], x) && in_place(places(store, node)[j], x)),
{
    let rb = store.record_bytes(node);
    if is_tree(rb) {
        tree::lemma_tree_place(store, labels, node, heads, i);
        tree::lemma_tree_place(store, labels, node, heads, j);
    } else if shape_of(rb) == LIST {
        let ext = list_ext(store.owned(), rb);
        if i < j {
            lemma_offsets(ext, len_of(rb), i, j);
        } else {
            lemma_offsets(ext, len_of(rb), j, i);
        }
        lemma_entry_owned(store, rb, i);
        lemma_entry_owned(store, rb, j);
    }
}

/// A node whose record names a list or a tree has its heads in full slots of the graph's bytes.
pub(crate) proof fn lemma_listed_slot<M: Memory>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int)
    requires
        tidy(store, labels, node, heads),
        is_tree(store.record_bytes(node)),
        0 <= i < heads.len(),
    ensures
        places(store, node)[i] is Listed,
        places(store, node)[i].slot_of() == Slot::Full,
{
    if is_tree(store.record_bytes(node)) {
        tree::lemma_tree_place(store, labels, node, heads, i);
    }
}

/// A record changed only past its shape byte, in one that names no list, names the same places
/// and still no list.
pub(crate) proof fn lemma_places_kept<M: Memory>(after: &Store<M>, before: &Store<M>, node: int)
    requires
        after.spec_record_at(node) == before.spec_record_at(node),
        after.record_bytes(node).len() == before.record_bytes(node).len(),
        before.record_bytes(node).len() >= 1,
        after.record_bytes(node)[0] == before.record_bytes(node)[0],
        shape_of(before.record_bytes(node)) != LIST,
    ensures
        places(after, node) == places(before, node),
        forall|x: int| !#[trigger] in_list(after.owned(), after.record_bytes(node), x) && !in_list(before.owned(), before.record_bytes(node), x),
{
}

/// The bytes of a right list are the graph's.
pub(crate) proof fn lemma_list_owned<M: Memory>(store: &Store<M>, rb: Seq<u8>)
    requires
        list_ok(store, rb),
    ensures
        forall|a: int| #[trigger] in_list(store.owned(), rb, a) ==> 0 <= a && store.owned().contains_key(a as nat),
{
    assert forall|a: int| #[trigger] in_list(store.owned(), rb, a) implies 0 <= a && store.owned().contains_key(a as nat) by {
        if is_tree(rb) {
            let dir = base_of(rb);
            let d = dir_of(store.owned(), rb);
            if !(dir <= a < dir + PAGE) {
                let j = choose|j: int| 0 <= j < leaves_of(rb) && #[trigger] leaf_base(d, j) <= a < leaf_base(d, j) + PAGE;
                assert(leaf_count(d, j) >= 1);
                assert(store.owned().dom().contains(a as nat));
            } else {
                assert(store.owned().dom().contains(a as nat));
            }
        } else {
            assert(0 <= list_base(rb));
            assert(store.owned().dom().contains(a as nat));
        }
    }
}

/// A record that names a tree whose directory is as it was names the places and list it named.
pub(crate) proof fn lemma_dir_held<M: Memory>(after: &Store<M>, before: &Store<M>, node: int)
    requires
        after.spec_record_at(node) == before.spec_record_at(node),
        after.record_bytes(node) == before.record_bytes(node),
        is_tree(before.record_bytes(node)) ==> forall|a: nat| base_of(before.record_bytes(node)) <= a < base_of(before.record_bytes(node)) + PAGE
            ==> #[trigger] after.owned().contains_key(a) && after.owned()[a] == before.owned()[a],
        is_packed(before.record_bytes(node)) ==> list_ok(before, before.record_bytes(node)),
        is_packed(before.record_bytes(node)) ==> front_kept(after.owned(), before.owned(), before.record_bytes(node)),
    ensures
        places(after, node) == places(before, node),
        forall|x: int| #[trigger] in_list(after.owned(), after.record_bytes(node), x) == in_list(before.owned(), before.record_bytes(node), x),
        is_tree(before.record_bytes(node)) ==> dir_of(after.owned(), after.record_bytes(node)) == dir_of(before.owned(), before.record_bytes(node)),
        is_packed(before.record_bytes(node)) ==> forall|j: int| 0 <= j < len_of(before.record_bytes(node))
            ==> #[trigger] hint_in(before.record_bytes(node), list_ext(after.owned(), before.record_bytes(node)), len_of(before.record_bytes(node)), j)
                == hint_in(before.record_bytes(node), list_ext(before.owned(), before.record_bytes(node)), len_of(before.record_bytes(node)), j),
{
    let rb = before.record_bytes(node);
    if is_tree(rb) {
        assert(0 <= base_of(rb));
        tree::lemma_dir_same(after.owned(), before.owned(), base_of(rb));
    }
    if is_packed(rb) {
        lemma_front_carried(after.owned(), before.owned(), rb);
        assert(places(after, node) =~= places(before, node)) by {
            assert(places(after, node) == places_of(rb, before.spec_record_at(node) as u64, after.owned()));
        }
    }
}

/// [`lemma_front_kept`], for a list right in `before` whose front `after` keeps.
pub(crate) proof fn lemma_front_carried(after: Map<nat, u8>, before: Map<nat, u8>, rb: Seq<u8>)
    requires
        is_packed(rb),
        packed_ok(rb, list_ext(before, rb)),
        front_kept(after, before, rb),
    ensures
        forall|at: u64| #[trigger] places_of(rb, at, after) == places_of(rb, at, before),
        packed_ok(rb, list_ext(after, rb)),
        forall|j: int| 0 <= j < len_of(rb) ==> #[trigger] hint_in(rb, list_ext(after, rb), len_of(rb), j)
            == hint_in(rb, list_ext(before, rb), len_of(rb), j),
{
    lemma_offsets(list_ext(before, rb), len_of(rb), 0, len_of(rb));
    assert forall|a: nat| list_base(rb) <= a < list_base(rb) + prefix_of(len_of(rb)) implies #[trigger] after[a] == before[a] by {
        assert(after.contains_key(a));
    }
    lemma_front_kept(after, before, rb);
}

/// [`front_kept`], from its bytes kept one by one.
pub(crate) proof fn lemma_front_is_kept(after: Map<nat, u8>, before: Map<nat, u8>, bytes: Seq<u8>)
    requires
        forall|a: nat| list_base(bytes) <= a < list_base(bytes) + prefix_of(len_of(bytes))
            ==> #[trigger] after.contains_key(a) && after[a] == before[a],
    ensures
        front_kept(after, before, bytes),
{
}

/// The bytes of the front of the packed list a record's `bytes` name, its sizes and hints, are
/// in `after` as they were in `before`.
pub(crate) open spec fn front_kept(after: Map<nat, u8>, before: Map<nat, u8>, bytes: Seq<u8>) -> bool {
    forall|a: nat| list_base(bytes) <= a < list_base(bytes) + prefix_of(len_of(bytes))
        ==> #[trigger] after.contains_key(a) && after[a] == before[a]
}

/// A record's bytes that name a list right in `store`, its fields fitting the record, name a
/// list right by [`list_ok`], at the list's places and with its hints.
pub(super) proof fn lemma_named_ok<M: Memory>(store: &Store<M>, list: packed::List, b: Seq<u8>, at: u64)
    requires
        b.len() >= RECORD,
        list.named(b),
        is_packed(b),
        list.wf(),
        list.right(store),
    ensures
        list_ok(store, b),
        list_ext(store.owned(), b) == list.ext(store),
        len_of(b) == list.count as int,
        places_of(b, at, store.owned()) == Seq::new(list.count as nat, |i: int| list.place_at(store, i)),
        forall|j: int| 0 <= j < list.count ==> #[trigger] hint_in(b, list_ext(store.owned(), b), len_of(b), j) == list.hint_of(store, j),
{
    lemma_front_bytes(b);
    list.class.lemma_valid();
    let ext = list_ext(store.owned(), b);
    assert(ext == list.ext(store));
    let count = len_of(b);
    assert(count == list.count as int);
    let t = tail_of(b);
    assert((t >> 40u64) & 0x1fffu64 < 0x2000u64) by (bit_vector);
    assert((t >> 40u64) & 0x1fffu64 == list.used as u64);
    assert(used_of(b) == list.used as int);
    assert forall|j: int| 0 <= j < count && j < HINTS implies #[trigger] record_size(b, j) == ext[j] by {
        let s = (5 * j) as u64;
        assert(s <= 35 ==> ((t & 0xff_ffff_ffffu64) >> s) & 31u64 == (t >> s) & 31u64) by (bit_vector);
        assert(list.size_at(j) == ext[j]);
    }
    assert(packed_ok(b, ext));
    assert(list_ok(store, b));
    assert(places_of(b, at, store.owned()) =~= Seq::new(list.count as nat, |i: int| list.place_at(store, i)));
    assert forall|j: int| 0 <= j < list.count implies #[trigger] hint_in(b, ext, count, j) == list.hint_of(store, j) by {
        if j < HINTS {
            assert(list.hint_at(j) == record_hint(b, j));
        }
    }
}

/// A packed list's front lies within it: bytes kept wherever its list was keep its front.
pub(crate) proof fn lemma_front_held<M: Memory>(after: Map<nat, u8>, store: &Store<M>, rb: Seq<u8>)
    requires
        list_ok(store, rb),
        is_packed(rb),
        forall|a: nat| #[trigger] in_list(store.owned(), rb, a as int) && store.owned().contains_key(a)
            ==> after.contains_key(a) && after[a] == store.owned()[a],
    ensures
        front_kept(after, store.owned(), rb),
{
    let ext = list_ext(store.owned(), rb);
    lemma_offsets(ext, len_of(rb), 0, len_of(rb));
    lemma_list_owned(store, rb);
    assert forall|a: nat| list_base(rb) <= a < list_base(rb) + prefix_of(len_of(rb))
        implies #[trigger] after.contains_key(a) && after[a] == store.owned()[a] by {
        assert(in_list(store.owned(), rb, a as int));
        assert(store.owned().contains_key(a));
    }
}

/// A list or tree, right in `before`, is right in `after`, which names it alike and still owns
/// its bytes.
pub(crate) proof fn lemma_list_held<M: Memory>(after: &Store<M>, before: &Store<M>, rb: Seq<u8>)
    requires
        list_ok(before, rb),
        is_tree(rb) ==> dir_of(after.owned(), rb) == dir_of(before.owned(), rb),
        is_packed(rb) ==> front_kept(after.owned(), before.owned(), rb),
        forall|a: nat| #[trigger] in_list(before.owned(), rb, a as int) && before.owned().contains_key(a)
            ==> after.owned().contains_key(a),
    ensures
        list_ok(after, rb),
{
    if is_packed(rb) {
        lemma_front_carried(after.owned(), before.owned(), rb);
    }
    if is_tree(rb) {
        let dir = base_of(rb);
        let n = leaves_of(rb);
        let d = dir_of(before.owned(), rb);
        assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] after.owned().dom().contains(a) by {
            assert(before.owned().dom().contains(a));
            assert(in_list(before.owned(), rb, a as int));
        }
        assert forall|k: int| 0 <= k < n implies {
            &&& 1 <= #[trigger] leaf_count(d, k) <= MOST
            &&& leaf_base(d, k) != dir
            &&& owned(after.owned(), leaf_base(d, k), PAGE as int)
        } by {
            assert(leaf_count(d, k) >= 1);
            assert forall|a: nat| leaf_base(d, k) <= a < leaf_base(d, k) + PAGE implies #[trigger] after.owned().dom().contains(a) by {
                assert(before.owned().dom().contains(a));
                assert(tree::in_leaves(d, n, a as int));
                assert(in_list(before.owned(), rb, a as int));
            }
        }
    } else if shape_of(rb) == LIST {
        assert forall|a: nat| list_base(rb) <= a < list_base(rb) + size_of(rb[2] as int) implies #[trigger] after.owned().dom().contains(a) by {
            assert(before.owned().dom().contains(a));
            assert(in_list(before.owned(), rb, a as int));
        }
    }
}

/// Whether records `a` and `b` agree in their first [`RECORD`] bytes, where the heads and the
/// list are, and are as long.
pub(crate) open spec fn same_front(a: Seq<u8>, b: Seq<u8>) -> bool {
    &&& a.len() == b.len()
    &&& forall|k: int| 0 <= k < RECORD ==> #[trigger] a[k] == b[k]
}

/// A store that owns what `before` did, as it was, and more, reads the same places and list off
/// a record whose list `before` owns.
pub(crate) proof fn lemma_widened<M: Memory>(after: &Store<M>, before: &Store<M>, bytes: Seq<u8>)
    requires
        before.owned() <= after.owned(),
        list_ok(before, bytes),
    ensures
        list_ok(after, bytes),
        forall|at: u64| #[trigger] places_of(bytes, at, after.owned()) == places_of(bytes, at, before.owned()),
        forall|x: int| #[trigger] in_list(after.owned(), bytes, x) == in_list(before.owned(), bytes, x),
        list_ext(after.owned(), bytes) == list_ext(before.owned(), bytes) || !(shape_of(bytes) == LIST && !is_tree(bytes)),
        is_tree(bytes) ==> dir_of(after.owned(), bytes) == dir_of(before.owned(), bytes),
{
    let (a, b) = (after.owned(), before.owned());
    lemma_submap(a, b);
    if is_tree(bytes) {
        let dir = base_of(bytes);
        assert(dir_ok(before, dir, leaves_of(bytes)));
        assert(owned(b, dir, PAGE as int));
        assert forall|i: int| 0 <= i < PAGE implies #[trigger] dir_bytes(a, dir)[i] == dir_bytes(b, dir)[i] by {
            let x = (dir + i) as nat;
            assert(b.dom().contains(x));
            assert(a[x] == b[x]);
        }
        assert(dir_bytes(a, dir) =~= dir_bytes(b, dir));
        assert(dir_of(a, bytes) == dir_of(b, bytes));
        let d = dir_bytes(b, dir);
        assert(leaves_ok(b, dir, d, leaves_of(bytes)));
        assert forall|k: int| 0 <= k < leaves_of(bytes) implies owned(a, #[trigger] leaf_base(d, k), PAGE as int) by {
            assert(1 <= leaf_count(d, k));
            assert(owned(b, leaf_base(d, k), PAGE as int));
            assert forall|i: nat| leaf_base(d, k) <= i < leaf_base(d, k) + PAGE implies #[trigger] a.dom().contains(i) by {
                assert(b.dom().contains(i));
            }
        }
        assert(owned(a, dir, PAGE as int)) by {
            assert forall|i: nat| dir <= i < dir + PAGE implies #[trigger] a.dom().contains(i) by {
                assert(b.dom().contains(i));
            }
        }
    } else if shape_of(bytes) == LIST {
        let size = size_of(bytes[2] as int);
        assert(owned(b, list_base(bytes), size as int));
        assert forall|i: int| 0 <= i < size implies #[trigger] bytes_of(a, list_base(bytes) as nat, size as nat)[i]
            == bytes_of(b, list_base(bytes) as nat, size as nat)[i] by {
            let x = (list_base(bytes) + i) as nat;
            assert(b.dom().contains(x));
            assert(a[x] == b[x]);
        }
        assert(bytes_of(a, list_base(bytes) as nat, size as nat) =~= bytes_of(b, list_base(bytes) as nat, size as nat));
        assert(owned(a, list_base(bytes), size as int)) by {
            assert forall|i: nat| list_base(bytes) <= i < list_base(bytes) + size implies #[trigger] a.dom().contains(i) by {
                assert(b.dom().contains(i));
            }
        }
    }
}

/// Records that agree in their first [`RECORD`] bytes name the same places and list, and hold
/// the same bytes at each place.
pub(crate) proof fn lemma_same_front(a: Seq<u8>, b: Seq<u8>, at: u64, owned: Map<nat, u8>)
    requires
        a.len() == NODE_RECORD,
        same_front(a, b),
    ensures
        places_of(a, at, owned) == places_of(b, at, owned),
        shape_of(a) == shape_of(b),
        len_of(a) == len_of(b),
        base_of(a) == base_of(b),
        list_base(a) == list_base(b),
        tail_of(a) == tail_of(b),
        forall|j: int| 0 <= j < HINTS ==> #[trigger] record_hint(a, j) == record_hint(b, j),
        a[2] == b[2],
        forall|x: int| #[trigger] in_list(owned, a, x) == in_list(owned, b, x),
        forall|from: int, to: int| 0 <= from <= to <= RECORD ==> #[trigger] a.subrange(from, to) == b.subrange(from, to),
{
    assert(a[0] == b[0] && a[1] == b[1] && a[2] == b[2]);
    assert(window(a, 8, 8) =~= window(b, 8, 8));
    assert(window(a, 0, 8) =~= window(b, 0, 8));
    assert(window(a, 16, 8) =~= window(b, 16, 8));
    assert(window(a, 4, 4) =~= window(b, 4, 4));
    assert(window(a, 16, 2) =~= window(b, 16, 2));
    assert forall|from: int, to: int| 0 <= from <= to <= RECORD implies #[trigger] a.subrange(from, to) == b.subrange(from, to) by {
        assert(a.subrange(from, to) =~= b.subrange(from, to));
    }
}

} // verus!
