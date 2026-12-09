//! The edge part of a node's record: its first 24 bytes, naming where its buckets' heads are. The
//! last 8 of the record's 32 are left for node labels.
//!
//! The first byte is the record's shape:
//!
//! - empty: no buckets;
//! - one: a full head in bytes 1 to 23;
//! - two: compact heads in bytes 1 to 11 and 12 to 22;
//! - list: the number of heads (byte 1), the class of the extent listing them (byte 2) and its
//!   offset (bytes 8 to 15); each listed head is full, 24 bytes apart.
//!
//! A node with out- and in-edges of one label has two heads, so two keys fit the record and one
//! read finds either bucket.

use crate::bucket::{Bucket, FULL, Head, Place, Slot};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Held, in_place, names_of, rewrote, saved};
use crate::edge::Key;
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::labels::Labels;
use crate::le;
#[cfg(verus_keep_ghost)]
use crate::le::{fits, u64_bytes, u64_of, window};
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{
    NODE_RECORD, PAGE, SLAB_CLASSES, bytes_of, lemma_inside, lemma_outside, lemma_window,
    lemma_written_inside, lemma_written_outside, owned, placed_map, size_of,
};
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes of a record's edge part.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const RECORD: usize = 24;

/// The byte of a node's record holding its mark ([`crate::NodeState`]): the first past the
/// edge part.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MARK: usize = RECORD;

/// Bytes of a record read at once: the edge part and the node's mark.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FRONT: usize = MARK + 1;

/// Bytes between a list's heads.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const STRIDE: u64 = 24;

/// The most heads a list holds: a page of them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MOST: u8 = 170;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const EMPTY: u8 = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const ONE: u8 = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const TWO: u8 = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const LIST: u8 = 3;

/// A record's bytes, read once: its edge part and its node's mark.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Record {
    /// The record's offset.
    at: u64,
    bytes: [u8; FRONT],
    /// The node whose record it is.
    #[cfg(verus_keep_ghost)]
    node: Ghost<int>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// A record's shape, from its first byte.
pub(crate) open spec fn shape_of(bytes: Seq<u8>) -> u8 {
    bytes[0] & 3
}

/// A list's length, from a record's bytes.
pub(crate) open spec fn len_of(bytes: Seq<u8>) -> int {
    bytes[1] as int
}

/// A list's offset, from a record's bytes.
pub(crate) open spec fn base_of(bytes: Seq<u8>) -> int {
    u64_of(window(bytes, 8, 8)) as int
}

/// Where entry `i` of the list at `base` is.
pub(crate) open spec fn entry_at(base: int, i: int) -> Place {
    Place::Listed { at: (base + STRIDE * i) as u64 }
}

/// Whether bucket `b`'s head is where its place says: in node `node`'s record or in the bytes
/// the graph owns.
pub(crate) open spec fn held<M>(store: &Store<M>, node: int, b: Bucket) -> bool {
    match b.place_of() {
        Place::Record { from, slot, at } => {
            &&& at == store.spec_record_at(node)
            &&& from + slot.size() <= RECORD
            &&& b.head_of().fits(slot)
            &&& b.head_of().written(slot, store.record_bytes(node).subrange(from as int, from + slot.size()))
        },
        Place::Listed { at } => {
            &&& store.owns(at as int, FULL as int)
            &&& b.head_of().fits(Slot::Full)
            &&& b.head_of().written(Slot::Full, bytes_of(store.owned(), at as nat, FULL as nat))
        },
    }
}

/// The places a record's `bytes`, at `at`, names, in order.
pub(crate) open spec fn places_of(bytes: Seq<u8>, at: u64) -> Seq<Place> {
    let shape = shape_of(bytes);
    if shape == ONE {
        seq![Place::Record { from: 1, slot: Slot::Full, at }]
    } else if shape == TWO {
        seq![Place::Record { from: 1, slot: Slot::Compact, at }, Place::Record { from: 12, slot: Slot::Compact, at }]
    } else if shape == LIST {
        Seq::new(len_of(bytes) as nat, |i: int| entry_at(base_of(bytes), i))
    } else {
        Seq::empty()
    }
}

/// The places node `node`'s record names, in order.
pub(crate) open spec fn places<M>(store: &Store<M>, node: int) -> Seq<Place> {
    places_of(store.record_bytes(node), store.spec_record_at(node) as u64)
}

/// The bytes of node `node`'s head at `place`.
pub(crate) open spec fn bytes_at<M>(store: &Store<M>, node: int, place: Place) -> Seq<u8> {
    match place {
        Place::Record { from, slot, .. } => store.record_bytes(node).subrange(from as int, from + slot.size()),
        Place::Listed { at } => bytes_of(store.owned(), at as nat, FULL as nat),
    }
}

/// Where the list a record's `bytes` name lies: its class's extent at its offset.
pub(crate) open spec fn in_list(bytes: Seq<u8>, a: int) -> bool {
    &&& shape_of(bytes) == LIST
    &&& base_of(bytes) <= a < base_of(bytes) + size_of(bytes[2] as int)
}

/// A list the record's `bytes` name is an extent of its class the graph owns, with room for its
/// heads.
pub(crate) open spec fn list_ok<M>(store: &Store<M>, bytes: Seq<u8>) -> bool {
    shape_of(bytes) == LIST ==> {
        let class = bytes[2] as int;
        &&& len_of(bytes) <= MOST
        &&& class <= SLAB_CLASSES
        &&& STRIDE * len_of(bytes) <= size_of(class)
        &&& store.owns(base_of(bytes), size_of(class) as int)
        &&& base_of(bytes) + STRIDE * len_of(bytes) <= u64::MAX
        &&& base_of(bytes) % 16 == 0
        &&& class == SLAB_CLASSES ==> base_of(bytes) % PAGE as int == 0
    }
}

/// The width of `head`'s values.
pub(crate) open spec fn width_for(labels: &Labels, head: Head) -> Width {
    labels.width_of(head.spec_key().label_of())
}

/// Head `i` of `heads` fits node `node`'s place `i`, is written there and laid out for its
/// label's width.
pub(crate) open spec fn entry_ok<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int) -> bool {
    let place = places(store, node)[i];
    &&& heads[i].fits(place.slot_of())
    &&& heads[i].written(place.slot_of(), bytes_at(store, node, place))
    &&& heads[i].laid(place.slot_of(), width_for(labels, heads[i]))
}

/// `heads` are node `node`'s: one for each place its record names, in order, each written there
/// and laid out for its label's width, no two of one key.
pub(crate) open spec fn tidy<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>) -> bool {
    &&& 0 <= node < store.nodes()
    &&& store.record_bytes(node).len() == NODE_RECORD
    &&& list_ok(store, store.record_bytes(node))
    &&& heads.len() == places(store, node).len()
    &&& forall|i: int| 0 <= i < heads.len() ==> #[trigger] entry_ok(store, labels, node, heads, i)
    &&& forall|i: int, j: int| 0 <= i < j < heads.len() ==> #[trigger] heads[i].spec_key() != #[trigger] heads[j].spec_key()
}

/// The parts of [`tidy`] give it.
pub(crate) proof fn lemma_tidy<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>)
    requires
        0 <= node < store.nodes(),
        store.record_bytes(node).len() == NODE_RECORD,
        list_ok(store, store.record_bytes(node)),
        heads.len() == places(store, node).len(),
        forall|i: int| 0 <= i < heads.len() ==> #[trigger] entry_ok(store, labels, node, heads, i),
        forall|i: int, j: int| 0 <= i < j < heads.len() ==> #[trigger] heads[i].spec_key() != #[trigger] heads[j].spec_key(),
    ensures
        tidy(store, labels, node, heads),
{
}

/// What node `node`'s `heads` hold, in order.
pub(crate) open spec fn contents<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>) -> Seq<Held> {
    Seq::new(heads.len(), |i: int| heads[i].held(places(store, node)[i].slot_of(), width_for(labels, heads[i])))
}

/// The bytes the graph owned `before` are as they were `after`, but for the list a record's
/// `bytes` name.
pub(crate) open spec fn kept_apart(after: Map<nat, u8>, before: Map<nat, u8>, bytes: Seq<u8>) -> bool {
    forall|a: nat| #[trigger] before.contains_key(a) && !in_list(bytes, a as int)
        ==> after.contains_key(a) && after[a] == before[a]
}

/// Every byte of the list a record's bytes `after` name is one of the list `before` named, or one
/// the graph did not own: a new list is a new extent.
pub(crate) open spec fn fresh_list(after: Seq<u8>, before: Seq<u8>, owned: Map<nat, u8>) -> bool {
    forall|a: int| #[trigger] in_list(after, a) ==> in_list(before, a) || !owned.contains_key(a as nat)
}

/// `head` is an empty bucket's: it fits and is laid out in any slot, and holds nothing.
pub(crate) open spec fn blank(head: Head) -> bool {
    head.blank()
}

/// `moved` are node `node`'s `heads` laid out for `slot`: of the same keys, fitting and laid out
/// there, holding the same.
pub(crate) open spec fn moves<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, moved: Seq<Head>, slot: Slot) -> bool {
    &&& moved.len() == heads.len()
    &&& forall|i: int| 0 <= i < moved.len() ==> {
        &&& #[trigger] moved[i].spec_key() == heads[i].spec_key()
        &&& moved[i].fits(slot)
        &&& moved[i].laid(slot, width_for(labels, moved[i]))
        &&& moved[i].held(slot, width_for(labels, moved[i])) == heads[i].held(places(store, node)[i].slot_of(), width_for(labels, heads[i]))
    }
}

/// The heads of a pair: the first, then the second if there is one.
pub(crate) open spec fn listed(pair: (Head, Option<Head>)) -> Seq<Head> {
    match pair.1 {
        Some(h) => seq![pair.0, h],
        None => seq![pair.0],
    }
}

/// The `len` bytes at `at` that `before` owned are as they were in `after`, when every address
/// there is.
pub(crate) proof fn lemma_kept(after: Map<nat, u8>, before: Map<nat, u8>, at: nat, len: nat)
    requires
        forall|a: nat| at <= a < at + len ==> #[trigger] before.contains_key(a) && after[a] == before[a],
    ensures
        bytes_of(after, at, len) == bytes_of(before, at, len),
{
    assert forall|i: int| 0 <= i < len implies #[trigger] bytes_of(after, at, len)[i] == bytes_of(before, at, len)[i] by {
        assert(before.contains_key((at + i) as nat));
    }
    assert(bytes_of(after, at, len) =~= bytes_of(before, at, len));
}

/// A node's heads, `moved` to full slots, then `fresh`, written to a new list at `base` of an
/// extent of `class`, are the node's heads with `fresh` after them.
pub(crate) proof fn lemma_listed<M>(before: &Store<M>, now: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, moved: (Head, Option<Head>), fresh: Head, list: (u64, int))
    requires
        tidy(before, labels, node, heads),
        moves(before, labels, node, heads, listed(moved), Slot::Full),
        blank(fresh),
        lacks(heads, fresh.spec_key()),
        now.nodes() == before.nodes(),
        now.record_bytes(node).len() == NODE_RECORD,
        shape_of(now.record_bytes(node)) == LIST,
        len_of(now.record_bytes(node)) == heads.len() + 1,
        now.record_bytes(node)[2] as int == list.1,
        base_of(now.record_bytes(node)) == list.0,
        list.1 <= SLAB_CLASSES,
        STRIDE * (heads.len() + 1) <= size_of(list.1),
        now.owns(list.0 as int, size_of(list.1) as int),
        list.1 == SLAB_CLASSES ==> list.0 % PAGE == 0,
        list.0 % 16 == 0,
        list.0 + STRIDE * 3 <= u64::MAX,
        forall|i: int| 0 <= i < listed(moved).len() ==> #[trigger] listed(moved)[i].written(Slot::Full,
            bytes_of(now.owned(), (list.0 + STRIDE * i) as nat, FULL as nat)),
        fresh.written(Slot::Full, bytes_of(now.owned(), (list.0 + STRIDE * heads.len()) as nat, FULL as nat)),
    ensures
        tidy(now, labels, node, listed(moved).push(fresh)),
        contents(now, labels, node, listed(moved).push(fresh)) == contents(before, labels, node, heads).push(Held::empty(fresh.spec_key())),
{
    let later = listed(moved).push(fresh);
    let (base, len) = (list.0, heads.len() as int);
    assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(now, labels, node, later, i) by {
        assert(places(now, node)[i] == entry_at(base as int, i));
        assert(base + STRIDE * i <= base + STRIDE * 3);
        assert(bytes_at(now, node, places(now, node)[i]) == bytes_of(now.owned(), (base + STRIDE * i) as nat, FULL as nat));
        if i < len {
            assert(later[i] == listed(moved)[i]);
            assert(listed(moved)[i].spec_key() == heads[i].spec_key());
            assert(listed(moved)[i].written(Slot::Full, bytes_of(now.owned(), (base + STRIDE * i) as nat, FULL as nat)));
        } else {
            fresh.lemma_blank(Slot::Full, width_for(labels, fresh));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < later.len() implies #[trigger] later[i].spec_key() != #[trigger] later[j].spec_key() by {
        assert(listed(moved)[i].spec_key() == heads[i].spec_key());
        if j < len {
            assert(listed(moved)[j].spec_key() == heads[j].spec_key());
        }
    }
    lemma_tidy(now, labels, node, later);
    assert(contents(now, labels, node, later) =~= contents(before, labels, node, heads).push(Held::empty(fresh.spec_key()))) by {
        assert forall|i: int| 0 <= i < later.len() implies #[trigger] contents(now, labels, node, later)[i]
            == contents(before, labels, node, heads).push(Held::empty(fresh.spec_key()))[i] by {
            if i < len {
                assert(later[i] == listed(moved)[i]);
            } else {
                fresh.lemma_blank(Slot::Full, width_for(labels, fresh));
            }
        }
    }
}

/// A node's list with `fresh` appended, at `base` of an extent of `class`, holds the node's heads
/// and then `fresh`.
pub(crate) proof fn lemma_appended<M>(before: &Store<M>, after: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, fresh: Head, list: (u64, int))
    requires
        tidy(before, labels, node, heads),
        shape_of(before.record_bytes(node)) == LIST,
        heads.len() < MOST,
        blank(fresh),
        lacks(heads, fresh.spec_key()),
        after.nodes() == before.nodes(),
        after.spec_record_at(node) == before.spec_record_at(node),
        after.record_bytes(node).len() == NODE_RECORD,
        shape_of(after.record_bytes(node)) == LIST,
        len_of(after.record_bytes(node)) == heads.len() + 1,
        after.record_bytes(node)[2] as int == list.1,
        base_of(after.record_bytes(node)) == list.0,
        list.1 <= SLAB_CLASSES,
        STRIDE * (heads.len() + 1) <= size_of(list.1),
        after.owns(list.0 as int, size_of(list.1) as int),
        list.1 == SLAB_CLASSES ==> list.0 % PAGE == 0,
        list.0 % 16 == 0,
        list.0 + size_of(list.1) <= u64::MAX,
        forall|i: int| 0 <= i < heads.len() ==> bytes_at(before, node, places(before, node)[i])
            == #[trigger] bytes_of(after.owned(), (list.0 + STRIDE * i) as nat, FULL as nat),
        fresh.written(Slot::Full, bytes_of(after.owned(), (list.0 + STRIDE * heads.len()) as nat, FULL as nat)),
    ensures
        tidy(after, labels, node, heads.push(fresh)),
        contents(after, labels, node, heads.push(fresh)) == contents(before, labels, node, heads).push(Held::empty(fresh.spec_key())),
        places(after, node).last() == (Place::Listed { at: (list.0 + STRIDE * heads.len()) as u64 }),
{
    let later = heads.push(fresh);
    let n = heads.len() as int;
    let w = width_for(labels, fresh);
    fresh.lemma_blank(Slot::Full, w);
    assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(after, labels, node, later, i) by {
        assert(places(after, node)[i] == entry_at(list.0 as int, i));
        if i < n {
            assert(later[i] == heads[i]);
            assert(places(before, node)[i] == entry_at(base_of(before.record_bytes(node)), i));
            assert(entry_ok(before, labels, node, heads, i));
            assert(bytes_of(after.owned(), (list.0 + STRIDE * i) as nat, FULL as nat) == bytes_at(before, node, places(before, node)[i]));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < later.len() implies #[trigger] later[i].spec_key() != #[trigger] later[j].spec_key() by {
        assert(later[i] == heads[i]);
        if j < n {
            assert(later[j] == heads[j]);
        } else {
            assert(heads[i].spec_key() != fresh.spec_key());
        }
    }
    lemma_tidy(after, labels, node, later);
    assert(contents(after, labels, node, later) =~= contents(before, labels, node, heads).push(Held::empty(fresh.spec_key()))) by {
        assert forall|i: int| 0 <= i < later.len() implies #[trigger] contents(after, labels, node, later)[i]
            == contents(before, labels, node, heads).push(Held::empty(fresh.spec_key()))[i] by {
            if i < n {
                assert(later[i] == heads[i]);
                assert(places(before, node)[i] == entry_at(base_of(before.record_bytes(node)), i));
            }
        }
    }
}

/// A node's head `i` rewritten at its place by `b`, of the same key, fitting there and laid out
/// for its label's width: the node stays tidy with only that head changed.
pub(crate) proof fn lemma_saved<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int, b: Bucket)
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
            let base = base_of(rb);
            assert(places(after, node) =~= named);
            assert(at == base + STRIDE * i);
            assert forall|j: int| 0 <= j < later.len() implies #[trigger] entry_ok(after, labels, node, later, j) by {
                assert(entry_ok(before, labels, node, heads, j));
                assert(named[j] == entry_at(base, j));
                assert(base + STRIDE * j + FULL <= base + STRIDE * len_of(rb));
                assert(bytes.len() == FULL);
                assert(owned(before.owned(), base + STRIDE * j, FULL as int));
                let p = (base + STRIDE * j) as nat;
                assert(bytes_at(after, node, named[j]) == bytes_of(after.owned(), p, FULL as nat));
                if j == i {
                    lemma_inside(before.owned(), at as int, bytes, 0, FULL as int);
                    assert(bytes_of(after.owned(), p, FULL as nat) == bytes);
                } else {
                    lemma_outside(before.owned(), at as int, bytes, base + STRIDE * j, FULL as int);
                    assert(bytes_of(after.owned(), p, FULL as nat) == bytes_at(before, node, named[j]));
                    assert(later[j] == heads[j]);
                }
            }
        },
    }
    assert forall|j: int, k: int| 0 <= j < k < later.len() implies #[trigger] later[j].spec_key() != #[trigger] later[k].spec_key() by {
        assert(heads[j].spec_key() != heads[k].spec_key());
    }
    lemma_tidy(after, labels, node, later);
    assert(contents(after, labels, node, later) =~= contents(before, labels, node, heads).update(
        i,
        b.head_of().held(b.place_of().slot_of(), width_for(labels, b.head_of())),
    ));
}

/// `key` is none of `heads`' keys.
pub(crate) open spec fn lacks(heads: Seq<Head>, key: Key) -> bool {
    forall|i: int| 0 <= i < heads.len() ==> #[trigger] heads[i].spec_key() != key
}

/// The store `after` node `node`, with `heads`, made the bucket `b`: only the node's record and
/// list changed, and its heads hold what they held, then `b`'s, which is empty.
pub(crate) open spec fn made<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, b: Bucket) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.spare() + 1 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.record_bytes(node), before.record_bytes(node), before.owned())
    &&& exists|later: Seq<Head>| {
        &&& #[trigger] tidy(after, labels, node, later)
        &&& contents(after, labels, node, later) == contents(before, labels, node, heads).push(Held::empty(b.head_of().spec_key()))
        &&& later.last() == b.head_of()
        &&& places(after, node).last() == b.place_of()
    }
}

/// Entry `i` of the list a tidy record's bytes `rb` name is the graph's.
proof fn lemma_entry_owned<M>(store: &Store<M>, rb: Seq<u8>, i: int)
    requires
        shape_of(rb) == LIST,
        list_ok(store, rb),
        0 <= i < len_of(rb),
    ensures
        store.owns(base_of(rb) + STRIDE * i, FULL as int),
        base_of(rb) + STRIDE * i + FULL <= base_of(rb) + size_of(rb[2] as int),
{
    assert(STRIDE * i + FULL <= STRIDE * len_of(rb)) by (nonlinear_arith)
        requires 0 <= i < len_of(rb), STRIDE == 24, FULL == 23;
}

/// What a tidy node's place `i` is: a slot of its record past the shape byte, in a record that
/// names no list, or an entry of its list, of bytes the graph owns.
pub(crate) proof fn lemma_place<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int)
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
            ==> in_list(store.record_bytes(node), x) && store.owned().contains_key(x as nat),
{
    let rb = store.record_bytes(node);
    if shape_of(rb) == LIST {
        lemma_entry_owned(store, rb, i);
        assert(STRIDE * i <= STRIDE * len_of(rb)) by (nonlinear_arith)
            requires 0 <= i < len_of(rb), STRIDE == 24;
        assert forall|x: int| #[trigger] in_place(places(store, node)[i], x)
            implies in_list(rb, x) && store.owned().contains_key(x as nat) by {
            assert(store.owned().dom().contains(x as nat));
        }
    }
}

/// Two places of a tidy node share no byte: two slots of its record, or two entries of its list.
pub(crate) proof fn lemma_places_apart<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int, j: int)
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
    if shape_of(rb) == LIST {
        assert(STRIDE * i < STRIDE * len_of(rb) && STRIDE * j < STRIDE * len_of(rb)) by (nonlinear_arith)
            requires 0 <= i < len_of(rb), 0 <= j < len_of(rb), STRIDE == 24;
        assert(STRIDE * i + STRIDE <= STRIDE * j || STRIDE * j + STRIDE <= STRIDE * i) by (nonlinear_arith)
            requires 0 <= i, 0 <= j, i != j, STRIDE == 24;
    }
}

/// A record changed only past its shape byte, in one that names no list, names the same places
/// and still no list.
pub(crate) proof fn lemma_places_kept<M>(after: &Store<M>, before: &Store<M>, node: int)
    requires
        after.spec_record_at(node) == before.spec_record_at(node),
        after.record_bytes(node).len() == before.record_bytes(node).len(),
        before.record_bytes(node).len() >= 1,
        after.record_bytes(node)[0] == before.record_bytes(node)[0],
        shape_of(before.record_bytes(node)) != LIST,
    ensures
        places(after, node) == places(before, node),
        forall|x: int| !#[trigger] in_list(after.record_bytes(node), x) && !in_list(before.record_bytes(node), x),
{
}

/// Whether records `a` and `b` agree in their first [`RECORD`] bytes, where the heads and the
/// list are, and are as long.
pub(crate) open spec fn same_front(a: Seq<u8>, b: Seq<u8>) -> bool {
    &&& a.len() == b.len()
    &&& forall|k: int| 0 <= k < RECORD ==> #[trigger] a[k] == b[k]
}

/// Records that agree in their first [`RECORD`] bytes name the same places and list, and hold
/// the same bytes at each place.
pub(crate) proof fn lemma_same_front(a: Seq<u8>, b: Seq<u8>, at: u64)
    requires
        a.len() == NODE_RECORD,
        same_front(a, b),
    ensures
        places_of(a, at) == places_of(b, at),
        shape_of(a) == shape_of(b),
        len_of(a) == len_of(b),
        base_of(a) == base_of(b),
        a[2] == b[2],
        forall|x: int| #[trigger] in_list(a, x) == in_list(b, x),
        forall|from: int, to: int| 0 <= from <= to <= RECORD ==> #[trigger] a.subrange(from, to) == b.subrange(from, to),
{
    assert(a[0] == b[0] && a[1] == b[1] && a[2] == b[2]);
    assert(window(a, 8, 8) =~= window(b, 8, 8));
    assert forall|from: int, to: int| 0 <= from <= to <= RECORD implies #[trigger] a.subrange(from, to) == b.subrange(from, to) by {
        assert(a.subrange(from, to) =~= b.subrange(from, to));
    }
}

impl Record {
    /// The node whose record it is.
    pub(crate) closed spec fn node_of(&self) -> int {
        self.node@
    }

    /// Read from the store: node `node_of()`'s record, at its offset.
    pub(crate) closed spec fn read_from<M>(&self, store: &Store<M>) -> bool {
        &&& 0 <= self.node@ < store.nodes()
        &&& self.node@ <= u32::MAX
        &&& store.record_bytes(self.node@).len() == NODE_RECORD
        &&& self.at == store.spec_record_at(self.node@)
        &&& self.bytes@ == store.record_bytes(self.node@).subrange(0, FRONT as int)
    }

    /// The node's mark, as read.
    pub(crate) closed spec fn mark_spec(&self) -> u8 {
        self.bytes@[MARK as int]
    }

    /// Read from the store, the mark is the node's.
    pub(crate) proof fn lemma_mark<M>(&self, store: &Store<M>)
        requires
            self.read_from(store),
        ensures
            self.mark_spec() == store.record_bytes(self.node_of())[MARK as int],
    {
    }

    /// A list the record names is the graph's, and its offsets fit a `u64`.
    pub(crate) closed spec fn lists_owned<M>(&self, store: &Store<M>) -> bool {
        shape_of(self.bytes@) == LIST ==> {
            &&& store.owns(base_of(self.bytes@), STRIDE * len_of(self.bytes@))
            &&& base_of(self.bytes@) + STRIDE * len_of(self.bytes@) <= u64::MAX
        }
    }

    /// How many heads the record names.
    pub(crate) closed spec fn count(&self) -> int {
        places_of(self.bytes@, self.at).len() as int
    }

    /// Read from a store that keeps its node's record where it was, it is read from that too.
    pub(crate) proof fn lemma_read_kept<M>(&self, after: &Store<M>, before: &Store<M>)
        requires
            self.read_from(before),
            after.nodes() == before.nodes(),
            after.spec_record_at(self.node_of()) == before.spec_record_at(self.node_of()),
            after.record_bytes(self.node_of()) == before.record_bytes(self.node_of()),
        ensures
            self.read_from(after),
    {
    }

    /// The record read is a node's.
    pub(crate) proof fn lemma_node<M>(&self, store: &Store<M>)
        requires
            self.read_from(store),
        ensures
            0 <= self.node_of() < store.nodes(),
            self.node_of() <= u32::MAX,
    {
    }

    /// Read from the store, the record names as many heads as its node's record does.
    pub(crate) proof fn lemma_count<M>(&self, store: &Store<M>)
        requires
            self.read_from(store),
        ensures
            self.count() == places(store, self.node_of()).len(),
    {
        let rb = store.record_bytes(self.node@);
        assert(self.bytes@[0] == rb[0] && self.bytes@[1] == rb[1]);
    }

    /// Head `i` of a tidy node, in `slot` at byte `from` of its record, is held there, and is the
    /// only head held there.
    pub(crate) proof fn lemma_found<M>(&self, store: &Store<M>, labels: &Labels, heads: Seq<Head>, i: int, from: u8, slot: Slot)
        requires
            self.read_from(store),
            tidy(store, labels, self.node_of(), heads),
            0 <= i < heads.len(),
            places(store, self.node_of())[i] == self.place_spec(from, slot),
            from + slot.size() <= RECORD,
        ensures
            Bucket::of(self.place_spec(from, slot), heads[i]).place_of() == self.place_spec(from, slot),
            held(store, self.node_of(), Bucket::of(self.place_spec(from, slot), heads[i])),
            heads[i].laid(slot, width_for(labels, heads[i])),
            forall|b: Bucket| b.place_of() == self.place_spec(from, slot) && #[trigger] held(store, self.node_of(), b)
                ==> b.head_of() == heads[i],
    {
        let place = self.place_spec(from, slot);
        let node = self.node_of();
        assert(place == (Place::Record { from, slot, at: self.at }));
        Bucket::lemma_of(place, heads[i]);
        let bytes = bytes_at(store, node, place);
        assert(entry_ok(store, labels, node, heads, i));
        assert(bytes == store.record_bytes(node).subrange(from as int, from + slot.size()));
        assert(held(store, node, Bucket::of(place, heads[i])));
        assert forall|b: Bucket| b.place_of() == place && #[trigger] held(store, node, b)
            implies b.head_of() == heads[i] by {
            assert(b.head_of().fits(slot));
            Head::lemma_unique(b.head_of(), heads[i], slot, bytes);
        }
    }

    /// The heads of a tidy node are the buckets its record names and holds: each is named and
    /// held at its place, and any bucket named and held is one of them.
    pub(crate) proof fn lemma_heads<M>(&self, store: &Store<M>, labels: &Labels, heads: Seq<Head>)
        requires
            self.read_from(store),
            tidy(store, labels, self.node_of(), heads),
        ensures
            self.lists_owned(store),
            forall|i: int| 0 <= i < heads.len() ==> {
                &&& self.names(#[trigger] places(store, self.node_of())[i])
                &&& held(store, self.node_of(), Bucket::of(places(store, self.node_of())[i], heads[i]))
            },
            forall|b: Bucket| self.names(b.place_of()) && #[trigger] held(store, self.node_of(), b)
                ==> exists|i: int| 0 <= i < heads.len() && places(store, self.node_of())[i] == b.place_of()
                    && heads[i] == b.head_of(),
    {
        let node = self.node@;
        let rb = store.record_bytes(node);
        let ps = places(store, node);
        assert(self.bytes@[0] == rb[0] && self.bytes@[1] == rb[1] && self.bytes@[2] == rb[2]);
        assert(window(self.bytes@, 8, 8) == window(rb, 8, 8));
        assert(shape_of(self.bytes@) == shape_of(rb));
        if shape_of(rb) == LIST {
            assert(STRIDE * len_of(rb) <= size_of(rb[2] as int));
        }
        assert forall|i: int| 0 <= i < heads.len() implies {
            &&& self.names(#[trigger] places(store, self.node_of())[i])
            &&& held(store, self.node_of(), Bucket::of(places(store, self.node_of())[i], heads[i]))
        } by {
            assert(entry_ok(store, labels, node, heads, i));
            Bucket::lemma_of(ps[i], heads[i]);
            if shape_of(rb) == LIST {
                assert(ps[i] == entry_at(base_of(rb), i));
                lemma_entry_owned(store, rb, i);
            }
        }
        assert forall|b: Bucket| self.names(b.place_of()) && #[trigger] held(store, node, b)
            implies exists|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of() by {
            let place = b.place_of();
            let i = if shape_of(rb) == LIST {
                choose|i: int| 0 <= i < len_of(rb) && place == #[trigger] entry_at(base_of(rb), i)
            } else if shape_of(rb) == TWO && place == (Place::Record { from: 12, slot: Slot::Compact, at: self.at }) {
                1
            } else {
                0
            };
            assert(ps[i] == place);
            assert(entry_ok(store, labels, node, heads, i));
            let slot = place.slot_of();
            assert(b.head_of().fits(slot));
            Head::lemma_unique(b.head_of(), heads[i], slot, bytes_at(store, node, place));
        }
    }

    /// Where a head with `slot`'s room from byte `from` of the record is.
    pub(crate) closed spec fn place_spec(&self, from: u8, slot: Slot) -> Place {
        Place::Record { from, slot, at: self.at }
    }

    /// Whether the record names `place` as one of its heads'.
    pub(crate) closed spec fn names(&self, place: Place) -> bool {
        let bytes = self.bytes@;
        match shape_of(bytes) {
            ONE => place == Place::Record { from: 1, slot: Slot::Full, at: self.at },
            TWO => place == Place::Record { from: 1, slot: Slot::Compact, at: self.at }
                || place == Place::Record { from: 12, slot: Slot::Compact, at: self.at },
            LIST => exists|i: int| 0 <= i < len_of(bytes) && place == #[trigger] entry_at(base_of(bytes), i),
            _ => false,
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Node `node`'s record, if there is such a node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
        ensures
            r matches Some(record) ==> record.read_from(store) && record.node_of() == node && node < store.nodes(),
            r is None ==> node >= store.nodes(),
    ))]
    pub(crate) fn read<M: Memory>(store: &Store<M>, node: u32) -> Option<Self> {
        let id = u64::from(node);
        if id >= store.node_count() {
            return None;
        }
        let at = store.record_at(id);
        let mut bytes = [0; FRONT];
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(id));
        store.read_record(at, 0, &mut bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_record_len(id as int);
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {node: Ghost(id as int)}
        let record = Self {
            at,
            bytes,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            node: erased!(Ghost),
        };
        Some(record)
    }

    /// The bucket of `key`, if the node has one: a head of `key` held where the record names it,
    /// or none such.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    pub(crate) fn find<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        match self.shape() {
            ONE => self.head(store, Slot::Full, 1, key),
            TWO => match self.head(store, Slot::Compact, 1, key) {
                Some(b) => Some(b),
                None => self.head(store, Slot::Compact, 12, key),
            },
            LIST => self.listed(store, key),
            _ => None,
        }
    }

    /// How many heads the record names.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == self.count(),
    ))]
    pub(crate) fn len(&self) -> u8 {
        match self.shape() {
            ONE => 1,
            TWO => 2,
            LIST => self.list().0,
            _ => 0,
        }
    }

    /// The bucket at the record's place `i`, if a head is held there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            i < self.count(),
        ensures
            r matches Some(b) ==> b.place_of() == places(store, self.node_of())[i as int]
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure"
    )]
    pub(crate) fn nth<M: Memory>(&self, store: &Store<M>, i: u8) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = store.record_bytes(self.node@);
            assert(self.bytes@[0] == rb[0] && self.bytes@[1] == rb[1]);
            assert(window(self.bytes@, 8, 8) == window(rb, 8, 8));
            assert(places(store, self.node@) == places_of(self.bytes@, self.at));
        }
        match self.shape() {
            ONE => self.any_head(store, Slot::Full, 1),
            TWO => {
                if i == 0 {
                    self.any_head(store, Slot::Compact, 1)
                } else {
                    self.any_head(store, Slot::Compact, 12)
                }
            }
            _ => {
                let (_, _, base) = self.list();
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(STRIDE * i + FULL <= STRIDE * len_of(self.bytes@)) by (nonlinear_arith)
                        requires i < len_of(self.bytes@), STRIDE == 24, FULL == 23;
                }
                let at = base + u64::from(i) * STRIDE;
                let mut bytes = [0; FULL];
                store.read(at, &mut bytes);
                match Head::decode(Slot::Full, &bytes) {
                    Some(h) => Some(Bucket::new(Place::Listed { at }, h)),
                    None => None,
                }
            }
        }
    }

    /// The bucket in `slot` at byte `from` of the record, if a head is written there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.read_from(store),
            from + slot.size() <= RECORD,
        ensures
            r matches Some(b) ==> b.place_of() == self.place_spec(from, slot) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == self.place_spec(from, slot)
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the store is for the proofs")
    )]
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure"
    )]
    fn any_head<M: Memory>(&self, store: &Store<M>, slot: Slot, from: u8) -> Option<Bucket> {
        let bytes = le::slice(&self.bytes, usize::from(from), slot.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= store.record_bytes(self.node@).subrange(from as int, from + slot.size()));
        }
        match Head::decode(slot, bytes) {
            Some(h) => Some(Bucket::new(self.place(from, slot), h)),
            None => None,
        }
    }

    /// The bucket of `key` in `slot` at byte `from` of the record, if its head is there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.read_from(store),
            from + slot.size() <= RECORD,
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && b.place_of() == self.place_spec(from, slot)
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == self.place_spec(from, slot)
                && held(store, self.node_of(), b) ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    fn head<M: Memory>(&self, store: &Store<M>, slot: Slot, from: u8, key: Key) -> Option<Bucket> {
        let bytes = le::slice(&self.bytes, usize::from(from), slot.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= store.record_bytes(self.node@).subrange(from as int, from + slot.size()));
            assert forall|b: Bucket| b.place_of() == self.place_spec(from, slot)
                && held(store, self.node_of(), b) implies names_of(bytes@, key) == (#[trigger] b.head_of().spec_key() == key) by {
                b.head_of().lemma_names(slot, bytes@, key);
            }
        }
        if !Head::names(bytes, key) {
            return None;
        }
        let found = self.any_head(store, slot, from);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Some(b) = found {
                b.head_of().lemma_names(slot, bytes@, key);
            }
        }
        found
    }

    /// The bucket of `key` in the record's list, if its head is there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            shape_of(self.bytes@) == LIST,
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    #[expect(clippy::collapsible_if, reason = "Verus has no let chains")]
    fn listed<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        let (len, _, base) = self.list();
        let mut i: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf(),
                self.read_from(store),
                self.lists_owned(store),
                shape_of(self.bytes@) == LIST,
                len as int == len_of(self.bytes@),
                base as int == base_of(self.bytes@),
                i <= len,
                forall|k: int, b: Bucket| 0 <= k < i && b.place_of() == #[trigger] entry_at(base as int, k)
                    && #[trigger] held(store, self.node_of(), b) ==> b.head_of().spec_key() != key,
            decreases len - i,
        ))]
        while i < len {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(STRIDE * i + FULL <= STRIDE * len);
            }
            let at = base + u64::from(i) * STRIDE;
            let mut bytes = [0; FULL];
            store.read(at, &mut bytes);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|b: Bucket| b.place_of() == (Place::Listed { at })
                    && held(store, self.node_of(), b) implies names_of(bytes@, key) == (#[trigger] b.head_of().spec_key() == key) by {
                    b.head_of().lemma_names(Slot::Full, bytes@, key);
                }
            }
            if Head::names(&bytes, key) {
                if let Some(h) = Head::decode(Slot::Full, &bytes) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        h.lemma_names(Slot::Full, bytes@, key);
                        assert(Place::Listed { at } == entry_at(base as int, i as int));
                        assert(self.names(Place::Listed { at }));
                    }
                    return Some(Bucket::new(Place::Listed { at }, h));
                }
            }
            i += 1;
        }
        None
    }

    /// Where a head with `slot`'s room from byte `from` of the record is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.place_spec(from, slot),
    ))]
    const fn place(&self, from: u8, slot: Slot) -> Place {
        Place::Record {
            from,
            slot,
            at: self.at,
        }
    }

    /// The node's mark.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.mark_spec(),
    ))]
    pub(crate) const fn mark(&self) -> u8 {
        self.bytes[MARK]
    }

    /// The record's shape.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == shape_of(self.bytes@),
    ))]
    const fn shape(&self) -> u8 {
        self.bytes[0] & 3
    }

    /// A list's length, class and offset.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.0 as int == len_of(self.bytes@),
            r.1 == self.bytes@[2],
            r.2 as int == base_of(self.bytes@),
    ))]
    fn list(&self) -> (u8, u8, u64) {
        (self.bytes[1], self.bytes[2], le::u64_at(&self.bytes, 8))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Whether the node can take buckets of `missing` keys more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            missing <= 2,
        ensures
            r == (self.count() + missing <= MOST),
    ))]
    pub(crate) fn has_room_for(&self, missing: usize) -> bool {
        let held = match self.shape() {
            ONE => 1,
            TWO => 2,
            LIST => usize::from(self.list().0),
            _ => 0,
        };
        held + missing <= usize::from(MOST)
    }

    /// Makes an empty bucket of `key`, which the node lacks. The caller made sure the node has
    /// room ([`Self::has_room_for`]) and the store can take a page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            heads.len() < MOST,
            lacks(heads, key),
        ensures
            r matches Some(b) && b.head_of().spec_key() == key
                && made(final(store), old(store), labels, self.node_of(), heads, b),
    ))]
    pub(crate) fn make<M: Memory>(
        mut self,
        store: &mut Store<M>,
        labels: &Labels,
        key: Key,
    ) -> Option<Bucket> {
        let fresh = Head::empty(key);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.bytes@[0] == store.record_bytes(self.node@)[0]);
            assert(self.bytes@[1] == store.record_bytes(self.node@)[1]);
            assert(self.bytes@[2] == store.record_bytes(self.node@)[2]);
            assert(window(self.bytes@, 8, 8) == window(store.record_bytes(self.node@), 8, 8));
        }
        match self.shape() {
            EMPTY => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                let made = self.start(store, labels, fresh);
                Some(made)
            }
            ONE => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_found(store, labels, heads, 0, 1, Slot::Full);
                }
                let one = self.any_head(store, Slot::Full, 1)?;
                let width = labels.width(one.key().label());
                if one.compacts(width) {
                    let moved = one.moved_to(Slot::Compact, width);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(seq![moved][0] == moved);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(heads));
                    let made = self.pair(store, labels, moved, fresh);
                    Some(made)
                } else {
                    let moved = (one.moved_to(Slot::Full, width), None);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(listed(moved)[0] == moved.0);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(heads));
                    self.to_list(store, labels, moved, fresh)
                }
            }
            TWO => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_found(store, labels, heads, 0, 1, Slot::Compact);
                    self.lemma_found(store, labels, heads, 1, 12, Slot::Compact);
                }
                let a = self.any_head(store, Slot::Compact, 1)?;
                let b = self.any_head(store, Slot::Compact, 12)?;
                let (wa, wb) = (labels.width(a.key().label()), labels.width(b.key().label()));
                #[cfg(verus_keep_ghost)]
                proof! {
                    a.head_of().lemma_widens(wa);
                    b.head_of().lemma_widens(wb);
                }
                let (ma, mb) = (a.moved_to(Slot::Full, wa), b.moved_to(Slot::Full, wb));
                let moved = (ma, Some(mb));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(listed(moved)[0] == ma && listed(moved)[1] == mb);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.to_list(store, labels, moved, fresh)
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let b = self.bytes@[0];
                    assert(b & 3 <= 3) by (bit_vector);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.push(store, labels, fresh)
            }
        }
    }

    /// Moves the node's heads, `moved` to full slots, to a new list, with `fresh` after them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == ONE || shape_of(self.bytes@) == TWO,
            moves(old(store), labels, self.node_of(), heads, listed(moved), Slot::Full),
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r matches Some(b) && b.head_of() == fresh && made(final(store), old(store), labels, self.node_of(), heads, b),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn to_list<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        moved: (Head, Option<Head>),
        fresh: Head,
    ) -> Option<Bucket> {
        let class = Class::fitting(STRIDE * 4)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            let ghost size = size_of(class.id());
            class.lemma_valid();
        }
        let base = store.take(class);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            store.lemma_bounded(base as int, size as int);
            let ghost taken = *store;
        }
        let len = lay(store, base, moved, fresh);
        let at = base + u64::from(len) * STRIDE;
        let mut bytes = [0; RECORD];
        bytes[0] = LIST;
        bytes[1] = len + 1;
        bytes[2] = class.index();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost named = bytes@;
        }
        le::put_u64(&mut bytes, 8, base);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost laid = *store;
            assert(bytes@[0] == named[0] && bytes@[1] == named[1] && bytes@[2] == named[2]);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        let place = Place::Listed { at };
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = *store;
            let later = listed(moved).push(fresh);
            let rb = before.record_bytes(node);
            let after = now.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(shape_of(after) == LIST) by {
                assert(after[0] == bytes@[0]);
                assert(LIST & 3 == LIST) by (bit_vector);
            }
            assert(len_of(after) == len + 1) by {
                assert(after[1] == bytes@[1]);
            }
            assert(after[2] as int == class.id()) by {
                assert(after[2] == bytes@[2]);
            }
            assert(base_of(after) == base) by {
                le::lemma_u64();
                assert(window(after, 8, 8) =~= u64_bytes(base));
            }
            assert(heads.len() == len);
            assert(now.owned() == laid.owned());
            assert(now.owns(base as int, size as int)) by {
                assert forall|a: nat| base <= a < base + size implies #[trigger] now.owned().dom().contains(a) by {
                    assert(taken.owned().dom().contains(a));
                }
            }
            lemma_listed(&before, &now, labels, node, heads, moved, fresh, (base, class.id()));
            assert(kept_apart(now.owned(), before.owned(), rb)) by {
                assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(rb, a as int)
                    implies now.owned().contains_key(a) && now.owned()[a] == before.owned()[a] by {
                    assert(taken.owned().contains_key(a));
                }
            }
            assert(fresh_list(after, rb, before.owned()));
        }
        Some(Bucket::new(place, fresh))
    }

    /// Appends `fresh` to the list, moving it to a larger extent when it is full.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            old(self).read_from(old(store)),
            tidy(old(store), labels, old(self).node_of(), heads),
            shape_of(old(self).bytes@) == LIST,
            heads.len() < MOST,
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r matches Some(b) && b.head_of() == fresh && made(final(store), old(store), labels, old(self).node_of(), heads, b),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn push<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        labels: &Labels,
        fresh: Head,
    ) -> Option<Bucket> {
        let (len, class, base) = self.list();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.bytes@[2] == store.record_bytes(self.node@)[2]);
        }
        let class = Class::of(class)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            let ghost rb = before.record_bytes(node);
            let ghost old_base = base;
            assert(self.bytes@[0] == rb[0] && self.bytes@[1] == rb[1]);
            assert(self.bytes@[MARK as int] == rb[MARK as int]);
            assert(window(self.bytes@, 8, 8) == window(rb, 8, 8));
            store.lemma_bounded(base as int, size_of(class.id()) as int);
            let ghost moved = false;
        }
        let (mut base, mut class) = (base, class);
        if u64::from(len) * STRIDE + STRIDE > class.bytes() {
            let (to, larger) = relocate(store, (base, class), len)?;
            base = to;
            class = larger;
            le::put_u64(&mut self.bytes, 8, base);
            self.bytes[2] = class.index();
            #[cfg(verus_keep_ghost)]
            proof! {
                moved = true;
                assert(forall|a: nat| to <= a < to + size_of(larger.id()) ==> !#[trigger] before.owned().contains_key(a));
                le::lemma_u64();
                assert(window(self.bytes@, 8, 8) =~= u64_bytes(base));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost relocated = *store;
            let ghost n = STRIDE * len;
            let ghost placed = self.bytes@;
            assert(bytes_of(relocated.owned(), base as nat, n as nat) == bytes_of(before.owned(), old_base as nat, n as nat));
            assert(base_of(placed) == base);
        }
        let at = base + u64::from(len) * STRIDE;
        write_full(store, at, &fresh);
        self.bytes[1] = len + 1;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &self.bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = store.record_bytes(node);
            assert(after.subrange(0, FRONT as int) =~= self.bytes@);
            assert(self.bytes@[MARK as int] == rb[MARK as int]);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after[0] == self.bytes@[0] && after[1] == self.bytes@[1] && after[2] == self.bytes@[2]);
            assert(window(after, 8, 8) == window(self.bytes@, 8, 8));
            assert(window(self.bytes@, 8, 8) =~= window(placed, 8, 8));
            assert forall|i: int| 0 <= i < len implies bytes_at(&before, node, places(&before, node)[i])
                == #[trigger] bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
                assert(places(&before, node)[i] == entry_at(old_base as int, i));
                lemma_window(relocated.owned(), base as nat, n as nat, (STRIDE * i) as nat, FULL as nat);
                lemma_window(before.owned(), old_base as nat, n as nat, (STRIDE * i) as nat, FULL as nat);
                assert forall|a: nat| (base + STRIDE * i) as nat <= a < (base + STRIDE * i) as nat + (FULL as nat)
                    implies #[trigger] relocated.owned().contains_key(a) && store.owned()[a] == relocated.owned()[a] by {
                    assert(relocated.owned().dom().contains(a));
                }
                lemma_kept(store.owned(), relocated.owned(), (base + STRIDE * i) as nat, FULL as nat);
            }
            lemma_appended(&before, store, labels, node, heads, fresh, (base, class.id()));
            assert(fresh_list(after, rb, before.owned())) by {
                if moved {
                    assert(forall|a: nat| base <= a < base + size_of(class.id()) ==> !#[trigger] before.owned().contains_key(a));
                    assert forall|a: int| #[trigger] in_list(after, a) implies !before.owned().contains_key(a as nat) by {
                        assert(base <= (a as nat) < base + size_of(class.id()));
                    }
                } else {
                    assert(after[2] == rb[2]);
                    assert(base == old_base);
                }
            }
        }
        Some(Bucket::new(Place::Listed { at }, fresh))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// Makes the first bucket of a node that has none: `fresh`, alone in the record.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == EMPTY,
            blank(fresh),
        ensures
            r.head_of() == fresh,
            made(final(store), old(store), labels, self.node_of(), heads, r),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn start<M: Memory>(&self, store: &mut Store<M>, labels: &Labels, fresh: Head) -> Bucket {
        let name = fresh.blank_name();
        let [n0, n1, n2] = name;
        let mut bytes = [0; RECORD];
        bytes[0] = ONE;
        bytes[1] = n0;
        bytes[2] = n1;
        bytes[3] = n2;
        #[cfg(verus_keep_ghost)]
        proof! {
            let held = bytes@.subrange(1, 24);
            assert(held.subrange(0, 3) =~= name@);
            assert(fresh.written(Slot::Full, held));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            assert(bytes@[0] == ONE);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        let place = self.place(1, Slot::Full);
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = before.record_bytes(node);
            let after = store.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after.subrange(1, 24) =~= bytes@.subrange(1, 24));
            assert(shape_of(after) == ONE) by {
                assert(after[0] == bytes@[0]);
                assert(ONE & 3 == ONE) by (bit_vector);
            }
            assert(shape_of(rb) == EMPTY) by {
                assert(rb[0] == self.bytes@[0]);
            }
            let later = seq![fresh];
            let w = width_for(labels, fresh);
            fresh.lemma_blank(Slot::Full, w);
            assert(places(store, node) == seq![place]);
            assert(tidy(store, labels, node, later));
            assert(contents(store, labels, node, later) =~= contents(&before, labels, node, heads).push(Held::empty(fresh.spec_key())));
            assert(kept_apart(store.owned(), before.owned(), rb));
        }
        Bucket::new(place, fresh)
    }

    /// Makes the second bucket of a node with one: its head `one`, moved to a compact slot, then
    /// `fresh`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(store).wf(),
            self.read_from(old(store)),
            tidy(old(store), labels, self.node_of(), heads),
            shape_of(self.bytes@) == ONE,
            moves(old(store), labels, self.node_of(), heads, seq![one], Slot::Compact),
            blank(fresh),
            lacks(heads, fresh.spec_key()),
        ensures
            r.head_of() == fresh,
            made(final(store), old(store), labels, self.node_of(), heads, r),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn pair<M: Memory>(
        &self,
        store: &mut Store<M>,
        labels: &Labels,
        one: Head,
        fresh: Head,
    ) -> Bucket {
        let mut bytes = [0; RECORD];
        bytes[0] = TWO;
        put_head(&mut bytes, 1, Slot::Compact, &one);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost first = bytes@;
        }
        let name = fresh.blank_name();
        let [n0, n1, n2] = name;
        bytes[12] = n0;
        bytes[13] = n1;
        bytes[14] = n2;
        #[cfg(verus_keep_ghost)]
        proof! {
            let held = bytes@.subrange(12, 23);
            assert(held.subrange(0, 3) =~= name@);
            assert forall|i: int| 3 <= i < 11 implies held[i] == 0 by {
                assert(held[i] == first[12 + i]);
            }
            assert(fresh.written(Slot::Compact, held));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            assert(bytes@[0] == TWO);
            assert(bytes@.subrange(1, 12) =~= first.subrange(1, 12));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        let place = self.place(12, Slot::Compact);
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = before.record_bytes(node);
            let after = store.record_bytes(node);
            assert(after.subrange(0, RECORD as int) =~= bytes@);
            assert(after.subrange(RECORD as int, NODE_RECORD as int) =~= rb.subrange(RECORD as int, NODE_RECORD as int));
            assert(after.subrange(1, 12) =~= bytes@.subrange(1, 12));
            assert(after.subrange(12, 23) =~= bytes@.subrange(12, 23));
            assert(shape_of(after) == TWO) by {
                assert(after[0] == bytes@[0]);
                assert(TWO & 3 == TWO) by (bit_vector);
            }
            assert(heads.len() == 1);
            assert(seq![one][0] == one);
            let later = seq![one, fresh];
            assert(seq![one][0].spec_key() == heads[0].spec_key());
            assert(one.spec_key() != fresh.spec_key());
            assert(later[0] == one && later[1] == fresh);
            fresh.lemma_blank(Slot::Compact, width_for(labels, fresh));
            assert(one.fits(Slot::Compact) && one.laid(Slot::Compact, width_for(labels, one)));
            assert(places(store, node) == seq![self.place_spec(1, Slot::Compact), place]);
            assert(tidy(store, labels, node, later));
            assert(contents(store, labels, node, later) =~= contents(&before, labels, node, heads).push(Held::empty(fresh.spec_key())));
            assert(kept_apart(store.owned(), before.owned(), rb));
        }
        Bucket::new(place, fresh)
    }
}

/// Moves the `len` heads of the list at `list` (its offset and class) to a new extent of the next
/// larger class, giving the old one back; returns the new offset and class.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        list.1.valid(),
        old(store).owns(list.0 as int, size_of(list.1.id()) as int),
        list.0 + size_of(list.1.id()) <= u64::MAX,
        list.1.id() == SLAB_CLASSES ==> list.0 % PAGE == 0,
        list.0 % 16 == 0,
        STRIDE * len <= size_of(list.1.id()),
        len < MOST,
        size_of(list.1.id()) < STRIDE * len + STRIDE,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        r matches Some((to, larger)) && {
            &&& larger.valid()
            &&& larger.id() == list.1.id() + 1
            &&& STRIDE * (len + 1) <= size_of(larger.id())
            &&& final(store).owns(to as int, size_of(larger.id()) as int)
            &&& to + size_of(larger.id()) <= u64::MAX
            &&& larger.id() == SLAB_CLASSES ==> to % PAGE == 0
            &&& to % 16 == 0
            &&& bytes_of(final(store).owned(), to as nat, (STRIDE * len) as nat)
                == bytes_of(old(store).owned(), list.0 as nat, (STRIDE * len) as nat)
            &&& forall|a: nat| to <= a < to + size_of(larger.id()) ==> !#[trigger] old(store).owned().contains_key(a)
        },
        forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !(list.0 <= a < list.0 + size_of(list.1.id()))
            ==> final(store).owned().contains_key(a) && final(store).owned()[a] == old(store).owned()[a],
))]
fn relocate<M: Memory>(store: &mut Store<M>, list: (u64, Class), len: u8) -> Option<(u64, Class)> {
    let (base, class) = list;
    #[cfg(verus_keep_ghost)]
    proof! {
        class.lemma_valid();
        assert(class.id() < SLAB_CLASSES);
    }
    let larger = class.larger()?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
        let ghost size = size_of(class.id());
        let ghost n = STRIDE * len;
        assert(size_of(larger.id()) == 2 * size);
    }
    let moved = store.take(larger);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost taken = store.owned();
        assert(before.submap_of(taken));
        assert forall|a: nat| base <= a < base + size implies #[trigger] taken.dom().contains(a) by {
            assert(before.dom().contains(a));
        }
    }
    let mut bytes = [0; 4096];
    let used = bytes.get_mut(..usize::from(len) * 24)?;
    store.read(base, used);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: nat| (base as nat) <= a < (base as nat) + (n as nat) implies #[trigger] before.contains_key(a) && taken[a] == before[a] by {
            assert(before.dom().contains(a));
            assert(taken.dom().contains(a));
        }
        lemma_kept(taken, before, base as nat, n as nat);
    }
    store.write(moved, used);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost copied = store.owned();
        assert(copied.dom() == taken.dom());
        lemma_inside(taken, moved as int, used@, 0, n as int);
        assert(used@.subrange(0, n as int) =~= used@);
    }
    store.give(class, base);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: nat| moved <= a < moved + n implies #[trigger] copied.contains_key(a)
            && store.owned()[a] == copied[a] by {
            assert(!before.contains_key(a));
        }
        lemma_kept(store.owned(), copied, moved as nat, n as nat);
        assert(STRIDE * (len + 1) <= size_of(larger.id())) by {
            assert(size >= 16);
        }
        assert forall|a: nat| #[trigger] before.contains_key(a) && !(base <= a < base + size)
            implies store.owned().contains_key(a) && store.owned()[a] == before[a] by {
            assert(before.dom().contains(a));
            assert(taken.dom().contains(a));
            assert(taken[a] == before[a]);
            assert(!(moved <= a < moved + size_of(larger.id())));
        }
        assert forall|a: nat| moved <= a < moved + size_of(larger.id()) implies #[trigger] store.owned().dom().contains(a) by {
            assert(!before.contains_key(a));
        }
        store.lemma_bounded(moved as int, size_of(larger.id()) as int);
    }
    Some((moved, larger))
}

/// Writes `moved`'s heads and then `fresh` to a new list at `base`, returning how many came before
/// `fresh`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).owns(base as int, STRIDE * 3),
        base + STRIDE * 3 <= u64::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        final(store).owned().dom() == old(store).owned().dom(),
        r as int == listed(moved).len(),
        forall|i: int| 0 <= i < listed(moved).len() ==> #[trigger] listed(moved)[i].written(Slot::Full,
            bytes_of(final(store).owned(), (base + STRIDE * i) as nat, FULL as nat)),
        fresh.written(Slot::Full, bytes_of(final(store).owned(), (base + STRIDE * r) as nat, FULL as nat)),
        forall|a: nat| old(store).owned().contains_key(a) && !(base <= a < base + STRIDE * 3)
            ==> #[trigger] final(store).owned()[a] == old(store).owned()[a],
))]
fn lay<M: Memory>(store: &mut Store<M>, base: u64, moved: (Head, Option<Head>), fresh: Head) -> u8 {
    let (first, second) = moved;
    write_full(store, base, &first);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost one = store.owned();
    }
    let len: u8 = match second {
        Some(h) => {
            write_full(store, base + STRIDE, &h);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_kept(store.owned(), one, base as nat, FULL as nat);
            }
            2
        }
        None => 1,
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost two = store.owned();
    }
    write_full(store, base + u64::from(len) * STRIDE, &fresh);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_kept(store.owned(), two, base as nat, FULL as nat);
        if len == 2 {
            lemma_kept(store.owned(), two, (base + STRIDE) as nat, FULL as nat);
        }
        assert(listed(moved)[0] == first);
    }
    len
}

/// Writes `head` into `bytes` at `at` for `slot`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        at + slot.size() <= RECORD,
    ensures
        head.written(slot, final(bytes)@.subrange(at as int, at + slot.size())),
        forall|i: int| 0 <= i < RECORD && !(at <= i < at + slot.size()) ==> #[trigger] final(bytes)@[i] == old(bytes)@[i],
))]
fn put_head(bytes: &mut [u8; RECORD], at: usize, slot: Slot, head: &Head) {
    let mut out = [0; FULL];
    let len = head.encode(slot, &mut out);
    let data = le::slice(&out, 0, len);
    le::put(bytes, at, data);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(data@ =~= out@.subrange(0, slot.size()));
        assert(data@.subrange(0, slot.size()) =~= data@);
        assert(bytes@.subrange(at as int, at + slot.size()) =~= data@);
        head.lemma_prefix(slot, out@, data@);
    }
}

/// Writes `head` as a full head at `at`, which the graph owns.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(at as int, FULL as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        final(store).owned().dom() == old(store).owned().dom(),
        head.written(Slot::Full, bytes_of(final(store).owned(), at as nat, FULL as nat)),
        forall|a: nat| old(store).owned().contains_key(a) && !(at <= a < at + FULL)
            ==> #[trigger] final(store).owned()[a] == old(store).owned()[a],
))]
fn write_full<M: Memory>(store: &mut Store<M>, at: u64, head: &Head) {
    let mut out = [0; FULL];
    let len = head.encode(Slot::Full, &mut out);
    let data = le::slice(&out, 0, len);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
        assert(data@ =~= out@.subrange(0, FULL as int));
    }
    store.write(at, data);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_inside(before, at as int, data@, 0, FULL as int);
        assert(data@.subrange(0, FULL as int) =~= data@);
        head.lemma_prefix(Slot::Full, out@, data@);
    }
}
