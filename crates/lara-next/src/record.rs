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
use crate::edge::Label;
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::labels::Labels;
use crate::le;
#[cfg(verus_keep_ghost)]
use crate::le::{fits, u16_of, u64_bytes, u64_of, window};
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{
    NODE_RECORD, PAGE, SLAB_CLASSES, bytes_of, lemma_inside, lemma_outside, lemma_window,
    lemma_written_inside, lemma_written_outside, owned, placed_map, size_of,
};
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod extent;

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

/// A key's place in the order of a node's heads: by label, out before in.
pub(crate) open spec fn rank_of(key: Key) -> int {
    key.label_of().number() * 2 + key.direction_of().bit_of()
}

/// The rank of the key of a head whose first bytes are `bytes`.
pub(crate) open spec fn rank_in(bytes: Seq<u8>) -> int {
    u16_of(window(bytes, 0, 2)) * 2 + (bytes[2] & 1)
}

/// `heads` rise strictly by their keys' ranks.
pub(crate) open spec fn ordered(heads: Seq<Head>) -> bool {
    forall|i: int, j: int| 0 <= i < j < heads.len()
        ==> #[trigger] rank_of(heads[i].spec_key()) < #[trigger] rank_of(heads[j].spec_key())
}

/// `heads` are written, in rising order, at the places node `node`'s record names, each fitting
/// there.
pub(crate) open spec fn ranked<M>(store: &Store<M>, node: int, heads: Seq<Head>) -> bool {
    &&& heads.len() == places(store, node).len()
    &&& forall|i: int| 0 <= i < heads.len() ==> {
        &&& #[trigger] heads[i].fits(places(store, node)[i].slot_of())
        &&& heads[i].written(places(store, node)[i].slot_of(), bytes_at(store, node, places(store, node)[i]))
    }
    &&& ordered(heads)
}

/// `heads` are full heads written at the entries of the list at `base`, which the graph owns.
pub(crate) open spec fn entries<M>(store: &Store<M>, base: int, heads: Seq<Head>) -> bool {
    &&& base + STRIDE * heads.len() <= u64::MAX
    &&& forall|i: int| 0 <= i < heads.len() ==> {
        &&& store.owns(base + STRIDE * i, FULL as int)
        &&& #[trigger] heads[i].fits(Slot::Full)
        &&& heads[i].written(Slot::Full, bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat))
    }
}

/// `heads` are node `node`'s: one for each place its record names, in order, each written there
/// and laid out for its label's width, no two of one key; two compact heads or a list rise by
/// their keys.
pub(crate) open spec fn tidy<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>) -> bool {
    &&& 0 <= node < store.nodes()
    &&& store.record_bytes(node).len() == NODE_RECORD
    &&& list_ok(store, store.record_bytes(node))
    &&& heads.len() == places(store, node).len()
    &&& forall|i: int| 0 <= i < heads.len() ==> #[trigger] entry_ok(store, labels, node, heads, i)
    &&& forall|i: int, j: int| 0 <= i < j < heads.len() ==> #[trigger] heads[i].spec_key() != #[trigger] heads[j].spec_key()
    &&& ordered(heads)
}

/// The parts of [`tidy`] give it.
pub(crate) proof fn lemma_tidy<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>)
    requires
        0 <= node < store.nodes(),
        store.record_bytes(node).len() == NODE_RECORD,
        list_ok(store, store.record_bytes(node)),
        heads.len() == places(store, node).len(),
        forall|i: int| 0 <= i < heads.len() ==> #[trigger] entry_ok(store, labels, node, heads, i),
        ordered(heads),
    ensures
        tidy(store, labels, node, heads),
{
    assert forall|i: int, j: int| 0 <= i < j < heads.len() implies #[trigger] heads[i].spec_key() != #[trigger] heads[j].spec_key() by {
        assert(rank_of(heads[i].spec_key()) < rank_of(heads[j].spec_key()));
    }
}

/// A tidy node's heads are [`ranked`].
pub(crate) proof fn lemma_ranked<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>)
    requires
        tidy(store, labels, node, heads),
    ensures
        ranked(store, node, heads),
{
    assert forall|i: int| 0 <= i < heads.len() implies {
        &&& #[trigger] heads[i].fits(places(store, node)[i].slot_of())
        &&& heads[i].written(places(store, node)[i].slot_of(), bytes_at(store, node, places(store, node)[i]))
    } by {
        assert(entry_ok(store, labels, node, heads, i));
    }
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

/// The `len` entries of a list copied from `at.1` to `at.0` are as they were.
pub(crate) proof fn lemma_entries_moved(after: Map<nat, u8>, before: Map<nat, u8>, at: (int, int), len: int)
    requires
        0 <= len,
        0 <= at.0,
        0 <= at.1,
        bytes_of(after, at.0 as nat, (STRIDE * len) as nat) == bytes_of(before, at.1 as nat, (STRIDE * len) as nat),
    ensures
        forall|i: int| 0 <= i < len ==> #[trigger] bytes_of(after, (at.0 + STRIDE * i) as nat, FULL as nat)
            == bytes_of(before, (at.1 + STRIDE * i) as nat, FULL as nat),
{
    let n = (STRIDE * len) as nat;
    assert forall|i: int| 0 <= i < len implies #[trigger] bytes_of(after, (at.0 + STRIDE * i) as nat, FULL as nat)
        == bytes_of(before, (at.1 + STRIDE * i) as nat, FULL as nat) by {
        assert(STRIDE * i + FULL <= n) by (nonlinear_arith)
            requires 0 <= i < len, n == STRIDE * len;
        lemma_window(after, at.0 as nat, n, (STRIDE * i) as nat, FULL as nat);
        lemma_window(before, at.1 as nat, n, (STRIDE * i) as nat, FULL as nat);
    }
}

/// A node's heads, `moved` to full slots, with `fresh` put where it splits them, written to a new
/// list at `base` of an extent of `class`, are the node's heads with `fresh` among them.
pub(crate) proof fn lemma_listed<M>(before: &Store<M>, now: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, moved: (Head, Option<Head>), fresh: Head, list: (u64, int), p: int)
    requires
        tidy(before, labels, node, heads),
        moves(before, labels, node, heads, listed(moved), Slot::Full),
        blank(fresh),
        splits(heads, fresh.spec_key(), p),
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
        forall|i: int| 0 <= i <= heads.len() ==> #[trigger] listed(moved).insert(p, fresh)[i].written(Slot::Full,
            bytes_of(now.owned(), (list.0 + STRIDE * i) as nat, FULL as nat)),
    ensures
        tidy(now, labels, node, listed(moved).insert(p, fresh)),
        contents(now, labels, node, listed(moved).insert(p, fresh))
            == contents(before, labels, node, heads).insert(p, Held::empty(fresh.spec_key())),
{
    let mv = listed(moved);
    let later = mv.insert(p, fresh);
    let base = list.0;
    let w = width_for(labels, fresh);
    fresh.lemma_blank(Slot::Full, w);
    assert forall|i: int, j: int| 0 <= i < j < mv.len()
        implies #[trigger] rank_of(mv[i].spec_key()) < #[trigger] rank_of(mv[j].spec_key()) by {
        assert(rank_of(heads[i].spec_key()) < rank_of(heads[j].spec_key()));
    }
    assert(splits(mv, fresh.spec_key(), p)) by {
        assert forall|i: int| 0 <= i < p implies #[trigger] rank_of(mv[i].spec_key()) < rank_of(fresh.spec_key()) by {
            assert(rank_of(heads[i].spec_key()) < rank_of(fresh.spec_key()));
        }
        assert forall|i: int| p <= i < mv.len() implies #[trigger] rank_of(mv[i].spec_key()) > rank_of(fresh.spec_key()) by {
            assert(rank_of(heads[i].spec_key()) > rank_of(fresh.spec_key()));
        }
    }
    lemma_split(mv, fresh, p);
    let cb = contents(before, labels, node, heads);
    cb.insert_ensures(p, Held::empty(fresh.spec_key()));
    let ce = cb.insert(p, Held::empty(fresh.spec_key()));
    assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(now, labels, node, later, i) by {
        assert(places(now, node)[i] == entry_at(base as int, i));
        assert(base + STRIDE * i <= base + STRIDE * 3);
        assert(bytes_at(now, node, places(now, node)[i]) == bytes_of(now.owned(), (base + STRIDE * i) as nat, FULL as nat));
        assert(later[i].written(Slot::Full, bytes_of(now.owned(), (base + STRIDE * i) as nat, FULL as nat)));
        if i < p {
            assert(later[i] == mv[i]);
            assert(mv[i].spec_key() == heads[i].spec_key());
        } else if i > p {
            assert(later[i] == mv[i - 1]);
            assert(mv[i - 1].spec_key() == heads[i - 1].spec_key());
        }
    }
    lemma_tidy(now, labels, node, later);
    assert(contents(now, labels, node, later) =~= ce) by {
        assert forall|i: int| 0 <= i < later.len() implies #[trigger] contents(now, labels, node, later)[i] == ce[i] by {
            if i < p {
                assert(later[i] == mv[i]);
            } else if i > p {
                assert(later[i] == mv[i - 1]);
                assert(ce[(i - 1) + 1] == cb[i - 1]);
            }
        }
    }
}

/// A node's list with `fresh` put where it splits its heads, those after moved one entry on, at
/// `base` of an extent of `class`, holds the node's heads with `fresh` among them.
pub(crate) proof fn lemma_inserted<M>(before: &Store<M>, after: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, fresh: Head, list: (u64, int), p: int)
    requires
        tidy(before, labels, node, heads),
        shape_of(before.record_bytes(node)) == LIST,
        heads.len() < MOST,
        blank(fresh),
        splits(heads, fresh.spec_key(), p),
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
        forall|i: int| 0 <= i < p ==> bytes_at(before, node, places(before, node)[i])
            == #[trigger] bytes_of(after.owned(), (list.0 + STRIDE * i) as nat, FULL as nat),
        forall|i: int| p < i <= heads.len() ==> bytes_at(before, node, places(before, node)[i - 1])
            == #[trigger] bytes_of(after.owned(), (list.0 + STRIDE * i) as nat, FULL as nat),
        fresh.written(Slot::Full, bytes_of(after.owned(), (list.0 + STRIDE * p) as nat, FULL as nat)),
    ensures
        tidy(after, labels, node, heads.insert(p, fresh)),
        contents(after, labels, node, heads.insert(p, fresh))
            == contents(before, labels, node, heads).insert(p, Held::empty(fresh.spec_key())),
        places(after, node)[p] == (Place::Listed { at: (list.0 + STRIDE * p) as u64 }),
{
    let later = heads.insert(p, fresh);
    let w = width_for(labels, fresh);
    fresh.lemma_blank(Slot::Full, w);
    lemma_split(heads, fresh, p);
    let old_base = base_of(before.record_bytes(node));
    assert forall|i: int| 0 <= i < later.len() implies #[trigger] entry_ok(after, labels, node, later, i) by {
        assert(places(after, node)[i] == entry_at(list.0 as int, i));
        if i < p {
            assert(places(before, node)[i] == entry_at(old_base, i));
            assert(entry_ok(before, labels, node, heads, i));
            assert(bytes_of(after.owned(), (list.0 + STRIDE * i) as nat, FULL as nat) == bytes_at(before, node, places(before, node)[i]));
        } else if i > p {
            assert(places(before, node)[i - 1] == entry_at(old_base, i - 1));
            assert(entry_ok(before, labels, node, heads, i - 1));
            assert(bytes_of(after.owned(), (list.0 + STRIDE * i) as nat, FULL as nat) == bytes_at(before, node, places(before, node)[i - 1]));
        }
    }
    lemma_tidy(after, labels, node, later);
    let cb = contents(before, labels, node, heads);
    cb.insert_ensures(p, Held::empty(fresh.spec_key()));
    let ce = cb.insert(p, Held::empty(fresh.spec_key()));
    assert(contents(after, labels, node, later) =~= ce) by {
        assert forall|i: int| 0 <= i < later.len() implies #[trigger] contents(after, labels, node, later)[i] == ce[i] by {
            if i < p {
                assert(places(before, node)[i] == entry_at(old_base, i));
            } else if i > p {
                assert(places(before, node)[i - 1] == entry_at(old_base, i - 1));
                assert(ce[(i - 1) + 1] == cb[i - 1]);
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

/// A full head written at `at` has the rank its first three bytes say.
pub(crate) proof fn lemma_rank_at(head: Head, owned: Map<nat, u8>, at: nat)
    requires
        head.fits(Slot::Full),
        head.written(Slot::Full, bytes_of(owned, at, FULL as nat)),
    ensures
        rank_in(bytes_of(owned, at, 3)) == rank_of(head.spec_key()),
{
    let full = bytes_of(owned, at, FULL as nat);
    let three = bytes_of(owned, at, 3);
    head.lemma_names(Slot::Full, full, head.spec_key());
    assert(three =~= full.subrange(0, 3));
    assert(window(three, 0, 2) =~= window(full, 0, 2));
    assert(three[2] == full[2]);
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
    &&& exists|at: (Seq<Head>, int)| #[trigger] made_as(after, before, labels, node, heads, b, at)
}

/// Node `node`'s heads, now `at.0`, hold what `heads` held, with `b`'s, empty, at `at.1`.
pub(crate) open spec fn made_as<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, b: Bucket, at: (Seq<Head>, int)) -> bool {
    &&& 0 <= at.1 <= heads.len()
    &&& tidy(after, labels, node, at.0)
    &&& contents(after, labels, node, at.0) == contents(before, labels, node, heads).insert(at.1, Held::empty(b.head_of().spec_key()))
    &&& at.0[at.1] == b.head_of()
    &&& places(after, node)[at.1] == b.place_of()
}

/// Keys of one rank are one key.
pub(crate) proof fn lemma_rank_unique(a: Key, b: Key)
    ensures
        rank_of(a) == rank_of(b) ==> a == b,
{
    if rank_of(a) == rank_of(b) {
        let (x, y) = (a.direction_of().bit_of() as int, b.direction_of().bit_of() as int);
        assert(0 <= x <= 1 && 0 <= y <= 1);
        assert(a.label_of().number() == b.label_of().number());
        Label::lemma_numbered(a.label_of(), b.label_of());
        assert(a.direction_of() == b.direction_of());
        Key::lemma_named(a, b);
    }
}

/// `p` is where a head of `key` goes among `heads`: after those ranking below it, before those
/// ranking above.
pub(crate) open spec fn splits(heads: Seq<Head>, key: Key, p: int) -> bool {
    &&& 0 <= p <= heads.len()
    &&& forall|i: int| 0 <= i < p ==> #[trigger] rank_of(heads[i].spec_key()) < rank_of(key)
    &&& forall|i: int| p <= i < heads.len() ==> #[trigger] rank_of(heads[i].spec_key()) > rank_of(key)
}

/// Rising heads with `fresh` put where it splits them still rise.
pub(crate) proof fn lemma_split(heads: Seq<Head>, fresh: Head, p: int)
    requires
        ordered(heads),
        splits(heads, fresh.spec_key(), p),
    ensures
        ordered(heads.insert(p, fresh)),
        heads.insert(p, fresh).len() == heads.len() + 1,
        heads.insert(p, fresh)[p] == fresh,
        forall|i: int| 0 <= i < p ==> #[trigger] heads.insert(p, fresh)[i] == heads[i],
        forall|i: int| p < i <= heads.len() ==> #[trigger] heads.insert(p, fresh)[i] == heads[i - 1],
{
    heads.insert_ensures(p, fresh);
    let later = heads.insert(p, fresh);
    assert forall|i: int| p < i <= heads.len() implies #[trigger] later[i] == heads[i - 1] by {
        assert(later[(i - 1) + 1] == heads[i - 1]);
    }
    assert forall|i: int, j: int| 0 <= i < j < later.len()
        implies #[trigger] rank_of(later[i].spec_key()) < #[trigger] rank_of(later[j].spec_key()) by {
        if i == p {
            assert(later[j] == heads[j - 1]);
        } else if j == p {
            assert(later[i] == heads[i]);
        } else {
            let a = if i < p { i } else { i - 1 };
            let b = if j < p { j } else { j - 1 };
            assert(later[i] == heads[a]);
            assert(later[j] == heads[b]);
            assert(a < b);
            assert(rank_of(heads[a].spec_key()) < rank_of(heads[b].spec_key()));
        }
    }
}

/// A key none of rising `heads` has splits them where every one before ranks below it.
pub(crate) proof fn lemma_splits(heads: Seq<Head>, key: Key, p: int)
    requires
        ordered(heads),
        lacks(heads, key),
        0 <= p <= heads.len(),
        forall|i: int| 0 <= i < p ==> #[trigger] rank_of(heads[i].spec_key()) < rank_of(key),
        forall|i: int| p <= i < heads.len() ==> #[trigger] rank_of(heads[i].spec_key()) >= rank_of(key),
    ensures
        splits(heads, key, p),
{
    assert forall|i: int| p <= i < heads.len() implies #[trigger] rank_of(heads[i].spec_key()) > rank_of(key) by {
        lemma_rank_unique(heads[i].spec_key(), key);
        assert(heads[i].spec_key() != key);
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

    /// A listed record's heads, [`ranked`], are full heads written in rising order at its
    /// list's entries, which the graph owns.
    proof fn lemma_entries<M>(&self, store: &Store<M>, heads: Seq<Head>)
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            shape_of(self.bytes@) == LIST,
            ranked(store, self.node_of(), heads),
        ensures
            heads.len() == len_of(self.bytes@),
            base_of(self.bytes@) + STRIDE * len_of(self.bytes@) <= u64::MAX,
            entries(store, base_of(self.bytes@), heads),
            forall|i: int| 0 <= i < len_of(self.bytes@)
                ==> #[trigger] places(store, self.node_of())[i] == entry_at(base_of(self.bytes@), i),
            ordered(heads),
    {
        let node = self.node@;
        let rb = store.record_bytes(node);
        let len = len_of(self.bytes@);
        let base = base_of(self.bytes@);
        assert(self.bytes@[0] == rb[0] && self.bytes@[1] == rb[1]);
        assert(window(self.bytes@, 8, 8) == window(rb, 8, 8));
        assert forall|i: int| 0 <= i < len implies {
            &&& store.owns(base + STRIDE * i, FULL as int)
            &&& #[trigger] heads[i].fits(Slot::Full)
            &&& heads[i].written(Slot::Full, bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat))
            &&& places(store, node)[i] == entry_at(base, i)
        } by {
            assert(places(store, node)[i] == entry_at(base, i));
            assert(STRIDE * i + FULL <= STRIDE * len) by (nonlinear_arith)
                requires 0 <= i < len, STRIDE == 24, FULL == 23;
            assert forall|a: nat| base + STRIDE * i <= a < base + STRIDE * i + FULL implies #[trigger] store.owned().dom().contains(a) by {
                assert(base <= a < base + STRIDE * len);
            }
            assert(((base + STRIDE * i) as u64) as int == base + STRIDE * i);
            assert(heads[i].fits(places(store, node)[i].slot_of()));
            assert(heads[i].written(places(store, node)[i].slot_of(), bytes_at(store, node, places(store, node)[i])));
        }
    }

    /// No head the list names is of `key`, when the heads before `i` rank below it, those from
    /// `i` at least as high, and head `i`, if any, is of another key.
    proof fn lemma_absent<M>(&self, store: &Store<M>, heads: Seq<Head>, key: Key, i: int)
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            shape_of(self.bytes@) == LIST,
            ranked(store, self.node_of(), heads),
            0 <= i <= len_of(self.bytes@),
            forall|j: int| 0 <= j < i ==> #[trigger] rank_of(heads[j].spec_key()) < rank_of(key),
            forall|j: int| i <= j < len_of(self.bytes@) ==> #[trigger] rank_of(heads[j].spec_key()) >= rank_of(key),
            i < len_of(self.bytes@) ==> heads[i].spec_key() != key,
        ensures
            forall|b: Bucket| self.names(b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    {
        self.lemma_entries(store, heads);
        let len = len_of(self.bytes@);
        let base = base_of(self.bytes@);
        assert forall|b: Bucket| self.names(b.place_of()) && held(store, self.node_of(), b)
            implies #[trigger] b.head_of().spec_key() != key by {
            let j = choose|j: int| 0 <= j < len && b.place_of() == #[trigger] entry_at(base, j);
            assert(STRIDE * j <= STRIDE * len) by (nonlinear_arith)
                requires 0 <= j < len;
            assert(((base + STRIDE * j) as u64) as int == base + STRIDE * j);
            assert(heads[j].fits(Slot::Full));
            assert(b.head_of().fits(Slot::Full));
            assert(b.head_of().written(Slot::Full, bytes_of(store.owned(), (base + STRIDE * j) as nat, FULL as nat)));
            Head::lemma_unique(b.head_of(), heads[j], Slot::Full, bytes_of(store.owned(), (base + STRIDE * j) as nat, FULL as nat));
            assert(b.head_of() == heads[j]);
            if j < i {
                assert(rank_of(heads[j].spec_key()) < rank_of(key));
            } else if j > i {
                assert(rank_of(heads[i].spec_key()) < rank_of(heads[j].spec_key()));
                assert(rank_of(heads[i].spec_key()) >= rank_of(key));
            }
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            ranked(store, self.node_of(), heads),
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
            LIST => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.listed(store, key)
            }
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

    /// The bucket of `key` in the record's list, if its head is there: the list rises by key, so
    /// a search finds where it would be.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            shape_of(self.bytes@) == LIST,
            ranked(store, self.node_of(), heads),
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    fn listed<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        let list = self.list();
        let len = list.0;
        let base = list.2;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_entries(store, heads);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let i = extent::seek(store, base, len, extent::rank(key));
        if i < len {
            let at = base + u64::from(i) * STRIDE;
            let mut bytes = [0; FULL];
            store.read(at, &mut bytes);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(STRIDE * i <= STRIDE * len) by (nonlinear_arith)
                    requires i < len;
                assert(heads[i as int].fits(Slot::Full));
                assert(heads[i as int].written(Slot::Full, bytes@));
                heads[i as int].lemma_names(Slot::Full, bytes@, key);
            }
            if Head::names(&bytes, key) {
                let found = Head::decode(Slot::Full, &bytes)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(Place::Listed { at } == entry_at(base as int, i as int));
                    assert(self.names(Place::Listed { at }));
                    Head::lemma_unique(found, heads[i as int], Slot::Full, bytes@);
                }
                return Some(Bucket::new(Place::Listed { at }, found));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_absent(store, heads, key, i as int);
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
        let len: u8 = match moved.1 {
            Some(_) => 2,
            None => 1,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(listed(moved).len() == len);
            assert(heads.len() == len);
            assert forall|i: int| 0 <= i < len implies #[trigger] listed(moved)[i].spec_key() == heads[i].spec_key() by {}
            assert(ordered(listed(moved))) by {
                if len == 2 {
                    assert(rank_of(heads[0].spec_key()) < rank_of(heads[1].spec_key()));
                }
            }
        }
        let p = extent::rank_among(moved, &fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| p <= i < len implies #[trigger] rank_of(heads[i].spec_key()) >= rank_of(fresh.spec_key()) by {
                assert(listed(moved)[i].spec_key() == heads[i].spec_key());
            }
            assert forall|i: int| 0 <= i < p implies #[trigger] rank_of(heads[i].spec_key()) < rank_of(fresh.spec_key()) by {
                assert(listed(moved)[i].spec_key() == heads[i].spec_key());
                lemma_rank_unique(heads[i].spec_key(), fresh.spec_key());
            }
            lemma_splits(heads, fresh.spec_key(), p as int);
        }
        extent::lay(store, base, moved, fresh, p);
        let at = base + u64::from(p) * STRIDE;
        let bytes = extent::list_front(len + 1, class.index(), base);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost laid = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        let place = Place::Listed { at };
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = *store;
            let later = listed(moved).insert(p as int, fresh);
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
            assert(window(after, 8, 8) =~= window(bytes@, 8, 8));
            assert(now.owned() == laid.owned());
            assert(now.owns(base as int, size as int)) by {
                assert forall|a: nat| base <= a < base + size implies #[trigger] now.owned().dom().contains(a) by {
                    assert(taken.owned().dom().contains(a));
                }
            }
            assert forall|i: int| 0 <= i <= heads.len() implies #[trigger] later[i].written(Slot::Full,
                bytes_of(now.owned(), (base + STRIDE * i) as nat, FULL as nat)) by {
                assert(0 <= i <= listed(moved).len());
                assert(later[i].written(Slot::Full, bytes_of(laid.owned(), (base + STRIDE * i) as nat, FULL as nat)));
            }
            lemma_listed(&before, &now, labels, node, heads, moved, fresh, (base, class.id()), p as int);
            assert(kept_apart(now.owned(), before.owned(), rb)) by {
                assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !in_list(rb, a as int)
                    implies now.owned().contains_key(a) && now.owned()[a] == before.owned()[a] by {
                    assert(taken.owned().contains_key(a));
                }
            }
            assert(fresh_list(after, rb, before.owned()));
        }
        let made = Bucket::new(place, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            let later = listed(moved).insert(p as int, fresh);
            listed(moved).insert_ensures(p as int, fresh);
            assert(places(store, node)[p as int] == entry_at(base as int, p as int));
            assert(made_as(store, &before, labels, node, heads, made, (later, p as int)));
        }
        Some(made)
    }

    /// Where a head of `key`, which none of the list's heads has, goes among them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            tidy(store, labels, self.node_of(), heads),
            shape_of(self.bytes@) == LIST,
            lacks(heads, key),
        ensures
            splits(heads, key, r as int),
            base_of(self.bytes@) + STRIDE * len_of(self.bytes@) <= u64::MAX,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the labels are for the proofs")
    )]
    fn split<M: Memory>(&self, store: &Store<M>, labels: &Labels, key: Key) -> u8 {
        let list = self.list();
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_heads(store, labels, heads);
            lemma_ranked(store, labels, self.node_of(), heads);
            self.lemma_entries(store, heads);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let p = extent::seek(store, list.2, list.0, extent::rank(key));
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_splits(heads, key, p as int);
        }
        p
    }

    /// Puts `fresh` into the list where its key ranks, moving it to a larger extent when it is full.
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
            self.lemma_heads(store, labels, heads);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let p = self.split(store, labels, fresh.key());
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
            let (to, larger) = extent::relocate(store, (base, class), len)?;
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
        let at = extent::put_entry(store, (base, len), p, &fresh);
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
            lemma_entries_moved(relocated.owned(), before.owned(), (base as int, old_base as int), len as int);
            assert forall|i: int| 0 <= i < len implies bytes_at(&before, node, places(&before, node)[i])
                == #[trigger] bytes_of(relocated.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
                assert(STRIDE * i <= STRIDE * len) by (nonlinear_arith)
                    requires 0 <= i < len;
                assert(old_base + STRIDE * len <= u64::MAX);
                assert(((old_base + STRIDE * i) as u64) as int == old_base + STRIDE * i);
                assert(places(&before, node)[i] == entry_at(old_base as int, i));
                assert(bytes_of(relocated.owned(), (base + STRIDE * i) as nat, FULL as nat)
                    == bytes_of(before.owned(), (old_base + STRIDE * i) as nat, FULL as nat));
            }
            assert forall|i: int| 0 <= i < p implies bytes_at(&before, node, places(&before, node)[i])
                == #[trigger] bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
                assert(bytes_of(relocated.owned(), (base + STRIDE * i) as nat, FULL as nat)
                    == bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat));
            }
            assert forall|i: int| p < i <= len implies bytes_at(&before, node, places(&before, node)[i - 1])
                == #[trigger] bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
                assert(bytes_at(&before, node, places(&before, node)[i - 1])
                    == bytes_of(relocated.owned(), (base + STRIDE * (i - 1)) as nat, FULL as nat));
            }
            lemma_inserted(&before, store, labels, node, heads, fresh, (base, class.id()), p as int);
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
        let made = Bucket::new(Place::Listed { at }, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(made_as(store, &before, labels, node, heads, made, (heads.insert(p as int, fresh), p as int)));
        }
        Some(made)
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
            contents(&before, labels, node, heads).insert_ensures(0, Held::empty(fresh.spec_key()));
            assert(contents(store, labels, node, later) =~= contents(&before, labels, node, heads).insert(0, Held::empty(fresh.spec_key())));
            assert(kept_apart(store.owned(), before.owned(), rb));
        }
        let made = Bucket::new(place, fresh);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(made_as(store, &before, labels, node, heads, made, (seq![fresh], 0)));
        }
        made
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
        let below = extent::rank(fresh.key()) < extent::rank(one.key());
        let (one_at, fresh_at): (usize, usize) = if below { (12, 1) } else { (1, 12) };
        let mut bytes = [0; RECORD];
        bytes[0] = TWO;
        put_head(&mut bytes, one_at, Slot::Compact, &one);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost first = bytes@;
        }
        let name = fresh.blank_name();
        le::put(&mut bytes, fresh_at, &name);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(fits(first, fresh_at as int, 3));
            let held = bytes@.subrange(fresh_at as int, fresh_at + 11);
            assert(held.subrange(0, 3) =~= name@);
            assert forall|i: int| 3 <= i < 11 implies held[i] == 0 by {
                assert(held[i] == first[fresh_at + i]);
            }
            assert(fresh.written(Slot::Compact, held));
            assert(bytes@.subrange(one_at as int, one_at + 11) =~= first.subrange(one_at as int, one_at + 11));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost node = self.node@;
            assert(bytes@[0] == TWO);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node as u64));
        store.write_record(self.at, 0, &bytes);
        let place = self.place(if below { 1 } else { 12 }, Slot::Compact);
        let made = Bucket::new(place, fresh);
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
            assert(seq![one][0].spec_key() == heads[0].spec_key());
            assert(one.spec_key() != fresh.spec_key());
            lemma_rank_unique(one.spec_key(), fresh.spec_key());
            let p: int = if below { 0 } else { 1 };
            let later = heads.insert(p, fresh).update(1 - p, one);
            heads.insert_ensures(p, fresh);
            assert(later.len() == 2 && later[p] == fresh && later[1 - p] == one);
            fresh.lemma_blank(Slot::Compact, width_for(labels, fresh));
            assert(one.fits(Slot::Compact) && one.laid(Slot::Compact, width_for(labels, one)));
            assert(places(store, node) == seq![self.place_spec(1, Slot::Compact), self.place_spec(12, Slot::Compact)]);
            assert(places(store, node)[p] == place);
            assert(entry_ok(store, labels, node, later, 0));
            assert(entry_ok(store, labels, node, later, 1));
            assert(ordered(later)) by {
                assert(rank_of(later[0].spec_key()) < rank_of(later[1].spec_key()));
            }
            lemma_tidy(store, labels, node, later);
            let cb = contents(&before, labels, node, heads);
            cb.insert_ensures(p, Held::empty(fresh.spec_key()));
            assert(contents(store, labels, node, later) =~= cb.insert(p, Held::empty(fresh.spec_key()))) by {
                if p == 0 {
                    assert(cb.insert(p, Held::empty(fresh.spec_key()))[1int] == cb[0]);
                }
            }
            assert(kept_apart(store.owned(), before.owned(), rb));
            assert(made_as(store, &before, labels, node, heads, made, (later, p)));
        }
        made
    }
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
