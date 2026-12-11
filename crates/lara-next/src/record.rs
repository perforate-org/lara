//! The edge part of a node's record: its first 24 bytes, naming where its buckets' heads are. The
//! last 8 of the record's 32 are left for node labels.
//!
//! The first byte is the record's shape:
//!
//! - empty: no buckets;
//! - one: a full head in bytes 1 to 23;
//! - two: compact heads in bytes 1 to 11 and 12 to 22;
//! - list: the number of heads (byte 1), the class of the extent listing them (byte 2) and its
//!   offset (bytes 8 to 15); each listed head is full, 24 bytes apart. The free bytes 3 to 7 and
//!   16 to 23 hint at the keys of the first thirteen heads, one byte each ([`HINTS`], [`extent::hint_at`]), so that a
//!   read finds its head without searching the list; a lookup checks the head a hint names, and
//!   searches when the hints are behind.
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
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, u16_of, u32_of, u64_bytes, u64_of, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{
    Class, NODE_RECORD, PAGE, SLAB_CLASSES, bytes_of, lemma_inside, lemma_outside, lemma_window,
    lemma_written_inside, lemma_written_outside, owned, placed_map, size_of,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod extent;
pub(crate) use extent::rank;
mod make;
mod unmake;
#[cfg(verus_keep_ghost)]
pub(crate) use unmake::{unmade, unmade_as};
mod tree;
use tree::TREE;
#[cfg(verus_keep_ghost)]
use tree::{LEAVES, dir_bytes, dir_ok, in_tree, leaf_rank, start, tree_places};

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

/// How many of a list's first heads its record hints at, in the bytes a list leaves free.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const HINTS: u8 = 13;

/// The hint byte of `key`: the low byte of its rank.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(
    clippy::as_conversions,
    reason = "a hint keeps only the rank's low byte; Verus has no `u8::try_from`"
)]
pub(crate) fn hint_of(key: Key) -> u8 {
    (rank(key) & 0xff) as u8
}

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

/// Whether a record's `bytes` name a tree of leaves ([`tree`]) rather than one list.
pub(crate) open spec fn is_tree(bytes: Seq<u8>) -> bool {
    shape_of(bytes) == LIST && bytes[2] == TREE
}

/// How many leaves the tree a record's `bytes` name has.
pub(crate) open spec fn leaves_of(bytes: Seq<u8>) -> int {
    u16_of(window(bytes, 16, 2)) as int
}

/// How many heads the tree a record's `bytes` name holds.
pub(crate) open spec fn total_of(bytes: Seq<u8>) -> int {
    u32_of(window(bytes, 4, 4)) as int
}

/// The directory of the tree a record's `bytes` name, as `owned` holds it.
pub(crate) open spec fn dir_of(owned: Map<nat, u8>, bytes: Seq<u8>) -> Seq<u8> {
    dir_bytes(owned, base_of(bytes))
}

/// The places a record's `bytes`, at `at`, names, in order, its tree's directory as `owned`
/// holds it.
pub(crate) open spec fn places_of(bytes: Seq<u8>, at: u64, owned: Map<nat, u8>) -> Seq<Place> {
    let shape = shape_of(bytes);
    if shape == ONE {
        seq![Place::Record { from: 1, slot: Slot::Full, at }]
    } else if shape == TWO {
        seq![Place::Record { from: 1, slot: Slot::Compact, at }, Place::Record { from: 12, slot: Slot::Compact, at }]
    } else if is_tree(bytes) {
        tree_places(dir_of(owned, bytes), leaves_of(bytes))
    } else if shape == LIST {
        Seq::new(len_of(bytes) as nat, |i: int| entry_at(base_of(bytes), i))
    } else {
        Seq::empty()
    }
}

/// The places node `node`'s record names, in order.
pub(crate) open spec fn places<M>(store: &Store<M>, node: int) -> Seq<Place> {
    places_of(store.record_bytes(node), store.spec_record_at(node) as u64, store.owned())
}

/// The bytes of node `node`'s head at `place`.
pub(crate) open spec fn bytes_at<M>(store: &Store<M>, node: int, place: Place) -> Seq<u8> {
    match place {
        Place::Record { from, slot, .. } => store.record_bytes(node).subrange(from as int, from + slot.size()),
        Place::Listed { at } => bytes_of(store.owned(), at as nat, FULL as nat),
    }
}

/// Where the list a record's `bytes` name lies: its class's extent at its offset, or its tree's
/// directory and leaves, as `owned` holds the directory.
pub(crate) open spec fn in_list(owned: Map<nat, u8>, bytes: Seq<u8>, a: int) -> bool {
    if is_tree(bytes) {
        in_tree(owned, base_of(bytes), leaves_of(bytes), a)
    } else {
        &&& shape_of(bytes) == LIST
        &&& base_of(bytes) <= a < base_of(bytes) + size_of(bytes[2] as int)
    }
}

/// A list the record's `bytes` name is an extent of its class the graph owns, with room for its
/// heads; a tree's directory is a page the graph owns, naming its leaves and as many heads as
/// the record counts.
pub(crate) open spec fn list_ok<M>(store: &Store<M>, bytes: Seq<u8>) -> bool {
    if is_tree(bytes) {
        &&& dir_ok(store, base_of(bytes), leaves_of(bytes))
        &&& total_of(bytes) == start(dir_of(store.owned(), bytes), leaves_of(bytes))
    } else {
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
}

/// The directory of a node's tree names, for each leaf, the rank of its first head.
pub(crate) open spec fn ranks_named<M>(store: &Store<M>, node: int, heads: Seq<Head>) -> bool {
    let bytes = store.record_bytes(node);
    let d = dir_of(store.owned(), bytes);
    is_tree(bytes) ==> forall|k: int| 0 <= k < leaves_of(bytes)
        ==> #[trigger] leaf_rank(d, k) == rank_of(heads[start(d, k)].spec_key())
}

/// How many keys more a record's `bytes` have room for: as many as its tree can take leaves, one
/// for each, or as a tree of two leaves could.
pub(crate) open spec fn room_of(bytes: Seq<u8>) -> int {
    if is_tree(bytes) { LEAVES - leaves_of(bytes) } else { LEAVES - 2 }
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

/// A key's place in the order of a node's heads: by label, then out, in and undirected.
pub(crate) open spec fn rank_of(key: Key) -> int {
    key.label_of().number() * 4 + key.direction_of().bit_of()
}

/// The rank of the key of a head whose first bytes are `bytes`.
pub(crate) open spec fn rank_in(bytes: Seq<u8>) -> int {
    u16_of(window(bytes, 0, 2)) * 4 + (bytes[2] & 3)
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
    &&& ranks_named(store, node, heads)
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
    &&& ranks_named(store, node, heads)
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
        ranks_named(store, node, heads),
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
    forall|a: nat| #[trigger] before.contains_key(a) && !in_list(before, bytes, a as int)
        ==> after.contains_key(a) && after[a] == before[a]
}

/// Every byte of the list a record's bytes `now` name, as `after` holds its directory, is one of
/// the list `was` named, as `before` held it, or one the graph did not own: a new list is a new
/// extent.
pub(crate) open spec fn fresh_list(after: Map<nat, u8>, now: Seq<u8>, before: Map<nat, u8>, was: Seq<u8>) -> bool {
    forall|a: int| #[trigger] in_list(after, now, a) ==> in_list(before, was, a) || !before.contains_key(a as nat)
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

/// The `len` entries of a list copied from `from` to `to` are as they were.
pub(crate) proof fn lemma_entries_moved(after: Map<nat, u8>, before: Map<nat, u8>, to: int, from: int, len: int)
    requires
        0 <= len,
        0 <= to,
        0 <= from,
        bytes_of(after, to as nat, (STRIDE * len) as nat) == bytes_of(before, from as nat, (STRIDE * len) as nat),
    ensures
        forall|i: int| 0 <= i < len ==> #[trigger] bytes_of(after, (to + STRIDE * i) as nat, FULL as nat)
            == bytes_of(before, (from + STRIDE * i) as nat, FULL as nat),
{
    let n = (STRIDE * len) as nat;
    assert forall|i: int| 0 <= i < len implies #[trigger] bytes_of(after, (to + STRIDE * i) as nat, FULL as nat)
        == bytes_of(before, (from + STRIDE * i) as nat, FULL as nat) by {
        assert(STRIDE * i + FULL <= n) by (nonlinear_arith)
            requires 0 <= i < len, n == STRIDE * len;
        lemma_window(after, to as nat, n, (STRIDE * i) as nat, FULL as nat);
        lemma_window(before, from as nat, n, (STRIDE * i) as nat, FULL as nat);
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
        !is_tree(before.record_bytes(node)),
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
                        lemma_places_apart(before, labels, node, heads, i, j);
                        assert(aj + FULL <= at || at + FULL <= aj) by {
                            if !(aj + FULL <= at || at + FULL <= aj) {
                                let x = if at <= aj { aj as int } else { at as int };
                                assert(in_place(named[i], x) && in_place(named[j], x));
                            }
                        }
                        lemma_outside(before.owned(), at as int, bytes, aj as int, FULL as int);
                        assert(later[j] == heads[j]);
                    }
                } else {
                    assert(false);
                }
            }
        },
    }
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
    &&& after.spare() + 2 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() && i != node ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& room_of(after.record_bytes(node)) + 1 >= room_of(before.record_bytes(node))
    &&& after.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
        == before.record_bytes(node).subrange(RECORD as int, NODE_RECORD as int)
    &&& kept_apart(after.owned(), before.owned(), before.record_bytes(node))
    &&& fresh_list(after.owned(), after.record_bytes(node), before.owned(), before.record_bytes(node))
    &&& exists|at: (Seq<Head>, int)| #[trigger] made_as(after, before, labels, node, heads, b, at)
}

/// Node `node`'s heads, now `at.0`, hold what `heads` held, with `b`'s at `at.1`.
pub(crate) open spec fn made_as<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, b: Bucket, at: (Seq<Head>, int)) -> bool {
    &&& 0 <= at.1 <= heads.len()
    &&& tidy(after, labels, node, at.0)
    &&& contents(after, labels, node, at.0) == contents(before, labels, node, heads)
        .insert(at.1, b.head_of().held(b.place_of().slot_of(), width_for(labels, b.head_of())))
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
        assert(0 <= x <= 2 && 0 <= y <= 2);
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
        !is_tree(rb),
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
            ==> in_list(store.owned(), store.record_bytes(node), x) && store.owned().contains_key(x as nat),
        is_tree(store.record_bytes(node)) ==> forall|x: int| #[trigger] in_place(places(store, node)[i], x)
            ==> !(base_of(store.record_bytes(node)) <= x < base_of(store.record_bytes(node)) + PAGE),
{
    let rb = store.record_bytes(node);
    if is_tree(rb) {
        tree::lemma_tree_place(store, labels, node, heads, i);
    } else if shape_of(rb) == LIST {
        lemma_entry_owned(store, rb, i);
        assert(STRIDE * i <= STRIDE * len_of(rb)) by (nonlinear_arith)
            requires 0 <= i < len_of(rb), STRIDE == 24;
        assert forall|x: int| #[trigger] in_place(places(store, node)[i], x)
            implies in_list(store.owned(), rb, x) && store.owned().contains_key(x as nat) by {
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
    if is_tree(rb) {
        tree::lemma_tree_place(store, labels, node, heads, i);
        tree::lemma_tree_place(store, labels, node, heads, j);
    } else if shape_of(rb) == LIST {
        assert(STRIDE * i < STRIDE * len_of(rb) && STRIDE * j < STRIDE * len_of(rb)) by (nonlinear_arith)
            requires 0 <= i < len_of(rb), 0 <= j < len_of(rb), STRIDE == 24;
        assert(STRIDE * i + STRIDE <= STRIDE * j || STRIDE * j + STRIDE <= STRIDE * i) by (nonlinear_arith)
            requires 0 <= i, 0 <= j, i != j, STRIDE == 24;
    }
}

/// A node whose record names a list or a tree has its heads in full slots of the graph's bytes.
pub(crate) proof fn lemma_listed_slot<M>(store: &Store<M>, labels: &Labels, node: int, heads: Seq<Head>, i: int)
    requires
        tidy(store, labels, node, heads),
        shape_of(store.record_bytes(node)) == LIST,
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
pub(crate) proof fn lemma_places_kept<M>(after: &Store<M>, before: &Store<M>, node: int)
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
pub(crate) proof fn lemma_list_owned<M>(store: &Store<M>, rb: Seq<u8>)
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
                let j = choose|j: int| 0 <= j < leaves_of(rb) && #[trigger] tree::leaf_base(d, j) <= a < tree::leaf_base(d, j) + PAGE;
                assert(tree::leaf_count(d, j) >= 1);
                assert(store.owned().dom().contains(a as nat));
            } else {
                assert(store.owned().dom().contains(a as nat));
            }
        } else {
            assert(store.owned().dom().contains(a as nat));
        }
    }
}

/// A record that names a tree whose directory is as it was names the places and list it named.
pub(crate) proof fn lemma_dir_held<M>(after: &Store<M>, before: &Store<M>, node: int)
    requires
        after.spec_record_at(node) == before.spec_record_at(node),
        after.record_bytes(node) == before.record_bytes(node),
        is_tree(before.record_bytes(node)) ==> forall|a: nat| base_of(before.record_bytes(node)) <= a < base_of(before.record_bytes(node)) + PAGE
            ==> #[trigger] after.owned().contains_key(a) && after.owned()[a] == before.owned()[a],
    ensures
        places(after, node) == places(before, node),
        forall|x: int| #[trigger] in_list(after.owned(), after.record_bytes(node), x) == in_list(before.owned(), before.record_bytes(node), x),
        is_tree(before.record_bytes(node)) ==> dir_of(after.owned(), after.record_bytes(node)) == dir_of(before.owned(), before.record_bytes(node)),
{
    let rb = before.record_bytes(node);
    if is_tree(rb) {
        assert(0 <= base_of(rb));
        tree::lemma_dir_same(after.owned(), before.owned(), base_of(rb));
    }
}

/// A list or tree, right in `before`, is right in `after`, which names it alike and still owns
/// its bytes.
pub(crate) proof fn lemma_list_held<M>(after: &Store<M>, before: &Store<M>, rb: Seq<u8>)
    requires
        list_ok(before, rb),
        is_tree(rb) ==> dir_of(after.owned(), rb) == dir_of(before.owned(), rb),
        forall|a: nat| #[trigger] in_list(before.owned(), rb, a as int) && before.owned().contains_key(a)
            ==> after.owned().contains_key(a),
    ensures
        list_ok(after, rb),
{
    if is_tree(rb) {
        let dir = base_of(rb);
        let n = leaves_of(rb);
        let d = dir_of(before.owned(), rb);
        assert forall|a: nat| dir <= a < dir + PAGE implies #[trigger] after.owned().dom().contains(a) by {
            assert(before.owned().dom().contains(a));
            assert(in_list(before.owned(), rb, a as int));
        }
        assert forall|k: int| 0 <= k < n implies {
            &&& 1 <= #[trigger] tree::leaf_count(d, k) <= MOST
            &&& tree::leaf_base(d, k) != dir
            &&& owned(after.owned(), tree::leaf_base(d, k), PAGE as int)
        } by {
            assert(tree::leaf_count(d, k) >= 1);
            assert forall|a: nat| tree::leaf_base(d, k) <= a < tree::leaf_base(d, k) + PAGE implies #[trigger] after.owned().dom().contains(a) by {
                assert(before.owned().dom().contains(a));
                assert(tree::in_leaves(d, n, a as int));
                assert(in_list(before.owned(), rb, a as int));
            }
        }
    } else if shape_of(rb) == LIST {
        assert forall|a: nat| base_of(rb) <= a < base_of(rb) + size_of(rb[2] as int) implies #[trigger] after.owned().dom().contains(a) by {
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
        a[2] == b[2],
        forall|x: int| #[trigger] in_list(owned, a, x) == in_list(owned, b, x),
        forall|from: int, to: int| 0 <= from <= to <= RECORD ==> #[trigger] a.subrange(from, to) == b.subrange(from, to),
{
    assert(a[0] == b[0] && a[1] == b[1] && a[2] == b[2]);
    assert(window(a, 8, 8) =~= window(b, 8, 8));
    assert(window(a, 4, 4) =~= window(b, 4, 4));
    assert(window(a, 16, 2) =~= window(b, 16, 2));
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

    /// The node has no buckets, as read.
    pub(crate) closed spec fn is_bare(&self) -> bool {
        shape_of(self.bytes@) == EMPTY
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
        &&& shape_of(self.bytes@) == LIST && !is_tree(self.bytes@) ==> {
            &&& store.owns(base_of(self.bytes@), STRIDE * len_of(self.bytes@))
            &&& base_of(self.bytes@) + STRIDE * len_of(self.bytes@) <= u64::MAX
        }
        &&& is_tree(self.bytes@) ==> list_ok(store, self.bytes@)
    }

    /// How many keys' buckets more the node can take, as [`room_of`] says.
    pub(crate) closed spec fn room(&self) -> int {
        room_of(self.bytes@)
    }

    /// How many heads the record names.
    pub(crate) closed spec fn count(&self) -> int {
        if is_tree(self.bytes@) {
            total_of(self.bytes@)
        } else {
            places_of(self.bytes@, self.at, Map::empty()).len() as int
        }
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
            list_ok(store, store.record_bytes(self.node_of())),
        ensures
            self.count() == places(store, self.node_of()).len(),
    {
        self.lemma_read(store);
        if is_tree(self.bytes@) {
            let d = dir_of(store.owned(), self.bytes@);
            tree::lemma_start(d, 0, leaves_of(self.bytes@));
        }
    }

    /// Read from the store, the record has the room its node's record has.
    pub(crate) proof fn lemma_room<M>(&self, store: &Store<M>)
        requires
            self.read_from(store),
        ensures
            self.room() == room_of(store.record_bytes(self.node_of())),
    {
        self.lemma_read(store);
    }

    /// Read from the store, the record names what its node's record does.
    proof fn lemma_read<M>(&self, store: &Store<M>)
        requires
            self.read_from(store),
        ensures
            shape_of(self.bytes@) == shape_of(store.record_bytes(self.node_of())),
            len_of(self.bytes@) == len_of(store.record_bytes(self.node_of())),
            base_of(self.bytes@) == base_of(store.record_bytes(self.node_of())),
            self.bytes@[2] == store.record_bytes(self.node_of())[2],
            is_tree(self.bytes@) == is_tree(store.record_bytes(self.node_of())),
            leaves_of(self.bytes@) == leaves_of(store.record_bytes(self.node_of())),
            total_of(self.bytes@) == total_of(store.record_bytes(self.node_of())),
            self.room() == room_of(store.record_bytes(self.node_of())),
            places_of(self.bytes@, self.at, store.owned()) == places(store, self.node_of()),
            list_ok(store, self.bytes@) == list_ok(store, store.record_bytes(self.node_of())),
            forall|a: int| #[trigger] in_list(store.owned(), self.bytes@, a) == in_list(store.owned(), store.record_bytes(self.node_of()), a),
    {
        let rb = store.record_bytes(self.node@);
        let b = self.bytes@;
        assert(b[0] == rb[0] && b[1] == rb[1] && b[2] == rb[2]);
        assert(window(b, 8, 8) =~= window(rb, 8, 8));
        assert(window(b, 4, 4) =~= window(rb, 4, 4));
        assert(window(b, 16, 2) =~= window(rb, 16, 2));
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
                &&& self.names(store, #[trigger] places(store, self.node_of())[i])
                &&& held(store, self.node_of(), Bucket::of(places(store, self.node_of())[i], heads[i]))
            },
            forall|b: Bucket| self.names(store, b.place_of()) && #[trigger] held(store, self.node_of(), b)
                ==> exists|i: int| 0 <= i < heads.len() && places(store, self.node_of())[i] == b.place_of()
                    && heads[i] == b.head_of(),
    {
        let node = self.node@;
        let rb = store.record_bytes(node);
        let ps = places(store, node);
        self.lemma_read(store);
        if shape_of(rb) == LIST && !is_tree(rb) {
            assert(STRIDE * len_of(rb) <= size_of(rb[2] as int));
        }
        assert forall|i: int| 0 <= i < heads.len() implies {
            &&& self.names(store, #[trigger] places(store, self.node_of())[i])
            &&& held(store, self.node_of(), Bucket::of(places(store, self.node_of())[i], heads[i]))
        } by {
            assert(entry_ok(store, labels, node, heads, i));
            Bucket::lemma_of(ps[i], heads[i]);
            if is_tree(rb) {
                tree::lemma_tree_place(store, labels, node, heads, i);
                if let Place::Listed { at } = ps[i] {
                    assert(in_place(ps[i], at as int));
                    assert forall|x: nat| at <= x < at + FULL implies #[trigger] store.owned().dom().contains(x) by {
                        assert(in_place(ps[i], x as int));
                    }
                }
            } else if shape_of(rb) == LIST {
                assert(ps[i] == entry_at(base_of(rb), i));
                lemma_entry_owned(store, rb, i);
            }
        }
        assert forall|b: Bucket| self.names(store, b.place_of()) && #[trigger] held(store, node, b)
            implies exists|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of() by {
            let place = b.place_of();
            let i = if is_tree(rb) {
                choose|i: int| 0 <= i < ps.len() && place == #[trigger] ps[i]
            } else if shape_of(rb) == LIST {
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
            !is_tree(self.bytes@),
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
            !is_tree(self.bytes@),
            ranked(store, self.node_of(), heads),
            0 <= i <= len_of(self.bytes@),
            forall|j: int| 0 <= j < i ==> #[trigger] rank_of(heads[j].spec_key()) < rank_of(key),
            forall|j: int| i <= j < len_of(self.bytes@) ==> #[trigger] rank_of(heads[j].spec_key()) >= rank_of(key),
            i < len_of(self.bytes@) ==> heads[i].spec_key() != key,
        ensures
            forall|b: Bucket| self.names(store, b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    {
        self.lemma_entries(store, heads);
        let len = len_of(self.bytes@);
        let base = base_of(self.bytes@);
        assert forall|b: Bucket| self.names(store, b.place_of()) && held(store, self.node_of(), b)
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

    /// A bucket a record naming a tree names and holds is the head written at its place.
    proof fn lemma_named_held<M>(&self, store: &Store<M>, heads: Seq<Head>)
        requires
            self.read_from(store),
            self.lists_owned(store),
            is_tree(self.bytes@),
            ranked(store, self.node_of(), heads),
        ensures
            forall|b: Bucket| self.names(store, b.place_of()) && #[trigger] held(store, self.node_of(), b)
                ==> exists|i: int| 0 <= i < heads.len() && places(store, self.node_of())[i] == b.place_of()
                    && heads[i] == b.head_of(),
    {
        let node = self.node@;
        let ps = places(store, node);
        let d = dir_bytes(store.owned(), base_of(self.bytes@));
        let n = leaves_of(self.bytes@);
        self.lemma_read(store);
        tree::lemma_start(d, 0, n);
        assert forall|b: Bucket| self.names(store, b.place_of()) && #[trigger] held(store, node, b)
            implies exists|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of() by {
            let place = b.place_of();
            let i = choose|i: int| 0 <= i < ps.len() && place == #[trigger] ps[i];
            let kj = tree::lemma_tree_at(d, n, i);
            assert(b.head_of().fits(Slot::Full));
            assert(heads[i].fits(ps[i].slot_of()));
            Head::lemma_unique(b.head_of(), heads[i], Slot::Full, bytes_at(store, node, place));
        }
    }

    /// Whether the record names `place` as one of its heads'.
    pub(crate) closed spec fn names<M>(&self, store: &Store<M>, place: Place) -> bool {
        let bytes = self.bytes@;
        if is_tree(bytes) {
            let ps = places_of(bytes, self.at, store.owned());
            exists|i: int| 0 <= i < ps.len() && place == #[trigger] ps[i]
        } else {
            match shape_of(bytes) {
                ONE => place == Place::Record { from: 1, slot: Slot::Full, at: self.at },
                TWO => place == Place::Record { from: 1, slot: Slot::Compact, at: self.at }
                    || place == Place::Record { from: 12, slot: Slot::Compact, at: self.at },
                LIST => exists|i: int| 0 <= i < len_of(bytes) && place == #[trigger] entry_at(base_of(bytes), i),
                _ => false,
            }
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
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(store, b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(store, b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    pub(crate) fn find<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        match self.shape() {
            ONE => self.head(store, Slot::Full, 1, key),
            TWO => match self.head(store, Slot::Compact, 1, key) {
                Some(b) => Some(b),
                None => self.head(store, Slot::Compact, 12, key),
            },
            LIST if self.bytes[2] == TREE => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.leafed(store, key)
            }
            LIST => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads));
                self.listed(store, key)
            }
            _ => None,
        }
    }

    /// The bucket of `key` in the record's tree, if its head is there: the tree finds the only
    /// place it can be.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            is_tree(self.bytes@),
            ranked(store, self.node_of(), heads),
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(store, b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(store, b.place_of()) && held(store, self.node_of(), b)
                ==> #[trigger] b.head_of().spec_key() != key,
    ))]
    fn leafed<M: Memory>(&self, store: &Store<M>, key: Key) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost node = self.node@;
            let ghost dir = base_of(self.bytes@);
            let ghost n = leaves_of(self.bytes@);
            let ghost ps = places(store, node);
            self.lemma_read(store);
            tree::lemma_holds_of(store, node, heads);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let found = tree::find(store, self.dir(), self.leaves(), rank(key));
        let Some(at) = found else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_named_held(store, heads);
                assert forall|b: Bucket| self.names(store, b.place_of()) && held(store, node, b)
                    implies #[trigger] b.head_of().spec_key() != key by {
                    let i = choose|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of();
                    assert(rank_of(heads[i].spec_key()) != rank_of(key));
                }
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g = choose|g: int| 0 <= g < heads.len()
                && #[trigger] tree_places(dir_bytes(store.owned(), dir), n)[g] == (Place::Listed { at })
                && forall|h: int| 0 <= h < heads.len() && h != g ==> #[trigger] rank_of(heads[h].spec_key()) != rank_of(key);
            let ghost kj = tree::lemma_holds_at(store, dir, n, heads, g);
        }
        let mut bytes = [0; FULL];
        store.read(at, &mut bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            heads[g].lemma_names(Slot::Full, bytes@, key);
            self.lemma_named_held(store, heads);
            assert forall|b: Bucket| self.names(store, b.place_of()) && held(store, node, b) && !names_of(bytes@, key)
                implies #[trigger] b.head_of().spec_key() != key by {
                let i = choose|i: int| 0 <= i < heads.len() && ps[i] == b.place_of() && heads[i] == b.head_of();
                if i != g {
                    assert(rank_of(heads[i].spec_key()) != rank_of(key));
                }
            }
        }
        if !Head::names(&bytes, key) {
            return None;
        }
        let head = Head::decode(Slot::Full, &bytes)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            Head::lemma_unique(head, heads[g], Slot::Full, bytes@);
            assert(self.names(store, Place::Listed { at }));
        }
        Some(Bucket::new(Place::Listed { at }, head))
    }

    /// The tree's directory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == base_of(self.bytes@),
    ))]
    fn dir(&self) -> u64 {
        le::u64_at(&self.bytes, 8)
    }

    /// How many leaves the tree has.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == leaves_of(self.bytes@),
    ))]
    fn leaves(&self) -> u16 {
        le::u16_at(&self.bytes, 16)
    }

    /// How many heads the tree holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == total_of(self.bytes@),
    ))]
    fn total(&self) -> u32 {
        le::u32_at(&self.bytes, 4)
    }

    /// How many heads the record names.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == self.count(),
    ))]
    pub(crate) fn len(&self) -> u32 {
        match self.shape() {
            ONE => 1,
            TWO => 2,
            LIST if self.bytes[2] == TREE => self.total(),
            LIST => u32::from(self.list().0),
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
    pub(crate) fn nth<M: Memory>(&self, store: &Store<M>, i: u32) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = store.record_bytes(self.node@);
            assert(self.bytes@[0] == rb[0] && self.bytes@[1] == rb[1]);
            assert(window(self.bytes@, 8, 8) == window(rb, 8, 8));
            assert(places(store, self.node@) == places_of(self.bytes@, self.at, store.owned()));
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
            LIST if self.bytes[2] == TREE => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_read(store);
                    let d = dir_bytes(store.owned(), base_of(self.bytes@));
                    let kj = tree::lemma_tree_at(d, leaves_of(self.bytes@), i as int);
                    tree::lemma_leaf_base(d, kj.0);
                    tree::lemma_in_page(kj.1);
                    assert forall|a: nat| tree::leaf_base(d, kj.0) + STRIDE * kj.1 <= a < tree::leaf_base(d, kj.0) + STRIDE * kj.1 + FULL
                        implies #[trigger] store.owned().dom().contains(a) by {}
                }
                let at = tree::nth(store, self.dir(), self.leaves(), i);
                let mut bytes = [0; FULL];
                store.read(at, &mut bytes);
                match Head::decode(Slot::Full, &bytes) {
                    Some(h) => Some(Bucket::new(Place::Listed { at }, h)),
                    None => None,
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
            !is_tree(self.bytes@),
            ranked(store, self.node_of(), heads),
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(store, b.place_of()) && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| self.names(store, b.place_of()) && held(store, self.node_of(), b)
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
        if let Some(j) = self.hinted(len, key) {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            let hit = self.entry(store, (base, len), j, key);
            if hit.is_some() {
                return hit;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let i = extent::seek(store, base, len, rank(key));
        if i < len {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            let hit = self.entry(store, (base, len), i, key);
            if hit.is_some() {
                return hit;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_absent(store, heads, key, i as int);
        }
        None
    }

    /// Which of the list's first [`HINTS`] heads the record's hint bytes say is of `key`, if one
    /// is: a guess the caller checks, since a removal may leave the hints behind.
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves the indices in bounds"
    )]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(j) ==> j < len,
    ))]
    fn hinted(&self, len: u8, key: Key) -> Option<u8> {
        if len > HINTS {
            return None;
        }
        let want = hint_of(key);
        let mut j: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= len,
                len <= HINTS,
            decreases len - j,
        ))]
        while j < len {
            if self.bytes[extent::hint_at(j)] == want {
                return Some(j);
            }
            j += 1;
        }
        None
    }

    /// The bucket of the `i`-th head of the list at `list` (its base and length), if that head is
    /// of `key`.
    #[expect(clippy::unused_self, reason = "the record is named only by the proof")]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            shape_of(self.bytes@) == LIST,
            !is_tree(self.bytes@),
            ranked(store, self.node_of(), heads),
            list.0 == base_of(self.bytes@),
            list.1 == len_of(self.bytes@),
            i < list.1,
        ensures
            r matches Some(b) ==> b.head_of().spec_key() == key && self.names(store, b.place_of()) && held(store, self.node_of(), b),
            r is None ==> heads[i as int].spec_key() != key,
    ))]
    fn entry<M: Memory>(
        &self,
        store: &Store<M>,
        list: (u64, u8),
        i: u8,
        key: Key,
    ) -> Option<Bucket> {
        let base = list.0;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_entries(store, heads);
        }
        let at = base + u64::from(i) * STRIDE;
        let mut bytes = [0; FULL];
        store.read(at, &mut bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let len = list.1;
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
                assert(self.names(store, Place::Listed { at }));
                Head::lemma_unique(found, heads[i as int], Slot::Full, bytes@);
            }
            return Some(Bucket::new(Place::Listed { at }, found));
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
