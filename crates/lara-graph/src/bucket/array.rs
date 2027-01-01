//! Array buckets: a sorted array in one slab extent, `[targets; cap][values; cap]`.

#[cfg(verus_keep_ghost)]
use super::head::FULL;
use super::hub;
#[cfg(verus_keep_ghost)]
use super::hub::{hub_set, leaf_cap_of};
#[cfg(verus_keep_ghost)]
use super::model::{
    bucket_ok, bucket_set, lemma_changed_in, lemma_changed_sits, lemma_changed_then,
    lemma_kept_changed, stored, took_edge,
};
#[cfg(verus_keep_ghost)]
use super::pairs;
use super::run;
#[cfg(verus_keep_ghost)]
use super::run::{arrays_wf, lemma_same_edges, run_edges};
use super::search::{among, nth};
use super::{ARRAY_MAX, BODY, Bucket, LINE, Scratch, Tier, Want};
#[cfg(verus_keep_ghost)]
use super::{
    Head, Place, changed, in_place, kept_but, lemma_changed, lemma_saved_apart,
    lemma_sorted_insert, records_kept, saved, sits, sorted,
};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::Width;
use crate::store::ids::{Ids, Targets};
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{NODE_RECORD, PAGE, SLAB_CLASSES, lemma_sizes_rise, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

/// The bytes of an extent of class `c` an array uses: all of it, but a page's [`BODY`], so that
/// an array holds no more than a hub's leaf.
pub(super) open spec fn room_of(c: int) -> int {
    if c == SLAB_CLASSES { BODY as int } else { size_of(c) as int }
}

/// How many edges an extent of class `c` holds with values of `width` bytes.
pub(super) open spec fn cap_of(c: int, width: int, ids: Ids) -> int {
    room_of(c) / (ids.size() + width)
}

/// The arrays of an array head with values of `width` bytes: its targets, then its values.
pub(super) open spec fn arrays_of(head: Head, width: int) -> (u64, u64) {
    match head.tier {
        Tier::Array { class, at, ids, .. } => extent_arrays(class, at, width, ids),
        _ => (0, 0),
    }
}

/// The arrays of an extent of `class` at `at` with values of `width` bytes: its targets, then its
/// values.
pub(super) open spec fn extent_arrays(class: Class, at: u64, width: int, ids: Ids) -> (u64, u64) {
    (at, (at + ids.off(cap_of(class.id(), width, ids))) as u64)
}

/// The edges an array head's arrays hold, with values of `width` bytes, in order.
pub(super) open spec fn array_edges<M: Memory>(store: &Store<M>, head: Head, width: int) -> Seq<(u32, Seq<u8>)> {
    match head.tier {
        Tier::Array { count, ids, .. } => run_edges(store, arrays_of(head, width), count as int, width, ids),
        _ => Seq::empty(),
    }
}

/// How wide the targets of an inline or array head are.
pub(super) open spec fn ids_of(head: Head) -> Ids {
    match head.tier {
        Tier::Inline { ids, .. } | Tier::Array { ids, .. } => ids,
        Tier::Hub { .. } => Ids::Long,
    }
}

/// The bytes of an array head's extent.
pub(super) open spec fn extent_set(head: Head) -> Set<nat> {
    match head.tier {
        Tier::Array { class, at, .. } => Set::<nat>::range(at as nat, (at + size_of(class.id())) as nat),
        _ => Set::empty(),
    }
}

/// An array head's extent is the graph's and holds its edges, sorted, with values of `width`
/// bytes.
pub(super) open spec fn array_ok<M: Memory>(store: &Store<M>, head: Head, width: int) -> bool {
    head.tier matches Tier::Array { count, class, at, ids } && {
        &&& class.valid()
        &&& 0 <= width <= MAX_WIDTH
        &&& store.owns(at as int, size_of(class.id()) as int)
        &&& at + size_of(class.id()) <= u64::MAX
        &&& count <= cap_of(class.id(), width, ids)
        &&& class.id() == SLAB_CLASSES ==> at % PAGE == 0
        &&& sorted(array_edges(store, head, width))
    }
}

/// A right array holds at most half as many edges as its extent has bytes.
pub(super) proof fn lemma_array_few<M: Memory>(store: &Store<M>, head: Head, width: int)
    requires
        array_ok(store, head, width),
    ensures
        2 * array_edges(store, head, width).len() <= extent_set(head).len(),
{
    broadcast use vstd::set_lib::range_set_properties;
    if let Tier::Array { count, class, at, ids } = head.tier {
        let (room, size) = (room_of(class.id()), size_of(class.id()) as int);
        assert(room <= size);
        let z = ids.size();
        assert(2 * count <= room) by (nonlinear_arith)
            requires
                count <= room / (z + width),
                0 <= width,
                z >= 2,
                0 <= room;
        assert(extent_set(head).len() == size);
    }
}

/// A right array whose extent's bytes are all kept is the same array, holding the same edges.
pub(super) proof fn lemma_array_frame<M: Memory>(after: &Store<M>, before: &Store<M>, head: Head, width: int)
    requires
        array_ok(before, head, width),
        forall|x: nat| #[trigger] extent_set(head).contains(x)
            ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x],
    ensures
        array_ok(after, head, width),
        array_edges(after, head, width) == array_edges(before, head, width),
{
    if let Tier::Array { count, class, at, ids } = head.tier {
        lemma_arrays(before, head, width, count as int);
        let (t, v) = arrays_of(head, width);
        assert forall|x: nat| at <= x < at + size_of(class.id()) implies #[trigger] after.owned().dom().contains(x) by {
            assert(extent_set(head).contains(x));
        }
        assert forall|x: nat| t <= x < t + ids.off(count as int) implies #[trigger] after.owned()[x] == before.owned()[x] by {
            assert(extent_set(head).contains(x));
        }
        assert forall|x: nat| v <= x < v + width * count implies #[trigger] after.owned()[x] == before.owned()[x] by {
            assert(extent_set(head).contains(x));
        }
        lemma_same_edges(after, before, (t, v), count as int, width, ids);
    }
}

/// The arrays of an array head hold `count` of its edges, apart from each other within its
/// extent, when `count` is at most its capacity.
pub(super) proof fn lemma_arrays<M: Memory>(store: &Store<M>, head: Head, width: int, count: int)
    requires
        head.tier matches Tier::Array { class, at, ids, .. } && {
            &&& class.valid()
            &&& 0 <= width <= MAX_WIDTH
            &&& store.owns(at as int, size_of(class.id()) as int)
            &&& at + size_of(class.id()) <= u64::MAX
            &&& 0 <= count <= cap_of(class.id(), width, ids)
        },
    ensures
        arrays_wf(store, arrays_of(head, width), count, width, ids_of(head)),
        head.tier matches Tier::Array { class, at, ids, .. } && {
            let (t, v) = arrays_of(head, width);
            &&& t == at
            &&& at + ids.off(count) <= v
            &&& v + width * count <= at + size_of(class.id())
        },
{
    if let Tier::Array { class, at, ids, .. } = head.tier {
        lemma_extent(store, class, at, width, count, ids);
    }
}

/// The arrays of an extent of `class` at `at` hold `count` edges, apart from each other within
/// it, when `count` is at most its capacity.
pub(super) proof fn lemma_extent<M: Memory>(store: &Store<M>, class: Class, at: u64, width: int, count: int, ids: Ids)
    requires
        class.valid(),
        0 <= width <= MAX_WIDTH,
        store.owns(at as int, size_of(class.id()) as int),
        at + size_of(class.id()) <= u64::MAX,
        0 <= count <= cap_of(class.id(), width, ids),
    ensures
        arrays_wf(store, extent_arrays(class, at, width, ids), count, width, ids),
        ({
            let (t, v) = extent_arrays(class, at, width, ids);
            &&& t == at
            &&& at + ids.off(count) <= v
            &&& v + width * count <= at + size_of(class.id())
        }),
{
    class.lemma_valid();
    let size = size_of(class.id()) as int;
    let room = room_of(class.id());
    let cap = cap_of(class.id(), width, ids);
    assert(size <= 4096 && 0 <= room <= size);
    let z = ids.size();
    ids.lemma_off(count);
    ids.lemma_off(cap);
    assert(cap * (z + width) <= size && 0 <= cap) by (nonlinear_arith)
        requires cap == room / (z + width), 0 <= width, 0 <= room <= size, 2 <= z;
    assert(width * count <= width * cap && z * count + width * count <= cap * (z + width)) by (nonlinear_arith)
        requires 0 <= count <= cap, 0 <= width, 2 <= z;
    assert(z * cap + width * count <= size) by (nonlinear_arith)
        requires cap * (z + width) <= size, 0 <= count <= cap, 0 <= width, 2 <= z;
    assert(z * count <= z * cap) by (nonlinear_arith)
        requires 0 <= count <= cap, 2 <= z;
    let v = at + ids.off(cap);
    assert forall|a: nat| v <= a < v + width * count implies #[trigger] store.owned().dom().contains(a) by {
        assert(at <= a < at + size);
    }
    assert forall|a: nat| at <= a < at + ids.off(count) implies #[trigger] store.owned().dom().contains(a) by {
        assert(at <= a < at + size);
    }
}

/// `after` is `before` with a fresh extent of `class` at `at` taken, its other bytes as they were
/// but for those in `gone`, which may have been given back.
pub(super) open spec fn moved_out<M: Memory>(after: &Store<M>, before: &Store<M>, class: Class, at: u64, gone: Set<nat>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.spare() + 1 >= before.spare()
    &&& records_kept(after, before)
    &&& class.valid()
    &&& at % 16 == 0
    &&& at + size_of(class.id()) < 0x1000_0000_0000
    &&& class.id() == SLAB_CLASSES ==> at % PAGE == 0
    &&& after.owns(at as int, size_of(class.id()) as int)
    &&& forall|x: nat| at <= x < at + size_of(class.id()) ==> !#[trigger] before.owned().contains_key(x)
    &&& forall|x: nat| #[trigger] before.owned().contains_key(x) && !gone.contains(x)
        ==> after.owned().contains_key(x) && after.owned()[x] == before.owned()[x]
    &&& forall|x: nat| #[trigger] after.owned().contains_key(x) && !before.owned().contains_key(x)
        ==> at <= x < at + size_of(class.id())
}

/// A bucket whose array head names an extent `mid` moved out of `before`, and whose place is
/// apart from the bytes in `gone`, can be saved there: the store changed only in `gone` and the
/// new extent, which is apart from the place.
pub(super) proof fn lemma_moved_in<M: Memory>(mid: &Store<M>, before: &Store<M>, node: int, b: Bucket, gone: Set<nat>, width: int)
    requires
        b.head_of().tier matches Tier::Array { count, class, at, ids } && {
            &&& moved_out(mid, before, class, at, gone)
            &&& count <= cap_of(class.id(), width, ids)
        },
        0 <= width <= MAX_WIDTH,
        sorted(array_edges(mid, b.head_of(), width)),
        sits(before, node, b.place_of()),
        b.place_of() matches Place::Record { .. } ==> before.record_bytes(node).len() == NODE_RECORD,
        forall|x: nat| #[trigger] gone.contains(x) ==> !in_place(b.place_of(), x as int),
    ensures
        sits(mid, node, b.place_of()),
        b.place_of() matches Place::Record { .. } ==> mid.record_bytes(node).len() == NODE_RECORD,
        array_ok(mid, b.head_of(), width),
        kept_but(mid, before, gone + extent_set(b.head_of()), b.place_of()),
        forall|x: nat| #[trigger] extent_set(b.head_of()).contains(x)
            ==> !before.owned().contains_key(x) && !in_place(b.place_of(), x as int) && (gone + extent_set(b.head_of())).contains(x),
{
    let ext = extent_set(b.head_of());
    if let Tier::Array { class, at, .. } = b.head_of().tier {
        assert forall|x: nat| #[trigger] ext.contains(x) implies !before.owned().contains_key(x) && !in_place(b.place_of(), x as int) by {
            assert(at <= x < at + size_of(class.id()));
            if !(b.place_of() is Record) {
                let (p, len) = crate::bucket::span_of(b.place_of());
                if p <= x < p + len {
                    assert(before.owned().contains_key(x));
                }
            }
        }
        if !(b.place_of() is Record) {
            let (p, len) = crate::bucket::span_of(b.place_of());
            assert forall|x: nat| p <= x < p + len implies #[trigger] mid.owned().contains_key(x) by {
                assert(before.owned().contains_key(x) && !gone.contains(x));
            }
        }
    }
}

/// Saving an array head whose fresh extent holds its edges, over a store changed only in
/// `region` since `before`, changes the store only there and at the head's place, and leaves the
/// edges as they were.
pub(super) proof fn lemma_laid_out<M: Memory>(
    after: &Store<M>,
    mid: &Store<M>,
    before: &Store<M>,
    node: int,
    b: Bucket,
    region: Set<nat>,
    width: int,
)
    requires
        saved(after, mid, node, b),
        sits(mid, node, b.place_of()),
        b.place_of() matches Place::Record { .. } ==> mid.record_bytes(node).len() == NODE_RECORD,
        array_ok(mid, b.head_of(), width),
        forall|x: nat| #[trigger] extent_set(b.head_of()).contains(x) ==> !in_place(b.place_of(), x as int) && region.contains(x),
        mid.id() == before.id(),
        records_kept(mid, before),
        kept_but(mid, before, region, b.place_of()),
    ensures
        changed(after, before, node, b, region),
        array_ok(after, b.head_of(), width),
        array_edges(after, b.head_of(), width) == array_edges(mid, b.head_of(), width),
{
    let head = b.head_of();
    lemma_saved_apart(after, mid, node, b, extent_set(head));
    if let Tier::Array { count, class, at, ids } = head.tier {
        lemma_arrays(mid, head, width, count as int);
        assert forall|x: nat| at <= x < at + size_of(class.id()) implies #[trigger] after.owned()[x] == mid.owned()[x] by {
            assert(extent_set(head).contains(x));
        }
        lemma_same_edges(after, mid, arrays_of(head, width), count as int, width, ids);
    }
    lemma_changed(after, mid, before, node, b, region);
}

/// Entries of a target and a value, no more than fit a page's edges, fit its body.
proof fn lemma_paged(width: int, n: int, ids: Ids)
    requires
        0 <= width <= MAX_WIDTH,
        0 <= n <= leaf_cap_of(width, ids),
    ensures
        n * (ids.size() + width) <= BODY,
{
    let d = ids.size() + width;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(BODY as int, d);
    assert(n * d <= BODY) by (nonlinear_arith)
        requires n <= BODY as int / d, BODY == d * (BODY as int / d) + BODY as int % d, 0 <= BODY as int % d, d > 0;
}

/// An extent whose bytes hold `n` targets and values, no more than fit a page's edges,
/// has room for as many edges.
pub(super) proof fn lemma_roomy(c: int, width: int, n: int, ids: Ids)
    requires
        0 <= c <= SLAB_CLASSES,
        0 <= width <= MAX_WIDTH,
        0 <= n <= leaf_cap_of(width, ids),
        n * (ids.size() + width) <= size_of(c),
    ensures
        n <= cap_of(c, width, ids),
{
    let (room, d) = (room_of(c), ids.size() + width);
    lemma_paged(width, n, ids);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(room, d);
    assert(n <= room / d) by (nonlinear_arith)
        requires n * d <= room, room == d * (room / d) + room % d, room % d < d, d > 0;
}

} // verus!

/// How many edges an extent of `class` holds with values of `width` bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        class.valid(),
        width <= MAX_WIDTH,
    ensures
        r as int == cap_of(class.id(), width as int, ids),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no specification of `u64::try_from(usize)`; both are below 4096"
)]
pub(super) fn cap(class: Class, width: usize, ids: Ids) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        class.lemma_valid();
        let (room, d) = (room_of(class.id()), ids.size() + width);
        assert(0 <= room / d <= room) by (nonlinear_arith)
            requires 0 <= room, d >= 1;
    }
    let bytes = class.bytes();
    let room = if bytes < BODY { bytes } else { BODY };
    ids.edges_in(room, width) as u32
}

/// Where the values of an array of `class` at `at` start.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        class.valid(),
        width <= MAX_WIDTH,
        at + size_of(class.id()) <= u64::MAX,
    ensures
        r == at + ids.off(cap_of(class.id(), width as int, ids)),
))]
pub(super) fn values_of(class: Class, at: u64, width: usize, ids: Ids) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        class.lemma_valid();
        let cap = cap_of(class.id(), width as int, ids);
        assert(room_of(class.id()) <= size_of(class.id()));
        let z = ids.size();
        ids.lemma_off(cap);
        assert(z * cap <= size_of(class.id())) by (nonlinear_arith)
            requires cap == room_of(class.id()) / (z + width), width >= 0, z >= 2, room_of(class.id()) <= size_of(class.id());
    }
    at + ids.offset(cap(class, width, ids))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Where a read of an array's values, of `width` bytes each, starts, and where it ends or has
    /// read two cache lines: `None` when there are none outside the head, or a hub's.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
        requires
            self.ok(store, node, model),
            width == model.size(),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the store is for the proofs")
    )]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no specification of `u64::try_from(usize)`; widths are below 33"
    )]
    pub(crate) fn values_at<M: Memory>(
        &self,
        store: &Store<M>,
        width: usize,
    ) -> Option<(u64, u64)> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, model);
            self.lemma_ok(store, node, model);
        }
        match self.head.tier {
            Tier::Array {
                count,
                class,
                at,
                ids,
            } if width > 0 => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_arrays(store, self.head_of(), width as int, count as int);
                    assert(count * width <= 65535 * 32) by (nonlinear_arith)
                        requires count <= 65535, width <= 32;
                }
                let from = values_of(class, at, width, ids);
                let bytes = u64::from(count) * width as u64;
                Some((
                    from,
                    from.saturating_add(if bytes < 2 * LINE { bytes } else { 2 * LINE }),
                ))
            }
            Tier::Array { .. } | Tier::Hub { .. } | Tier::Inline { .. } => None,
        }
    }
}

/// Where the value of edge `i` of an array of `class` at `at` is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        class.valid(),
        width <= MAX_WIDTH,
        at + size_of(class.id()) <= u64::MAX,
        i < cap_of(class.id(), width as int, ids),
    ensures
        r == at + ids.off(cap_of(class.id(), width as int, ids)) + width * i,
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u64::try_from(usize)`; widths are below 33"
)]
pub(super) fn value_at(class: Class, at: u64, i: u32, width: usize, ids: Ids) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        class.lemma_valid();
        let cap = cap_of(class.id(), width as int, ids);
        assert(room_of(class.id()) <= size_of(class.id()));
        let z = ids.size();
        ids.lemma_off(cap);
        assert(z * cap + width * i <= size_of(class.id())) by (nonlinear_arith)
            requires cap == room_of(class.id()) / (z + width), width >= 0, z >= 2, 0 <= i < cap,
                room_of(class.id()) <= size_of(class.id());
        assert(i * width == width * i) by (nonlinear_arith);
    }
    values_of(class, at, width, ids) + u64::from(i) * width as u64
}

/// How many edges an array holds before its bucket becomes a hub: as many as fit a leaf, at
/// most [`ARRAY_MAX`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
    ensures
        r <= 2 * ARRAY_MAX,
        r <= leaf_cap_of(width as int, ids),
))]
pub(super) fn most(ids: Ids, width: usize) -> u32 {
    words_most(ids).min(hub::leaf_cap(ids, width))
}

/// How many targets an array holds at most, each `ids` wide.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= 2 * ARRAY_MAX,
))]
#[inline]
pub(super) const fn words_most(ids: Ids) -> u32 {
    match ids {
        Ids::Short => 2 * ARRAY_MAX,
        Ids::Long => ARRAY_MAX,
    }
}

/// Copies the `from.2` edges of the array of class `from.0` at `from.1`, with `edge` inserted at
/// index `i`, to a new extent of `to.0`, gives the old extent back, and returns the new one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        old(scratch).ready(),
        from.0.valid(),
        to.0.valid(),
        old(store).owns(from.1 as int, size_of(from.0.id()) as int),
        from.1 % 16 == 0,
        from.0.id() == SLAB_CLASSES ==> from.1 % PAGE == 0,
        from.1 + size_of(from.0.id()) <= u64::MAX,
        edge.2@.len() <= MAX_WIDTH,
        from.2 <= cap_of(from.0.id(), edge.2@.len() as int, to.1.0),
        from.2 < cap_of(to.0.id(), edge.2@.len() as int, to.1.1),
        to.1.0 is Short || to.1.1 is Long,
        to.1.1.holds(edge.1),
        edge.0 <= from.2,
    ensures
        moved_out(final(store), old(store), to.0, r, Set::<nat>::range(from.1 as nat, (from.1 + size_of(from.0.id())) as nat)),
        final(scratch).ready(),
        run_edges(final(store), extent_arrays(to.0, r, edge.2@.len() as int, to.1.1), from.2 + 1, edge.2@.len() as int, to.1.1)
            == run_edges(old(store), extent_arrays(from.0, from.1, edge.2@.len() as int, to.1.0), from.2 as int, edge.2@.len() as int, to.1.0)
                .insert(edge.0 as int, (edge.1, edge.2@)),
))]
fn regrow<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    from: (Class, u64, u32),
    to: (Class, (Ids, Ids)),
    edge: (u32, u32, &[u8]),
) -> u64 {
    let (larger, ids) = to;
    let ((class, at, n), (i, target, value)) = (from, edge);
    let width = value.len();
    let source = (at, values_of(class, at, width, ids.0));
    let moved = store.take(larger);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost o1 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(moved as int, size_of(larger.id()) as int);
        lemma_extent(store, larger, moved, w, n + 1, ids.1);
        assert forall|x: nat| at <= x < at + size_of(class.id()) implies #[trigger] store.owned().contains_key(x)
            && store.owned()[x] == old(store).owned()[x] by {
            assert(old(store).owned().contains_key(x));
            assert(old(store).owned().submap_of(store.owned()));
        }
        lemma_extent(store, class, at, w, n as int, ids.0);
        assert forall|x: nat| at <= x < at + ids.0.off(n as int) implies #[trigger] store.owned()[x] == old(store).owned()[x] by {
            assert(store.owned().contains_key(x));
        }
        assert forall|x: nat| source.1 <= x < source.1 + w * n implies #[trigger] store.owned()[x] == old(store).owned()[x] by {
            assert(store.owned().contains_key(x));
        }
        lemma_same_edges(store, old(store), source, n as int, w, ids.0);
    }
    run::relay(
        store,
        scratch,
        (
            (source, ids.0),
            ((moved, values_of(larger, moved, width, ids.1)), ids.1),
        ),
        (n, i),
        (target, value),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o2 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|x: nat| at <= x < at + size_of(class.id()) implies #[trigger] store.owned().contains_key(x) by {
            assert(o1.owned().contains_key(x));
        }
    }
    store.give(class, at);
    #[cfg(verus_keep_ghost)]
    proof! {
        let (to, size) = (extent_arrays(larger, moved, w, ids.1), size_of(larger.id()));
        assert forall|x: nat| moved <= x < moved + size implies #[trigger] store.owned().contains_key(x)
            && store.owned()[x] == o2.owned()[x] by {
            assert(!old(store).owned().contains_key(x));
        }
        lemma_same_edges(store, &o2, to, n + 1, w, ids.1);
        let gone = Set::<nat>::range(at as nat, (at + size_of(class.id())) as nat);
        assert forall|x: nat| #[trigger] old(store).owned().contains_key(x) && !gone.contains(x)
            implies store.owned().contains_key(x) && store.owned()[x] == old(store).owned()[x] by {
            assert(!(to.0 <= x < to.0 + ids.1.off(n + 1)));
            assert(!(to.1 <= x < to.1 + w * (n + 1)));
            assert(old(store).owned().submap_of(o1.owned()));
            assert(o1.owned().dom().contains(x));
        }
        assert forall|x: nat| #[trigger] store.owned().contains_key(x) && !old(store).owned().contains_key(x)
            implies moved <= x < moved + size by {
            assert(o1.owned().contains_key(x));
        }
    }
    moved
}

/// Writes the `place.0` edges whose targets and values are `source`, with `edge` inserted at
/// index `place.1`, to a new extent of `class`, and returns it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        class.valid(),
        edge.1@.len() <= MAX_WIDTH,
        place.1 <= place.0,
        place.0 < cap_of(class.id(), edge.1@.len() as int, source.0.width_spec()),
        source.0.spelled().len() == source.0.width_spec().off(place.0 as int),
        source.0.width_spec().holds(edge.0),
        source.1@.len() == edge.1@.len() * place.0,
    ensures
        moved_out(final(store), old(store), class, r, Set::empty()),
        run_edges(final(store), extent_arrays(class, r, edge.1@.len() as int, source.0.width_spec()), place.0 + 1, edge.1@.len() as int, source.0.width_spec())
            == pairs(source.0@, source.1@, edge.1@.len() as int).insert(place.1 as int, (edge.0, edge.1@)),
))]
pub(super) fn spill_out<M: Memory>(
    store: &mut Store<M>,
    class: Class,
    source: (Targets<'_>, &[u8]),
    place: (u32, u32),
    edge: (u32, &[u8]),
) -> u64 {
    let width = edge.1.len();
    let moved = store.take(class);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost o1 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        store.lemma_bounded(moved as int, size_of(class.id()) as int);
        lemma_extent(store, class, moved, w, place.0 + 1, source.0.width_spec());
    }
    let (words, ids) = source.0.parts();
    let to = (moved, values_of(class, moved, width, ids));
    run::lay(store, (to, ids), (words, source.1), place, edge);
    #[cfg(verus_keep_ghost)]
    proof! {
        let n = place.0 as int;
        assert forall|x: nat| #[trigger] old(store).owned().contains_key(x) && !Set::<nat>::empty().contains(x)
            implies store.owned().contains_key(x) && store.owned()[x] == old(store).owned()[x] by {
            assert(!(to.0 <= x < to.0 + ids.off(n + 1)));
            assert(!(to.1 <= x < to.1 + w * (n + 1)));
            assert(old(store).owned().submap_of(o1.owned()));
            assert(o1.owned().dom().contains(x));
        }
        assert forall|x: nat| #[trigger] store.owned().contains_key(x) && !old(store).owned().contains_key(x)
            implies moved <= x < moved + size_of(class.id()) by {
            assert(o1.owned().contains_key(x));
        }
    }
    moved
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Inserts in order, moving to a larger extent when the array is full, or to a hub when it
    /// is as large as arrays get.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(store).spare() >= 6,
            old(scratch).ready(),
            value@.len() == width.size(),
            bucket_ok(old(store), node, *old(self), width),
            stored(old(store), node, *old(self)),
            old(self).head_of().tier is Array,
        ensures
            final(store).spare() + 6 >= old(store).spare(),
            final(scratch).ready(),
            took_edge(final(store), old(store), node, (*final(self), *old(self)), width, (target, value@)),
    ))]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the bucket holds the edges put in it"
    )]
    pub(super) fn insert_array<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        target: u32,
        value: &[u8],
    ) {
        let Tier::Array {
            count,
            class,
            at,
            ids,
        } = self.head.tier
        else {
            return;
        };
        let (width_len, n) = (value.len(), u32::from(count));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost extent = extent_set(was.head);
            let ghost w = width.size() as int;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_array(self.place.slot_of(), width);
            class.lemma_valid();
            assert(bucket_set(old(store), was) == extent);
        }
        let wide = ids.or(Ids::holding(target));
        if n >= most(wide, width_len) {
            self.make_hub(
                store,
                scratch,
                values_of(class, at, width_len, ids),
                width_len,
            );
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost mid = *store;
                let ghost made = *self;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_arrays(old(store), was.head, w, count as int);
                if !(self.place is Record) {
                    let (at, len) = crate::bucket::span_of(self.place);
                    assert forall|i: nat| at <= i < at + len implies #[trigger] mid.owned().dom().contains(i) by {
                        assert(old(store).owned().dom().contains(i));
                        assert(!extent.contains(i));
                    }
                }
                assert forall|x: nat| #[trigger] hub_set(&mid, made.head).contains(x) implies !in_place(self.place, x as int) by {
                    if !(self.place is Record) {
                        let (at, len) = crate::bucket::span_of(self.place);
                        if at <= x < at + len {
                            assert(old(store).owned().dom().contains(x));
                        }
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node));
            self.insert_hub(store, scratch, target, value);
            #[cfg(verus_keep_ghost)]
            proof! {
                let h1 = hub_set(&mid, made.head);
                let hf = hub_set(store, self.head);
                self.head.lemma_hub(self.place.slot_of());
                assert forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !(extent + h1).contains(a)
                    && !in_place(self.place, a as int) implies mid.owned().contains_key(a) && mid.owned()[a] == old(store).owned()[a] by {}
                assert forall|a: nat| #[trigger] mid.owned().contains_key(a) && !old(store).owned().contains_key(a)
                    implies (extent + h1).contains(a) by {}
                lemma_changed_then(store, &mid, old(store), node, *self, (extent + h1, hf));
                assert((extent + h1 + hf).subset_of(extent + hf));
                lemma_changed_in(store, old(store), node, *self, extent + h1 + hf, extent + hf);
                lemma_changed_sits(store, old(store), node, *self, extent + hf);
                assert forall|x: nat| #[trigger] hf.contains(x) implies extent.contains(x) || !old(store).owned().contains_key(x) by {
                    if !h1.contains(x) && old(store).owned().contains_key(x) && !extent.contains(x) {
                        assert(mid.owned().contains_key(x));
                    }
                }
            }
            return;
        }
        if n < cap(class, width_len, ids) && wide.same(ids) {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            self.add_array(store, scratch, target, value);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.head.lemma_array(self.place.slot_of(), width);
                lemma_changed_in(store, old(store), node, *self, extent, extent + extent);
                lemma_changed_sits(store, old(store), node, *self, extent + extent);
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if class.id() == SLAB_CLASSES {
                assert(cap_of(class.id(), w, ids) == leaf_cap_of(w, ids));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        self.grow_array(store, scratch, target, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_array(self.place.slot_of(), width);
            lemma_changed_sits(store, old(store), node, *self, extent + extent_set(self.head));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Inserts `target` and `value` in order into an array with room for one more edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(scratch).ready(),
            sits(old(store), node, old(self).place_of()),
            old(self).place_of() matches Place::Record { .. } ==> old(store).record_bytes(node).len() == NODE_RECORD,
            value@.len() == width.size(),
            old(self).head_of().fits(old(self).place_of().slot_of()),
            array_ok(old(store), old(self).head_of(), width.size() as int),
            stored(old(store), node, *old(self)),
            old(self).head_of().tier matches Tier::Array { count, class, ids, .. }
                && count < cap_of(class.id(), width.size() as int, ids) && ids.holds(target),
            forall|x: nat| #[trigger] extent_set(old(self).head_of()).contains(x) ==> !in_place(old(self).place_of(), x as int),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().tier is Array,
            extent_set(final(self).head_of()) == extent_set(old(self).head_of()),
            array_ok(final(store), final(self).head_of(), width.size() as int),
            changed(final(store), old(store), node, *final(self), extent_set(old(self).head_of())),
            final(store).spare() == old(store).spare(),
            final(scratch).ready(),
            array_edges(final(store), final(self).head_of(), width.size() as int).to_multiset()
                == array_edges(old(store), old(self).head_of(), width.size() as int).to_multiset().insert((target, value@)),
    ))]
    fn add_array<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        target: u32,
        value: &[u8],
    ) {
        let (count, class, at, ids) = match self.head.tier {
            Tier::Array {
                count,
                class,
                at,
                ids,
            } => (count, class, at, ids),
            Tier::Inline { .. } | Tier::Hub { .. } => return,
        };
        let width_len = value.len();
        let arrays = (at, values_of(class, at, width_len, ids));
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            lemma_arrays(store, self.head, w, count + 1);
            lemma_arrays(store, self.head, w, count as int);
            class.lemma_valid();
            run::lemma_sorted_run(store, arrays, count as int, w, ids);
        }
        run::insert_sorted(
            store,
            scratch,
            (arrays, ids),
            u32::from(count),
            (target, value),
        );
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost mid = *store;
        }
        self.head.tier = Tier::Array {
            count: count + 1,
            class,
            at,
            ids,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            was.lemma_array(slot, width);
            self.head.lemma_array(slot, width);
            assert(arrays_of(self.head, width.size() as int) == arrays);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_kept_changed(&mid, old(store), node, *old(self), extent_set(was));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(*old(self)));
        self.save_count(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            let region = extent_set(was);
            lemma_saved_apart(store, &mid, node, *self, region);
            lemma_arrays(store, self.head, w, count + 1);
            assert forall|x: nat| arrays.0 <= x < arrays.0 + ids.off(count + 1) implies #[trigger] store.owned()[x] == mid.owned()[x] by {
                assert(region.contains(x));
                assert(mid.owned().dom().contains(x));
            }
            assert forall|x: nat| arrays.1 <= x < arrays.1 + w * (count + 1) implies #[trigger] store.owned()[x] == mid.owned()[x] by {
                assert(region.contains(x));
                assert(mid.owned().dom().contains(x));
            }
            lemma_same_edges(store, &mid, arrays, count + 1, w, ids);
            assert forall|x: nat| #[trigger] old(store).owned().contains_key(x) && !region.contains(x) && !in_place(self.place, x as int)
                implies mid.owned().contains_key(x) && mid.owned()[x] == old(store).owned()[x] by {
                assert(!(arrays.0 <= x < arrays.0 + ids.off(count + 1)));
                assert(!(arrays.1 <= x < arrays.1 + w * (count + 1)));
            }
            lemma_changed(store, &mid, old(store), node, *self, region);
        }
    }

    /// Inserts `target` and `value` in order into a full array, moving its edges to a new extent
    /// and giving the old one back: of the next larger class, or of the first past it with room
    /// for an edge more when the value is wider than the step between them.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            old(scratch).ready(),
            sits(old(store), node, old(self).place_of()),
            old(self).place_of() matches Place::Record { .. } ==> old(store).record_bytes(node).len() == NODE_RECORD,
            value@.len() == width.size(),
            old(self).head_of().fits(old(self).place_of().slot_of()),
            array_ok(old(store), old(self).head_of(), width.size() as int),
            old(self).head_of().tier matches Tier::Array { count, ids, .. } && count < leaf_cap_of(width.size() as int, if target > 0xFFFF { Ids::Long } else { ids }),
            forall|x: nat| #[trigger] extent_set(old(self).head_of()).contains(x) ==> !in_place(old(self).place_of(), x as int),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().tier is Array,
            final(scratch).ready(),
            array_ok(final(store), final(self).head_of(), width.size() as int),
            forall|x: nat| #[trigger] extent_set(final(self).head_of()).contains(x) ==> !old(store).owned().contains_key(x),
            forall|x: nat| #[trigger] extent_set(final(self).head_of()).contains(x) ==> !in_place(final(self).place_of(), x as int),
            changed(final(store), old(store), node, *final(self), extent_set(old(self).head_of()) + extent_set(final(self).head_of())),
            final(store).spare() + 1 >= old(store).spare(),
            array_edges(final(store), final(self).head_of(), width.size() as int).to_multiset()
                == array_edges(old(store), old(self).head_of(), width.size() as int).to_multiset().insert((target, value@)),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no specification of `u64::try_from(usize)`; widths are below 33"
    )]
    fn grow_array<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        target: u32,
        value: &[u8],
    ) {
        let (count, class, at, ids) = match self.head.tier {
            Tier::Array {
                count,
                class,
                at,
                ids,
            } => (count, class, at, ids),
            Tier::Inline { .. } | Tier::Hub { .. } => return,
        };
        let n = u32::from(count);
        let wider = if target > 0xFFFF { Ids::Long } else { ids };
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            let z = wider.size();
            assert(count + 1 <= leaf_cap_of(w, wider) <= 2016) by (nonlinear_arith)
                requires count < leaf_cap_of(w, wider), leaf_cap_of(w, wider) == BODY as int / (z + w), w >= 0, z >= 2, BODY == 4032;
            assert((n + 1) * (z + w) <= 2016 * 36) by (nonlinear_arith)
                requires n + 1 <= 2016, 0 <= w <= 32, 2 <= z <= 4;
        }
        let bytes = (u64::from(n) + 1) * (wider.bytes() + value.len() as u64);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_paged(width.size() as int, n + 1, wider);
        }
        let Some(larger) = Class::fitting(bytes) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            class.lemma_valid();
            larger.lemma_valid();
            lemma_roomy(larger.id(), w, n + 1, wider);
            self.head.lemma_array(self.place.slot_of(), width);
            lemma_arrays(store, self.head, w, count as int);
            run::lemma_sorted_run(store, arrays_of(self.head, w), count as int, w, ids);
        }
        let run = (at, ids);
        let i = run::position_for(store, run, n, target);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost edges = array_edges(store, was, width.size() as int);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(run.0 == at && run.1 == ids);
        }
        let moved = regrow(
            store,
            scratch,
            (class, at, n),
            (larger, (ids, wider)),
            (i, target, value),
        );
        self.head.tier = Tier::Array {
            count: count + 1,
            class: larger,
            at: moved,
            ids: wider,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            was.lemma_array(slot, width);
            self.head.lemma_array(slot, width);
            assert forall|k: int| 0 <= k < i implies #[trigger] edges[k].0 <= target by {}
            if i < count {
                assert(edges[i as int].0 >= target);
            }
            lemma_sorted_insert(edges, i as int, (target, value@));
            assert forall|x: nat| #[trigger] extent_set(was).contains(x) implies !in_place(self.place, x as int) by {}
            lemma_moved_in(store, old(store), node, *self, extent_set(was), width.size() as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            lemma_laid_out(store, &mid, old(store), node, *self, extent_set(was) + extent_set(self.head), width.size() as int);
        }
    }

    /// Removes edge `i` of an array.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            sits(old(store), node, old(self).place_of()),
            old(self).place_of() matches Place::Record { .. } ==> old(store).record_bytes(node).len() == NODE_RECORD,
            width.size() <= MAX_WIDTH,
            old(self).head_of().fits(old(self).place_of().slot_of()),
            array_ok(old(store), old(self).head_of(), width.size() as int),
            stored(old(store), node, *old(self)),
            old(self).head_of().tier matches Tier::Array { count, .. } && i < count,
            forall|x: nat| #[trigger] extent_set(old(self).head_of()).contains(x) ==> !in_place(old(self).place_of(), x as int),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().tier is Array,
            extent_set(final(self).head_of()) == extent_set(old(self).head_of()),
            array_ok(final(store), final(self).head_of(), width.size() as int),
            changed(final(store), old(store), node, *final(self), extent_set(old(self).head_of())),
            final(store).spare() == old(store).spare(),
            final(scratch).ready(),
            array_edges(final(store), final(self).head_of(), width.size() as int)
                == array_edges(old(store), old(self).head_of(), width.size() as int).remove(i as int),
    ))]
    pub(super) fn remove_array<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        i: u32,
        width: Width,
    ) {
        let (count, class, at, ids) = match self.head.tier {
            Tier::Array {
                count,
                class,
                at,
                ids,
            } => (count, class, at, ids),
            Tier::Inline { .. } | Tier::Hub { .. } => return,
        };
        let w = width.len();
        let arrays = (at, values_of(class, at, w, ids));
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_arrays(store, self.head, w as int, count as int);
            class.lemma_valid();
            run::lemma_sorted_run(store, arrays, count as int, w as int, ids);
        }
        run::remove_index(store, scratch, (arrays, ids), (u32::from(count), i), w);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost mid = *store;
        }
        self.head.tier = Tier::Array {
            count: count - 1,
            class,
            at,
            ids,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            was.lemma_array(slot, width);
            self.head.lemma_array(slot, width);
            assert(arrays_of(self.head, w as int) == arrays);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_kept_changed(&mid, old(store), node, *old(self), extent_set(was));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(*old(self)));
        self.save_count(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            let wi = w as int;
            let region = extent_set(was);
            lemma_saved_apart(store, &mid, node, *self, region);
            lemma_arrays(store, self.head, wi, count - 1);
            lemma_arrays(old(store), was, wi, count as int);
            assert forall|x: nat| arrays.0 <= x < arrays.0 + ids.off(count - 1) implies #[trigger] store.owned()[x] == mid.owned()[x] by {
                assert(region.contains(x));
                assert(mid.owned().dom().contains(x));
            }
            assert(wi * (count - 1) <= wi * count) by (nonlinear_arith) requires count >= 1, wi >= 0;
            assert forall|x: nat| arrays.1 <= x < arrays.1 + wi * (count - 1) implies #[trigger] store.owned()[x] == mid.owned()[x] by {
                assert(region.contains(x));
                assert(mid.owned().dom().contains(x));
            }
            lemma_same_edges(store, &mid, arrays, count - 1, wi, ids);
            assert forall|x: nat| #[trigger] old(store).owned().contains_key(x) && !region.contains(x) && !in_place(self.place, x as int)
                implies mid.owned().contains_key(x) && mid.owned()[x] == old(store).owned()[x] by {
                assert(!(arrays.0 <= x < arrays.0 + ids.off(count as int)));
                assert(!(arrays.1 <= x < arrays.1 + wi * count));
            }
            lemma_changed(store, &mid, old(store), node, *self, region);
        }
    }

    /// Whether an array has an edge to `target`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<Width>
        requires
            store.wf(),
            array_ok(store, self.head_of(), width.size() as int),
        ensures
            ({
                let edges = array_edges(store, self.head_of(), width.size() as int);
                r == exists|k: int| 0 <= k < edges.len() && #[trigger] edges[k].0 == target
            }),
    ))]
    #[inline]
    pub(super) fn contains_array<M: Memory>(&self, store: &Store<M>, target: u32) -> bool {
        let (count, at, ids) = match self.head.tier {
            Tier::Array { count, at, ids, .. } => (count, at, ids),
            Tier::Inline { .. } | Tier::Hub { .. } => return false,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            lemma_arrays(store, self.head, w, count as int);
            run::lemma_sorted_run(store, arrays_of(self.head, w), count as int, w, ids);
        }
        let places = (at, ids);
        let met = match among(store, places, u32::from(count), target) {
            Some(met) => met,
            None => run::find(store, places, u32::from(count), target).is_some(),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let edges = array_edges(store, self.head, width.size() as int);
            assert forall|k: int| 0 <= k < count
                implies #[trigger] edges[k].0 == super::search::nth_of(store, at as int, k, ids) by {}
            if met {
                let k = choose|k: int| 0 <= k < count && #[trigger] super::search::nth_of(store, places.0 as int, k, places.1) == target;
                assert(edges[k].0 == target);
            }
            assert forall|k: int| 0 <= k < edges.len() && #[trigger] edges[k].0 == target implies met by {
                assert(super::search::nth_of(store, places.0 as int, k, places.1) == target);
            }
        }
        met
    }

    /// The index of an edge `want` admits to `target` in an array, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<Width>
        requires
            store.wf(),
            array_ok(store, self.head_of(), width.size() as int),
            want.wide(width.size() as int),
        ensures
            ({
                let edges = array_edges(store, self.head_of(), width.size() as int);
                match r {
                    Some(k) => k < edges.len() && want.admits(edges[k as int], target),
                    None => forall|k: int| 0 <= k < edges.len() ==> !want.admits(#[trigger] edges[k], target),
                }
            }),
    ))]
    #[inline]
    pub(super) fn find_array<M: Memory>(
        &self,
        store: &Store<M>,
        target: u32,
        want: Want<'_>,
    ) -> Option<u32> {
        let (count, class, at, ids) = match self.head.tier {
            Tier::Array {
                count,
                class,
                at,
                ids,
            } => (count, class, at, ids),
            Tier::Inline { .. } | Tier::Hub { .. } => return None,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            lemma_arrays(store, self.head, w, count as int);
            run::lemma_sorted_run(store, arrays_of(self.head, w), count as int, w, ids);
        }
        match want {
            Want::Target => {
                let run = (at, ids);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(run.0 == at && run.1 == ids);
                }
                run::find(store, run, u32::from(count), target)
            }
            Want::Edge(_) | Want::Among(_) => {
                let arrays = (at, values_of(class, at, want.width(), ids));
                let run = (arrays, ids);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(run.0 == arrays && run.1 == ids);
                }
                let found = run::find_edge(store, run, u32::from(count), target, want);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let edges = array_edges(store, self.head, width.size() as int);
                    assert(arrays == arrays_of(self.head, width.size() as int));
                    assert forall|k: int| 0 <= k < count
                        implies #[trigger] edges[k] == run::edge_at(store, arrays, k, width.size() as int, ids) by {}
                }
                found
            }
        }
    }

    /// Reads the value of edge `i` of an array into `out`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(width): Ghost<Width>
        requires
            store.wf(),
            old(out)@.len() == width.size(),
            array_ok(store, self.head_of(), width.size() as int),
            self.head_of().tier matches Tier::Array { count, .. } && i < count,
        ensures
            final(out)@ == array_edges(store, self.head_of(), width.size() as int)[i as int].1,
    ))]
    pub(super) fn value_array<M: Memory>(&self, store: &Store<M>, i: u32, out: &mut [u8]) {
        let (class, at, ids) = match self.head.tier {
            Tier::Array { class, at, ids, .. } => (class, at, ids),
            Tier::Inline { .. } | Tier::Hub { .. } => return,
        };
        let w = out.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Tier::Array { count, .. } = self.head.tier {
                lemma_arrays(store, self.head, w as int, count as int);
                run::lemma_item_bounds(arrays_of(self.head, w as int), count as int, w as int, i as int);
            }
        }
        store.read(value_at(class, at, i, w, ids), out);
    }

    /// The target of edge `i` of an array.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<int>
        requires
            store.wf(),
            width >= 0,
            array_ok(store, self.head_of(), width),
            self.head_of().tier matches Tier::Array { count, .. } && i < count,
        ensures
            r == array_edges(store, self.head_of(), width)[i as int].0,
    ))]
    #[inline]
    pub(super) fn target_array<M: Memory>(&self, store: &Store<M>, i: u32) -> u32 {
        let Tier::Array { at, ids, .. } = self.head.tier else {
            return 0;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Tier::Array { count, .. } = self.head.tier {
                lemma_arrays(store, self.head, width, count as int);
                run::lemma_item_bounds(arrays_of(self.head, width), count as int, width, i as int);
            }
        }
        nth(store, at, i, ids)
    }

    /// Whether the edges on either side of index `gone`, where one to `target` was removed, show
    /// that no other is left: an array's targets ascend, so one below the target or the start,
    /// and one above it or the end, leave none between. False says nothing.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            store.wf(),
            self.ok(store, node, width),
        ensures
            r ==> forall|k: int| 0 <= k < self.edges_in(store, width).len()
                ==> !Want::Target.admits(#[trigger] self.edges_in(store, width)[k], target),
    ))]
    #[inline]
    pub(crate) fn none_beside<M: Memory>(
        &self,
        store: &Store<M>,
        gone: Option<u32>,
        target: u32,
    ) -> bool {
        let (Some(i), Tier::Array { count, .. }) = (gone, self.head.tier) else {
            return false;
        };
        let count = u32::from(count);
        if i > count {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
            let w = width.size() as int;
            lemma_arrays(store, self.head, w, count as int);
            run::lemma_sorted_run(store, arrays_of(self.head, w), count as int, w, ids_of(self.head));
        }
        if i > 0 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(width.size() as int));
            let below = self.target_array(store, i - 1);
            if below >= target {
                return false;
            }
        }
        if i == count {
            return true;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width.size() as int));
        let above = self.target_array(store, i);
        above > target
    }

    /// Writes `value` to edge `i` of an array.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            value@.len() == width.size(),
            array_ok(old(store), self.head_of(), width.size() as int),
            self.head_of().tier matches Tier::Array { count, .. } && i < count,
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() == old(store).spare(),
            records_kept(final(store), old(store)),
            final(store).owned().dom() == old(store).owned().dom(),
            forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !extent_set(self.head_of()).contains(a)
                ==> final(store).owned()[a] == old(store).owned()[a],
            array_ok(final(store), self.head_of(), width.size() as int),
            ({
                let before = array_edges(old(store), self.head_of(), width.size() as int);
                array_edges(final(store), self.head_of(), width.size() as int)
                    == before.update(i as int, (before[i as int].0, value@))
            }),
    ))]
    pub(super) fn set_array<M: Memory>(&self, store: &mut Store<M>, i: u32, value: &[u8]) {
        let (class, at, ids) = match self.head.tier {
            Tier::Array { class, at, ids, .. } => (class, at, ids),
            Tier::Inline { .. } | Tier::Hub { .. } => return,
        };
        let w = value.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Tier::Array { count, .. } = self.head.tier {
                lemma_arrays(store, self.head, w as int, count as int);
                run::lemma_item_bounds(arrays_of(self.head, w as int), count as int, w as int, i as int);
            }
        }
        store.write(value_at(class, at, i, w, ids), value);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Tier::Array { count, .. } = self.head.tier {
                let wi = w as int;
                let arrays = arrays_of(self.head, wi);
                lemma_arrays(store, self.head, wi, count as int);
                run::lemma_set_value(old(store), store, arrays, count as int, wi, i as int, value@, ids);
            }
        }
    }
}
