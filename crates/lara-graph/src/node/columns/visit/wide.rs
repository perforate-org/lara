//! Visiting a column whose values, wider than 16 bytes, take two extents a block: as the visit of
//! narrower ones, a block's half at a time, and comparing numbers no integer holds.

use super::super::{Columns, ENTRIES, HALF, Slot, WIDE_FLOOR};
#[cfg(verus_keep_ghost)]
use super::super::{at_of, be, be_at, body_as, body_key, bounded, halved, value_at};
use super::reach_of;
#[cfg(verus_keep_ghost)]
use super::{lemma_split, reach, worth};
use crate::bucket::read::sink::Until;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::targets;
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::node::aside::bit_in;
#[cfg(verus_keep_ghost)]
use crate::node::postings::{
    lemma_broke, lemma_broke_within, lemma_none, lemma_push, lemma_skip, visited,
};
use crate::store::Store;
use crate::store::memory::Memory;
use crate::store::spell::Number;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Half a block to visit: the block's number and where its head is, the stretch of its nodes, by
/// offset, within the half, and the bounds of the scan.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Half<'a> {
    /// The block's number.
    number: u64,
    /// Where the block's head is.
    at: u64,
    /// The first node offset to visit.
    lo: u64,
    /// Past the last node offset to visit.
    hi: u64,
    /// The bounds of the scan.
    bounds: &'a (Number, Number),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// As [`Columns::visit`], for a column whose values take two extents a block.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
            self.copied(),
            halved(self.width_of(column as int) as int),
            from <= 0x1_0000_0000,
            targets(old(sink)@).len() == 0,
            worth(old(sink)@).len() == 0,
            old(sink).ok(),
        ensures
            final(sink).ok(),
            visited(targets(final(sink)@), |n: int| self.holds_in(column as int, n, bounds.0.value() as int, bounds.1.value() as int), from as int, 0x1_0000_0000, r is Some),
            self.shown(column as int, targets(final(sink)@), worth(final(sink)@)),
    ))]
    #[cold]
    #[inline(never)]
    pub(crate) fn visit_wide<M: Memory, B, S: Until<B>>(
        &self,
        store: &Store<M>,
        column: u16,
        from: u64,
        bounds: &(Number, Number),
        sink: &mut S,
    ) -> Option<B> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = column as int;
            let ghost marked = |n: int| self.holds_in(column as int, n, bounds.0.value() as int, bounds.1.value() as int);
            lemma_none(marked, from as int);
        }
        let upto: u64 = 0x1_0000_0000;
        if from >= upto {
            return None;
        }
        let slot = self.slot(store, column, from)?;
        let mut n = from;
        let (mut at, mut table) = (0, 0);
        // One room for the values of half a block, however many the visit reads.
        let mut room = [0; 4096];
        // Bound: capped: it counts down the 2^32 nodes from `from`, a table page's at a time
        // where there is none, and half a block's where there is.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf() && self.wf(store) && c == column as int,
            table != 0 ==> at < 32768 && table == self.table_of(c, at as int),
            marked == |n: int| self.holds_in(column as int, n, bounds.0.value() as int, bounds.1.value() as int),
            self.at(&slot, column, from) && halved(slot.width as int) && from < upto && upto == 0x1_0000_0000,
            from <= n <= upto,
            visited(targets(sink@), marked, from as int, n as int, false),
            self.shown(c, targets(sink@), worth(sink@)),
            sink.ok(),
        ensures
            visited(targets(sink@), marked, from as int, upto as int, false),
        decreases upto - n,
        ))]
        while n < upto {
            let b = n / 256;
            let t = b / ENTRIES;
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(from));
            let found = self.table_from(store, &slot, t, (at, table));
            at = found.0;
            table = found.1;
            if at != t || table == 0 {
                let next = reach_of(at * ENTRIES * 256, upto);
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_no_tables(c, t as int, at as int, n as int, next as int);
                    lemma_skip(targets(sink@), marked, from as int, n as int, next as int);
                }
                n = next;
                continue;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(column), Ghost((b / 512) as int));
            let entry = self.read_entry(store, table, b % ENTRIES);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(512 * (b / 512) + b % 512 == b);
            }
            if !self.meets(store, &slot, (b, entry), bounds) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|m: int| n <= m < (b + 1) * 256 implies !#[trigger] marked(m) by {
                        let x = m - b * 256;
                        assert(0 <= x < 256 && m == b * 256 + x);
                        assert(!self.holds_in(slot.column as int, b * 256 + x, bounds.0.value() as int, bounds.1.value() as int));
                    }
                    lemma_skip(targets(sink@), marked, from as int, n as int, (b + 1) * 256);
                }
                n = (b + 1) * 256;
                continue;
            }
            let lo = n % 256;
            let half = Half {
                number: b,
                at: entry - entry % 16,
                lo,
                hi: half_end(lo),
                bounds,
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((|n: int| self.holds_in(slot.column as int, n, half.bounds.0.value() as int, half.bounds.1.value() as int)) =~= marked);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(from as int));
            let r = self.visit_half(store, &slot, &half, &mut room, sink);
            if r.is_some() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_broke_within(targets(sink@), marked, from as int, b * 256 + half.hi, upto as int);
                }
                return r;
            }
            n = b * 256 + half.hi;
        }
        None
    }

    /// Whether some value of `slot`'s column's block `block.0`, whose entry is `block.1`, may lie
    /// within `bounds`, as its head's bounds tell: none does when it has no head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
            halved(slot.width as int),
            slot.width == self.width_of(slot.column as int),
            block.0 < 0x100_0000,
            block.1 == self.entry(slot.column as int, block.0 as int),
        ensures
            r ==> block.1 != 0,
            !r ==> forall|x: int| 0 <= x < 256 ==>
                !#[trigger] self.holds_in(slot.column as int, block.0 * 256 + x, bounds.0.value() as int, bounds.1.value() as int),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a width of at most 32; Verus has no `usize::try_from`"
    )]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the body's token from `self`"
    )]
    fn meets<M: Memory>(
        &self,
        store: &Store<M>,
        slot: &Slot,
        block: (u64, u64),
        bounds: &(Number, Number),
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, b, w) = (slot.column as int, block.0 as int, slot.width as int);
        }
        if block.1 == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_no_entry(c, b, b * 256, b * 256 + 256);
                assert forall|x: int| 0 <= x < 256 implies !#[trigger] self.holds_in(c, b * 256 + x, bounds.0.value() as int, bounds.1.value() as int) by {
                    assert(!self.holds(c, b * 256 + x));
                }
            }
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost bytes = self.body(c, b);
            assert(self.index_ok(store.id(), c));
            assert(self.body_ok(store.id(), c, b));
            assert(body_as(block.1, w, bytes) && bounded(bytes, self.vals(c, b), w));
        }
        let at = block.1 - block.1 % 16;
        let mut room = [0; 64];
        let (both, _) = room.split_at_mut((2 * slot.width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(body_key(c, b))));
        store.read_aside(at + WIDE_FLOOR, both);
        let (floor, ceiling) = both.split_at(slot.width as usize);
        let (floor, ceiling) = (Number::of(floor), Number::of(ceiling));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(both@.subrange(0, w) =~= bytes.subrange(48, 48 + w));
            assert(both@.subrange(w, 2 * w) =~= bytes.subrange(48 + w, 48 + 2 * w));
            assert forall|x: int| 0 <= x < 256 && #[trigger] self.holds(c, b * 256 + x) implies
                floor.value() <= be_at(self.vals(c, b), value_at(w, x), w) <= ceiling.value()
                && self.value(c, b * 256 + x) == Some(self.vals(c, b).subrange(value_at(w, x), value_at(w, x) + w)) by {
                lemma_split(b * 256 + x, 256, b, x);
            }
        }
        floor.at_most(&bounds.1) && bounds.0.at_most(&ceiling)
    }

    /// Calls `f` with each node of `half` that has a value in `slot`'s column within the bounds,
    /// and the value, ascending, until it breaks. The half's values are read once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(from): Ghost<int>
        requires
            store.wf(),
            self.wf(store),
            self.at(slot, slot.column, from as u64),
            halved(slot.width as int),
            0 <= from < 0x1_0000_0000,
            half.number < 0x100_0000,
            self.entry(slot.column as int, half.number as int) != 0,
            half.at == at_of(self.entry(slot.column as int, half.number as int)),
            half.lo < half.hi <= 256,
            half.hi <= 128 || half.lo >= 128,
            from <= half.number * 256 + half.lo,
            visited(targets(old(sink)@), |n: int| self.holds_in(slot.column as int, n, half.bounds.0.value() as int, half.bounds.1.value() as int), from, half.number * 256 + half.lo, false),
            self.shown(slot.column as int, targets(old(sink)@), worth(old(sink)@)),
            old(sink).ok(),
        ensures
            visited(targets(final(sink)@), |n: int| self.holds_in(slot.column as int, n, half.bounds.0.value() as int, half.bounds.1.value() as int), from, half.number * 256 + half.hi, r is Some),
            self.shown(slot.column as int, targets(final(sink)@), worth(final(sink)@)),
            final(sink).ok(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a node below 2^32 and values within a page; Verus has no `u32::try_from`"
    )]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that it visits just the nodes in range"
    )]
    fn visit_half<M: Memory, B, S: Until<B>>(
        &self,
        store: &Store<M>,
        slot: &Slot,
        half: &Half<'_>,
        room: &mut [u8; 4096],
        sink: &mut S,
    ) -> Option<B> {
        let bounds = half.bounds;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, b, w) = (slot.column as int, half.number as int, slot.width as int);
            let ghost marked = |n: int| self.holds_in(slot.column as int, n, half.bounds.0.value() as int, half.bounds.1.value() as int);
            let ghost bytes = self.body(c, b);
            assert(self.index_ok(store.id(), c));
            assert(self.body_ok(store.id(), c, b));
        }
        let (width, lo, hi, base) = (slot.width, half.lo, half.hi, half.number * 256);
        let mut bitmap = [0; 32];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(body_key(c, b))));
        store.read_aside(half.at, &mut bitmap);
        #[cfg(verus_keep_ghost)]
        proof! { assert(bitmap@ =~= bytes.subrange(0, 32)); }
        let start = Slot {
            block: half.number,
            offset: lo,
            ..*slot
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_split(base + lo, 256, b, lo as int);
            let ghost ekey = self.extent_key(c, b, lo as int);
            let ghost y = self.lemma_extent(store.id(), c, b, lo as int);
            let ghost first: int = if lo < 128 { 0 } else { 128 };
            assert(y == (lo - first) * w);
            assert((lo - first) * w + (hi - lo) * w == (hi - first) * w && (hi - first) * w <= 128 * w
                && 0 <= (hi - lo) * w <= 4096) by (nonlinear_arith)
                requires first <= lo < hi <= first + 128, 1 <= w <= 32;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((base + lo) as u64));
        let at = self.wide_value(store, &start, half.at);
        let (held, _) = room.split_at_mut(((hi - lo) * width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(ekey)));
        let vals = store.aside_bytes(at, held);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < vals@.len() implies #[trigger] vals@[k] == self.vals(c, b)[lo * w + k] by {
                assert(lo * w == first * w + (lo - first) * w) by (nonlinear_arith);
            }
        }
        let mut x = lo;
        // Bound: constant: half a block holds 128 nodes.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf() && self.wf(store),
            c == slot.column as int && b == half.number as int && 0 <= b < 0x100_0000,
            marked == (|n: int| self.holds_in(slot.column as int, n, half.bounds.0.value() as int, half.bounds.1.value() as int)) && self.entry(c, b) != 0,
            bytes == self.body(c, b) && bitmap@ == bytes.subrange(0, 32) && bytes.len() >= 32,
            256 * w <= self.vals(c, b).len(),
            0 <= from <= base + x && base == half.number * 256,
            lo == half.lo && hi == half.hi && lo <= x <= hi <= 256 && lo < hi,
            w == width && w == slot.width && w == self.width_of(c) && 17 <= w <= 32,
            vals@.len() == (hi - lo) * w && (hi - lo) * w <= 4096,
            forall|k: int| 0 <= k < vals@.len() ==> #[trigger] vals@[k] == self.vals(c, b)[lo * w + k],
            visited(targets(sink@), marked, from, base + x, false) && self.shown(c, targets(sink@), worth(sink@)),
            sink.ok(),
            bounds == half.bounds,
        ensures
            visited(targets(sink@), marked, from, base + half.hi, false),
        decreases half.hi - x,
        ))]
        while x < hi {
            let byte = bitmap[(x / 8) as usize];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(byte == bytes[(x / 8) as int]);
                assert((x - lo) * w + w <= (hi - lo) * w && (x - lo) * w >= 0) by (nonlinear_arith)
                    requires lo <= x < hi, 1 <= w <= 32;
            }
            let (_, tail) = vals.split_at(((x - lo) * width) as usize);
            let (value, _) = tail.split_at(width as usize);
            let n = base + x;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(value@ =~= vals@.subrange((x - lo) * w, (x - lo) * w + w));
                lemma_split(n as int, 256, b, x as int);
                if bit_in(bytes, x as int) {
                    self.lemma_value_read(c, b, x as int, lo as int, vals@, value@);
                }
            }
            x += 1;
            if (byte >> ((x - 1) % 8)) & 1 != 1 || !within(value, bounds) {
                #[cfg(verus_keep_ghost)]
                proof! { lemma_skip(targets(sink@), marked, from, n as int, n + 1); }
                continue;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert(bit_in(bytes, x - 1) && self.holds(c, b * 256 + (x - 1)));
                lemma_push(targets(sink@), marked, from, n as int, n as u32);
                let ghost before = sink@;
            }
            let flow = sink.meet(NodeId::new(n as u32), value);
            #[cfg(verus_keep_ghost)]
            proof! { self.lemma_shown_push(c, before, sink@, n as int, value@); }
            if let ControlFlow::Break(stop) = flow {
                #[cfg(verus_keep_ghost)]
                proof! { lemma_broke(targets(sink@), marked, from, base + x, base + half.hi); }
                return Some(stop);
            }
        }
        None
    }
}

/// Past the last node offset of the half of a block that `lo` is in.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        lo < 256,
    ensures
        r == if lo < 128 { 128u64 } else { 256u64 },
))]
const fn half_end(lo: u64) -> u64 {
    if lo < HALF { HALF } else { 256 }
}

/// Whether `value`, as a number, is within `bounds`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        value@.len() <= 32,
    ensures
        r <==> bounds.0.value() <= be(value@) <= bounds.1.value(),
))]
fn within(value: &[u8], bounds: &(Number, Number)) -> bool {
    let v = Number::of(value);
    bounds.0.at_most(&v) && v.at_most(&bounds.1)
}
