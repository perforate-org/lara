//! Visiting a column's values in ascending node order, those from a low to a high bound: a table
//! page none of whose blocks has a head is passed over whole, and so is a block without one, a
//! block whose bounds lie outside them and 64 nodes of no values. A block's bitmap and the
//! entry of its values are read in one read, its values in another. Where only some of a block's
//! values may lie within the bounds, [`sift`] clears the bits of the others, 64 at a time, before
//! any is visited. A column of values in two extents a block is visited apart, in [`wide`].

mod sift;
mod wide;

use super::{Columns, ENTRIES, FLOOR};
#[cfg(verus_keep_ghost)]
use super::{
    at_of, be, be_at, body_as, body_key, bounded, floor_at, halved, lemma_be_room, room, values_as,
    values_key,
};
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
use crate::store::le;
use crate::store::memory::Memory;
use crate::store::spell::number;
#[cfg(verus_keep_ghost)]
use crate::store::spell::{lemma_room_16, lemma_room_grows};
use core::ops::ControlFlow;
use sift::{NODES, kept};
#[cfg(verus_keep_ghost)]
use sift::{
    has_bit, lemma_and, lemma_ends, lemma_from, lemma_lowest, lemma_next, lemma_nth, lies, nth,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Which numbers a visit seeks.
type Marks = spec_fn(int) -> bool;

/// The values of the nodes `s` holds, in turn.
pub(crate) open spec fn worth(s: Seq<(u32, Seq<u8>)>) -> Seq<Seq<u8>> {
    s.map_values(|e: (u32, Seq<u8>)| e.1)
}

impl Columns {
    /// Whether node `n` has a value in column `c`.
    pub(crate) open spec fn holds(&self, c: int, n: int) -> bool {
        self.value(c, n) is Some
    }

    /// Whether node `n` has a value in column `c` from `low` to `high`, read as a big-endian
    /// number.
    pub(crate) open spec fn holds_in(&self, c: int, n: int, low: int, high: int) -> bool {
        &&& self.holds(c, n)
        &&& match self.value(c, n) {
            Some(v) => low <= be(v) && be(v) <= high,
            None => false,
        }
    }

    /// `values` are the values in column `c` of the nodes `log` lists, in its order.
    pub(crate) open spec fn shown(&self, c: int, log: Seq<u32>, values: Seq<Seq<u8>>) -> bool {
        &&& values.len() == log.len()
        &&& forall|i: int| 0 <= i < log.len() ==> #[trigger] self.value(c, log[i] as int) == Some(values[i])
    }

    /// A node shown with its value, after others shown with theirs, leaves them all shown.
    proof fn lemma_shown_push(&self, c: int, before: Seq<(u32, Seq<u8>)>, now: Seq<(u32, Seq<u8>)>, n: int, value: Seq<u8>)
        requires
            self.shown(c, targets(before), worth(before)),
            now == before.push((n as u32, value)),
            0 <= n < 0x1_0000_0000,
            self.value(c, n) == Some(value),
        ensures
            self.shown(c, targets(now), worth(now)),
            targets(now) == targets(before).push(n as u32),
    {
        assert(targets(now) =~= targets(before).push(n as u32));
        assert(worth(now) =~= worth(before).push(value));
        assert forall|i: int| 0 <= i < targets(now).len() implies #[trigger] self.value(c, targets(now)[i] as int) == Some(worth(now)[i]) by {}
    }
}

impl Columns {
    /// A column's values are at most 32 bytes wide.
    pub(crate) proof fn lemma_narrow<M: Memory>(&self, store: &Store<M>, c: int)
        requires
            self.wf(store),
            0 <= c < 65536,
        ensures
            self.width_of(c) <= 32,
    {
        assert(self.index_ok(store.id(), c));
    }

    /// Node `n`'s value in column `c`, if it has one, is as wide as the column, and spells no
    /// number past those of 32 bytes, nor past a `u128` where it is no wider than 16.
    pub(crate) proof fn lemma_wide<M: Memory>(&self, store: &Store<M>, c: int, n: int)
        requires
            self.wf(store),
            0 <= c < 65536,
            0 <= n < 0x1_0000_0000,
        ensures
            self.value(c, n) matches Some(v) ==> v.len() == self.width_of(c) && be(v) < room(32)
                && (!halved(self.width_of(c) as int) ==> be(v) <= u128::MAX),
    {
        if let Some(v) = self.value(c, n) {
            let (b, x, w) = (n / 256, n % 256, self.width_of(c) as int);
            assert(self.index_ok(store.id(), c));
            assert(self.body_ok(store.id(), c, b));
            let y = self.lemma_extent(store.id(), c, b, x);
            assert(v.len() == w);
            lemma_be_room(v);
            lemma_room_grows(v.len(), 32);
            if !halved(w) {
                lemma_room_grows(v.len(), 16);
            }
            lemma_room_16();
        }
    }

    /// Every value of column `c`, no wider than 16 bytes, lies within the widest bounds of a
    /// `u128`: a node has one in them exactly when it has one.
    pub(crate) proof fn lemma_whole<M: Memory>(&self, store: &Store<M>, c: int)
        requires
            self.wf(store),
            0 <= c < 65536,
            !halved(self.width_of(c) as int),
        ensures
            forall|n: int| 0 <= n < 0x1_0000_0000 ==> #[trigger] self.holds_in(c, n, 0, u128::MAX as int) == self.holds(c, n),
    {
        assert forall|n: int| 0 <= n < 0x1_0000_0000 implies #[trigger] self.holds_in(c, n, 0, u128::MAX as int) == self.holds(c, n) by {
            self.lemma_wide(store, c, n);
        }
    }

    /// As [`Self::lemma_whole`], for values of any width, of the least number and the greatest.
    pub(crate) proof fn lemma_whole_wide<M: Memory>(&self, store: &Store<M>, c: int)
        requires
            self.wf(store),
            0 <= c < 65536,
        ensures
            forall|n: int| 0 <= n < 0x1_0000_0000 ==> #[trigger] self.holds_in(c, n, 0, room(32) - 1) == self.holds(c, n),
    {
        assert forall|n: int| 0 <= n < 0x1_0000_0000 implies #[trigger] self.holds_in(c, n, 0, room(32) - 1) == self.holds(c, n) by {
            self.lemma_wide(store, c, n);
        }
    }
}

impl Columns {
    /// `value`, read at offset `x` of the values `vals` from offset `lo` of column `c`'s block
    /// `b`, is node `x`'s value there when its bit is set.
    proof fn lemma_value_read(&self, c: int, b: int, x: int, lo: int, vals: Seq<u8>, value: Seq<u8>)
        requires
            self.entry(c, b) != 0,
            0 <= b < 0x100_0000,
            1 <= self.width_of(c) <= 32,
            256 * self.width_of(c) <= self.vals(c, b).len(),
            0 <= lo <= x < 256,
            bit_in(self.body(c, b), x),
            (x - lo) * self.width_of(c) + self.width_of(c) <= vals.len(),
            forall|k: int| 0 <= k < vals.len() ==> #[trigger] vals[k] == self.vals(c, b)[lo * self.width_of(c) + k],
            value == vals.subrange((x - lo) * self.width_of(c), (x - lo) * self.width_of(c) + self.width_of(c)),
        ensures
            self.value(c, b * 256 + x) == Some(value),
    {
        let w = self.width_of(c) as int;
        let bytes = self.vals(c, b);
        lemma_split(b * 256 + x, 256, b, x);
        assert(0 <= (x - lo) * w) by (nonlinear_arith)
            requires lo <= x, 1 <= w;
        assert forall|k: int| 0 <= k < w implies #[trigger] value[k] == bytes[x * w + k] by {
            assert(value[k] == vals[(x - lo) * w + k]);
            assert(lo * w + ((x - lo) * w + k) == x * w + k) by (nonlinear_arith)
                requires lo <= x;
        }
        assert(x * w + w <= 256 * w && 0 <= x * w) by (nonlinear_arith)
            requires 0 <= x < 256, 1 <= w;
        assert(value =~= bytes.subrange(x * w, x * w + w));
    }
}

/// `n` lies in block `q` of `d`, at `r`.
proof fn lemma_split(n: int, d: int, q: int, r: int)
    requires
        d > 0,
        n == q * d + r,
        0 <= r < d,
    ensures
        n / d == q,
        n % d == r,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n, d, q, r);
}

impl Columns {
    /// No node of column `c`'s table pages from `t` to `u` has a value, from `a` to `z`, when
    /// none of those pages is.
    proof fn lemma_no_tables(&self, c: int, t: int, u: int, a: int, z: int)
        requires
            0 <= t,
            forall|v: int| t <= v < u ==> #[trigger] self.table_of(c, v) == 0,
            t * 512 * 256 <= a,
            z <= u * 512 * 256,
        ensures
            forall|n: int| a <= n < z ==> !#[trigger] self.holds(c, n),
    {
        assert forall|n: int| a <= n < z implies !#[trigger] self.holds(c, n) by {
            let q = n / 256;
            let v = q / 512;
            lemma_split(n, 256, q, n % 256);
            lemma_split(q, 512, v, q % 512);
            assert(t <= v < u);
            assert(self.table_of(c, v) == 0);
            assert(self.entry(c, q) == 0);
        }
    }

    /// No node of column `c`'s block `b` from `a` to `z` has a value when it has no body.
    proof fn lemma_no_entry(&self, c: int, b: int, a: int, z: int)
        requires
            self.entry(c, b) == 0,
            b * 256 <= a,
            z <= (b + 1) * 256,
        ensures
            forall|n: int| a <= n < z ==> !#[trigger] self.holds(c, n),
    {
        assert forall|n: int| a <= n < z implies !#[trigger] self.holds(c, n) by {
            lemma_split(n, 256, b, n - b * 256);
        }
    }
}

impl Columns {
    /// Which nodes a scan seeks: those with a value in `slot`'s column within `block`'s bounds.
    spec fn sought(&self, slot: &super::Slot, block: &Block) -> spec_fn(int) -> bool {
        |n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int)
    }

    /// `block` is one with values of `slot`'s column, to be visited from a node no earlier than
    /// `from`, and lies against its bounds as it says.
    spec fn asked(&self, slot: &super::Slot, block: &Block, from: int) -> bool {
        &&& block.number < 0x100_0000
        &&& block.entry != 0
        &&& block.entry == self.entry(slot.column as int, block.number as int)
        &&& block.lo < 256
        &&& 0 <= from <= block.number * 256 + block.lo
        &&& block.reach is Within ==> forall|x: int| 0 <= x < 256 && #[trigger] self.holds(slot.column as int, block.number * 256 + x) ==>
            self.holds_in(slot.column as int, block.number * 256 + x, block.bounds.0 as int, block.bounds.1 as int)
    }

    /// Bit `i` of `word`, the bits of 64 nodes of `block` from offset `64 * k` on, but for those
    /// before `lo`, says whether the scan seeks node `i` of them: as the bitmap has it, and where
    /// not all of the block's values are within the bounds, as `kept` has it too.
    proof fn lemma_sifted(&self, slot: &super::Slot, block: &Block, k: int, i: int, bits: u64, asked: u64, among: u64, vals: Seq<u8>)
        requires
            1 <= slot.width <= 16,
            slot.width == self.width_of(slot.column as int),
            self.asked(slot, block, 0),
            self.body(slot.column as int, block.number as int).len() >= 32,
            256 * slot.width <= self.vals(slot.column as int, block.number as int).len(),
            !(block.reach is Outside),
            0 <= k < 4,
            0 <= i < 64,
            has_bit(bits, i) == bit_in(self.body(slot.column as int, block.number as int), 64 * k + i),
            block.reach is Partly ==> has_bit(among, i) == lies(vals, slot.width as int, i, block.bounds.0 as int, block.bounds.1 as int),
            block.reach is Within ==> has_bit(among, i),
            vals.len() == 64 * slot.width,
            forall|j: int| 0 <= j < vals.len() ==> #[trigger] vals[j] == self.vals(slot.column as int, block.number as int)[64 * k * slot.width + j],
        ensures
            has_bit(bits & asked & among, i) == (has_bit(asked, i) && self.sought(slot, block)(block.number * 256 + 64 * k + i)),
            has_bit(bits, i) ==> self.value(slot.column as int, block.number * 256 + 64 * k + i) == Some(nth(vals, slot.width as int, i)),
    {
        let (c, b, w) = (slot.column as int, block.number as int, slot.width as int);
        let x = 64 * k + i;
        lemma_and(bits, asked, i);
        lemma_and(bits & asked, among, i);
        lemma_split(b * 256 + x, 256, b, x);
        assert((x - 64 * k) * w == i * w && 0 <= i * w && i * w + w <= 64 * w) by (nonlinear_arith)
            requires x == 64 * k + i, 0 <= i < 64, 1 <= w;
        if has_bit(bits, i) {
            self.lemma_value_read(c, b, x, 64 * k, vals, nth(vals, w, i));
            assert(self.holds(slot.column as int, block.number * 256 + x));
            assert(b * 256 + x == b * 256 + 64 * k + i);
        } else {
            assert(!self.holds(c, b * 256 + x));
        }
    }
}

/// The stretch visited so far: up to `a`, or to `upto` past it.
spec fn reach(a: int, upto: int) -> int {
    if a <= upto { a } else { upto }
}

/// The greater of `a` and `b`.
spec fn later(a: int, b: int) -> int {
    if a >= b { a } else { b }
}

} // verus!

/// `a`, or `upto` if it is less.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == reach(a as int, upto as int),
))]
const fn reach_of(a: u64, upto: u64) -> u64 {
    if a <= upto { a } else { upto }
}

/// A block to visit: its number, its entry, the first of its nodes, by offset, and how its
/// values lie against the bounds of the scan.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Block {
    /// The block's number.
    number: u64,
    /// The block's entry.
    entry: u64,
    /// The first node offset to visit.
    lo: u64,
    /// How its values lie against the bounds of the scan.
    reach: Reach,
    /// The bounds of the scan.
    bounds: (u128, u128),
}

/// How a block's values lie against the bounds of a scan, as its own bounds tell.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Reach {
    /// None of them is within: the scan passes over the block.
    Outside,
    /// All of them are within: none needs comparing.
    Within,
    /// Some may be: each is compared.
    Partly,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// Calls `f` with each node from `from` on that has a value in `column`, which is declared, of
    /// values no wider than 16 bytes, within `bounds`, and the value, ascending, until it breaks; returns the break value. The proofs
    /// note each node in `log` and its value in `values`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
            self.copied(),
            self.width_of(column as int) != 0,
            !halved(self.width_of(column as int) as int),
            from <= 0x1_0000_0000,
            targets(old(sink)@).len() == 0,
            worth(old(sink)@).len() == 0,
            old(sink).ok(),
        ensures
            final(sink).ok(),
            visited(targets(final(sink)@), |n: int| self.holds_in(column as int, n, bounds.0 as int, bounds.1 as int), from as int, 0x1_0000_0000, r is Some),
            self.shown(column as int, targets(final(sink)@), worth(final(sink)@)),
    ))]
    pub(crate) fn visit<M: Memory, B, S: Until<B>>(
        &self,
        store: &Store<M>,
        column: u16,
        from: u64,
        bounds: (u128, u128),
        sink: &mut S,
    ) -> Option<B> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = column as int;
            let ghost marked = |n: int| self.holds_in(column as int, n, bounds.0 as int, bounds.1 as int);
            lemma_none(marked, from as int);
        }
        let upto: u64 = 0x1_0000_0000;
        if from >= upto {
            return None;
        }
        let slot = self.slot(store, column, from)?;
        let mut b = from / 256;
        let mut lo = from % 256;
        let (mut at, mut table) = (0, 0);
        // One room for the values of a block, however many blocks the visit reads.
        let mut room = [0; 4096];
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf() && self.wf(store) && c == column as int,
            table != 0 ==> at < 32768 && table == self.table_of(c, at as int),
            marked == |n: int| self.holds_in(column as int, n, bounds.0 as int, bounds.1 as int),
            self.at(&slot, column, from) && !halved(slot.width as int) && from < upto && upto == 0x1_0000_0000,
            b <= 0x100_0000 && lo < 256 && b * 256 + lo >= from,
            lo != 0 ==> b * 256 + lo == from,
            visited(targets(sink@), marked, from as int, reach(b * 256 + lo, upto as int), false),
            self.shown(c, targets(sink@), worth(sink@)),
            sink.ok(),
        ensures
            visited(targets(sink@), marked, from as int, upto as int, false),
        decreases 0x100_0000 - b,
        ))]
        while b * 256 < upto {
            let t = b / ENTRIES;
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(from));
            let found = self.table_from(store, &slot, t, (at, table));
            at = found.0;
            table = found.1;
            if at != t || table == 0 {
                let next = at * ENTRIES;
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_no_tables(c, t as int, at as int, reach(b * 256 + lo, upto as int), reach(next * 256, upto as int));
                    lemma_skip(targets(sink@), marked, from as int, reach(b * 256 + lo, upto as int), reach(next * 256, upto as int));
                }
                b = next;
                lo = 0;
                continue;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(column), Ghost((b / 512) as int));
            let entry = self.read_entry(store, table, b % ENTRIES);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(512 * (b / 512) + b % 512 == b);
            }
            let mut block = Block {
                number: b,
                entry,
                lo,
                reach: Reach::Partly,
                bounds,
            };
            block.reach = self.lie(store, &slot, &block, bounds);
            if let Reach::Outside = block.reach {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|n: int| b * 256 + lo <= n < b * 256 + 256 implies !#[trigger] marked(n) by {
                        assert(!self.holds_in(c, b * 256 + (n - b * 256), bounds.0 as int, bounds.1 as int));
                    }
                    lemma_skip(targets(sink@), marked, from as int, b * 256 + lo, b * 256 + 256);
                }
                b += 1;
                lo = 0;
                continue;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.sought(&slot, &block) =~= marked);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(from as int));
            let r = self.visit_block(store, &slot, &block, &mut room, sink);
            if r.is_some() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_broke_within(targets(sink@), marked, from as int, b * 256 + 256, upto as int);
                }
                return r;
            }
            b += 1;
            lo = 0;
        }
        None
    }

    /// How the values of `block` lie against `bounds`, as its body's own bounds tell: outside
    /// when it has no body.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
            1 <= slot.width <= 16,
            slot.width == self.width_of(slot.column as int),
            block.number < 0x100_0000,
            block.entry == self.entry(slot.column as int, block.number as int),
        ensures
            block.entry == 0 ==> r is Outside,
            r is Outside ==> forall|x: int| 0 <= x < 256 ==>
                !#[trigger] self.holds_in(slot.column as int, block.number * 256 + x, bounds.0 as int, bounds.1 as int),
            r is Within ==> forall|x: int| 0 <= x < 256 && #[trigger] self.holds(slot.column as int, block.number * 256 + x) ==>
                self.holds_in(slot.column as int, block.number * 256 + x, bounds.0 as int, bounds.1 as int),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a width of at most 16; Verus has no `usize::try_from`"
    )]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the body's token from `self`"
    )]
    fn lie<M: Memory>(
        &self,
        store: &Store<M>,
        slot: &super::Slot,
        block: &Block,
        bounds: (u128, u128),
    ) -> Reach {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, b, w) = (slot.column as int, block.number as int, slot.width as int);
        }
        if block.entry == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_no_entry(c, b, b * 256, b * 256 + 256);
                assert forall|x: int| 0 <= x < 256 implies !#[trigger] self.holds_in(c, b * 256 + x, bounds.0 as int, bounds.1 as int) by {
                    assert(!self.holds(c, b * 256 + x));
                }
            }
            return Reach::Outside;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (key, bytes) = (body_key(c, b), self.body(c, b));
            assert(self.body_ok(store.id(), c, b));
            assert(body_as(block.entry, w, bytes) && bounded(bytes, self.vals(c, b), w));
        }
        let at = block.entry - block.entry % 16;
        let mut room = [0; 32];
        let (both, _) = room.split_at_mut((2 * slot.width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
        store.read_aside(at + FLOOR, both);
        let (floor, ceiling) = both.split_at(slot.width as usize);
        let (floor, ceiling) = (number(floor), number(ceiling));
        #[cfg(verus_keep_ghost)]
        proof! {
            let f = floor_at(w);
            assert(both@.subrange(0, w) =~= bytes.subrange(f, f + w));
            assert(both@.subrange(w, 2 * w) =~= bytes.subrange(f + w, f + 2 * w));
            assert forall|x: int| 0 <= x < 256 && #[trigger] self.holds(c, b * 256 + x) implies
                floor <= be_at(self.vals(c, b), super::value_at(w, x), w) <= ceiling
                && self.value(c, b * 256 + x) == Some(self.vals(c, b).subrange(super::value_at(w, x), super::value_at(w, x) + w)) by {
                lemma_split(b * 256 + x, 256, b, x);
            }
        }
        if floor > bounds.1 || ceiling < bounds.0 {
            Reach::Outside
        } else if bounds.0 <= floor && ceiling <= bounds.1 {
            Reach::Within
        } else {
            Reach::Partly
        }
    }

    /// Calls `f` with each node of `block` that has a value in `slot`'s column within the bounds,
    /// and the value, ascending, until it breaks. The block's bitmap and values are each read once,
    /// from the 64 nodes on that the first to visit is among.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(from): Ghost<int>
        requires
            store.wf(),
            self.wf(store),
            self.at(slot, slot.column, from as u64),
            !halved(slot.width as int),
            self.asked(slot, block, from) && !(block.reach is Outside),
            visited(targets(old(sink)@), self.sought(slot, block), from, block.number * 256 + block.lo, false),
            self.shown(slot.column as int, targets(old(sink)@), worth(old(sink)@)),
            old(sink).ok(),
        ensures
            visited(targets(final(sink)@), self.sought(slot, block), from, block.number * 256 + 256, r is Some),
            self.shown(slot.column as int, targets(final(sink)@), worth(final(sink)@)),
            final(sink).ok(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a body within a page; Verus has no `usize::try_from`"
    )]
    fn visit_block<M: Memory, B, S: Until<B>>(
        &self,
        store: &Store<M>,
        slot: &super::Slot,
        block: &Block,
        room: &mut [u8; 4096],
        sink: &mut S,
    ) -> Option<B> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, b, w) = (slot.column as int, block.number as int, slot.width as int);
            assert(self.body_ok(store.id(), c, b));
        }
        let (width, first) = (slot.width, block.lo / NODES);
        let at = block.entry - block.entry % 16;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(at == at_of(block.entry) && body_as(block.entry, w, self.body(c, b)));
            assert(first * 64 * w + (256 - first * 64) * w == 256 * w && 0 <= first * 64 * w <= 4096 && 0 <= (256 - first * 64) * w <= 4096) by (nonlinear_arith)
                requires first < 4, 1 <= w <= 16;
        }
        let mut bitmap = [0; 32];
        let (bits, _) = bitmap.split_at_mut((32 - first * 8) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(c), Ghost(b));
        let v = self.head_at(store, at, first * 8, bits);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost vkey = values_key(c, b); assert(values_as(v, w, self.vals(c, b))); }
        let (held, _) = room.split_at_mut(((256 - first * NODES) * width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(vkey)));
        let vals = store.aside_bytes(v - v % 16 + first * NODES * width, held);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(from));
        self.visit_marked(slot, block, bits, vals, sink)
    }

    /// Calls `f` with each node of `block` that has a value in `slot`'s column within the bounds,
    /// and the value, ascending, until it breaks: the bytes `bits` of the block's bitmap and the
    /// values `vals`, from the 64 nodes on that the first to visit is among, are read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(from): Ghost<int>
        requires
            !halved(slot.width as int),
            self.asked(slot, block, from) && !(block.reach is Outside),
            visited(targets(old(sink)@), self.sought(slot, block), from, block.number * 256 + block.lo, false),
            self.shown(slot.column as int, targets(old(sink)@), worth(old(sink)@)),
            old(sink).ok(),
            1 <= slot.width <= 16 && slot.width == self.width_of(slot.column as int),
            256 * slot.width <= self.vals(slot.column as int, block.number as int).len(),
            self.body(slot.column as int, block.number as int).len() >= 32,
            bits@.len() == 32 - block.lo / 64 * 8,
            vals@.len() == (256 - block.lo / 64 * 64) * slot.width,
            forall|k: int| 0 <= k < bits@.len() ==> #[trigger] bits@[k] == self.body(slot.column as int, block.number as int)[block.lo / 64 * 8 + k],
            forall|k: int| 0 <= k < vals@.len() ==> #[trigger] vals@[k] == self.vals(slot.column as int, block.number as int)[block.lo / 64 * 64 * slot.width + k],
        ensures
            visited(targets(final(sink)@), self.sought(slot, block), from, block.number * 256 + 256, r is Some),
            self.shown(slot.column as int, targets(final(sink)@), worth(final(sink)@)),
            final(sink).ok(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a body within a page; Verus has no `usize::try_from`"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the words mark just the nodes in range"
    )]
    fn visit_marked<B, S: Until<B>>(
        &self,
        slot: &super::Slot,
        block: &Block,
        bits: &[u8],
        vals: &[u8],
        sink: &mut S,
    ) -> Option<B> {
        let first = block.lo / NODES;
        let size = (NODES * slot.width) as usize;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, b, w) = (slot.column as int, block.number as int, slot.width as int);
            let ghost marked = self.sought(slot, block);
            let ghost base = block.number as int * 256;
            let ghost bytes = self.body(c, b);
            assert forall|i: int| 0 <= i < 64 implies #[trigger] has_bit(u64::MAX << (block.lo % 64), i) == (64 * first + i >= block.lo) by {
                lemma_from(block.lo % 64, i);
            }
            assert(first * 64 * w == 64 * first * w) by (nonlinear_arith);
        }
        // The bits of the nodes to visit among the first 64: those before are passed over.
        let mut asked = u64::MAX << (block.lo % NODES);
        let (mut k, mut rest) = (first, vals);
        // Bound: constant: a block holds 256 nodes.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.asked(slot, block, from) && !(block.reach is Outside),
            c == slot.column as int && b == block.number as int && w == slot.width as int && base == b * 256,
            marked == self.sought(slot, block) && bytes == self.body(c, b) && bytes.len() >= 32,
            1 <= w <= 16 && w == self.width_of(c) && size == 64 * w && 256 * w <= self.vals(c, b).len(),
            first == block.lo / 64 && first <= k <= 4,
            bits@.len() == 32 - first * 8,
            forall|j: int| 0 <= j < bits@.len() ==> #[trigger] bits@[j] == bytes[first * 8 + j],
            rest@.len() == (256 - 64 * k) * w,
            forall|j: int| 0 <= j < rest@.len() ==> #[trigger] rest@[j] == self.vals(c, b)[64 * k * w + j],
            forall|i: int| 0 <= i < 64 ==> #[trigger] has_bit(asked, i) == (64 * k + i >= block.lo),
            visited(targets(sink@), marked, from, base + later(64 * k as int, block.lo as int), false),
            self.shown(c, targets(sink@), worth(sink@)) && sink.ok(),
        ensures
            visited(targets(sink@), marked, from, base + 256, false),
        decreases 4 - k,
        ))]
        while k < 4 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((256 - 64 * k) * w - 64 * w == (256 - 64 * (k + 1)) * w && (256 - 64 * (k + 1)) * w >= 0
                    && 64 * k * w + 64 * w == 64 * (k + 1) * w) by (nonlinear_arith)
                    requires k < 4, 1 <= w;
            }
            let (here, after) = rest.split_at(size);
            let marks = le::u64_at(bits, ((k - first) * 8) as usize);
            let mut word = marks & asked;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost at = base + later(64 * k as int, block.lo as int);
                let ghost mut among = u64::MAX;
                let ghost eight = bits@.subrange((k - first) * 8, (k - first) * 8 + 8);
                assert(le::fits(bits@, (k - first) * 8, 8) && le::window(bits@, (k - first) * 8, 8) =~= eight);
                assert forall|i: int| 0 <= i < 64 implies #[trigger] has_bit(marks, i) == bit_in(bytes, 64 * k + i) by {
                    le::lemma_u64_bit(eight, i);
                    assert((64 * k + i) / 8 == 8 * k + i / 8 && (64 * k + i) % 8 == i % 8);
                    assert(eight[i / 8] == bytes[8 * k + i / 8]);
                }
                assert forall|i: int| 0 <= i < 64 implies #[trigger] has_bit(among, i) by { lemma_ends(i); }
                assert(word & u64::MAX == word) by (bit_vector);
            }
            if word != 0 {
                if let Reach::Partly = block.reach {
                    let near = kept(here, slot.width as usize, &block.bounds);
                    #[cfg(verus_keep_ghost)]
                    proof! { among = near; }
                    word &= near;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|i: int| 0 <= i < 64 implies
                        #[trigger] has_bit(word, i) == (base + 64 * k + i >= at && marked(base + 64 * k + i))
                        && (has_bit(word, i) ==> self.value(c, base + 64 * k + i) == Some(nth(here@, w, i))) by {
                        assert(has_bit(marks, i) == bit_in(bytes, 64 * k + i));
                        self.lemma_sifted(slot, block, k as int, i, marks, asked, among, here@);
                        lemma_and(marks, asked, i);
                        lemma_and(marks & asked, among, i);
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(marked), Ghost((from, at)));
                let stop = self.visit_word(slot, (block.number * 4 + k) * NODES, word, here, sink);
                if stop.is_some() {
                    #[cfg(verus_keep_ghost)]
                    proof! { lemma_broke_within(targets(sink@), marked, from, base + 64 * k + 64, base + 256); }
                    return stop;
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|n: int| at <= n < base + 64 * k + 64 implies !#[trigger] marked(n) by {
                        let i = n - base - 64 * k;
                        lemma_ends(i);
                        lemma_and(marks, asked, i);
                        assert(has_bit(marks, i) == bit_in(bytes, 64 * k + i));
                        lemma_split(n, 256, b, 64 * k + i);
                        assert(!self.holds(c, n));
                    }
                    lemma_skip(targets(sink@), marked, from, at, base + 64 * k + 64);
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! { assert forall|i: int| 0 <= i < 64 implies #[trigger] has_bit(u64::MAX, i) by { lemma_ends(i); } }
            asked = u64::MAX;
            rest = after;
            k += 1;
        }
        None
    }

    /// Calls `f` with each of the 64 nodes from `base` on whose bit `word` has set, and its value
    /// in `slot`'s column, of theirs `vals`, ascending, until it breaks. The proofs know `word`
    /// to mark those `marked` does, from the node `span.1` on.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(marked): Ghost<Marks>, Ghost(span): Ghost<(int, int)>
        requires
            1 <= slot.width <= 16,
            vals@.len() == 64 * slot.width,
            base + 64 <= 0x1_0000_0000,
            0 <= span.0 <= span.1 && base <= span.1 <= base + 64,
            forall|i: int| 0 <= i < 64 ==> #[trigger] has_bit(word, i) == (base + i >= span.1 && marked(base + i))
                && (has_bit(word, i) ==> self.value(slot.column as int, base + i) == Some(nth(vals@, slot.width as int, i))),
            visited(targets(old(sink)@), marked, span.0, span.1, false),
            self.shown(slot.column as int, targets(old(sink)@), worth(old(sink)@)),
            old(sink).ok(),
        ensures
            visited(targets(final(sink)@), marked, span.0, base + 64, r is Some),
            self.shown(slot.column as int, targets(final(sink)@), worth(final(sink)@)),
            final(sink).ok(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a node below 2^32 and a value within a page; Verus has no `u32::try_from`"
    )]
    #[inline]
    fn visit_word<B, S: Until<B>>(
        &self,
        slot: &super::Slot,
        base: u64,
        word: u64,
        vals: &[u8],
        sink: &mut S,
    ) -> Option<B> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, w) = (slot.column as int, slot.width as int);
            let ghost mut at = span.1;
        }
        let width = slot.width as usize;
        if word == u64::MAX {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_ends(0);
                assert(has_bit(word, 0));
                assert forall|i: int| 0 <= i < 64 implies marked(#[trigger] (base + i))
                    && self.value(c, base + i) == Some(nth(vals@, w, i)) by {
                    lemma_ends(i);
                    assert(has_bit(word, i));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(marked), Ghost(span.0));
            let stop = self.visit_full(slot, base, vals, sink);
            return stop;
        }
        let mut left = word;
        // Bound: constant: a word marks 64 nodes, and each turn clears a mark.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= w <= 16 && width == w && c == slot.column as int && w == slot.width as int,
            base + 64 <= 0x1_0000_0000 && 0 <= span.0 <= at && base <= at <= base + 64,
            vals@.len() == 64 * w,
            forall|i: int| 0 <= i < 64 ==> #[trigger] has_bit(left, i) == (base + i >= at && marked(base + i))
                && (has_bit(left, i) ==> self.value(c, base + i) == Some(nth(vals@, w, i))),
            visited(targets(sink@), marked, span.0, at, false),
            self.shown(c, targets(sink@), worth(sink@)) && sink.ok(),
        decreases left,
        ))]
        while left != 0 {
            let x = left.trailing_zeros();
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_lowest(left, x);
                lemma_nth(vals@, w, x as int);
            }
            let (_, tail) = vals.split_at(x as usize * width);
            let (value, _) = tail.split_at(width);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost y = base + x;
                assert(value@ =~= nth(vals@, w, x as int));
                assert(has_bit(left, x as int));
                assert forall|n: int| at <= n < y implies !#[trigger] marked(n) by {
                    assert(!has_bit(left, n - base));
                }
                lemma_push(targets(sink@), marked, span.0, at, y as u32);
                let ghost before = sink@;
            }
            let flow = sink.meet(NodeId::new((base + u64::from(x)) as u32), value);
            #[cfg(verus_keep_ghost)]
            proof! { self.lemma_shown_push(c, before, sink@, y, value@); }
            if let ControlFlow::Break(stop) = flow {
                #[cfg(verus_keep_ghost)]
                proof! { lemma_broke(targets(sink@), marked, span.0, y + 1, base + 64); }
                return Some(stop);
            }
            #[cfg(verus_keep_ghost)]
            proof! { at = y + 1; }
            left &= left - 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|n: int| at <= n < base + 64 implies !#[trigger] marked(n) by {
                lemma_ends(n - base);
                assert(!has_bit(left, n - base));
            }
            lemma_skip(targets(sink@), marked, span.0, at, base + 64);
        }
        None
    }
    /// [`Self::visit_word`] where every bit is set: the nodes in turn, which costs less than
    /// looking for each bit.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(marked): Ghost<Marks>, Ghost(from): Ghost<int>
        requires
            1 <= slot.width <= 16,
            vals@.len() == 64 * slot.width,
            base + 64 <= 0x1_0000_0000,
            0 <= from <= base,
            forall|i: int| 0 <= i < 64 ==> marked(#[trigger] (base + i))
                && self.value(slot.column as int, base + i) == Some(nth(vals@, slot.width as int, i)),
            visited(targets(old(sink)@), marked, from, base as int, false),
            self.shown(slot.column as int, targets(old(sink)@), worth(old(sink)@)),
            old(sink).ok(),
        ensures
            visited(targets(final(sink)@), marked, from, base + 64, r is Some),
            self.shown(slot.column as int, targets(final(sink)@), worth(final(sink)@)),
            final(sink).ok(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a node below 2^32 and a value within a page; Verus has no `u32::try_from`"
    )]
    #[expect(
        clippy::unused_self,
        reason = "the proofs read the block's bytes from `self`"
    )]
    #[inline]
    fn visit_full<B, S: Until<B>>(
        &self,
        slot: &super::Slot,
        base: u64,
        vals: &[u8],
        sink: &mut S,
    ) -> Option<B> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, w) = (slot.column as int, slot.width as int);
            assert(0 * w == 0);
        }
        let width = slot.width as usize;
        let (mut x, mut rest) = (0, vals);
        // Bound: constant: a word marks 64 nodes.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            x <= 64 && 1 <= w <= 16 && width == w && c == slot.column as int && w == slot.width as int,
            base + 64 <= 0x1_0000_0000 && 0 <= from <= base,
            vals@.len() == 64 * w && rest@ == vals@.skip(x * w),
            forall|i: int| 0 <= i < 64 ==> marked(#[trigger] (base + i)) && self.value(c, base + i) == Some(nth(vals@, w, i)),
            visited(targets(sink@), marked, from, base + x, false),
            self.shown(c, targets(sink@), worth(sink@)) && sink.ok(),
        decreases 64 - x,
        ))]
        while x < NODES {
            #[cfg(verus_keep_ghost)]
            proof! { lemma_next(vals@, rest@, w, x as int); }
            let (value, after) = rest.split_at(width);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert(value@ =~= nth(vals@, w, x as int) && after@ =~= vals@.skip((x + 1) * w));
                assert(marked(base + x as int));
                lemma_push(targets(sink@), marked, from, base + x, (base + x) as u32);
                let ghost before = sink@;
            }
            let flow = sink.meet(NodeId::new((base + x) as u32), value);
            #[cfg(verus_keep_ghost)]
            proof! { self.lemma_shown_push(c, before, sink@, base + x, value@); }
            if let ControlFlow::Break(stop) = flow {
                #[cfg(verus_keep_ghost)]
                proof! { lemma_broke(targets(sink@), marked, from, base + x + 1, base + 64); }
                return Some(stop);
            }
            rest = after;
            x += 1;
        }
        None
    }
}
