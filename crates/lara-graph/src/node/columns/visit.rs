//! Visiting a column's values in ascending node order, those from a low to a high bound: a table
//! page none of whose blocks has a head is passed over whole, and so is a block without one, a
//! block whose bounds lie outside them and a bitmap byte of no values. A block's bitmap and the
//! entry of its values are read in one read, its values in another. A column of values in two
//! extents a block is visited apart, in [`wide`].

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
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::spell::{lemma_room_16, lemma_room_grows};
use crate::store::spell::{narrow, number};
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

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

    /// No node of column `c`'s block `b` from offset `x` to `z`, within `x`'s byte of the
    /// bitmap, has a value when that byte is 0.
    proof fn lemma_zero_byte(&self, c: int, b: int, x: int, z: int)
        requires
            self.entry(c, b) != 0,
            self.body(c, b).len() >= 32,
            0 <= x <= z <= (x / 8 + 1) * 8,
            z <= 256,
            self.body(c, b)[x / 8] == 0,
        ensures
            forall|n: int| b * 256 + x <= n < b * 256 + z ==> !#[trigger] self.holds(c, n),
    {
        assert forall|n: int| b * 256 + x <= n < b * 256 + z implies !#[trigger] self.holds(c, n) by {
            let y = n - b * 256;
            lemma_split(n, 256, b, y);
            lemma_split(y, 8, x / 8, y - (x / 8) * 8);
            let s = (y % 8) as u8;
            assert((0u8 >> s) & 1 == 0) by (bit_vector) requires s < 8u8;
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

/// The stretch visited so far: up to `a`, or to `upto` past it.
spec fn reach(a: int, upto: int) -> int {
    if a <= upto { a } else { upto }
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

/// A block to visit: its number, its entry, the stretch of its nodes, by offset, and how its
/// values lie against the bounds of the scan.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Block {
    /// The block's number.
    number: u64,
    /// The block's entry.
    entry: u64,
    /// The first node offset to visit.
    lo: u64,
    /// Past the last node offset to visit.
    hi: u64,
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
impl Reach {
    /// Whether the scan keeps `value`, a block's: any where all are within, else whether it is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            value@.len() <= 16,
        ensures
            !r ==> be(value@) < bounds.0 || be(value@) > bounds.1,
            r && !(self is Within) ==> bounds.0 <= be(value@) <= bounds.1,
    ))]
    #[inline]
    fn keeps(self, value: &[u8], bounds: &(u128, u128)) -> bool {
        match self {
            Self::Within => true,
            Self::Outside | Self::Partly => within(value, bounds),
        }
    }
}

/// Whether `value`, as a number, is within `bounds`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        value@.len() <= 16,
    ensures
        r <==> bounds.0 <= be(value@) <= bounds.1,
))]
#[inline]
fn within(value: &[u8], bounds: &(u128, u128)) -> bool {
    if value.len() <= 8 {
        let v = u128::from(narrow(value));
        bounds.0 <= v && v <= bounds.1
    } else {
        within_wide(value, bounds)
    }
}

/// As [`within`], for the values of more than 8 bytes: apart, so that a scan of narrower ones
/// carries none of their arithmetic.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        value@.len() <= 16,
    ensures
        r <==> bounds.0 <= be(value@) <= bounds.1,
))]
#[cold]
#[inline(never)]
fn within_wide(value: &[u8], bounds: &(u128, u128)) -> bool {
    let v = number(value);
    bounds.0 <= v && v <= bounds.1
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
            let hi = reach_of(256, upto - b * 256);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(512 * (b / 512) + b % 512 == b);
            }
            let mut block = Block {
                number: b,
                entry,
                lo,
                hi,
                reach: Reach::Partly,
                bounds,
            };
            block.reach = self.lie(store, &slot, &block, bounds);
            if let Reach::Outside = block.reach {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|n: int| b * 256 + lo <= n < b * 256 + hi implies !#[trigger] marked(n) by {
                        assert(!self.holds_in(c, b * 256 + (n - b * 256), bounds.0 as int, bounds.1 as int));
                    }
                    lemma_skip(targets(sink@), marked, from as int, b * 256 + lo, b * 256 + hi);
                }
                b += 1;
                lo = 0;
                continue;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((|n: int| self.holds_in(slot.column as int, n, bounds.0 as int, bounds.1 as int)) =~= marked);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(from as int));
            let r = self.visit_block(store, &slot, &block, &mut room, sink);
            if r.is_some() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_broke_within(targets(sink@), marked, from as int, b * 256 + hi, upto as int);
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

    /// Calls `f` with each node of `block` that has a value in `slot`'s column, and the value,
    /// ascending, until it breaks. The block's bitmap and values are each read once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(from): Ghost<int>
        requires
            store.wf(),
            self.wf(store),
            self.at(slot, slot.column, from as u64),
            !halved(slot.width as int),
            0 <= from < 0x1_0000_0000,
            block.number < 0x100_0000,
            block.entry != 0,
            block.entry == self.entry(slot.column as int, block.number as int),
            block.lo < block.hi <= 256,
            block.number * 256 + block.hi <= 0x1_0000_0000,
            from <= block.number * 256 + block.lo,
            block.reach is Within ==> forall|x: int| 0 <= x < 256 && #[trigger] self.holds(slot.column as int, block.number * 256 + x) ==>
                self.holds_in(slot.column as int, block.number * 256 + x, block.bounds.0 as int, block.bounds.1 as int),
            visited(targets(old(sink)@), |n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int), from, block.number * 256 + block.lo, false),
            self.shown(slot.column as int, targets(old(sink)@), worth(old(sink)@)),
            old(sink).ok(),
        ensures
            visited(targets(final(sink)@), |n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int), from, block.number * 256 + block.hi, r is Some),
            self.shown(slot.column as int, targets(final(sink)@), worth(final(sink)@)),
            final(sink).ok(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a node below 2^32 and a body within a page; Verus has no `u32::try_from`"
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
            let ghost (key, bytes) = (body_key(c, b), self.body(c, b));
            assert(self.body_ok(store.id(), c, b));
        }
        let (width, lo, hi) = (slot.width, block.lo, block.hi);
        let (at, first) = (block.entry - block.entry % 16, lo / 8);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(at == at_of(block.entry) && body_as(block.entry, w, bytes));
            assert(lo * w <= hi * w <= 256 * w <= 4096 && lo * w + (hi - lo) * w == hi * w) by (nonlinear_arith)
                requires lo <= hi <= 256, 1 <= w <= 16;
        }
        let mut bitmap = [0; 32];
        let (bits, _) = bitmap.split_at_mut(((hi - 1) / 8 + 1 - first) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(c), Ghost(b));
        let v = self.head_at(store, at, first, bits);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost vkey = values_key(c, b); assert(values_as(v, w, self.vals(c, b))); }
        let (held, _) = room.split_at_mut(((hi - lo) * width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(vkey)));
        let vals = store.aside_bytes(v - v % 16 + lo * width, held);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(from));
        self.visit_marked(slot, block, bits, vals, sink)
    }

    /// Calls `f` with each node of `block` that has a value in `slot`'s column, and the value,
    /// ascending, until it breaks: the bytes `bits` of the block's bitmap that cover the nodes
    /// asked about, and those nodes' values `vals`, are read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(from): Ghost<int>
        requires
            self.at(slot, slot.column, from as u64),
            !halved(slot.width as int),
            0 <= from < 0x1_0000_0000,
            block.number < 0x100_0000,
            block.entry != 0,
            block.entry == self.entry(slot.column as int, block.number as int),
            block.lo < block.hi <= 256,
            block.number * 256 + block.hi <= 0x1_0000_0000,
            from <= block.number * 256 + block.lo,
            block.reach is Within ==> forall|x: int| 0 <= x < 256 && #[trigger] self.holds(slot.column as int, block.number * 256 + x) ==>
                self.holds_in(slot.column as int, block.number * 256 + x, block.bounds.0 as int, block.bounds.1 as int),
            visited(targets(old(sink)@), |n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int), from, block.number * 256 + block.lo, false),
            self.shown(slot.column as int, targets(old(sink)@), worth(old(sink)@)),
            old(sink).ok(),
            block.lo <= 256 && 1 <= slot.width <= 16 && slot.width == self.width_of(slot.column as int),
            body_as(block.entry, slot.width as int, self.body(slot.column as int, block.number as int)),
            256 * slot.width <= self.vals(slot.column as int, block.number as int).len(),
            bits@.len() == (block.hi - 1) / 8 + 1 - block.lo / 8,
            vals@.len() == (block.hi - block.lo) * slot.width,
            forall|k: int| 0 <= k < bits@.len() ==> #[trigger] bits@[k] == self.body(slot.column as int, block.number as int)[block.lo / 8 + k],
            forall|k: int| 0 <= k < vals@.len() ==> #[trigger] vals@[k] == self.vals(slot.column as int, block.number as int)[block.lo * slot.width + k],
        ensures
            visited(targets(final(sink)@), |n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int), from, block.number * 256 + block.hi, r is Some),
            self.shown(slot.column as int, targets(final(sink)@), worth(final(sink)@)),
            final(sink).ok(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a body within a page; Verus has no `usize::try_from`"
    )]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn visit_marked<B, S: Until<B>>(
        &self,
        slot: &super::Slot,
        block: &Block,
        bits: &[u8],
        vals: &[u8],
        sink: &mut S,
    ) -> Option<B> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, b, w) = (slot.column as int, block.number as int, slot.width as int);
            let ghost marked = |n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int);
            let ghost bytes = self.body(c, b);
        }
        let (width, lo, hi, first) = (slot.width, block.lo, block.hi, block.lo / 8);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost base = block.number as int * 256; }
        let (mut x, mut rest) = (lo, vals);
        // Bound: constant: a block holds 256 nodes.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.at(slot, slot.column, from as u64),
            c == slot.column as int && b == block.number as int && 0 <= b < 0x100_0000,
            marked == (|n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int)) && block.entry != 0 && block.entry == self.entry(c, b),
            bytes == self.body(c, b) && body_as(block.entry, w, bytes),
            256 * w <= self.vals(c, b).len(),
            0 <= from <= base + x && base == block.number * 256 && block.number * 256 + block.hi <= 0x1_0000_0000,
            lo == block.lo && hi == block.hi && lo <= x <= hi <= 256 && lo < hi && first == lo / 8,
            w == width && w == slot.width && w == self.width_of(c) && 1 <= w <= 16,
            bits@.len() == (hi - 1) / 8 + 1 - first && forall|k: int| 0 <= k < bits@.len() ==> #[trigger] bits@[k] == bytes[first + k],
            rest@.len() == (hi - x) * w,
            forall|k: int| 0 <= k < rest@.len() ==> #[trigger] rest@[k] == self.vals(c, b)[x * w + k],
            visited(targets(sink@), marked, from, base + x, false) && self.shown(c, targets(sink@), worth(sink@)),
            sink.ok() && (block.reach is Within ==> forall|y: int| 0 <= y < 256 && #[trigger] self.holds(c, b * 256 + y) ==> marked(b * 256 + y)),
        ensures
            visited(targets(sink@), marked, from, base + block.hi, false),
        decreases block.hi - x,
        ))]
        while x < hi {
            let byte = bits[(x / 8 - first) as usize];
            let end = reach_of((x / 8 + 1) * 8, hi);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(byte == bytes[(x / 8) as int]);
                assert((end - x) * w <= (hi - x) * w && (hi - x) * w - (end - x) * w == (hi - end) * w && (end - x) * w >= 0 && (hi - x) * w <= 4096 && x * w + (end - x) * w == end * w) by (nonlinear_arith)
                    requires x <= end <= hi <= 256, 1 <= w <= 16;
            }
            let (here, after) = rest.split_at(((end - x) * width) as usize);
            if byte != 0 {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(from));
                let stop = self.visit_byte(slot, block, (byte, x, end), here, sink);
                if stop.is_some() {
                    #[cfg(verus_keep_ghost)]
                    proof! { lemma_broke_within(targets(sink@), marked, from, base + end, base + block.hi); }
                    return stop;
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! { self.lemma_zero_byte(c, b, x as int, end as int); lemma_skip(targets(sink@), marked, from, base + x, base + end); }
            }
            rest = after;
            x = end;
        }
        None
    }

    /// [`Self::visit_marked`] for the nodes `part.1` up to `part.2`, which one byte of the
    /// bitmap, `part.0`, covers, and whose values are `vals`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(from): Ghost<int>
        requires
            self.at(slot, slot.column, from as u64),
            !halved(slot.width as int),
            0 <= from < 0x1_0000_0000,
            block.number < 0x100_0000,
            block.entry != 0,
            block.entry == self.entry(slot.column as int, block.number as int),
            part.1 < part.2 <= (part.1 / 8 + 1) * 8 <= 256,
            block.number * 256 + part.2 <= 0x1_0000_0000,
            from <= block.number * 256 + part.1,
            block.reach is Within ==> forall|x: int| 0 <= x < 256 && #[trigger] self.holds(slot.column as int, block.number * 256 + x) ==>
                self.holds_in(slot.column as int, block.number * 256 + x, block.bounds.0 as int, block.bounds.1 as int),
            visited(targets(old(sink)@), |n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int), from, block.number * 256 + part.1, false),
            self.shown(slot.column as int, targets(old(sink)@), worth(old(sink)@)),
            old(sink).ok(),
            1 <= slot.width <= 16 && slot.width == self.width_of(slot.column as int),
            body_as(block.entry, slot.width as int, self.body(slot.column as int, block.number as int)),
            256 * slot.width <= self.vals(slot.column as int, block.number as int).len(),
            vals@.len() == (part.2 - part.1) * slot.width,
            part.0 == self.body(slot.column as int, block.number as int)[(part.1 / 8) as int],
            forall|k: int| 0 <= k < vals@.len() ==> #[trigger] vals@[k] == self.vals(slot.column as int, block.number as int)[part.1 * slot.width + k],
        ensures
            visited(targets(final(sink)@), |n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int), from, block.number * 256 + part.2, r is Some),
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
    fn visit_byte<B, S: Until<B>>(
        &self,
        slot: &super::Slot,
        block: &Block,
        part: (u8, u64, u64),
        vals: &[u8],
        sink: &mut S,
    ) -> Option<B> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, b, w) = (slot.column as int, block.number as int, slot.width as int);
            let ghost marked = |n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int);
            let ghost (bytes, start) = (self.body(c, b), part.1);
        }
        let (width, bounds, reach) = (slot.width, block.bounds, block.reach);
        let (base, (byte, mut x, end)) = (block.number * 256, part);
        let mut rest = vals;
        // Bound: constant: a byte of the bitmap marks 8 nodes.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c == slot.column as int && b == block.number as int && 0 <= b < 0x100_0000,
            marked == (|n: int| self.holds_in(slot.column as int, n, block.bounds.0 as int, block.bounds.1 as int)) && block.entry != 0 && block.entry == self.entry(c, b),
            bytes == self.body(c, b) && body_as(block.entry, w, bytes),
            256 * w <= self.vals(c, b).len(),
            0 <= from <= base + x && base == block.number * 256 && base + end <= 0x1_0000_0000,
            end == part.2 && start <= x <= end <= 256 && end <= (start / 8 + 1) * 8 && byte == bytes[(start / 8) as int],
            w == width && w == slot.width && w == self.width_of(c) && 1 <= w <= 16,
            rest@.len() == (end - x) * w,
            forall|k: int| 0 <= k < rest@.len() ==> #[trigger] rest@[k] == self.vals(c, b)[x * w + k],
            visited(targets(sink@), marked, from, base + x, false) && self.shown(c, targets(sink@), worth(sink@)),
            sink.ok() && bounds == block.bounds && reach == block.reach && (reach is Within ==> forall|y: int| 0 <= y < 256 && #[trigger] self.holds(c, b * 256 + y) ==> marked(b * 256 + y)),
        ensures
            x == end,
        decreases end - x,
        ))]
        while x < end {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((end - x) * w - w == (end - (x + 1)) * w && (end - (x + 1)) * w >= 0 && x * w + w == (x + 1) * w) by (nonlinear_arith)
                    requires x < end, 1 <= w <= 16;
                assert(x / 8 == start / 8 && (x - x) * w == 0);
                lemma_split(base + x, 256, b, x as int);
                if bit_in(bytes, x as int) {
                    self.lemma_value_read(c, b, x as int, x as int, rest@, rest@.subrange(0, w));
                }
            }
            let (value, after) = rest.split_at(width as usize);
            let n = base + x;
            rest = after;
            if (byte >> (x % 8)) & 1 == 1 && reach.keeps(value, &bounds) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    assert(bit_in(bytes, x as int) && self.holds(c, b * 256 + x));
                    lemma_push(targets(sink@), marked, from, base + x, n as u32);
                    let ghost before = sink@;
                }
                let flow = sink.meet(NodeId::new(n as u32), value);
                #[cfg(verus_keep_ghost)]
                proof! { self.lemma_shown_push(c, before, sink@, n as int, value@); }
                if let ControlFlow::Break(stop) = flow {
                    #[cfg(verus_keep_ghost)]
                    proof! { lemma_broke(targets(sink@), marked, from, base + x + 1, base + end); }
                    return Some(stop);
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! { lemma_skip(targets(sink@), marked, from, base + x, base + x + 1); }
            }
            x += 1;
        }
        None
    }
}
