//! Visiting a column's values in ascending node order: a table page none of whose blocks has a
//! body is passed over whole, and so is a block without one and a bitmap byte of no values.

use super::{Columns, ENTRIES};
#[cfg(verus_keep_ghost)]
use super::{at_of, body_as, body_key};
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::node::aside::bit_in;
#[cfg(verus_keep_ghost)]
use crate::node::postings::{
    lemma_broke, lemma_broke_within, lemma_none, lemma_push, lemma_skip, visited,
};
use crate::store::Store;
use crate::store::memory::Memory;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

impl Columns {
    /// Whether node `n` has a value in column `c`.
    pub(crate) open spec fn holds(&self, c: int, n: int) -> bool {
        self.value(c, n) is Some
    }

    /// `values` are the values in column `c` of the nodes `log` lists, in its order.
    pub(crate) open spec fn shown(&self, c: int, log: Seq<u32>, values: Seq<Seq<u8>>) -> bool {
        &&& values.len() == log.len()
        &&& forall|i: int| 0 <= i < log.len() ==> #[trigger] self.value(c, log[i] as int) == Some(values[i])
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
    /// No node of column `c`'s table page `t` from `a` to `z` has a value when there is no page.
    proof fn lemma_no_table(&self, c: int, t: int, a: int, z: int)
        requires
            0 <= t < 1024,
            self.table_of(c, t) == 0,
            t * 512 * 256 <= a,
            z <= (t + 1) * 512 * 256,
        ensures
            forall|n: int| a <= n < z ==> !#[trigger] self.holds(c, n),
    {
        assert forall|n: int| a <= n < z implies !#[trigger] self.holds(c, n) by {
            let q = n / 256;
            lemma_split(n, 256, q, n % 256);
            lemma_split(q, 512, t, q - t * 512);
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

/// A block to visit: its number, its entry, and the stretch of its nodes, by offset.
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
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// Calls `f` with each node from `from` up to `upto` that has a value in `column`, which is
    /// declared, and the value, ascending, until it breaks; returns the break value. The proofs
    /// note each node in `log` and its value in `values`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>, Tracked(values): Tracked<&mut Ghost<Seq<Seq<u8>>>>
        requires
            store.wf(),
            self.wf(store),
            self.width_of(column as int) != 0,
            from <= upto <= 0x800_0000,
            old(log)@.len() == 0,
            old(values)@.len() == 0,
            forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
        ensures
            visited(final(log)@, |n: int| self.holds(column as int, n), from as int, upto as int, r is Some),
            self.shown(column as int, final(log)@, final(values)@),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a width of at most 8; Verus has no `usize::try_from`"
    )]
    pub(crate) fn visit<M: Memory, B>(
        &self,
        store: &Store<M>,
        column: u16,
        from: u64,
        upto: u64,
        f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Option<B> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = column as int;
            let ghost marked = |n: int| self.holds(column as int, n);
            lemma_none(marked, from as int);
        }
        if from >= upto {
            return None;
        }
        let slot = self.slot(store, column, from)?;
        let mut room = [0; 8];
        let (out, _) = room.split_at_mut(slot.width as usize);
        let mut b = from / 256;
        let mut lo = from % 256;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            self.wf(store),
            c == column as int,
            marked == |n: int| self.holds(column as int, n),
            self.at(&slot, column, from),
            out@.len() == slot.width,
            from < upto <= 0x800_0000,
            b <= 0x8_0000,
            lo < 256,
            b * 256 + lo >= from,
            lo != 0 ==> b * 256 + lo == from,
            visited(log@, marked, from as int, reach(b * 256 + lo, upto as int), false),
            self.shown(c, log@, values@),
            forall|t: NodeId, v: &[u8]| call_requires(*f, (t, v)),
        ensures
            visited(log@, marked, from as int, upto as int, false),
        decreases 0x8_0000 - b,
        ))]
        while b * 256 < upto {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(column));
            let table = self.table(store, slot.index, b / ENTRIES);
            if table == 0 {
                let next = (b / ENTRIES + 1) * ENTRIES;
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_no_table(c, (b / 512) as int, reach(b * 256 + lo, upto as int), reach(next * 256, upto as int));
                    lemma_skip(log@, marked, from as int, reach(b * 256 + lo, upto as int), reach(next * 256, upto as int));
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
            if entry == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_no_entry(c, b as int, b * 256 + lo, b * 256 + hi);
                    lemma_skip(log@, marked, from as int, b * 256 + lo, b * 256 + hi);
                }
                b += 1;
                lo = 0;
                continue;
            }
            let block = Block {
                number: b,
                entry,
                lo,
                hi,
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((|n: int| self.holds(slot.column as int, n)) =~= marked);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(
                Tracked(&mut *log),
                Tracked(&mut *values),
                Ghost(from as int)
            );
            let r = self.visit_block(store, &slot, &block, out, f);
            if r.is_some() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_broke_within(log@, marked, from as int, b * 256 + hi, upto as int);
                }
                return r;
            }
            b += 1;
            lo = 0;
        }
        None
    }

    /// Calls `f` with each node of `block` that has a value in `slot`'s column, and the value,
    /// ascending, until it breaks.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>, Tracked(values): Tracked<&mut Ghost<Seq<Seq<u8>>>>, Ghost(from): Ghost<int>
        requires
            store.wf(),
            self.wf(store),
            self.at(slot, slot.column, from as u64),
            0 <= from < 0x800_0000,
            block.number < 0x8_0000,
            block.entry != 0,
            block.entry == self.entry(slot.column as int, block.number as int),
            block.lo <= block.hi <= 256,
            block.number * 256 + block.hi <= 0x800_0000,
            from <= block.number * 256 + block.lo,
            old(out)@.len() == slot.width,
            visited(old(log)@, |n: int| self.holds(slot.column as int, n), from, block.number * 256 + block.lo, false),
            self.shown(slot.column as int, old(log)@, old(values)@),
            forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
        ensures
            visited(final(log)@, |n: int| self.holds(slot.column as int, n), from, block.number * 256 + block.hi, r is Some),
            self.shown(slot.column as int, final(log)@, final(values)@),
            final(out)@.len() == slot.width,
            forall|t: NodeId, v: &[u8]| call_requires(*final(f), (t, v)),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a node below 2^27; Verus has no `u32::try_from`"
    )]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the body's token from `self`"
    )]
    fn visit_block<M: Memory, B>(
        &self,
        store: &Store<M>,
        slot: &super::Slot,
        block: &Block,
        out: &mut [u8],
        f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Option<B> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = slot.column as int;
            let ghost b = block.number as int;
            let ghost marked = |n: int| self.holds(slot.column as int, n);
            let ghost key = body_key(c, b);
            assert(self.body_ok(store.id(), c, b));
            let ghost bytes = self.body(c, b);
            let ghost w = slot.width as int;
        }
        let at = block.entry - block.entry % 16;
        let base = block.number * 256;
        let mut x = block.lo;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(at == at_of(block.entry));
            assert(body_as(block.entry, w, bytes));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf() && self.wf(store),
            c == slot.column as int && b == block.number as int && 0 <= b < 0x8_0000 && key == body_key(c, b),
            marked == |n: int| self.holds(slot.column as int, n),
            self.bodies@.contains_key(key) && self.bodies@[key].id() == store.id() && self.bodies@[key].start() == at,
            bytes == self.body(c, b) && body_as(block.entry, w, bytes) && at == at_of(block.entry),
            block.entry != 0 && block.entry == self.entry(c, b),
            0 <= from <= base + x && base == block.number * 256 && block.number * 256 + block.hi <= 0x800_0000,
            block.lo <= x <= block.hi <= 256,
            out@.len() == w && w == slot.width && w == self.width_of(c) && 1 <= w <= 8,
            visited(log@, marked, from, base + x, false),
            self.shown(c, log@, values@),
            forall|t: NodeId, v: &[u8]| call_requires(*f, (t, v)),
        ensures
            visited(log@, marked, from, base + block.hi, false),
        decreases block.hi - x,
        ))]
        while x < block.hi {
            let mut one = [0; 1];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
            store.read_aside(at + x / 8, &mut one);
            let [byte] = one;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(byte == bytes[(x / 8) as int]);
            }
            if byte == 0 {
                let end = (x / 8 + 1) * 8;
                let next = reach_of(end, block.hi);
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_zero_byte(c, b, x as int, next as int);
                    lemma_skip(log@, marked, from, base + x, base + next);
                }
                x = next;
                continue;
            }
            if (byte >> (x % 8)) & 1 == 1 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(x * w + w <= 256 * w && x * w >= 0) by (nonlinear_arith)
                        requires x < 256, 1 <= w <= 8;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
                store.read_aside(at + 32 + x * slot.width, out);
                let n = base + x;
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_split(n as int, 256, b, x as int);
                    assert(bit_in(bytes, x as int));
                    assert(self.value(c, n as int) == Some(out@));
                    lemma_push(log@, marked, from, base + x, n as u32);
                    *log = Ghost(log@.push(n as u32));
                    *values = Ghost(values@.push(out@));
                    assert forall|i: int| 0 <= i < log@.len() implies #[trigger] self.value(c, log@[i] as int) == Some(values@[i]) by {}
                }
                let flow = f(NodeId::new(n as u32), out);
                x += 1;
                if let ControlFlow::Break(stop) = flow {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_broke(log@, marked, from, base + x, base + block.hi);
                    }
                    return Some(stop);
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let n = base + x;
                    lemma_split(n as int, 256, b, x as int);
                    lemma_skip(log@, marked, from, base + x, base + x + 1);
                }
                x += 1;
            }
        }
        None
    }
}
