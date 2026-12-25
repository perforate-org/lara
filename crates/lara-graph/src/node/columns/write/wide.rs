//! Giving a node a value wider than 16 bytes, and taking a block of them away: its values take
//! two extents, and its head names both.

use super::super::{BITMAP, Columns, ENTRIES, HALF, SECOND, Slot, WIDE_FLOOR};
#[cfg(verus_keep_ghost)]
use super::super::{
    at_of, be, be_at, body_as, body_key, bounded, extent_as, floor_at, halved, joined_values,
    seconds_key, stretch, table_key, value_at, values_as, values_key,
};
use super::class_in;
#[cfg(verus_keep_ghost)]
use super::{lemma_bounded_set, lemma_clear, lemma_keys_apart, lemma_others_kept};
use crate::error::Error;
use crate::node::aside::{self, Bit, Word};
#[cfg(verus_keep_ghost)]
use crate::node::aside::{aside_kept, bit_in, u64_in};
#[cfg(verus_keep_ghost)]
use crate::store::le::lemma_u64;
use crate::store::memory::Memory;
use crate::store::spell::Number;
use crate::store::{Class, Store, le};
#[cfg(verus_keep_ghost)]
use crate::store::{
    PAGE, SLAB_CLASSES, Span, lemma_written_inside, lemma_written_outside, size_of, written,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The bounds of a body of no values yet, `w` wide: the `2 w` bytes from `32 - w`, a floor of
/// all ones and a ceiling of all zeros, which the first value lowers and raises to itself.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EMPTY_BOUNDS: [u8; 64] = [
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

#[cfg(verus_keep_ghost)]
verus! {

/// Bytes `written` changed only from `at` on, and only as many as were written.
proof fn lemma_kept_beside(was: Seq<u8>, at: int, data: Seq<u8>)
    requires
        0 <= at,
        at + data.len() <= was.len(),
    ensures
        forall|i: int| 0 <= i < was.len() && !(at <= i < at + data.len()) ==> #[trigger] written(was, at, data)[i] == was[i],
        written(was, at, data).len() == was.len(),
{
    assert forall|i: int| 0 <= i < was.len() && !(at <= i < at + data.len()) implies #[trigger] written(was, at, data)[i] == was[i] by {
        lemma_written_outside(was, at, data, i, 1);
        assert(written(was, at, data).subrange(i, i + 1)[0] == written(was, at, data)[i]);
        assert(was.subrange(i, i + 1)[0] == was[i]);
    }
}

/// A value written in the extent that holds node offset `x`'s is written in the block's values
/// where `x`'s sits.
proof fn lemma_joined_written(w: int, first: Seq<u8>, second: Seq<u8>, x: int, v: Seq<u8>)
    requires
        17 <= w <= 32,
        0 <= x < 256,
        v.len() == w,
        128 * w <= first.len(),
        128 * w <= second.len(),
    ensures
        joined_values(w, first, second).len() == 256 * w,
        x < 128 ==> joined_values(w, written(first, x * w, v), second) == written(joined_values(w, first, second), value_at(w, x), v),
        x >= 128 ==> joined_values(w, first, written(second, (x - 128) * w, v)) == written(joined_values(w, first, second), value_at(w, x), v),
{
    let old = joined_values(w, first, second);
    let q = if x < 128 { x } else { x - 128 };
    assert(0 <= q * w && q * w + w <= 128 * w) by (nonlinear_arith)
        requires 0 <= q < 128, 17 <= w;
    assert(x * w == q * w + if x < 128 { 0 } else { 128 * w }) by (nonlinear_arith)
        requires q == if x < 128 { x } else { x - 128 };
    lemma_kept_beside(old, x * w, v);
    lemma_written_inside(old, x * w, v);
    let half = if x < 128 { first } else { second };
    lemma_kept_beside(half, q * w, v);
    lemma_written_inside(half, q * w, v);
    let now = if x < 128 { joined_values(w, written(first, x * w, v), second) } else {
        joined_values(w, first, written(second, (x - 128) * w, v))
    };
    let want = written(old, x * w, v);
    assert forall|i: int| 0 <= i < 256 * w implies now[i] == want[i] by {
        if x * w <= i < x * w + w {
            assert(want.subrange(x * w, x * w + w)[i - x * w] == want[i]);
            let h = written(half, q * w, v);
            assert(h.subrange(q * w, q * w + w)[i - x * w] == h[i - x * w + q * w]);
        }
    }
    assert(now =~= want);
}

} // verus!

/// Widens the bounds of the head at `at`, of values `width` wide, to take in `value`, as
/// [`super::widen`] does those of narrower ones.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        17 <= width <= 32,
        value@.len() == width,
        48 + 2 * width <= old(span).bytes().len(),
        at < 0x10_0000_0000_0000,
    ensures
        aside_kept(final(store), old(store)),
        final(store).spare() == old(store).spare(),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == old(span).bytes().len(),
        forall|i: int| 0 <= i < 48 ==> #[trigger] final(span).bytes()[i] == old(span).bytes()[i],
        be_at(final(span).bytes(), 48, width as int)
            == if be(value@) < be_at(old(span).bytes(), 48, width as int) { be(value@) }
                else { be_at(old(span).bytes(), 48, width as int) },
        be_at(final(span).bytes(), 48 + width, width as int)
            == if be(value@) > be_at(old(span).bytes(), 48 + width, width as int) { be(value@) }
                else { be_at(old(span).bytes(), 48 + width, width as int) },
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "a width of at most 32; Verus has no `usize::try_from`"
)]
fn widen<M: Memory>(store: &mut Store<M>, at: u64, width: u64, value: &[u8]) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost was = span.bytes();
    }
    let floor = at + WIDE_FLOOR;
    let mut room = [0; 64];
    let (bounds, _) = room.split_at_mut((2 * width) as usize);
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&*span));
    store.read_aside(floor, bounds);
    let (low, high) = bounds.split_at(width as usize);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(low@ =~= was.subrange(48, 48 + w));
        assert(high@ =~= was.subrange(48 + w, 48 + 2 * w));
    }
    let v = Number::of(value);
    let lower = !Number::of(low).at_most(&v);
    let higher = !v.at_most(&Number::of(high));
    if lower {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut *span));
        store.write_aside(floor, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_written_inside(was, 48, value@);
            lemma_written_outside(was, 48, value@, 48 + w, w);
            lemma_kept_beside(was, 48, value@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost lowered = span.bytes();
    }
    if higher {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut *span));
        store.write_aside(floor + width, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_written_inside(lowered, 48 + w, value@);
            lemma_written_outside(lowered, 48 + w, value@, 48, w);
            lemma_kept_beside(lowered, 48 + w, value@);
        }
    }
}

/// Starts the head at `at` of a block of values `width` wide whose extents' entries are
/// `entries`: no bit set, and bounds that the first value lowers and raises to itself.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        17 <= width <= 32,
        48 + 2 * width <= old(span).bytes().len(),
        at < 0x10_0000_0000_0000,
    ensures
        aside_kept(final(store), old(store)),
        final(store).spare() == old(store).spare(),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == old(span).bytes().len(),
        u64_in(final(span).bytes(), 4) == entries.0,
        u64_in(final(span).bytes(), 5) == entries.1,
        forall|y: int| 0 <= y < 256 ==> !#[trigger] bit_in(final(span).bytes(), y),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "a width of at most 32; Verus has no `usize::try_from`"
)]
fn start_head<M: Memory>(store: &mut Store<M>, at: u64, width: u64, entries: (u64, u64)) {
    let (_, empty) = EMPTY_BOUNDS.split_at((32 - width) as usize);
    let (empty, _) = empty.split_at((2 * width) as usize);
    let (first, second) = (le::u64_to(entries.0), le::u64_to(entries.1));
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + WIDE_FLOOR, empty);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost bounds_only = span.bytes();
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + SECOND, &second);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost seconded = span.bytes();
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + BITMAP, &first);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = span.bytes();
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at, &[0; 32]);
    #[cfg(verus_keep_ghost)]
    proof! {
        let now = span.bytes();
        lemma_written_inside(bounds_only, 40, second@);
        lemma_written_inside(seconded, 32, first@);
        lemma_written_outside(seconded, 32, first@, 40, 8);
        lemma_written_outside(was, 0, seq![0u8; 32], 32, 8);
        lemma_written_outside(was, 0, seq![0u8; 32], 40, 8);
        assert(now.subrange(32, 40) =~= first@);
        assert(now.subrange(40, 48) =~= second@);
        lemma_u64();
        lemma_written_inside(was, 0, seq![0u8; 32]);
        assert forall|y: int| 0 <= y < 256 implies !#[trigger] bit_in(now, y) by {
            assert(now.subrange(0, 32)[y / 8] == now[y / 8]);
            lemma_clear(now, y);
        }
    }
}

/// Gives back the extent entry `e` names, held aside, given its token.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<Span>
    requires
        old(store).wf(),
        span.id() == old(store).id(),
        span.start() == at_of(e),
        extent_as(e, span.bytes().len() as int),
    ensures
        aside_kept(final(store), old(store)),
        final(store).spare() >= old(store).spare(),
))]
fn give_extent<M: Memory>(store: &mut Store<M>, e: u64) {
    if let Some(class) = class_in(e) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        store.give_aside(class, e - e % 16);
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// The entry of `slot`'s block, whose table page is `table`, as [`Columns::ensure_body`]
    /// has it, for values that take two extents.
    ///
    /// # Errors
    ///
    /// None: the proofs show that a class holds each extent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            halved(slot.width as int),
            table != 0,
            table == old(self).table_of(slot.column as int, slot.block as int / 512),
            old(store).spare() >= 3,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 3 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), slot.column as int, slot.block as int),
            final(self).cell_as(old(self), slot.column as int),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            final(self).at(slot, slot.column, n),
            r is Ok,
            r matches Ok(e) ==> e != 0 && e == final(self).entry(slot.column as int, slot.block as int),
    ))]
    fn ensure_wide_body<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        slot: &Slot,
        table: u32,
    ) -> Result<u64, Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost column = slot.column as int;
            let ghost b = slot.block as int;
            let ghost t = b / 512;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column), Ghost(t));
        let e = self.read_entry(store, table, slot.block % ENTRIES);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(512 * t + slot.block % 512 == b);
            self.lemma_same_parts(self, store);
            assert(WIDE_FLOOR + 2 * slot.width <= PAGE && HALF * slot.width <= PAGE);
        }
        if e != 0 {
            return Ok(e);
        }
        let Some(head_class) = Class::fitting(WIDE_FLOOR + 2 * slot.width) else {
            return Err(Error::AddressSpaceExhausted);
        };
        let Some(class) = Class::fitting(HALF * slot.width) else {
            return Err(Error::AddressSpaceExhausted);
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(first)))]
        let first_at = store.take_aside(class);
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(second)))]
        let second_at = store.take_aside(class);
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let at = store.take_aside(head_class);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let tracked mut extent = extent;
            assert(before.table_ok(store.id(), column, t));
            let tracked mut page = self.pages.borrow_mut().tracked_remove(table_key(column, t));
        }
        let entries = (
            first_at + u64::from(class.index()),
            second_at + u64::from(class.index()),
        );
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        start_head(store, at, slot.width, entries);
        let e = at + u64::from(head_class.index());
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut page));
        aside::put(
            store,
            u64::from(table) * 4096,
            slot.block % ENTRIES,
            Word::Wide(e),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(table_key(column, t), page);
            self.bodies.borrow_mut().tracked_insert(body_key(column, b), extent);
            self.bodies.borrow_mut().tracked_insert(values_key(column, b), first);
            self.bodies.borrow_mut().tracked_insert(seconds_key(column, b), second);
            head_class.lemma_valid();
            class.lemma_valid();
            lemma_named_class(at, head_class);
            lemma_named_class(first_at, class);
            lemma_named_class(second_at, class);
            assert(self.pages@ =~= before.pages@.insert(table_key(column, t), page));
            lemma_keys_apart(column, b, column, b);
            assert(self.body(column, b) == extent.bytes());
            assert(self.first(column, b) == first.bytes());
            assert(self.second(column, b) == second.bytes());
            assert(self.vals_entry(column, b) == entries.0);
            assert(self.second_entry(column, b) == entries.1);
            assert(bounded(extent.bytes(), self.vals(column, b), slot.width as int));
            self.lemma_entry_put(&before, store.id(), column, b, e, page);
        }
        Ok(e)
    }

    /// Gives the node of `slot`, whose table page is `table`, the value `value`, as wide as its
    /// column's, which take two extents a block.
    ///
    /// # Errors
    ///
    /// None: with the pages it requires to spare, the proofs show it succeeds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            halved(slot.width as int),
            value@.len() == slot.width,
            table != 0,
            table == old(self).table_of(slot.column as int, slot.block as int / 512),
            old(store).spare() >= 3,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 3 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), slot.column as int, slot.block as int),
            final(self).cell_as(old(self), slot.column as int),
            final(self).kept_but(old(self), slot.column as int, n as int / 256),
            r is Ok,
            forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(slot.column as int, m)
                == if m == n { Some(value@) } else { old(self).value(slot.column as int, m) },
    ))]
    #[cold]
    #[inline(never)]
    pub(super) fn set_wide<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        slot: &Slot,
        table: u32,
        value: &[u8],
    ) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let e = self.ensure_wide_body(store, slot, table)?;
        let at = e - e % 16;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.width_of(slot.column as int) == old(self).width_of(slot.column as int));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let from = self.wide_value(store, slot, at);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost (c0, b) = (slot.column as int, slot.block as int);
            let ghost (w, x) = (slot.width as int, slot.offset as int);
            let ghost key = body_key(c0, b);
            let ghost ekey = before.extent_key(c0, b, x);
            assert(before.body_ok(store.id(), c0, b));
            lemma_keys_apart(c0, b, c0, b);
            let ghost y = before.lemma_extent(store.id(), c0, b, x);
            let ghost old_vals = before.vals(c0, b);
            let tracked mut body = self.bodies.borrow_mut().tracked_remove(key);
            let tracked mut extent = self.bodies.borrow_mut().tracked_remove(ekey);
            let ghost orig = body.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        widen(store, at, slot.width, value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = body.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        aside::put_bit(store, at, slot.offset, Bit::Set);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        store.write_aside(from, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = body.bytes();
            assert(now.subrange(32, 40) =~= orig.subrange(32, 40));
            assert(now.subrange(40, 48) =~= orig.subrange(40, 48));
            assert(now.subrange(48, 48 + w) =~= was.subrange(48, 48 + w));
            assert(now.subrange(48 + w, 48 + 2 * w) =~= was.subrange(48 + w, 48 + 2 * w));
            assert forall|z: int| 0 <= z < 256 && z != x implies #[trigger] bit_in(now, z) == bit_in(orig, z) by {
                assert(was[z / 8] == orig[z / 8]);
            }
            self.bodies.borrow_mut().tracked_insert(key, body);
            self.bodies.borrow_mut().tracked_insert(ekey, extent);
            assert(self.bodies@ =~= before.bodies@.insert(key, body).insert(ekey, extent));
            lemma_joined_written(w, before.first(c0, b), before.second(c0, b), x, value@);
            assert(self.width_of(c0) == before.width_of(c0)) by {
                assert(self.root_bytes() == before.root_bytes());
                assert(self.dir_id(c0 / 256) == before.dir_id(c0 / 256));
            }
            let nv = self.vals(c0, b);
            assert(nv == written(old_vals, value_at(w, x), value@));
            lemma_others_kept(old_vals, w, x, value@);
            lemma_bounded_set(orig, now, old_vals, nv, w, x, value@);
            self.lemma_body_changed(&before, store.id(), c0, b, body, ekey, extent);
            assert forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 implies #[trigger] self.value(c0, m)
                == if m == n { Some(value@) } else { before.value(c0, m) } by {
                let z = m % 256;
                if m != n {
                    assert(z != x);
                }
            }
        }
        Ok(())
    }

    /// As [`Columns::give_back`], for a block whose values take two extents.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            halved(slot.width as int),
            table != 0,
            table == old(self).table_of(slot.column as int, slot.block as int / 512),
            e != 0,
            e == old(self).entry(slot.column as int, slot.block as int),
            forall|y: int| 0 <= y < 256 ==> !#[trigger] bit_in(old(self).body(slot.column as int, slot.block as int), y),
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), slot.column as int, slot.block as int),
            final(self).cell_as(old(self), slot.column as int),
            final(self).kept_but(old(self), slot.column as int, slot.block as int),
            forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == slot.block ==> #[trigger] final(self).value(slot.column as int, m)
                == old(self).value(slot.column as int, m),
    ))]
    #[cold]
    #[inline(never)]
    pub(super) fn give_wide<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        slot: &Slot,
        table: u32,
        e: u64,
    ) {
        let at = e - e % 16;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column as int), Ghost(slot.block as int));
        let first = self.values_of(store, at, BITMAP);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column as int), Ghost(slot.block as int));
        let second = self.values_of(store, at, SECOND);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost (c0, b) = (slot.column as int, slot.block as int);
            let ghost t = b / 512;
            lemma_keys_apart(c0, b, c0, b);
            assert(before.body_ok(store.id(), c0, b));
            assert(before.table_ok(store.id(), c0, t));
            let tracked mut page = self.pages.borrow_mut().tracked_remove(table_key(c0, t));
            let tracked body = self.bodies.borrow_mut().tracked_remove(body_key(c0, b));
            let tracked one = self.bodies.borrow_mut().tracked_remove(values_key(c0, b));
            let tracked two = self.bodies.borrow_mut().tracked_remove(seconds_key(c0, b));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut page));
        aside::put(
            store,
            u64::from(table) * 4096,
            slot.block % ENTRIES,
            Word::Wide(0),
        );
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(body));
        give_extent(store, e);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(one));
        give_extent(store, first);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(two));
        give_extent(store, second);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(table_key(c0, t), page);
            assert(self.pages@ =~= before.pages@.insert(table_key(c0, t), page));
            self.lemma_entry_put(&before, store.id(), c0, b, 0, page);
            assert forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == slot.block implies #[trigger] self.value(c0, m)
                == before.value(c0, m) by {
                assert(!bit_in(before.body(c0, b), m % 256));
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// An extent's offset plus its class's number, as an entry holds it, names both.
proof fn lemma_named_class(at: u64, class: Class)
    requires
        at % 16 == 0,
        class.valid(),
        at + class.id() <= u64::MAX,
    ensures
        (at + class.id()) % 16 == class.id(),
        (at + class.id()) - (at + class.id()) % 16 == at,
{
    class.lemma_valid();
    let k = class.id();
    assert((at + k) % 16 == k && (at + k) - (at + k) % 16 == at) by (nonlinear_arith)
        requires at % 16 == 0, 0 <= k <= 14;
}

} // verus!
