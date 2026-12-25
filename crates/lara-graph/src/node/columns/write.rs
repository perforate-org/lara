//! Declaring a column, and giving a node a value in one or taking it away: the pages leading to a
//! block are taken aside and zeroed where none is yet, and a block's head and values when its
//! first value comes; they go back when its last value goes. What a block of values in two extents
//! needs is in [`wide`].

mod wide;

use super::copies::Block;
use super::{BITMAP, CELLS, Cell, Columns, ENTRIES, FLOOR, ONE_PAGE, Slot, TABLES, TOP};
#[cfg(verus_keep_ghost)]
use super::{
    at_of, be, be_at, body_as, body_key, bounded, class_of, extent_as, floor_at, halved, index_key,
    joined_values, seconds_key, table_key, top_key, value_at, values_as, values_key,
};
use crate::error::Error;
use crate::node::aside::{self, Bit, Word};
#[cfg(verus_keep_ghost)]
use crate::node::aside::{aside_kept, bit_in, lemma_zeroed, u32_in, u64_in};
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u64, lemma_u64_zero_bytes, u64_of, window};
use crate::store::memory::Memory;
use crate::store::spell::{narrow, number};
use crate::store::{Class, Store, le};
#[cfg(verus_keep_ghost)]
use crate::store::{
    PAGE, SLAB_CLASSES, Span, lemma_written_inside, lemma_written_outside, written,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

/// The bounds of a body of no values yet, `w` wide: the `2 w` bytes from `16 - w`, a floor of
/// all ones and a ceiling of all zeros, which the first value lowers and raises to itself.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EMPTY_BOUNDS: [u8; 32] = [
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// The highest offset a body may start at: past it, an entry would not hold it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FARTHEST: u64 = 0x10_0000_0000_0000;

/// Widens the bounds of the head at `at`, of values `width` wide, to take in `value`: the
/// floor comes down to it, or the ceiling up to it, where it lies outside them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        1 <= width <= 16,
        value@.len() == width,
        40 + 2 * width <= old(span).bytes().len(),
        at < FARTHEST,
    ensures
        aside_kept(final(store), old(store)),
        final(store).spare() == old(store).spare(),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == old(span).bytes().len(),
        forall|i: int| 0 <= i < floor_at(width as int) ==> #[trigger] final(span).bytes()[i] == old(span).bytes()[i],
        be_at(final(span).bytes(), floor_at(width as int), width as int)
            == if be(value@) < be_at(old(span).bytes(), floor_at(width as int), width as int) { be(value@) }
                else { be_at(old(span).bytes(), floor_at(width as int), width as int) },
        be_at(final(span).bytes(), floor_at(width as int) + width, width as int)
            == if be(value@) > be_at(old(span).bytes(), floor_at(width as int) + width, width as int) { be(value@) }
                else { be_at(old(span).bytes(), floor_at(width as int) + width, width as int) },
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "a width of at most 16; Verus has no `usize::try_from`"
)]
fn widen<M: Memory>(store: &mut Store<M>, at: u64, width: u64, value: &[u8]) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost was = span.bytes();
        let ghost f = floor_at(w);
    }
    let floor = at + FLOOR;
    let mut room = [0; 32];
    let (bounds, _) = room.split_at_mut((2 * width) as usize);
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&*span));
    store.read_aside(floor, bounds);
    let (low, high) = bounds.split_at(width as usize);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(low@ =~= was.subrange(f, f + w));
        assert(high@ =~= was.subrange(f + w, f + 2 * w));
    }
    // Up to 8 bytes are compared as `u64`s, so that the common widths pay for no wider arithmetic.
    let (lower, higher) = if width <= 8 {
        let v = narrow(value);
        (v < narrow(low), v > narrow(high))
    } else {
        let v = number(value);
        (v < number(low), v > number(high))
    };
    if lower {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut *span));
        store.write_aside(floor, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_written_inside(was, f, value@);
            lemma_written_outside(was, f, value@, f + w, w);
            assert forall|i: int| 0 <= i < f implies #[trigger] span.bytes()[i] == was[i] by {
                lemma_written_outside(was, f, value@, i, 1);
                assert(span.bytes().subrange(i, i + 1)[0] == span.bytes()[i]);
                assert(was.subrange(i, i + 1)[0] == was[i]);
            }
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
            lemma_written_inside(lowered, f + w, value@);
            lemma_written_outside(lowered, f + w, value@, f, w);
            assert forall|i: int| 0 <= i < f implies #[trigger] span.bytes()[i] == lowered[i] by {
                lemma_written_outside(lowered, f + w, value@, i, 1);
                assert(span.bytes().subrange(i, i + 1)[0] == span.bytes()[i]);
                assert(lowered.subrange(i, i + 1)[0] == lowered[i]);
            }
        }
    }
}

/// Starts the head at `at` of a block of values `width` wide whose values' entry is `v`: no bit
/// set, and bounds that the first value lowers and raises to itself.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        1 <= width <= 16,
        40 + 2 * width <= old(span).bytes().len(),
        at < FARTHEST,
    ensures
        aside_kept(final(store), old(store)),
        final(store).spare() == old(store).spare(),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == old(span).bytes().len(),
        u64_in(final(span).bytes(), 4) == v,
        forall|y: int| 0 <= y < 256 ==> !#[trigger] bit_in(final(span).bytes(), y),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "a width of at most 16; Verus has no `usize::try_from`"
)]
fn start_head<M: Memory>(store: &mut Store<M>, at: u64, width: u64, v: u64) {
    let (_, empty) = EMPTY_BOUNDS.split_at((16 - width) as usize);
    let (empty, _) = empty.split_at((2 * width) as usize);
    let entry = le::u64_to(v);
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + FLOOR, empty);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost bounded_only = span.bytes();
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + BITMAP, &entry);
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
        lemma_written_inside(bounded_only, 32, entry@);
        lemma_written_outside(was, 0, seq![0u8; 32], 32, 8);
        assert(now.subrange(32, 40) =~= entry@);
        lemma_u64();
        lemma_written_inside(was, 0, seq![0u8; 32]);
        assert forall|y: int| 0 <= y < 256 implies !#[trigger] bit_in(now, y) by {
            assert(now.subrange(0, 32)[y / 8] == now[y / 8]);
            lemma_clear(now, y);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Columns {
    /// The columns hold what `before` does but for the pages and bodies of column `column`'s
    /// block `block`: the same widths and the same values of every node outside it.
    pub(crate) open spec fn kept_but(&self, before: &Self, column: int, block: int) -> bool {
        &&& forall|c: int| 0 <= c < 65536 ==> #[trigger] self.width_of(c) == before.width_of(c)
        &&& forall|c: int| 0 <= c < 65536 ==> #[trigger] self.kind_of(c) == before.kind_of(c)
        &&& forall|c: int, n: int| 0 <= c < 65536 && 0 <= n < 0x1_0000_0000 && (c != column || n / 256 != block)
            ==> #[trigger] self.value(c, n) == before.value(c, n)
    }

    /// The pages of the root and directories are as in `before`, and so are the cells.
    closed spec fn cells_kept(&self, before: &Self) -> bool {
        &&& self.root == before.root
        &&& self.pages@.contains_key(-1) == before.pages@.contains_key(-1)
        &&& self.pages@[-1] == before.pages@[-1]
        &&& forall|d: int| 0 <= d < 256 ==> #[trigger] self.pages@.contains_key(d) == before.pages@.contains_key(d)
            && self.pages@[d] == before.pages@[d]
    }

    /// With the root and directories kept, so are their ids, cells and the directories' health.
    proof fn lemma_cells_kept(&self, before: &Self, id: Loc)
        requires
            self.cells_kept(before),
            before.pages_ok(id),
        ensures
            forall|d: int| 0 <= d < 256 ==> #[trigger] self.dir_id(d) == before.dir_id(d),
            forall|c: int, k: int| 0 <= c < 65536 ==> #[trigger] self.cell(c, k) == before.cell(c, k),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.width_of(c) == before.width_of(c),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.kind_of(c) == before.kind_of(c),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.index_of(c) == before.index_of(c),
            forall|d: int| 0 <= d < 256 ==> #[trigger] self.dir_ok(id, d),
            self.root_ok(id),
    {
        assert(self.root_bytes() == before.root_bytes());
        assert forall|d: int| 0 <= d < 256 implies #[trigger] self.dir_id(d) == before.dir_id(d) by {}
        assert forall|c: int, k: int| 0 <= c < 65536 implies #[trigger] self.cell(c, k) == before.cell(c, k) by {
            assert(self.dir_id(c / 256) == before.dir_id(c / 256));
            assert(self.pages@.contains_key(c / 256) == before.pages@.contains_key(c / 256));
            assert(self.pages@[c / 256] == before.pages@[c / 256]);
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.width_of(c) == before.width_of(c) by {
            assert(self.cell(c, 0) == before.cell(c, 0));
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.kind_of(c) == before.kind_of(c) by {
            assert(self.cell(c, 3) == before.cell(c, 3));
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_of(c) == before.index_of(c) by {
            assert(self.cell(c, 1) == before.cell(c, 1));
        }
        assert forall|d: int| 0 <= d < 256 implies #[trigger] self.dir_ok(id, d) by {
            assert(self.pages@.contains_key(d) == before.pages@.contains_key(d));
            assert(before.dir_ok(id, d));
        }
    }
}

/// Bits of zeroed bytes are clear.
proof fn lemma_clear(bytes: Seq<u8>, x: int)
    requires
        0 <= x < 8 * bytes.len(),
        bytes[x / 8] == 0,
    ensures
        !bit_in(bytes, x),
{
    let s = (x % 8) as u8;
    assert((0u8 >> s) & 1 == 0) by (bit_vector)
        requires s < 8u8;
}

/// Four `u64`s of 0 spell a bitmap of no bits.
proof fn lemma_empty_bitmap(m: Seq<u8>, body: Seq<u8>)
    requires
        m.len() == 32,
        body.len() >= 32,
        m == body.subrange(0, 32),
        u64_of(window(m, 0, 8)) == 0,
        u64_of(window(m, 8, 8)) == 0,
        u64_of(window(m, 16, 8)) == 0,
        u64_of(window(m, 24, 8)) == 0,
    ensures
        forall|y: int| 0 <= y < 256 ==> !#[trigger] bit_in(body, y),
{
    lemma_u64_zero_bytes(m.subrange(0, 8));
    lemma_u64_zero_bytes(m.subrange(8, 16));
    lemma_u64_zero_bytes(m.subrange(16, 24));
    lemma_u64_zero_bytes(m.subrange(24, 32));
    assert forall|i: int| 0 <= i < 32 implies #[trigger] m[i] == 0 by {
        if i < 8 {
            assert(m.subrange(0, 8)[i] == m[i]);
        } else if i < 16 {
            assert(m.subrange(8, 16)[i - 8] == m[i]);
        } else if i < 24 {
            assert(m.subrange(16, 24)[i - 16] == m[i]);
        } else {
            assert(m.subrange(24, 32)[i - 24] == m[i]);
        }
    }
    assert forall|y: int| 0 <= y < 256 implies !#[trigger] bit_in(body, y) by {
        assert(m[y / 8] == body[y / 8]);
        lemma_clear(body, y);
    }
}

/// A head whose bytes before its bounds are as another's has the same bits and values' entry.
proof fn lemma_below_floor(now: Seq<u8>, was: Seq<u8>)
    requires
        40 <= was.len(),
        now.len() == was.len(),
        forall|i: int| 0 <= i < 40 ==> #[trigger] now[i] == was[i],
    ensures
        forall|y: int| 0 <= y < 256 ==> #[trigger] bit_in(now, y) == bit_in(was, y),
        u64_in(now, 4) == u64_in(was, 4),
{
    assert forall|y: int| 0 <= y < 256 implies #[trigger] bit_in(now, y) == bit_in(was, y) by {
        assert(now[y / 8] == was[y / 8]);
    }
    assert(now.subrange(32, 40) =~= was.subrange(32, 40));
}

/// A head that lost bits and whose other bytes stayed keeps its values between its bounds.
proof fn lemma_bounded_kept(was: Seq<u8>, now: Seq<u8>, vals: Seq<u8>, w: int)
    requires
        1 <= w <= 32,
        floor_at(w) + 2 * w <= was.len(),
        now.len() == was.len(),
        bounded(was, vals, w),
        forall|i: int| 32 <= i < now.len() ==> #[trigger] now[i] == was[i],
        forall|y: int| 0 <= y < 256 && #[trigger] bit_in(now, y) ==> bit_in(was, y),
    ensures
        bounded(now, vals, w),
        u64_in(now, 4) == u64_in(was, 4),
        halved(w) ==> u64_in(now, 5) == u64_in(was, 5),
{
    let f = floor_at(w);
    assert(now.subrange(f, f + w) =~= was.subrange(f, f + w));
    assert(now.subrange(f + w, f + 2 * w) =~= was.subrange(f + w, f + 2 * w));
    assert(now.subrange(32, 40) =~= was.subrange(32, 40));
    if halved(w) {
        assert(now.subrange(40, 48) =~= was.subrange(40, 48));
    }
    assert forall|y: int| 0 <= y < 256 && #[trigger] bit_in(now, y) implies {
        &&& be_at(now, floor_at(w), w) <= be_at(vals, value_at(w, y), w)
        &&& be_at(vals, value_at(w, y), w) <= be_at(now, floor_at(w) + w, w)
    } by {
        assert(bit_in(was, y));
    }
}

/// A head given bit `x`, with its bounds widened to take in `v`, of values given `v` at `x`,
/// keeps each value its bitmap marks between them.
proof fn lemma_bounded_set(was: Seq<u8>, now: Seq<u8>, old_vals: Seq<u8>, vals: Seq<u8>, w: int, x: int, v: Seq<u8>)
    requires
        1 <= w <= 32,
        0 <= x < 256,
        bounded(was, old_vals, w),
        forall|y: int| 0 <= y < 256 ==> #[trigger] bit_in(now, y) == (y == x || bit_in(was, y)),
        forall|y: int| 0 <= y < 256 && y != x && bit_in(was, y) ==> #[trigger] vals.subrange(value_at(w, y), value_at(w, y) + w)
            == old_vals.subrange(value_at(w, y), value_at(w, y) + w),
        vals.subrange(value_at(w, x), value_at(w, x) + w) == v,
        be_at(now, floor_at(w), w) <= be_at(was, floor_at(w), w),
        be_at(now, floor_at(w), w) <= be(v),
        be_at(now, floor_at(w) + w, w) >= be_at(was, floor_at(w) + w, w),
        be_at(now, floor_at(w) + w, w) >= be(v),
    ensures
        bounded(now, vals, w),
{
    assert forall|y: int| 0 <= y < 256 && #[trigger] bit_in(now, y) implies {
        &&& be_at(now, floor_at(w), w) <= be_at(vals, value_at(w, y), w)
        &&& be_at(vals, value_at(w, y), w) <= be_at(now, floor_at(w) + w, w)
    } by {
        if y != x {
            assert(bit_in(was, y));
            assert(vals.subrange(value_at(w, y), value_at(w, y) + w) == old_vals.subrange(value_at(w, y), value_at(w, y) + w));
        }
    }
}

/// The keys of two blocks' heads and values differ unless they are one block's, and those of a
/// head, of values and of a second extent of them are never one.
proof fn lemma_keys_apart(c: int, x: int, c0: int, b: int)
    requires
        0 <= c < 65536,
        0 <= c0 < 65536,
        0 <= x < 0x100_0000,
        0 <= b < 0x100_0000,
    ensures
        (c != c0 || x != b) ==> body_key(c, x) != body_key(c0, b) && values_key(c, x) != values_key(c0, b)
            && seconds_key(c, x) != seconds_key(c0, b),
        body_key(c, x) != values_key(c0, b),
        values_key(c, x) != body_key(c0, b),
        seconds_key(c, x) != body_key(c0, b),
        seconds_key(c, x) != values_key(c0, b),
        body_key(c, x) != seconds_key(c0, b),
        values_key(c, x) != seconds_key(c0, b),
{
    assert(0 <= body_key(c, x) < 0x100_0000_0000 && 0 <= body_key(c0, b) < 0x100_0000_0000) by (nonlinear_arith)
        requires 0 <= c < 65536, 0 <= c0 < 65536, 0 <= x < 0x100_0000, 0 <= b < 0x100_0000;
    if c != c0 || x != b {
        assert(body_key(c, x) != body_key(c0, b)) by (nonlinear_arith)
            requires c != c0 || x != b, 0 <= x < 0x100_0000, 0 <= b < 0x100_0000;
    }
}

/// Values given `v` at node offset `x` hold it there, and at every other what they did.
proof fn lemma_others_kept(old_vals: Seq<u8>, w: int, x: int, v: Seq<u8>)
    requires
        1 <= w <= 32,
        0 <= x < 256,
        v.len() == w,
        256 * w <= old_vals.len(),
    ensures
        written(old_vals, value_at(w, x), v).subrange(value_at(w, x), value_at(w, x) + w) == v,
        forall|y: int| 0 <= y < 256 && y != x ==> #[trigger] written(old_vals, value_at(w, x), v).subrange(value_at(w, y), value_at(w, y) + w)
            == old_vals.subrange(value_at(w, y), value_at(w, y) + w),
{
    let now = written(old_vals, value_at(w, x), v);
    assert(x * w + w <= 256 * w && x * w >= 0) by (nonlinear_arith)
        requires 0 <= x < 256, 1 <= w;
    lemma_written_inside(old_vals, value_at(w, x), v);
    assert forall|y: int| 0 <= y < 256 && y != x implies #[trigger] now.subrange(value_at(w, y), value_at(w, y) + w)
        == old_vals.subrange(value_at(w, y), value_at(w, y) + w) by {
        if y < x {
            assert(y * w + w <= x * w) by (nonlinear_arith) requires y < x, w >= 1;
        } else {
            assert(x * w + w <= y * w) by (nonlinear_arith) requires x < y, w >= 1;
        }
        assert(y * w + w <= 256 * w) by (nonlinear_arith) requires 0 <= y < 256, 1 <= w;
        assert(y * w >= 0) by (nonlinear_arith) requires 0 <= y, w >= 1;
        lemma_written_outside(old_vals, value_at(w, x), v, value_at(w, y), w);
    }
}

impl Columns {
    /// The columns are `before` with column `c0`'s entry for block `b` made `e`, its head and
    /// values, if any, held where `e` and the head say: they are held, with the same widths,
    /// pages and other values.
    proof fn lemma_entry_put(&self, before: &Self, id: Loc, c0: int, b: int, e: u64, page: Span)
        requires
            before.held(id),
            0 <= c0 < 65536,
            0 <= b < 0x100_0000,
            before.table_of(c0, b / 512) != 0,
            self.root == before.root,
            self.copies == before.copies,
            self.pages@ == before.pages@.insert(table_key(c0, b / 512), page),
            page.id() == id,
            page.start() == before.table_of(c0, b / 512) * PAGE,
            page.bytes().len() == PAGE,
            forall|j: int| 0 <= j < 512 ==> #[trigger] u64_in(page.bytes(), j)
                == if j == b % 512 { e } else { u64_in(before.pages@[table_key(c0, b / 512)].bytes(), j) },
            forall|k: int| k != body_key(c0, b) && k != values_key(c0, b) && k != seconds_key(c0, b) ==> #[trigger] self.bodies@.contains_key(k)
                == before.bodies@.contains_key(k) && self.bodies@[k] == before.bodies@[k],
            e != 0 ==> {
                &&& before.width_of(c0) != 0
                &&& self.bodies@.contains_key(body_key(c0, b))
                &&& self.bodies@[body_key(c0, b)].id() == id
                &&& self.bodies@[body_key(c0, b)].start() == at_of(e)
                &&& body_as(e, before.width_of(c0) as int, self.body(c0, b))
                &&& self.bodies@.contains_key(values_key(c0, b))
                &&& self.bodies@[values_key(c0, b)].id() == id
                &&& self.bodies@[values_key(c0, b)].start() == at_of(self.vals_entry(c0, b))
                &&& values_as(self.vals_entry(c0, b), before.width_of(c0) as int, self.first(c0, b))
                &&& halved(before.width_of(c0) as int) ==> self.second_ok(id, c0, b, before.width_of(c0) as int)
                &&& bounded(self.body(c0, b), self.vals(c0, b), before.width_of(c0) as int)
            },
        ensures
            self.held(id),
            self.beside(before, c0, b),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.width_of(c) == before.width_of(c),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.kind_of(c) == before.kind_of(c),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.index_of(c) == before.index_of(c),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.top_of(c) == before.top_of(c),
            forall|d: int| 0 <= d < 256 ==> #[trigger] self.dir_id(d) == before.dir_id(d),
            forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 32768 ==> #[trigger] self.table_of(c, u) == before.table_of(c, u),
            forall|c: int, x: int| 0 <= c < 65536 && 0 <= x < 0x100_0000 ==> #[trigger] self.entry(c, x)
                == if c == c0 && x == b { e } else { before.entry(c, x) },
            forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x1_0000_0000 && (c != c0 || m / 256 != b)
                ==> #[trigger] self.value(c, m) == before.value(c, m),
    {
        let t = b / 512;
        let key = body_key(c0, b);
        assert(self.cells_kept(before));
        self.lemma_cells_kept(before, id);
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_at(c, i)
            == before.index_at(c, i) by {
            assert(self.pages@[top_key(c)] == before.pages@[top_key(c)]);
        }
        assert forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 32768 implies #[trigger] self.table_of(c, u)
            == before.table_of(c, u) by {
            assert(self.index_at(c, u / 1024) == before.index_at(c, u / 1024));
            assert(self.pages@[index_key(c, u / 1024)] == before.pages@[index_key(c, u / 1024)]);
        }
        assert forall|c: int, x: int| 0 <= c < 65536 && 0 <= x < 0x100_0000 implies #[trigger] self.entry(c, x)
            == if c == c0 && x == b { e } else { before.entry(c, x) } by {
            assert(self.table_of(c, x / 512) == before.table_of(c, x / 512));
            if c == c0 && x / 512 == t {
                assert(u64_in(page.bytes(), x % 512) == if x % 512 == b % 512 { e } else {
                    u64_in(before.pages@[table_key(c0, t)].bytes(), x % 512) });
            } else {
                assert(self.pages@[table_key(c, x / 512)] == before.pages@[table_key(c, x / 512)]);
            }
        }
        assert forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x1_0000_0000 && (c != c0 || m / 256 != b)
            implies #[trigger] self.value(c, m) == before.value(c, m) by {
            let q = m / 256;
            assert(0 <= q < 0x100_0000);
            assert(self.width_of(c) == before.width_of(c));
            assert(self.entry(c, q) == before.entry(c, q));
            assert(body_key(c, q) != key) by (nonlinear_arith)
                requires c != c0 || q != b, 0 <= q < 0x100_0000, 0 <= b < 0x100_0000, key == 0x100_0000 * c0 + b;
            lemma_keys_apart(c, q, c0, b);
            assert(self.bodies@.contains_key(body_key(c, q)) == before.bodies@.contains_key(body_key(c, q)));
            assert(self.body(c, q) == before.body(c, q));
            assert(self.bodies@.contains_key(values_key(c, q)) == before.bodies@.contains_key(values_key(c, q)));
            assert(self.bodies@[values_key(c, q)] == before.bodies@[values_key(c, q)]);
            assert(self.bodies@.contains_key(seconds_key(c, q)) == before.bodies@.contains_key(seconds_key(c, q)));
            assert(self.vals(c, q) == before.vals(c, q));
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(id, c) by {
            assert(before.index_ok(id, c));
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_page_ok(id, c, i) by {
            assert(before.index_page_ok(id, c, i));
            assert(self.index_at(c, i) == before.index_at(c, i));
        }
        assert forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 32768 implies #[trigger] self.table_ok(id, c, u) by {
            assert(before.table_ok(id, c, u));
        }
        assert forall|c: int, x: int| 0 <= c < 65536 && 0 <= x < 0x100_0000 && (c != c0 || x != b)
            implies #[trigger] self.body(c, x) == before.body(c, x) by {
            lemma_keys_apart(c, x, c0, b);
            assert(self.bodies@.contains_key(body_key(c, x)) == before.bodies@.contains_key(body_key(c, x)));
        }
        assert forall|c: int, x: int| 0 <= c < 65536 && 0 <= x < 0x100_0000 implies #[trigger] self.body_ok(id, c, x) by {
            assert(before.body_ok(id, c, x));
            assert(self.entry(c, x) == if c == c0 && x == b { e } else { before.entry(c, x) });
            if c != c0 || x != b {
                lemma_keys_apart(c, x, c0, b);
                assert(self.bodies@.contains_key(body_key(c, x)) == before.bodies@.contains_key(body_key(c, x)));
                assert(self.bodies@.contains_key(values_key(c, x)) == before.bodies@.contains_key(values_key(c, x)));
                assert(self.bodies@.contains_key(seconds_key(c, x)) == before.bodies@.contains_key(seconds_key(c, x)));
            }
        }
    }

    /// The columns are `before` but for the bytes of column `c0`'s head of block `b` and of an
    /// extent of its values, held at `key`, which stay where they were, as long, the head naming
    /// the same extents: they are held
    /// as `before` is, with the same widths, entries and values but in that block.
    proof fn lemma_body_changed(&self, before: &Self, id: Loc, c0: int, b: int, body: Span, key: int, extent: Span)
        requires
            before.held(id),
            0 <= c0 < 65536,
            0 <= b < 0x100_0000,
            before.entry(c0, b) != 0,
            self.root == before.root,
            self.copies == before.copies,
            self.pages@ == before.pages@,
            self.bodies@ == before.bodies@.insert(body_key(c0, b), body).insert(key, extent),
            key == values_key(c0, b) || (key == seconds_key(c0, b) && halved(before.width_of(c0) as int)),
            body.id() == before.bodies@[body_key(c0, b)].id(),
            body.start() == before.bodies@[body_key(c0, b)].start(),
            body.bytes().len() == before.body(c0, b).len(),
            u64_in(body.bytes(), 4) == before.vals_entry(c0, b),
            halved(before.width_of(c0) as int) ==> u64_in(body.bytes(), 5) == before.second_entry(c0, b),
            extent.id() == before.bodies@[key].id(),
            extent.start() == before.bodies@[key].start(),
            extent.bytes().len() == before.bodies@[key].bytes().len(),
            bounded(body.bytes(), self.vals(c0, b), before.width_of(c0) as int),
        ensures
            self.held(id),
            self.beside(before, c0, b),
            forall|c: int, x: int| #[trigger] self.entry(c, x) == before.entry(c, x),
            self.body(c0, b) == body.bytes(),
            self.kept_but(before, c0, b),
    {
        lemma_keys_apart(c0, b, c0, b);
        assert forall|d: int| #[trigger] self.dir_id(d) == before.dir_id(d) by {}
        assert forall|c: int, k: int| #[trigger] self.cell(c, k) == before.cell(c, k) by {
            assert(self.dir_id(c / 256) == before.dir_id(c / 256));
        }
        assert forall|c: int, i: int| #[trigger] self.index_at(c, i) == before.index_at(c, i) by {
            assert(self.cell(c, 1) == before.cell(c, 1) && self.cell(c, 2) == before.cell(c, 2));
        }
        assert forall|c: int, t: int| #[trigger] self.table_of(c, t) == before.table_of(c, t) by {
            assert(self.index_at(c, t / 1024) == before.index_at(c, t / 1024));
        }
        assert forall|c: int, x: int| #[trigger] self.entry(c, x) == before.entry(c, x) by {
            assert(self.table_of(c, x / 512) == before.table_of(c, x / 512));
        }
        assert forall|c: int| #[trigger] self.width_of(c) == before.width_of(c) by {
            assert(self.cell(c, 0) == before.cell(c, 0));
        }
        assert forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x1_0000_0000 && (c != c0 || m / 256 != b)
            implies #[trigger] self.value(c, m) == before.value(c, m) by {
            assert(self.entry(c, m / 256) == before.entry(c, m / 256));
            lemma_keys_apart(c, m / 256, c0, b);
            assert(self.body(c, m / 256) == before.body(c, m / 256));
            assert(self.vals(c, m / 256) == before.vals(c, m / 256));
        }
        assert forall|d: int| 0 <= d < 256 implies #[trigger] self.dir_ok(id, d) by {
            assert(before.dir_ok(id, d));
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(id, c) by {
            assert(before.index_ok(id, c));
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_page_ok(id, c, i) by {
            assert(before.index_page_ok(id, c, i));
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] self.table_ok(id, c, t) by {
            assert(before.table_ok(id, c, t));
        }
        assert forall|c: int, x: int| 0 <= c < 65536 && 0 <= x < 0x100_0000 implies #[trigger] self.body_ok(id, c, x) by {
            assert(before.body_ok(id, c, x));
            if c == c0 && x == b {
                assert(before.body_ok(id, c0, b));
            } else {
                lemma_keys_apart(c, x, c0, b);
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// Takes a root page where none is, and names it in the store's header.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            forall|c: int| #[trigger] final(self).beside(old(self), c, -1),
            final(self).same_view(old(self)),
            final(self).root_of() != 0,
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).cell(c, 0) == old(self).cell(c, 0)
                && final(self).cell(c, 1) == old(self).cell(c, 1) && final(self).cell(c, 2) == old(self).cell(c, 2) && final(self).cell(c, 3) == old(self).cell(c, 3),
            forall|k: int| k >= 256 ==> #[trigger] final(self).pages@.contains_key(k) == old(self).pages@.contains_key(k)
                && final(self).pages@[k] == old(self).pages@[k],
            final(self).bodies@ == old(self).bodies@,
    ))]
    fn ensure_root<M: Memory>(&mut self, store: &mut Store<M>) {
        if self.root != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_parts(self, store);
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        self.name_root(store, page.offset());
        #[cfg(verus_keep_ghost)]
        proof! {
            page.lemma_fits();
            self.pages.borrow_mut().tracked_insert(-1, token);
            lemma_zeroed(token.bytes());
            assert(self.root_bytes() == token.bytes());
            assert forall|d: int| 0 <= d < 256 implies #[trigger] self.dir_id(d) == 0 by {
                assert(u32_in(token.bytes(), d) == 0);
            }
            assert forall|c: int, k: int| 0 <= c < 65536 implies #[trigger] self.cell(c, k) == before.cell(c, k) by {
                assert(self.dir_id(c / 256) == 0);
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.cell(c, 0) == before.cell(c, 0)
                && self.cell(c, 1) == before.cell(c, 1) && self.cell(c, 2) == before.cell(c, 2)
                && self.cell(c, 3) == before.cell(c, 3) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
                assert(self.cell(c, 1) == before.cell(c, 1));
                assert(self.cell(c, 2) == before.cell(c, 2));
                assert(self.cell(c, 3) == before.cell(c, 3));
            }
            self.lemma_above(&before, store.id());
            assert forall|d: int| 0 <= d < 256 implies #[trigger] self.dir_ok(store.id(), d) by {
                assert(self.dir_id(d) == 0);
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.width_of(c) == before.width_of(c) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
            }
        }
    }

    /// `column`'s directory page, taken where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).root_of() != 0,
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), column as int, -1),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            r != 0,
            r == final(self).dir_id(column as int / 256),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).cell(c, 0) == old(self).cell(c, 0)
                && final(self).cell(c, 1) == old(self).cell(c, 1) && final(self).cell(c, 2) == old(self).cell(c, 2) && final(self).cell(c, 3) == old(self).cell(c, 3),
            forall|k: int| k >= 256 ==> #[trigger] final(self).pages@.contains_key(k) == old(self).pages@.contains_key(k)
                && final(self).pages@[k] == old(self).pages@[k],
            final(self).bodies@ == old(self).bodies@,
    ))]
    fn ensure_dir<M: Memory>(&mut self, store: &mut Store<M>, column: u16) -> u32 {
        let dir = self.dir(store, column);
        if dir != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_parts(self, store);
            }
            return dir;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost s0 = *store;
            let ghost d = column as int / 256;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut root = self.pages.borrow_mut().tracked_remove(-1);
            let ghost was = root.bytes();
        }
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut root));
        aside::put(
            store,
            self.root,
            u64::from(column) / CELLS,
            Word::Narrow(number),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(-1, root);
            self.pages.borrow_mut().tracked_insert(d, token);
            lemma_zeroed(token.bytes());
            assert(self.root_bytes() == root.bytes());
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_id(e)
                == if e == d { number } else { before.dir_id(e) } by {
                assert(u32_in(root.bytes(), e) == if e == d { number } else { u32_in(was, e) });
            }
            assert forall|c: int, k: int| 0 <= c < 65536 && 0 <= k < 3 implies #[trigger] self.cell(c, k) == before.cell(c, k) by {
                if c / 256 == d {
                    assert(u32_in(token.bytes(), 4 * (c % 256) + k) == 0);
                } else {
                    assert(self.pages@[c / 256] == before.pages@[c / 256]);
                }
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.cell(c, 0) == before.cell(c, 0)
                && self.cell(c, 1) == before.cell(c, 1) && self.cell(c, 2) == before.cell(c, 2)
                && self.cell(c, 3) == before.cell(c, 3) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
                assert(self.cell(c, 1) == before.cell(c, 1));
                assert(self.cell(c, 2) == before.cell(c, 2));
                assert(self.cell(c, 3) == before.cell(c, 3));
            }
            self.lemma_above(&before, store.id());
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(s0.id(), e));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.width_of(c) == before.width_of(c) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
            }
        }
        number
    }

    /// Declares `column`, which has no width, with values `width` bytes wide, of the kind numbered
    /// `kind`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            old(store).spare() >= 2,
            old(self).width_of(column as int) == 0,
            1 <= width <= 32,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 2 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).width_of(c)
                == if c == column { width } else { old(self).width_of(c) },
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).kind_of(c)
                == if c == column { kind } else { old(self).kind_of(c) },
            forall|c: int, n: int| 0 <= c < 65536 && 0 <= n < 0x1_0000_0000 ==> #[trigger] final(self).value(c, n)
                == old(self).value(c, n),
    ))]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the copy in the heap stays right"
    )]
    pub(crate) fn declare<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        column: u16,
        width: u32,
        kind: u32,
    ) {
        self.ensure_root(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost rooted = *self;
        }
        let dir = self.ensure_dir(store, column);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost listed = *self;
        }
        self.raise_top(store, column);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rooted.beside(old(self), column as int, -1));
            listed.lemma_beside_all(&rooted, old(self), column as int, -1);
            self.lemma_beside_all(&listed, old(self), column as int, -1);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost d = column as int / 256;
            assert(before.dir_ok(store.id(), d));
            assert(before.index_ok(store.id(), column as int));
            let tracked mut page = self.pages.borrow_mut().tracked_remove(d);
            let ghost was = page.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut page));
        aside::put(
            store,
            u64::from(dir) * 4096,
            4 * (u64::from(column) % CELLS),
            Word::Narrow(width),
        );
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = page.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut page));
        aside::put(
            store,
            u64::from(dir) * 4096,
            4 * (u64::from(column) % CELLS) + 3,
            Word::Narrow(kind),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(d, page);
            assert(self.root_bytes() == before.root_bytes());
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {}
            assert forall|c: int, k: int| 0 <= c < 65536 && 0 <= k < 4 implies #[trigger] self.cell(c, k)
                == if c == column && k == 0 { width } else if c == column && k == 3 { kind } else { before.cell(c, k) } by {
                if c / 256 == d {
                    assert(u32_in(mid, 4 * (c % 256) + k)
                        == if 4 * (c % 256) + k == 4 * (column as int % 256) { width } else { u32_in(was, 4 * (c % 256) + k) });
                    assert(u32_in(page.bytes(), 4 * (c % 256) + k)
                        == if 4 * (c % 256) + k == 4 * (column as int % 256) + 3 { kind } else { u32_in(mid, 4 * (c % 256) + k) });
                } else {
                    assert(self.pages@[c / 256] == before.pages@[c / 256]);
                }
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.cell(c, 1) == before.cell(c, 1)
                && self.cell(c, 2) == before.cell(c, 2) by {
                assert(self.cell(c, 1) == before.cell(c, 1));
                assert(self.cell(c, 2) == before.cell(c, 2));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.cell(c, 0) == before.cell(c, 0)
                || (before.cell(c, 0) == 0 && self.cell(c, 0) <= 32) by {
                assert(self.cell(c, 0) == if c == column { width } else { before.cell(c, 0) });
            }
            self.lemma_above(&before, store.id());
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(store.id(), e));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.width_of(c)
                == if c == column { width } else { old(self).width_of(c) } by {
                assert(self.cell(c, 0) == if c == column { width } else { before.cell(c, 0) });
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.kind_of(c)
                == if c == column { kind } else { old(self).kind_of(c) } by {
                assert(self.cell(c, 0) == if c == column { width } else { before.cell(c, 0) });
                assert(self.cell(c, 3) == if c == column { kind } else { before.cell(c, 3) });
            }
            assert(self.declared_to() == before.declared_to());
            assert(before.top_ok());
            assert(before.declared_to() > column);
            assert forall|c: int| self.declared_to() <= c < 65536 implies #[trigger] self.width_of(c) == 0 by {
                assert(c != column as int);
                assert(before.width_of(c) == 0);
                assert(self.cell(c, 0) == if c == column as int { width } else { before.cell(c, 0) });
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_of(c) == before.index_of(c)
                && self.top_of(c) == before.top_of(c) by {
                assert(self.cell(c, 1) == before.cell(c, 1) && self.cell(c, 2) == before.cell(c, 2));
            }
            assert(self.beside(&before, column as int, -1));
            self.lemma_beside_all(&before, old(self), column as int, -1);
            self.lemma_beside(old(self), column as int, -1);
            assert(old(self).cell_right(column as int));
            self.copies.lemma_declared(column as int);
            self.lemma_block_none(column as int);
            self.lemma_copied(self, column as int, -1);
        }
    }

    /// The index page of `slot`'s block, taken where none is, and the top page with it where
    /// the block lies past the first index page's; `slot` names the column's pages after.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(old(slot), old(slot).column, n),
            old(store).spare() >= 2,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 2 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), old(slot).column as int, old(slot).block as int),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            final(self).at(final(slot), old(slot).column, n),
            r != 0,
            r == final(self).index_at(old(slot).column as int, old(slot).block as int / 512 / 1024),
            forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 ==> #[trigger] final(self).table_of(c, t)
                == old(self).table_of(c, t),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] final(self).entry(c, b)
                == old(self).entry(c, b),
    ))]
    fn ensure_index<M: Memory>(&mut self, store: &mut Store<M>, slot: &mut Slot) -> u32 {
        let i = slot.block / ENTRIES / TABLES;
        if i == 0 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            let index = self.ensure_cell(store, slot, 1);
            return index;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        self.ensure_cell(store, slot, 2);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column));
        let index = self.index_in(store, slot.top, i);
        if index != 0 {
            return index;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        self.take_index(store, slot, i)
    }

    /// The page `slot`'s column's cell's slot `k` names, its first index page (1) or its top
    /// page (2), taken where none is; `slot` names the column's pages after.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(old(slot), old(slot).column, n),
            k == 1 || k == 2,
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), old(slot).column as int, old(slot).block as int),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            final(self).at(final(slot), old(slot).column, n),
            r != 0,
            r == final(self).cell(old(slot).column as int, k as int),
            forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 ==> #[trigger] final(self).table_of(c, t)
                == old(self).table_of(c, t),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] final(self).entry(c, b)
                == old(self).entry(c, b),
    ))]
    fn ensure_cell<M: Memory>(&mut self, store: &mut Store<M>, slot: &mut Slot, k: u64) -> u32 {
        let named = if k == 1 { slot.index } else { slot.top };
        if named != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_parts(self, store);
            }
            return named;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let page = self.take_cell(store, slot, k);
        if k == 1 {
            slot.index = page;
        } else {
            slot.top = page;
        }
        page
    }

    /// A page taken for `slot`'s column's cell's slot `k`, which names none: its first index
    /// page (1) or its top page (2).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            k == 1 || k == 2,
            old(self).cell(slot.column as int, k as int) == 0,
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), slot.column as int, slot.block as int),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            r != 0,
            forall|d: int| 0 <= d < 256 ==> #[trigger] final(self).dir_id(d) == old(self).dir_id(d),
            forall|c: int, j: int| 0 <= c < 65536 && 0 <= j < 3 ==> #[trigger] final(self).cell(c, j)
                == if c == slot.column && j == k { r } else { old(self).cell(c, j) },
            forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 ==> #[trigger] final(self).table_of(c, t)
                == old(self).table_of(c, t),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] final(self).entry(c, b)
                == old(self).entry(c, b),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the pages' tokens from `self`"
    )]
    fn take_cell<M: Memory>(&mut self, store: &mut Store<M>, slot: &Slot, k: u64) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost column = slot.column as int;
            let ghost d = column / 256;
            let ghost key = if k == 1 { index_key(column, 0) } else { top_key(column) };
            assert(before.dir_ok(store.id(), d));
            assert(before.index_ok(store.id(), column));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut dir = self.pages.borrow_mut().tracked_remove(d);
            let ghost was = dir.bytes();
        }
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut dir));
        aside::put(
            store,
            u64::from(slot.dir) * 4096,
            4 * (u64::from(slot.column) % CELLS) + k,
            Word::Narrow(number),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(d, dir);
            self.pages.borrow_mut().tracked_insert(key, token);
            lemma_zeroed(token.bytes());
            assert(self.root_bytes() == before.root_bytes());
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {}
            assert forall|c: int, j: int| 0 <= c < 65536 && 0 <= j < 3 implies #[trigger] self.cell(c, j)
                == if c == column && j == k { number } else { before.cell(c, j) } by {
                if c / 256 == d {
                    assert(u32_in(dir.bytes(), 4 * (c % 256) + j)
                        == if 4 * (c % 256) + j == 4 * (column % 256) + k { number } else { u32_in(was, 4 * (c % 256) + j) });
                } else {
                    assert(self.pages@[c / 256] == before.pages@[c / 256]);
                }
            }
            assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_at(c, i)
                == if c == column && i == 0 && k == 1 { number } else { before.index_at(c, i) } by {
                assert(self.cell(c, 1) == if c == column && k == 1 { number } else { before.cell(c, 1) });
                assert(self.cell(c, 2) == if c == column && k == 2 { number } else { before.cell(c, 2) });
                if c == column && k == 2 && i != 0 {
                    assert(u32_in(token.bytes(), i) == 0);
                } else if i != 0 {
                    assert(self.pages@[top_key(c)] == before.pages@[top_key(c)]);
                }
            }
            assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] self.table_of(c, t)
                == before.table_of(c, t) by {
                let i = t / 1024;
                assert(self.index_at(c, i) == if c == column && i == 0 && k == 1 { number } else { before.index_at(c, i) });
                if c == column && i == 0 && k == 1 {
                    assert(u32_in(token.bytes(), t % 1024) == 0);
                } else {
                    assert(self.pages@[index_key(c, i)] == before.pages@[index_key(c, i)]);
                }
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.entry(c, b)
                == before.entry(c, b) by {
                assert(self.table_of(c, b / 512) == before.table_of(c, b / 512));
                assert(self.pages@[table_key(c, b / 512)] == before.pages@[table_key(c, b / 512)]);
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.width_of(c) == before.width_of(c) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
            }
            assert forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x1_0000_0000 implies #[trigger] self.value(c, m)
                == before.value(c, m) by {
                assert(self.width_of(c) == before.width_of(c));
                assert(self.entry(c, m / 256) == before.entry(c, m / 256));
            }
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(store.id(), e));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(store.id(), c) by {
                assert(before.index_ok(store.id(), c));
                assert(self.cell(c, 0) == before.cell(c, 0));
                assert(self.cell(c, 1) == if c == column && k == 1 { number } else { before.cell(c, 1) });
                assert(self.cell(c, 2) == if c == column && k == 2 { number } else { before.cell(c, 2) });
            }
            assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_page_ok(store.id(), c, i) by {
                assert(before.index_page_ok(store.id(), c, i));
                assert(self.index_at(c, i) == if c == column && i == 0 && k == 1 { number } else { before.index_at(c, i) });
            }
            assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] self.table_ok(store.id(), c, t) by {
                assert(before.table_ok(store.id(), c, t));
                assert(self.table_of(c, t) == before.table_of(c, t));
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.body_ok(store.id(), c, b) by {
                assert(before.body_ok(store.id(), c, b));
                assert(self.entry(c, b) == before.entry(c, b));
                assert(self.width_of(c) == before.width_of(c));
            }
        }
        number
    }

    /// Index page `i`, past the first, of `slot`'s column, which has a top page but not that
    /// index page: taken, and named in the top page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            slot.top != 0,
            1 <= i < 32,
            old(self).index_at(slot.column as int, i as int) == 0,
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), slot.column as int, slot.block as int),
            final(self).cell_as(old(self), slot.column as int),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            final(self).at(slot, slot.column, n),
            r != 0,
            r == final(self).index_at(slot.column as int, i as int),
            forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 ==> #[trigger] final(self).table_of(c, t)
                == old(self).table_of(c, t),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] final(self).entry(c, b)
                == old(self).entry(c, b),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the pages' tokens from `self`"
    )]
    fn take_index<M: Memory>(&mut self, store: &mut Store<M>, slot: &Slot, i: u64) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost column = slot.column as int;
            assert(before.index_ok(store.id(), column));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut top = self.pages.borrow_mut().tracked_remove(top_key(column));
            let ghost was = top.bytes();
        }
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut top));
        aside::put(store, u64::from(slot.top) * 4096, i, Word::Narrow(number));
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(top_key(column), top);
            self.pages.borrow_mut().tracked_insert(index_key(column, i as int), token);
            lemma_zeroed(token.bytes());
            assert(self.cells_kept(&before));
            self.lemma_cells_kept(&before, store.id());
            assert forall|c: int, j: int| 0 <= c < 65536 && 0 <= j < 32 implies #[trigger] self.index_at(c, j)
                == if c == column && j == i { number } else { before.index_at(c, j) } by {
                assert(self.cell(c, 1) == before.cell(c, 1));
                assert(self.cell(c, 2) == before.cell(c, 2));
                if c == column && j != 0 {
                    assert(u32_in(top.bytes(), j) == if j == i { number } else { u32_in(was, j) });
                } else if j != 0 {
                    assert(self.pages@[top_key(c)] == before.pages@[top_key(c)]);
                }
            }
            assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] self.table_of(c, t)
                == before.table_of(c, t) by {
                let j = t / 1024;
                assert(self.index_at(c, j) == if c == column && j == i { number } else { before.index_at(c, j) });
                if c == column && j == i {
                    assert(u32_in(token.bytes(), t % 1024) == 0);
                } else {
                    assert(self.pages@[index_key(c, j)] == before.pages@[index_key(c, j)]);
                }
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.entry(c, b)
                == before.entry(c, b) by {
                assert(self.table_of(c, b / 512) == before.table_of(c, b / 512));
                assert(self.pages@[table_key(c, b / 512)] == before.pages@[table_key(c, b / 512)]);
            }
            assert forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x1_0000_0000 implies #[trigger] self.value(c, m)
                == before.value(c, m) by {
                assert(self.width_of(c) == before.width_of(c));
                assert(self.entry(c, m / 256) == before.entry(c, m / 256));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(store.id(), c) by {
                assert(before.index_ok(store.id(), c));
                assert(self.cell(c, 0) == before.cell(c, 0));
                assert(self.cell(c, 2) == before.cell(c, 2));
            }
            assert forall|c: int, j: int| 0 <= c < 65536 && 0 <= j < 32 implies #[trigger] self.index_page_ok(store.id(), c, j) by {
                assert(before.index_page_ok(store.id(), c, j));
                assert(self.index_at(c, j) == if c == column && j == i { number } else { before.index_at(c, j) });
            }
            assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] self.table_ok(store.id(), c, t) by {
                assert(before.table_ok(store.id(), c, t));
                assert(self.table_of(c, t) == before.table_of(c, t));
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.body_ok(store.id(), c, b) by {
                assert(before.body_ok(store.id(), c, b));
                assert(self.entry(c, b) == before.entry(c, b));
            }
        }
        number
    }

    /// The table page of `slot`'s block in its column's index page `index`, taken where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            index != 0,
            index == old(self).index_at(slot.column as int, slot.block as int / 512 / 1024),
            slot.block < 0x100_0000,
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), slot.column as int, slot.block as int),
            final(self).cell_as(old(self), slot.column as int),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            r != 0,
            r == final(self).table_of(slot.column as int, slot.block as int / 512),
            final(self).cells_kept(old(self)),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] final(self).entry(c, b)
                == old(self).entry(c, b),
    ))]
    fn ensure_table<M: Memory>(&mut self, store: &mut Store<M>, slot: &Slot, index: u32) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column));
        let table = self.table(store, index, slot.block / ENTRIES);
        if table != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_parts(self, store);
            }
            return table;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost column = slot.column as int;
            let ghost t = slot.block as int / 512;
            let ghost i = t / 1024;
            assert(before.index_page_ok(store.id(), column, i));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut pages = self.pages.borrow_mut().tracked_remove(index_key(column, i));
            let ghost was = pages.bytes();
        }
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut pages));
        aside::put(
            store,
            u64::from(index) * 4096,
            slot.block / ENTRIES % TABLES,
            Word::Narrow(number),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(index_key(column, i), pages);
            self.pages.borrow_mut().tracked_insert(table_key(column, t), token);
            lemma_zeroed(token.bytes());
            assert(self.cells_kept(&before));
            self.lemma_cells_kept(&before, store.id());
            assert forall|c: int, j: int| 0 <= c < 65536 && 0 <= j < 32 implies #[trigger] self.index_at(c, j)
                == before.index_at(c, j) by {
                assert(self.pages@[top_key(c)] == before.pages@[top_key(c)]);
            }
            assert forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 32768 implies #[trigger] self.table_of(c, u)
                == if c == column && u == t { number } else { before.table_of(c, u) } by {
                let j = u / 1024;
                assert(self.index_at(c, j) == before.index_at(c, j));
                if c == column && j == i {
                    assert(u32_in(pages.bytes(), u % 1024) == if u % 1024 == t % 1024 { number } else { u32_in(was, u % 1024) });
                } else {
                    assert(self.pages@[index_key(c, j)] == before.pages@[index_key(c, j)]);
                }
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.entry(c, b)
                == before.entry(c, b) by {
                if c == column && b / 512 == t {
                    assert(u64_in(token.bytes(), b % 512) == 0);
                } else {
                    assert(self.pages@[table_key(c, b / 512)] == before.pages@[table_key(c, b / 512)]);
                }
            }
            assert forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x1_0000_0000 implies #[trigger] self.value(c, m)
                == before.value(c, m) by {
                assert(self.width_of(c) == before.width_of(c));
                assert(self.entry(c, m / 256) == before.entry(c, m / 256));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(store.id(), c) by {
                assert(before.index_ok(store.id(), c));
            }
            assert forall|c: int, j: int| 0 <= c < 65536 && 0 <= j < 32 implies #[trigger] self.index_page_ok(store.id(), c, j) by {
                assert(before.index_page_ok(store.id(), c, j));
                assert(self.index_at(c, j) == before.index_at(c, j));
            }
            assert forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 32768 implies #[trigger] self.table_ok(store.id(), c, u) by {
                assert(before.table_ok(store.id(), c, u));
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.body_ok(store.id(), c, b) by {
                assert(before.body_ok(store.id(), c, b));
                assert(self.entry(c, b) == before.entry(c, b));
            }
        }
        number
    }

    /// The entry of `slot`'s block, whose table page is `table`: a head and values are taken,
    /// the head's bitmap cleared, where none are.
    ///
    /// # Errors
    ///
    /// None: [`Error::AddressSpaceExhausted`], were either to lie farther than an entry reaches,
    /// is ruled out by the proofs, since no extent lies past the pages' ids.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            !halved(slot.width as int),
            table != 0,
            table == old(self).table_of(slot.column as int, slot.block as int / 512),
            old(store).spare() >= 2,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 2 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), slot.column as int, slot.block as int),
            final(self).cell_as(old(self), slot.column as int),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            r is Ok,
            r matches Ok(e) ==> e != 0 && e == final(self).entry(slot.column as int, slot.block as int),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).index_of(c) == old(self).index_of(c),
    ))]
    fn ensure_body<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        slot: &Slot,
        table: u32,
    ) -> Result<u64, Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost column = slot.column as int;
            let ghost t = slot.block as int / 512;
            let ghost b = slot.block as int;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column), Ghost(t));
        let e = self.read_entry(store, table, slot.block % ENTRIES);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(512 * t + slot.block % 512 == b);
        }
        if e != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_parts(self, store);
            }
            return Ok(e);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_same_parts(self, store);
            assert(FLOOR + 2 * slot.width <= PAGE && 256 * slot.width <= PAGE);
        }
        let Some(head_class) = Class::fitting(FLOOR + 2 * slot.width) else {
            return Err(Error::AddressSpaceExhausted);
        };
        let Some(values_class) = Class::fitting(256 * slot.width) else {
            return Err(Error::AddressSpaceExhausted);
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(values)))]
        let v_at = store.take_aside(values_class);
        if v_at >= FARTHEST {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(values));
            store.give_aside(values_class, v_at);
            return Err(Error::AddressSpaceExhausted);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let at = store.take_aside(head_class);
        if at >= FARTHEST {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extent));
            store.give_aside(head_class, at);
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(values));
            store.give_aside(values_class, v_at);
            return Err(Error::AddressSpaceExhausted);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let tracked mut extent = extent;
            assert(before.table_ok(store.id(), column, t));
            let tracked mut page = self.pages.borrow_mut().tracked_remove(table_key(column, t));
            let ghost was = page.bytes();
        }
        let v = v_at + u64::from(values_class.index());
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        start_head(store, at, slot.width, v);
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
            self.bodies.borrow_mut().tracked_insert(values_key(column, b), values);
            head_class.lemma_valid();
            values_class.lemma_valid();
            assert(e % 16 == head_class.id() && e - e % 16 == at) by (nonlinear_arith)
                requires at % 16 == 0, 0 <= head_class.id() <= 14, e == at + head_class.id();
            assert(v % 16 == values_class.id() && v - v % 16 == v_at) by (nonlinear_arith)
                requires v_at % 16 == 0, 0 <= values_class.id() <= 14, v == v_at + values_class.id();
            assert(self.pages@ =~= before.pages@.insert(table_key(column, t), page));
            lemma_keys_apart(column, b, column, b);
            assert(self.body(column, b) == extent.bytes());
            assert(self.vals(column, b) == values.bytes());
            assert(self.vals_entry(column, b) == v);
            assert(bounded(extent.bytes(), values.bytes(), slot.width as int));
            self.lemma_entry_put(&before, store.id(), column, b, e, page);
        }
        Ok(e)
    }

    /// Gives node `n` the value `value` in `column`, which is declared as wide as it.
    ///
    /// # Errors
    ///
    /// None: with the pages it requires to spare, the proofs show it succeeds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            n < 0x1_0000_0000,
            old(self).width_of(column as int) != 0,
            value@.len() == old(self).width_of(column as int),
            old(store).spare() >= 6,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 6 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            final(self).kept_but(old(self), column as int, n as int / 256),
            r is Ok ==> forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(column as int, m)
                == if m == n { Some(value@) } else { old(self).value(column as int, m) },
            r is Ok,
    ))]
    pub(crate) fn set<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        column: u16,
        n: u64,
        value: &[u8],
    ) -> Result<(), Error> {
        let Some(slot) = self.slot(store, column, n) else {
            return Err(Error::UndeclaredColumn);
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(column), Ghost(n));
        self.set_slot(store, slot, value)
    }

    /// Gives the node `slot` is of the value `value`, as wide as its column.
    ///
    /// # Errors
    ///
    /// None: with the pages it requires to spare, the proofs show it succeeds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(column): Ghost<u16>, Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            old(self).at(&slot, column, n),
            value@.len() == old(self).width_of(column as int),
            old(store).spare() >= 6,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 6 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            final(self).kept_but(old(self), column as int, n as int / 256),
            r is Ok ==> forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(column as int, m)
                == if m == n { Some(value@) } else { old(self).value(column as int, m) },
            r is Ok,
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "Verus proves the byte within the bitmap"
    )]
    pub(crate) fn set_slot<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        slot: Slot,
        value: &[u8],
    ) -> Result<(), Error> {
        let Some(kept) = self.copies.block(slot.column, slot.block) else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            let set = self.set_paged(store, slot, value);
            return set;
        };
        let place = (slot.offset / 8) as usize;
        let (head, values, byte) = (kept.head, kept.values, kept.bitmap[place]);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost (c0, b) = (column as int, slot.block as int);
            assert(before.block_right(c0, b));
            assert(before.body_ok(store.id(), c0, b));
            assert(byte == before.body(c0, b)[place as int]);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let made = self.put_value(store, &slot, (head, values, byte), value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost put = *self;
            put.lemma_beside(&before, c0, b);
        }
        self.copies.mark(slot.column, slot.block, place, made);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_same_pages(&put, store.id());
            assert(before.cell_right(c0));
            self.lemma_copied(&put, c0, b);
        }
        Ok(())
    }

    /// Writes `value` where `slot`'s is, into its block, whose head's entry, values' offset and
    /// bitmap's byte are `block`: the bounds, the bit and the value. The byte as it is then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            !halved(slot.width as int),
            value@.len() == slot.width,
            block.0 != 0,
            block.0 == old(self).entry(slot.column as int, slot.block as int),
            block.1 == at_of(old(self).vals_entry(slot.column as int, slot.block as int)),
            block.2 == old(self).body(slot.column as int, slot.block as int)[slot.offset as int / 8],
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() == old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), slot.column as int, slot.block as int),
            final(self).cell_as(old(self), slot.column as int),
            final(self).cells_kept(old(self)),
            final(self).kept_but(old(self), slot.column as int, slot.block as int),
            forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == slot.block ==> #[trigger] final(self).value(slot.column as int, m)
                == if m == n { Some(value@) } else { old(self).value(slot.column as int, m) },
            final(self).entry(slot.column as int, slot.block as int) == block.0,
            final(self).vals_entry(slot.column as int, slot.block as int)
                == old(self).vals_entry(slot.column as int, slot.block as int),
            final(self).body(slot.column as int, slot.block as int).subrange(0, 32)
                == old(self).body(slot.column as int, slot.block as int).subrange(0, 32).update(slot.offset as int / 8, r),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the block's tokens from `self`"
    )]
    #[inline]
    fn put_value<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        slot: &Slot,
        block: (u64, u64, u8),
        value: &[u8],
    ) -> u8 {
        let (e, values, byte) = block;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost c0 = slot.column as int;
            let ghost b = slot.block as int;
            let ghost key = body_key(c0, b);
            let ghost vkey = values_key(c0, b);
            let ghost w = slot.width as int;
            let ghost x = slot.offset as int;
            assert(before.body_ok(store.id(), c0, b));
            lemma_keys_apart(c0, b, c0, b);
            assert(x * w + w <= 256 * w && x * w >= 0) by (nonlinear_arith)
                requires 0 <= x < 256, 1 <= w <= 16;
        }
        let at = e - e % 16;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut body = self.bodies.borrow_mut().tracked_remove(key);
            let tracked mut vals = self.bodies.borrow_mut().tracked_remove(vkey);
            let ghost orig = body.bytes();
            let ghost old_vals = vals.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        widen(store, at, slot.width, value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = body.bytes();
            lemma_below_floor(was, orig);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        let made = aside::put_bit_in(store, at, slot.offset, byte, Bit::Set);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut vals));
        store.write_aside(values + slot.offset * slot.width, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = body.bytes();
            let nv = vals.bytes();
            assert(now.subrange(32, 40) =~= was.subrange(32, 40));
            lemma_others_kept(old_vals, w, x, value@);
            let f = floor_at(w);
            assert(now.subrange(f, f + w) =~= was.subrange(f, f + w));
            assert(now.subrange(f + w, f + 2 * w) =~= was.subrange(f + w, f + 2 * w));
            assert(be(value@) == be_at(nv, value_at(w, x), w));
            lemma_bounded_set(orig, now, old_vals, nv, w, x, value@);
            assert(now.subrange(0, 32) =~= orig.subrange(0, 32).update(x / 8, made));
            self.bodies.borrow_mut().tracked_insert(key, body);
            self.bodies.borrow_mut().tracked_insert(vkey, vals);
            assert(self.bodies@ =~= before.bodies@.insert(key, body).insert(vkey, vals));
            assert(self.first(c0, b) == nv);
            self.lemma_body_changed(&before, store.id(), c0, b, body, vkey, vals);
            assert forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 implies #[trigger] self.value(c0, m)
                == if m == n { Some(value@) } else { before.value(c0, m) } by {
                let y = m % 256;
                if m != n {
                    assert(y != x);
                }
            }
        }
        made
    }

    /// As [`Self::set_slot`], where the heap's copy lacks the block: by the pages that lead to
    /// it, taken where none are. The copy takes the block and the column's cell.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            old(self).at(&slot, slot.column, n),
            value@.len() == slot.width,
            old(store).spare() >= 6,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 6 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            final(self).kept_but(old(self), slot.column as int, n as int / 256),
            r is Ok ==> forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(slot.column as int, m)
                == if m == n { Some(value@) } else { old(self).value(slot.column as int, m) },
            r is Ok,
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        clippy::indexing_slicing,
        reason = "a width of at most 32, and Verus proves the byte within the bitmap"
    )]
    #[cold]
    #[inline(never)]
    fn set_paged<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        slot: Slot,
        value: &[u8],
    ) -> Result<(), Error> {
        let mut slot = slot;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost (c0, b) = (slot.column as int, slot.block as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let index = self.ensure_index(store, &mut slot);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        let table = self.ensure_table(store, &slot, index);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_cells_kept(&mid, store.id());
            self.lemma_beside_all(&mid, &before, c0, b);
        }
        let cell = Cell {
            dir: slot.dir,
            width: slot.width as u32,
            index: slot.index,
            top: slot.top,
            kind: slot.kind,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost tabled = *self;
        }
        if slot.width > ONE_PAGE {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            let set = self.set_wide(store, &slot, table, value);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost put = *self;
                put.lemma_beside_all(&tabled, &before, c0, b);
                put.lemma_beside(&before, c0, b);
                assert(before.block_right(c0, b));
                assert(put.copies.block_of(c0, b) is None);
            }
            self.copies.seat(slot.column, cell);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_pages(&put, store.id());
                assert(before.cell_right(c0));
            self.lemma_copied(&put, c0, b);
            }
            return set;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let e = self.ensure_body(store, &slot, table)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost bodied = *self;
            bodied.lemma_beside_all(&tabled, &before, c0, b);
            assert(bodied.body_ok(store.id(), c0, b));
        }
        let mut bitmap = [0; 32];
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(c0), Ghost(b));
        let v = self.head_at(store, e - e % 16, 0, &mut bitmap);
        let values = v - v % 16;
        let place = (slot.offset / 8) as usize;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let made = self.put_value(store, &slot, (e, values, bitmap[place]), value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost put = *self;
            assert(bitmap@ =~= bodied.body(c0, b).subrange(0, 32));
            put.lemma_cells_kept(&bodied, store.id());
            put.lemma_beside_all(&bodied, &before, c0, b);
            put.lemma_beside(&before, c0, b);
        }
        bitmap[place] = made;
        self.copies.seat(slot.column, cell);
        self.copies.put(
            slot.column,
            slot.block,
            Block {
                head: e,
                values,
                bitmap,
            },
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_same_pages(&put, store.id());
            assert(before.cell_right(c0));
            self.lemma_copied(&put, c0, b);
        }
        Ok(())
    }

    /// Takes away node `n`'s value in `column`, if it is declared; whether it had one. A body
    /// whose last value goes is given back.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            n < 0x1_0000_0000,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            final(self).kept_but(old(self), column as int, n as int / 256),
            r == old(self).value(column as int, n as int) is Some,
            forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(column as int, m)
                == if m == n { None } else { old(self).value(column as int, m) },
    ))]
    pub(crate) fn clear<M: Memory>(&mut self, store: &mut Store<M>, column: u16, n: u64) -> bool {
        let Some(slot) = self.slot(store, column, n) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(column), Ghost(n));
        self.clear_at(store, &slot)
    }

    /// Takes away the value that sits at `slot`; whether there was one. A body whose last value
    /// goes is given back.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(column): Ghost<u16>, Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            n < 0x1_0000_0000,
            old(self).at(slot, column, n),
            old(self).width_of(column as int) != 0,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            final(self).kept_but(old(self), column as int, n as int / 256),
            r == old(self).value(column as int, n as int) is Some,
            forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(column as int, m)
                == if m == n { None } else { old(self).value(column as int, m) },
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "Verus proves the byte within the bitmap"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the copy in the heap stays right"
    )]
    pub(crate) fn clear_at<M: Memory>(&mut self, store: &mut Store<M>, slot: &Slot) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost c0 = slot.column as int;
            let ghost b = slot.block as int;
            let ghost key = body_key(c0, b);
            let ghost w = slot.width as int;
            let ghost x = slot.offset as int;
            assert(before.body_ok(store.id(), c0, b));
            assert(before.block_right(c0, b));
        }
        let (e, mut bitmap) = if let Some(kept) = self.copies.block(slot.column, slot.block) {
            (kept.head, kept.bitmap)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            let e = self.entry_of(store, slot);
            if e == 0 {
                return false;
            }
            let mut bitmap = [0; 32];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
            store.read_aside(e - e % 16, &mut bitmap);
            (e, bitmap)
        };
        let at = e - e % 16;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bitmap@ =~= before.body(c0, b).subrange(0, 32));
        }
        let place = (slot.offset / 8) as usize;
        let byte = bitmap[place];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(byte == before.body(c0, b)[x / 8]);
        }
        if (byte >> (slot.offset % 8)) & 1 != 1 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut body = self.bodies.borrow_mut().tracked_remove(key);
            let ghost was = body.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        let left = aside::put_bit_in(store, at, slot.offset, byte, Bit::Clear);
        bitmap[place] = left;
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = body.bytes();
            let vkey = values_key(c0, b);
            assert(bitmap@ =~= now.subrange(0, 32));
            lemma_keys_apart(c0, b, c0, b);
            assert forall|i: int| 32 <= i < now.len() implies #[trigger] now[i] == was[i] by {}
            lemma_bounded_kept(was, now, before.vals(c0, b), w);
            self.bodies.borrow_mut().tracked_insert(key, body);
            assert(self.bodies@ =~= before.bodies@.insert(key, body).insert(vkey, before.bodies@[vkey]));
            self.lemma_body_changed(&before, store.id(), c0, b, body, vkey, before.bodies@[vkey]);
            self.lemma_beside(&before, c0, b);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost cleared = *self;
        }
        if le::u64_at(&bitmap, 0) == 0
            && le::u64_at(&bitmap, 8) == 0
            && le::u64_at(&bitmap, 16) == 0
            && le::u64_at(&bitmap, 24) == 0
        {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_empty_bitmap(bitmap@, self.body(c0, b));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.at(slot, slot.column, n));
            }
            let t = slot.block / ENTRIES;
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            let index = self.index(store, slot, t / TABLES);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(slot.column));
            let table = self.table(store, index, t);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            self.give_back(store, slot, table, e);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost given = *self;
                given.lemma_beside_all(&cleared, &before, c0, b);
                given.lemma_beside(&before, c0, b);
            }
            self.copies.forget(slot.column, slot.block);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_pages(&given, store.id());
                assert(before.cell_right(c0));
                self.lemma_copied(&given, c0, b);
            }
        } else {
            self.copies.mark(slot.column, slot.block, place, left);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_pages(&cleared, store.id());
                assert(before.cell_right(c0));
                self.lemma_copied(&cleared, c0, b);
            }
        }
        true
    }

    /// Takes away every value of node `n`'s, in each column declared: what deleting it ends
    /// with. The root page says how far the columns declared reach, and which directory pages
    /// there are, so it reads the cells of those pages up to there, and no other.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).copied(),
            n < 0x1_0000_0000,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).copied(),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).width_of(c) == old(self).width_of(c),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).kind_of(c) == old(self).kind_of(c),
            forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x1_0000_0000 ==> #[trigger] final(self).value(c, m)
                == if m == n { None } else { old(self).value(c, m) },
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a column below 65536; Verus has no `u16::try_from`"
    )]
    pub(crate) fn clear_node<M: Memory>(&mut self, store: &mut Store<M>, n: u64) {
        let top = self.read_top(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *self;
            let ghost s0 = *store;
        }
        let mut c: u64 = 0;
        // Bound: capped: `read_top` caps the columns at 65536.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n < 0x1_0000_0000,
            c <= top,
            top <= 65536,
            top == start.declared_to() || (top == 65536 && start.declared_to() > 65536),
            store.wf(),
            self.wf(store),
            self.copied(),
            aside_kept(store, &s0),
            store.spare() >= s0.spare(),
            start.wf(&s0),
            forall|e: int| 0 <= e < 65536 ==> #[trigger] self.width_of(e) == start.width_of(e),
            forall|e: int| 0 <= e < 65536 ==> #[trigger] self.kind_of(e) == start.kind_of(e),
            forall|e: int, m: int| 0 <= e < 65536 && 0 <= m < 0x1_0000_0000 && m != n
                ==> #[trigger] self.value(e, m) == start.value(e, m),
            forall|e: int| 0 <= e < c ==> #[trigger] self.value(e, n as int) is None,
        decreases top - c,
        ))]
        while c < top {
            let column = c as u16;
            let cell = c % CELLS;
            if cell == 0 && self.none_beside(store, column) {
                let past = if top - c > CELLS { c + CELLS } else { top };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|e: int| 0 <= e < past implies #[trigger] self.value(e, n as int) is None by {
                        if e >= c {
                            assert(e / 256 == c as int / 256);
                            assert(self.width_of(e) == 0);
                            self.lemma_undeclared(e, n as int);
                        }
                    }
                }
                c = past;
            } else {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost before = *self;
                }
                self.clear(store, column, n);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|e: int, m: int| 0 <= e < 65536 && 0 <= m < 0x1_0000_0000 && m != n
                        implies #[trigger] self.value(e, m) == start.value(e, m) by {
                        if e == c && m / 256 == n / 256 {
                            assert(self.value(e, m) == before.value(e, m));
                        } else {
                            assert(self.value(e, m) == before.value(e, m));
                        }
                    }
                    assert forall|e: int| 0 <= e < c implies #[trigger] self.value(e, n as int) is None by {
                        assert(self.value(e, n as int) == before.value(e, n as int));
                    }
                }
                c += 1;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(start.top_ok());
            assert forall|e: int, m: int| 0 <= e < 65536 && 0 <= m < 0x1_0000_0000 implies #[trigger] self.value(e, m)
                == if m == n { None } else { start.value(e, m) } by {
                if m == n && e >= top {
                    assert(start.width_of(e) == 0);
                    assert(self.width_of(e) == 0);
                }
            }
        }
    }

    /// One past the last column declared, as the root page keeps it, and no more than 65536.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
        ensures
            r <= 65536,
            r == self.declared_to() || (r == 65536 && self.declared_to() > 65536),
    ))]
    pub(crate) fn read_top<M: Memory>(&self, store: &Store<M>) -> u64 {
        if self.root == 0 {
            return 0;
        }
        let mut four = [0; 4];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow().tracked_borrow(-1)));
        store.read_aside(self.root + 4 * TOP, &mut four);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(four@ =~= self.root_bytes().subrange(1024, 1028));
            assert(window(four@, 0, 4) =~= four@);
        }
        let declared = u64::from(le::u32_at(&four, 0));
        if declared > 65536 { 65536 } else { declared }
    }

    /// Makes the root page say that the columns declared reach `column` at least.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).root_of() != 0,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() == old(store).spare(),
            final(self).wf(final(store)),
            final(self).beside(old(self), column as int, -1),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            final(self).declared_to() > column,
            forall|d: int| 0 <= d < 256 ==> #[trigger] final(self).dir_id(d) == old(self).dir_id(d),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).cell(c, 0) == old(self).cell(c, 0)
                && final(self).cell(c, 1) == old(self).cell(c, 1) && final(self).cell(c, 2) == old(self).cell(c, 2) && final(self).cell(c, 3) == old(self).cell(c, 3),
            forall|k: int| k >= 0 ==> #[trigger] final(self).pages@.contains_key(k) == old(self).pages@.contains_key(k)
                && final(self).pages@[k] == old(self).pages@[k],
            final(self).bodies@ == old(self).bodies@,
    ))]
    fn raise_top<M: Memory>(&mut self, store: &mut Store<M>, column: u16) {
        if self.read_top(store) > u64::from(column) {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_parts(self, store);
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let tracked mut root = self.pages.borrow_mut().tracked_remove(-1);
            let ghost was = root.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut root));
        aside::put(store, self.root, TOP, Word::Narrow(u32::from(column) + 1));
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(-1, root);
            assert(self.root_bytes() == root.bytes());
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {
                assert(u32_in(root.bytes(), e) == u32_in(was, e));
            }
            assert forall|c: int, k: int| 0 <= c < 65536 implies #[trigger] self.cell(c, k) == before.cell(c, k) by {
                assert(self.dir_id(c / 256) == before.dir_id(c / 256));
                assert(self.pages@[c / 256] == before.pages@[c / 256]);
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.cell(c, 0) == before.cell(c, 0)
                && self.cell(c, 1) == before.cell(c, 1) && self.cell(c, 2) == before.cell(c, 2)
                && self.cell(c, 3) == before.cell(c, 3) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
                assert(self.cell(c, 1) == before.cell(c, 1));
                assert(self.cell(c, 2) == before.cell(c, 2));
                assert(self.cell(c, 3) == before.cell(c, 3));
            }
            self.lemma_above(&before, store.id());
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(store.id(), e));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.width_of(c) == before.width_of(c) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
            }
            assert(self.declared_to() == column + 1);
        }
    }

    /// Gives back the head and values of `slot`'s block, which holds no value, and clears its
    /// entry `e` in its table page `table`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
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
    fn give_back<M: Memory>(&mut self, store: &mut Store<M>, slot: &Slot, table: u32, e: u64) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.body_ok(store.id(), slot.column as int, slot.block as int));
            lemma_keys_apart(slot.column as int, slot.block as int, slot.column as int, slot.block as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column as int), Ghost(slot.block as int));
        let v = self.values_of(store, e - e % 16, BITMAP);
        if slot.width > ONE_PAGE {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            self.give_wide(store, slot, table, e);
            return;
        }
        let (Some(class), Some(values_class)) = (class_in(e), class_in(v)) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.body_ok(store.id(), slot.column as int, slot.block as int));
            }
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost c0 = slot.column as int;
            let ghost b = slot.block as int;
            let ghost t = b / 512;
            assert(before.body_ok(store.id(), c0, b));
            assert(before.table_ok(store.id(), c0, t));
            let tracked mut page = self.pages.borrow_mut().tracked_remove(table_key(c0, t));
            let tracked body = self.bodies.borrow_mut().tracked_remove(body_key(c0, b));
            let tracked vals = self.bodies.borrow_mut().tracked_remove(values_key(c0, b));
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
        store.give_aside(class, e - e % 16);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(vals));
        store.give_aside(values_class, v - v % 16);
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

/// The class an entry names, if it names one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(c) ==> c.valid() && c.id() == class_of(e),
        class_of(e) <= SLAB_CLASSES ==> r is Some,
))]
#[expect(
    clippy::as_conversions,
    reason = "below 16; Verus has no `u8::try_from`"
)]
fn class_in(e: u64) -> Option<Class> {
    Class::of((e % 16) as u8)
}
