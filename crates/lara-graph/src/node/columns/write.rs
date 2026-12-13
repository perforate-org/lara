//! Declaring a column, and giving a node a value in one or taking it away: the pages leading to a
//! block are taken aside and zeroed where none is yet, and a block's body when its first value
//! comes; a body goes back when its last value goes.

use super::{BITMAP, CELLS, Columns, ENTRIES, Slot, number};
#[cfg(verus_keep_ghost)]
use super::{
    at_of, be, be_at, body_as, body_key, bounded, class_of, floor_at, index_key, table_key,
    value_at,
};
use crate::error::Error;
use crate::node::aside::{self, Bit, Word};
#[cfg(verus_keep_ghost)]
use crate::node::aside::{aside_kept, bit_in, lemma_zeroed, u32_in, u64_in};
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u64_zero_bytes, u64_of, window};
use crate::store::memory::Memory;
use crate::store::{Class, Store, le};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, Span, lemma_written_inside, lemma_written_outside};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

/// The bounds of a body of no values yet, `w` wide: the `2 w` bytes from `8 - w`, a floor of
/// all ones and a ceiling of all zeros, which the first value lowers and raises to itself.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const EMPTY_BOUNDS: [u8; 16] = [
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// The highest offset a body may start at: past it, an entry would not hold it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FARTHEST: u64 = 0x10_0000_0000_0000;

/// Widens the bounds of the body at `at`, of values `width` wide, to take in `value`: the
/// floor comes down to it, or the ceiling up to it, where it lies outside them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        1 <= width <= 8,
        value@.len() == width,
        32 + 258 * width <= old(span).bytes().len(),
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
    reason = "a width of at most 8; Verus has no `usize::try_from`"
)]
fn widen<M: Memory>(store: &mut Store<M>, at: u64, width: u64, value: &[u8]) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        let ghost was = span.bytes();
        let ghost f = floor_at(w);
    }
    let floor = at + BITMAP + 256 * width;
    let mut room = [0; 16];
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
    let v = number(value);
    if v < number(low) {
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
    if v > number(high) {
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

#[cfg(verus_keep_ghost)]
verus! {

impl Columns {
    /// The columns hold what `before` does but for the pages and bodies of column `column`'s
    /// block `block`: the same widths and the same values of every node outside it.
    pub(crate) open spec fn kept_but(&self, before: &Self, column: int, block: int) -> bool {
        &&& forall|c: int| 0 <= c < 65536 ==> #[trigger] self.width_of(c) == before.width_of(c)
        &&& forall|c: int, n: int| 0 <= c < 65536 && 0 <= n < 0x800_0000 && (c != column || n / 256 != block)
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

/// A body whose bytes before its bounds are as another's has the same bits and values.
proof fn lemma_below_floor(now: Seq<u8>, was: Seq<u8>, w: int)
    requires
        1 <= w <= 8,
        32 + 256 * w <= was.len(),
        now.len() == was.len(),
        forall|i: int| 0 <= i < floor_at(w) ==> #[trigger] now[i] == was[i],
    ensures
        forall|y: int| 0 <= y < 256 ==> #[trigger] bit_in(now, y) == bit_in(was, y),
        forall|y: int| 0 <= y < 256 ==> #[trigger] now.subrange(value_at(w, y), value_at(w, y) + w)
            == was.subrange(value_at(w, y), value_at(w, y) + w),
{
    assert forall|y: int| 0 <= y < 256 implies #[trigger] bit_in(now, y) == bit_in(was, y) by {
        assert(now[y / 8] == was[y / 8]);
    }
    assert forall|y: int| 0 <= y < 256 implies #[trigger] now.subrange(value_at(w, y), value_at(w, y) + w)
        == was.subrange(value_at(w, y), value_at(w, y) + w) by {
        assert(y * w + w <= 256 * w && 0 <= y * w) by (nonlinear_arith)
            requires 0 <= y < 256, 1 <= w;
        assert(now.subrange(value_at(w, y), value_at(w, y) + w) =~= was.subrange(value_at(w, y), value_at(w, y) + w));
    }
}

/// A body whose bitmap lost bits and whose other bytes stayed keeps its values between its
/// bounds.
proof fn lemma_bounded_kept(was: Seq<u8>, now: Seq<u8>, w: int)
    requires
        1 <= w <= 8,
        32 + 258 * w <= was.len(),
        now.len() == was.len(),
        bounded(was, w),
        forall|i: int| 32 <= i < now.len() ==> #[trigger] now[i] == was[i],
        forall|y: int| 0 <= y < 256 && #[trigger] bit_in(now, y) ==> bit_in(was, y),
    ensures
        bounded(now, w),
{
    let f = floor_at(w);
    assert(now.subrange(f, f + w) =~= was.subrange(f, f + w));
    assert(now.subrange(f + w, f + 2 * w) =~= was.subrange(f + w, f + 2 * w));
    assert forall|y: int| 0 <= y < 256 && #[trigger] bit_in(now, y) implies {
        &&& be_at(now, floor_at(w), w) <= be_at(now, value_at(w, y), w)
        &&& be_at(now, value_at(w, y), w) <= be_at(now, floor_at(w) + w, w)
    } by {
        assert(bit_in(was, y));
        lemma_values_kept(now, was, w, y);
    }
}

/// A body given the value `v` at `x`, with its bounds widened to take it in, keeps each value
/// its bitmap marks between them.
proof fn lemma_bounded_set(was: Seq<u8>, now: Seq<u8>, w: int, x: int, v: Seq<u8>)
    requires
        1 <= w <= 8,
        0 <= x < 256,
        32 + 258 * w <= was.len(),
        now.len() == was.len(),
        bounded(was, w),
        forall|y: int| 0 <= y < 256 ==> #[trigger] bit_in(now, y) == (y == x || bit_in(was, y)),
        forall|y: int| 0 <= y < 256 && y != x && bit_in(was, y) ==> #[trigger] now.subrange(value_at(w, y), value_at(w, y) + w)
            == was.subrange(value_at(w, y), value_at(w, y) + w),
        now.subrange(value_at(w, x), value_at(w, x) + w) == v,
        be_at(now, floor_at(w), w) <= be_at(was, floor_at(w), w),
        be_at(now, floor_at(w), w) <= be(v),
        be_at(now, floor_at(w) + w, w) >= be_at(was, floor_at(w) + w, w),
        be_at(now, floor_at(w) + w, w) >= be(v),
    ensures
        bounded(now, w),
{
    assert forall|y: int| 0 <= y < 256 && #[trigger] bit_in(now, y) implies {
        &&& be_at(now, floor_at(w), w) <= be_at(now, value_at(w, y), w)
        &&& be_at(now, value_at(w, y), w) <= be_at(now, floor_at(w) + w, w)
    } by {
        if y != x {
            assert(bit_in(was, y));
            assert(now.subrange(value_at(w, y), value_at(w, y) + w) == was.subrange(value_at(w, y), value_at(w, y) + w));
        }
    }
}

/// The value bytes of a body whose bitmap alone changed are as they were.
proof fn lemma_values_kept(now: Seq<u8>, was: Seq<u8>, w: int, y: int)
    requires
        1 <= w <= 8,
        0 <= y < 256,
        32 + 256 * w <= was.len(),
        now.len() == was.len(),
        forall|i: int| 32 <= i < now.len() ==> #[trigger] now[i] == was[i],
    ensures
        now.subrange(value_at(w, y), value_at(w, y) + w) == was.subrange(value_at(w, y), value_at(w, y) + w),
{
    assert(y * w + w <= 256 * w) by (nonlinear_arith)
        requires y < 256, w <= 8, w >= 1, y >= 0;
    assert(now.subrange(value_at(w, y), value_at(w, y) + w) =~= was.subrange(value_at(w, y), value_at(w, y) + w));
}

impl Columns {
    /// The columns are `before` with column `c0`'s entry for block `b` made `e`, its body, if
    /// any, held where `e` says: they are held, with the same widths, pages and other values.
    proof fn lemma_entry_put(&self, before: &Self, id: Loc, c0: int, b: int, e: u64, page: Span)
        requires
            before.held(id),
            0 <= c0 < 65536,
            0 <= b < 0x8_0000,
            before.table_of(c0, b / 512) != 0,
            self.root == before.root,
            self.pages@ == before.pages@.insert(table_key(c0, b / 512), page),
            page.id() == id,
            page.start() == before.table_of(c0, b / 512) * PAGE,
            page.bytes().len() == PAGE,
            forall|j: int| 0 <= j < 512 ==> #[trigger] u64_in(page.bytes(), j)
                == if j == b % 512 { e } else { u64_in(before.pages@[table_key(c0, b / 512)].bytes(), j) },
            forall|k: int| k != body_key(c0, b) ==> #[trigger] self.bodies@.contains_key(k) == before.bodies@.contains_key(k)
                && self.bodies@[k] == before.bodies@[k],
            e != 0 ==> {
                &&& before.width_of(c0) != 0
                &&& self.bodies@.contains_key(body_key(c0, b))
                &&& self.bodies@[body_key(c0, b)].id() == id
                &&& self.bodies@[body_key(c0, b)].start() == at_of(e)
                &&& body_as(e, before.width_of(c0) as int, self.body(c0, b))
                &&& bounded(self.body(c0, b), before.width_of(c0) as int)
            },
        ensures
            self.held(id),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.width_of(c) == before.width_of(c),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.index_of(c) == before.index_of(c),
            forall|d: int| 0 <= d < 256 ==> #[trigger] self.dir_id(d) == before.dir_id(d),
            forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 1024 ==> #[trigger] self.table_of(c, u) == before.table_of(c, u),
            forall|c: int, x: int| 0 <= c < 65536 && 0 <= x < 0x8_0000 ==> #[trigger] self.entry(c, x)
                == if c == c0 && x == b { e } else { before.entry(c, x) },
            forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x800_0000 && (c != c0 || m / 256 != b)
                ==> #[trigger] self.value(c, m) == before.value(c, m),
    {
        let t = b / 512;
        let key = body_key(c0, b);
        assert(self.cells_kept(before));
        self.lemma_cells_kept(before, id);
        assert forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 1024 implies #[trigger] self.table_of(c, u)
            == before.table_of(c, u) by {
            assert(self.pages@[index_key(c)] == before.pages@[index_key(c)]);
        }
        assert forall|c: int, x: int| 0 <= c < 65536 && 0 <= x < 0x8_0000 implies #[trigger] self.entry(c, x)
            == if c == c0 && x == b { e } else { before.entry(c, x) } by {
            assert(self.table_of(c, x / 512) == before.table_of(c, x / 512));
            if c == c0 && x / 512 == t {
                assert(u64_in(page.bytes(), x % 512) == if x % 512 == b % 512 { e } else {
                    u64_in(before.pages@[table_key(c0, t)].bytes(), x % 512) });
            } else {
                assert(self.pages@[table_key(c, x / 512)] == before.pages@[table_key(c, x / 512)]);
            }
        }
        assert forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x800_0000 && (c != c0 || m / 256 != b)
            implies #[trigger] self.value(c, m) == before.value(c, m) by {
            let q = m / 256;
            assert(0 <= q < 0x8_0000);
            assert(self.width_of(c) == before.width_of(c));
            assert(self.entry(c, q) == before.entry(c, q));
            assert(body_key(c, q) != key) by (nonlinear_arith)
                requires c != c0 || q != b, 0 <= q < 0x8_0000, 0 <= b < 0x8_0000, key == 0x8_0000 * c0 + b;
            assert(self.bodies@.contains_key(body_key(c, q)) == before.bodies@.contains_key(body_key(c, q)));
            assert(self.body(c, q) == before.body(c, q));
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(id, c) by {
            assert(before.index_ok(id, c));
        }
        assert forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 1024 implies #[trigger] self.table_ok(id, c, u) by {
            assert(before.table_ok(id, c, u));
        }
        assert forall|c: int, x: int| 0 <= c < 65536 && 0 <= x < 0x8_0000 implies #[trigger] self.body_ok(id, c, x) by {
            assert(before.body_ok(id, c, x));
            assert(self.entry(c, x) == if c == c0 && x == b { e } else { before.entry(c, x) });
            if c != c0 || x != b {
                assert(body_key(c, x) != key) by (nonlinear_arith)
                    requires c != c0 || x != b, 0 <= x < 0x8_0000, 0 <= b < 0x8_0000, key == 0x8_0000 * c0 + b;
                assert(self.bodies@.contains_key(body_key(c, x)) == before.bodies@.contains_key(body_key(c, x)));
            }
        }
    }

    /// The columns are `before` but for the bytes of column `c0`'s body of block `b`, which
    /// stays where it was, as long: they are held as `before` is, with the same widths, entries
    /// and values but in that block.
    proof fn lemma_body_changed(&self, before: &Self, id: Loc, c0: int, b: int, body: Span)
        requires
            before.held(id),
            0 <= c0 < 65536,
            0 <= b < 0x8_0000,
            before.entry(c0, b) != 0,
            self.root == before.root,
            self.pages@ == before.pages@,
            self.bodies@ == before.bodies@.insert(body_key(c0, b), body),
            body.id() == before.bodies@[body_key(c0, b)].id(),
            body.start() == before.bodies@[body_key(c0, b)].start(),
            body.bytes().len() == before.body(c0, b).len(),
            bounded(body.bytes(), before.width_of(c0) as int),
        ensures
            self.held(id),
            forall|c: int, x: int| #[trigger] self.entry(c, x) == before.entry(c, x),
            self.body(c0, b) == body.bytes(),
            self.kept_but(before, c0, b),
    {
        assert forall|d: int| #[trigger] self.dir_id(d) == before.dir_id(d) by {}
        assert forall|c: int, k: int| #[trigger] self.cell(c, k) == before.cell(c, k) by {
            assert(self.dir_id(c / 256) == before.dir_id(c / 256));
        }
        assert forall|c: int, t: int| #[trigger] self.table_of(c, t) == before.table_of(c, t) by {
            assert(self.cell(c, 1) == before.cell(c, 1));
        }
        assert forall|c: int, x: int| #[trigger] self.entry(c, x) == before.entry(c, x) by {
            assert(self.table_of(c, x / 512) == before.table_of(c, x / 512));
        }
        assert forall|c: int| #[trigger] self.width_of(c) == before.width_of(c) by {
            assert(self.cell(c, 0) == before.cell(c, 0));
        }
        assert forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x800_0000 && (c != c0 || m / 256 != b)
            implies #[trigger] self.value(c, m) == before.value(c, m) by {
            assert(self.entry(c, m / 256) == before.entry(c, m / 256));
            assert(body_key(c, m / 256) != body_key(c0, b)) by (nonlinear_arith)
                requires c != c0 || m / 256 != b, 0 <= m / 256 < 0x8_0000, 0 <= b < 0x8_0000;
            assert(self.body(c, m / 256) == before.body(c, m / 256));
        }
        assert forall|d: int| 0 <= d < 256 implies #[trigger] self.dir_ok(id, d) by {
            assert(before.dir_ok(id, d));
        }
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(id, c) by {
            assert(before.index_ok(id, c));
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 1024 implies #[trigger] self.table_ok(id, c, t) by {
            assert(before.table_ok(id, c, t));
        }
        assert forall|c: int, x: int| 0 <= c < 65536 && 0 <= x < 0x8_0000 implies #[trigger] self.body_ok(id, c, x) by {
            assert(before.body_ok(id, c, x));
            if c == c0 && x == b {
                assert(before.body_ok(id, c0, b));
            } else {
                assert(body_key(c, x) != body_key(c0, b)) by (nonlinear_arith)
                    requires c != c0 || x != b, 0 <= x < 0x8_0000, 0 <= b < 0x8_0000;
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
            final(self).same_view(old(self)),
            final(self).root_of() != 0,
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).cell(c, 0) == old(self).cell(c, 0)
                && final(self).cell(c, 1) == old(self).cell(c, 1),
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
        self.root = page.offset();
        store.write_column_root(self.root);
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
                && self.cell(c, 1) == before.cell(c, 1) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
                assert(self.cell(c, 1) == before.cell(c, 1));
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
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            r != 0,
            r == final(self).dir_id(column as int / 256),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).cell(c, 0) == old(self).cell(c, 0)
                && final(self).cell(c, 1) == old(self).cell(c, 1),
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
            assert forall|c: int, k: int| 0 <= c < 65536 && 0 <= k < 2 implies #[trigger] self.cell(c, k) == before.cell(c, k) by {
                if c / 256 == d {
                    assert(u32_in(token.bytes(), 4 * (c % 256) + k) == 0);
                } else {
                    assert(self.pages@[c / 256] == before.pages@[c / 256]);
                }
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.cell(c, 0) == before.cell(c, 0)
                && self.cell(c, 1) == before.cell(c, 1) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
                assert(self.cell(c, 1) == before.cell(c, 1));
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

    /// Declares `column`, which has no width, with values `width` bytes wide.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(store).spare() >= 2,
            old(self).width_of(column as int) == 0,
            1 <= width <= 8,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 2 >= old(store).spare(),
            final(self).wf(final(store)),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).width_of(c)
                == if c == column { width } else { old(self).width_of(c) },
            forall|c: int, n: int| 0 <= c < 65536 && 0 <= n < 0x800_0000 ==> #[trigger] final(self).value(c, n)
                == old(self).value(c, n),
    ))]
    pub(crate) fn declare<M: Memory>(&mut self, store: &mut Store<M>, column: u16, width: u32) {
        self.ensure_root(store);
        let dir = self.ensure_dir(store, column);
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
        proof! {
            self.pages.borrow_mut().tracked_insert(d, page);
            assert(self.root_bytes() == before.root_bytes());
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {}
            assert forall|c: int, k: int| 0 <= c < 65536 && 0 <= k < 2 implies #[trigger] self.cell(c, k)
                == if c == column && k == 0 { width } else { before.cell(c, k) } by {
                if c / 256 == d {
                    assert(u32_in(page.bytes(), 4 * (c % 256) + k)
                        == if 4 * (c % 256) + k == 4 * (column as int % 256) { width } else { u32_in(was, 4 * (c % 256) + k) });
                } else {
                    assert(self.pages@[c / 256] == before.pages@[c / 256]);
                }
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.cell(c, 1) == before.cell(c, 1) by {
                assert(self.cell(c, 1) == before.cell(c, 1));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.cell(c, 0) == before.cell(c, 0)
                || (before.cell(c, 0) == 0 && before.cell(c, 1) == 0 && self.cell(c, 0) <= 8) by {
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
        }
    }

    /// `slot`'s column's index page, taken where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            r != 0,
            r == final(self).index_of(slot.column as int),
            final(self).dir_id(slot.column as int / 256) == slot.dir,
            forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 1024 ==> #[trigger] final(self).table_of(c, t)
                == old(self).table_of(c, t),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x8_0000 ==> #[trigger] final(self).entry(c, b)
                == old(self).entry(c, b),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the pages' tokens from `self`"
    )]
    fn ensure_index<M: Memory>(&mut self, store: &mut Store<M>, slot: &Slot) -> u32 {
        if slot.index != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_same_parts(self, store);
            }
            return slot.index;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost column = slot.column as int;
            let ghost d = column / 256;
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
            4 * (u64::from(slot.column) % CELLS) + 1,
            Word::Narrow(number),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(d, dir);
            self.pages.borrow_mut().tracked_insert(index_key(column), token);
            lemma_zeroed(token.bytes());
            assert(self.root_bytes() == before.root_bytes());
            assert forall|e: int| 0 <= e < 256 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {}
            assert forall|c: int, k: int| 0 <= c < 65536 && 0 <= k < 2 implies #[trigger] self.cell(c, k)
                == if c == column && k == 1 { number } else { before.cell(c, k) } by {
                if c / 256 == d {
                    assert(u32_in(dir.bytes(), 4 * (c % 256) + k)
                        == if 4 * (c % 256) + k == 4 * (column % 256) + 1 { number } else { u32_in(was, 4 * (c % 256) + k) });
                } else {
                    assert(self.pages@[c / 256] == before.pages@[c / 256]);
                }
            }
            assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 1024 implies #[trigger] self.table_of(c, t)
                == before.table_of(c, t) by {
                assert(self.cell(c, 1) == if c == column { number } else { before.cell(c, 1) });
                if c == column {
                    assert(u32_in(token.bytes(), t) == 0);
                } else {
                    assert(self.pages@[index_key(c)] == before.pages@[index_key(c)]);
                }
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x8_0000 implies #[trigger] self.entry(c, b)
                == before.entry(c, b) by {
                assert(self.table_of(c, b / 512) == before.table_of(c, b / 512));
                assert(self.pages@[table_key(c, b / 512)] == before.pages@[table_key(c, b / 512)]);
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.width_of(c) == before.width_of(c) by {
                assert(self.cell(c, 0) == before.cell(c, 0));
            }
            assert forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x800_0000 implies #[trigger] self.value(c, m)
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
                assert(self.cell(c, 1) == if c == column { number } else { before.cell(c, 1) });
            }
            assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 1024 implies #[trigger] self.table_ok(store.id(), c, t) by {
                assert(before.table_ok(store.id(), c, t));
                assert(self.table_of(c, t) == before.table_of(c, t));
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x8_0000 implies #[trigger] self.body_ok(store.id(), c, b) by {
                assert(before.body_ok(store.id(), c, b));
                assert(self.entry(c, b) == before.entry(c, b));
                assert(self.width_of(c) == before.width_of(c));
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
            index == old(self).index_of(slot.column as int),
            slot.block < 0x8_0000,
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            r != 0,
            r == final(self).table_of(slot.column as int, slot.block as int / 512),
            forall|d: int| 0 <= d < 256 ==> #[trigger] final(self).dir_id(d) == old(self).dir_id(d),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).index_of(c) == old(self).index_of(c),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x8_0000 ==> #[trigger] final(self).entry(c, b)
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
            assert(before.index_ok(store.id(), column));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut pages = self.pages.borrow_mut().tracked_remove(index_key(column));
            let ghost was = pages.bytes();
        }
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut pages));
        aside::put(
            store,
            u64::from(index) * 4096,
            slot.block / ENTRIES,
            Word::Narrow(number),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(index_key(column), pages);
            self.pages.borrow_mut().tracked_insert(table_key(column, t), token);
            lemma_zeroed(token.bytes());
            assert(self.cells_kept(&before));
            self.lemma_cells_kept(&before, store.id());
            assert forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 1024 implies #[trigger] self.table_of(c, u)
                == if c == column && u == t { number } else { before.table_of(c, u) } by {
                if c == column {
                    assert(u32_in(pages.bytes(), u) == if u == t { number } else { u32_in(was, u) });
                } else {
                    assert(self.pages@[index_key(c)] == before.pages@[index_key(c)]);
                }
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x8_0000 implies #[trigger] self.entry(c, b)
                == before.entry(c, b) by {
                if c == column && b / 512 == t {
                    assert(u64_in(token.bytes(), b % 512) == 0);
                } else {
                    assert(self.pages@[table_key(c, b / 512)] == before.pages@[table_key(c, b / 512)]);
                }
            }
            assert forall|c: int, m: int| 0 <= c < 65536 && 0 <= m < 0x800_0000 implies #[trigger] self.value(c, m)
                == before.value(c, m) by {
                assert(self.width_of(c) == before.width_of(c));
                assert(self.entry(c, m / 256) == before.entry(c, m / 256));
            }
            assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(store.id(), c) by {
                assert(before.index_ok(store.id(), c));
            }
            assert forall|c: int, u: int| 0 <= c < 65536 && 0 <= u < 1024 implies #[trigger] self.table_ok(store.id(), c, u) by {
                assert(before.table_ok(store.id(), c, u));
            }
            assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x8_0000 implies #[trigger] self.body_ok(store.id(), c, b) by {
                assert(before.body_ok(store.id(), c, b));
                assert(self.entry(c, b) == before.entry(c, b));
            }
        }
        number
    }

    /// The entry of `slot`'s block, whose table page is `table`: a body is taken, its bitmap
    /// cleared, where none is.
    ///
    /// # Errors
    ///
    /// [`Error::AddressSpaceExhausted`] when the body would lie farther than an entry reaches.
    /// Nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).at(slot, slot.column, n),
            table != 0,
            table == old(self).table_of(slot.column as int, slot.block as int / 512),
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root_of() == old(self).root_of(),
            r matches Ok(e) ==> e != 0 && e == final(self).entry(slot.column as int, slot.block as int),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] final(self).index_of(c) == old(self).index_of(c),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a width of at most 8; Verus has no `usize::try_from`"
    )]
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
            assert(BITMAP + 258 * slot.width <= PAGE);
        }
        let Some(class) = Class::fitting(BITMAP + 258 * slot.width) else {
            return Err(Error::AddressSpaceExhausted);
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let at = store.take_aside(class);
        if at >= FARTHEST {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extent));
            store.give_aside(class, at);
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
        let (_, empty) = EMPTY_BOUNDS.split_at((8 - slot.width) as usize);
        let (empty, _) = empty.split_at((2 * slot.width) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        store.write_aside(at + BITMAP + 256 * slot.width, empty);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was_body = extent.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        store.write_aside(at, &[0; 32]);
        let e = at + u64::from(class.index());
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
            class.lemma_valid();
            assert(e % 16 == class.id() && e - e % 16 == at) by (nonlinear_arith)
                requires at % 16 == 0, 0 <= class.id() <= 14, e == at + class.id();
            lemma_written_inside(was_body, 0, seq![0u8; 32]);
            assert(self.pages@ =~= before.pages@.insert(table_key(column, t), page));
            assert forall|y: int| 0 <= y < 256 implies !#[trigger] bit_in(extent.bytes(), y) by {
                assert(extent.bytes().subrange(0, 32)[y / 8] == extent.bytes()[y / 8]);
                lemma_clear(extent.bytes(), y);
            }
            assert(bounded(extent.bytes(), slot.width as int));
            self.lemma_entry_put(&before, store.id(), column, b, e, page);
        }
        Ok(e)
    }

    /// Gives node `n` the value `value` in `column`, which is declared as wide as it.
    ///
    /// # Errors
    ///
    /// [`Error::AddressSpaceExhausted`] when the value's body would lie farther than the
    /// columns reach. The values are as they were then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            n < 0x800_0000,
            old(self).width_of(column as int) != 0,
            value@.len() == old(self).width_of(column as int),
            old(store).spare() >= 3,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 3 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).kept_but(old(self), column as int, n as int / 256),
            r is Ok ==> forall|m: int| 0 <= m < 0x800_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(column as int, m)
                == if m == n { Some(value@) } else { old(self).value(column as int, m) },
            r is Err ==> final(self).same_view(old(self)),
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
        proof_with!(Ghost(n));
        let index = self.ensure_index(store, &slot);
        let table = self.ensure_table(store, &slot, index);
        let slot = Slot { index, ..slot };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let e = self.ensure_body(store, &slot, table)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost c0 = column as int;
            let ghost b = slot.block as int;
            let ghost key = body_key(c0, b);
            let ghost w = slot.width as int;
            let ghost x = slot.offset as int;
            assert(before.body_ok(store.id(), c0, b));
            let tracked mut body = self.bodies.borrow_mut().tracked_remove(key);
            let ghost orig = body.bytes();
            assert(x * w + w <= 256 * w && x * w >= 0) by (nonlinear_arith)
                requires 0 <= x < 256, 1 <= w <= 8;
        }
        let at = e - e % 16;
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        widen(store, at, slot.width, value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = body.bytes();
            lemma_below_floor(was, orig, w);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        aside::put_bit(store, at, slot.offset, Bit::Set);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost marked = body.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        store.write_aside(at + BITMAP + slot.offset * slot.width, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = body.bytes();
            lemma_written_inside(marked, value_at(w, x), value@);
            assert forall|y: int| 0 <= y < 256 implies #[trigger] bit_in(now, y) == bit_in(marked, y) by {
                lemma_written_outside(marked, value_at(w, x), value@, y / 8, 1);
                assert(now.subrange(y / 8, y / 8 + 1)[0] == now[y / 8]);
                assert(marked.subrange(y / 8, y / 8 + 1)[0] == marked[y / 8]);
            }
            assert forall|y: int| 0 <= y < 256 && y != x && bit_in(orig, y) implies #[trigger] now.subrange(value_at(w, y), value_at(w, y) + w)
                == orig.subrange(value_at(w, y), value_at(w, y) + w) by {
                if y < x {
                    assert(y * w + w <= x * w) by (nonlinear_arith) requires y < x, w >= 1;
                } else {
                    assert(x * w + w <= y * w) by (nonlinear_arith) requires x < y, w >= 1;
                }
                assert(y * w + w <= 256 * w) by (nonlinear_arith) requires 0 <= y < 256, 1 <= w <= 8;
                assert(y * w >= 0) by (nonlinear_arith) requires 0 <= y, w >= 1;
                lemma_written_outside(marked, value_at(w, x), value@, value_at(w, y), w);
                assert forall|i: int| 32 <= i < marked.len() implies #[trigger] marked[i] == was[i] by {}
                lemma_values_kept(marked, was, w, y);
            }
            let f = floor_at(w);
            lemma_written_outside(marked, value_at(w, x), value@, f, w);
            lemma_written_outside(marked, value_at(w, x), value@, f + w, w);
            assert(marked.subrange(f, f + w) =~= was.subrange(f, f + w));
            assert(marked.subrange(f + w, f + 2 * w) =~= was.subrange(f + w, f + 2 * w));
            assert(be(value@) == be_at(now, value_at(w, x), w));
            lemma_bounded_set(orig, now, w, x, value@);
            self.bodies.borrow_mut().tracked_insert(key, body);
            assert(self.bodies@ =~= before.bodies@.insert(key, body));
            self.lemma_body_changed(&before, store.id(), c0, b, body);
            assert forall|m: int| 0 <= m < 0x800_0000 && m / 256 == n / 256 implies #[trigger] self.value(c0, m)
                == if m == n { Some(value@) } else { before.value(c0, m) } by {
                let y = m % 256;
                if m != n {
                    assert(y != x);
                }
            }
        }
        Ok(())
    }

    /// Takes away node `n`'s value in `column`, which is declared; whether it had one. A body
    /// whose last value goes is given back.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            n < 0x800_0000,
            old(self).width_of(column as int) != 0,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).kept_but(old(self), column as int, n as int / 256),
            r == old(self).value(column as int, n as int) is Some,
            forall|m: int| 0 <= m < 0x800_0000 && m / 256 == n / 256 ==> #[trigger] final(self).value(column as int, m)
                == if m == n { None } else { old(self).value(column as int, m) },
    ))]
    pub(crate) fn clear<M: Memory>(&mut self, store: &mut Store<M>, column: u16, n: u64) -> bool {
        let Some(slot) = self.slot(store, column, n) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let e = self.entry_of(store, &slot);
        if e == 0 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost c0 = column as int;
            let ghost b = slot.block as int;
            let ghost key = body_key(c0, b);
            let ghost w = slot.width as int;
            let ghost x = slot.offset as int;
            assert(before.body_ok(store.id(), c0, b));
        }
        let at = e - e % 16;
        let mut one = [0; 1];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
        store.read_aside(at + slot.offset / 8, &mut one);
        let [byte] = one;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(byte == before.body(c0, b)[x / 8]);
        }
        if (byte >> (slot.offset % 8)) & 1 != 1 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column));
        let table = self.table(store, slot.index, slot.block / ENTRIES);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut body = self.bodies.borrow_mut().tracked_remove(key);
            let ghost was = body.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut body));
        aside::put_bit(store, at, slot.offset, Bit::Clear);
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = body.bytes();
            assert forall|i: int| 32 <= i < now.len() implies #[trigger] now[i] == was[i] by {}
            lemma_bounded_kept(was, now, w);
            self.bodies.borrow_mut().tracked_insert(key, body);
            assert(self.bodies@ =~= before.bodies@.insert(key, body));
            self.lemma_body_changed(&before, store.id(), c0, b, body);
            assert forall|m: int| 0 <= m < 0x800_0000 && m / 256 == n / 256 implies #[trigger] self.value(c0, m)
                == if m == n { None } else { before.value(c0, m) } by {
                if m != n {
                    lemma_values_kept(now, was, w, m % 256);
                }
            }
        }
        let mut bitmap = [0; 32];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
        store.read_aside(at, &mut bitmap);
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
            proof_with!(Ghost(n));
            self.give_back(store, &slot, table, e);
        }
        true
    }

    /// Gives back the body of `slot`'s block, which holds no value, and clears its entry `e` in
    /// its table page `table`.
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
            final(self).kept_but(old(self), slot.column as int, slot.block as int),
            forall|m: int| 0 <= m < 0x800_0000 && m / 256 == slot.block ==> #[trigger] final(self).value(slot.column as int, m)
                == old(self).value(slot.column as int, m),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the pages' tokens from `self`"
    )]
    fn give_back<M: Memory>(&mut self, store: &mut Store<M>, slot: &Slot, table: u32, e: u64) {
        let Some(class) = class_in(e) else {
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
        proof! {
            self.pages.borrow_mut().tracked_insert(table_key(c0, t), page);
            assert(self.pages@ =~= before.pages@.insert(table_key(c0, t), page));
            self.lemma_entry_put(&before, store.id(), c0, b, 0, page);
            assert forall|m: int| 0 <= m < 0x800_0000 && m / 256 == slot.block implies #[trigger] self.value(c0, m)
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
