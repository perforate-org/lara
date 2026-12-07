//! The directory's bytes, and what writing them does to it.

use vstd::prelude::*;

use super::super::allocator::Link;
use super::super::allocator::model::*;
use super::super::class::{CLASS_BYTES, slab_of};
use super::super::layout::{
    data_slot, directory_slot, lemma_data_apart, lemma_data_not_directory, lemma_records_apart,
    lemma_slots_apart, record_spec, slot_start,
};
use super::super::record::{
    ChunkState, lemma_link_in_place, lemma_state_in_place, link_of, record_of, restated,
    state_bytes, state_canon,
};
use super::super::{PageId, PageRecord, PageStore};
use crate::store::memory::Memory;

verus! {

/// A memory, byte by byte; past its end, the zeros growing it will bring.
pub(crate) uninterp spec fn memory_bytes<M: Memory>(memory: &M) -> spec_fn(int) -> u8;

/// The store's memory, byte by byte.
pub(crate) closed spec fn bytes<M: Memory>(s: &PageStore<M>) -> spec_fn(int) -> u8 {
    memory_bytes(&s.memory)
}

/// The store's bytes are its memory's: setting its other fields keeps them.
pub(in crate::store::page_store) proof fn lemma_bytes<M: Memory>(s: &PageStore<M>)
    ensures
        bytes(s) == memory_bytes(&s.memory),
{
}

/// The `n` bytes of `b` from `at`.
pub(crate) open spec fn window(b: spec_fn(int) -> u8, at: int, n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| b(at + i))
}

/// `b` with `data` written at `at`.
pub(crate) open spec fn written(b: spec_fn(int) -> u8, at: int, data: Seq<u8>) -> spec_fn(int) -> u8 {
    |i: int| if at <= i < at + data.len() { data[i - at] } else { b(i) }
}

/// Where the 16-byte extent `index` of page `p` starts: its link, when freed.
pub(in crate::store::page_store) open spec fn link_spec(p: u32, index: u16) -> int {
    slot_start(data_slot(p)) + 16 * index
}

/// Bytes of the extents key `k` names: its class's.
pub(in crate::store::page_store) open spec fn key_len(k: Key) -> int {
    CLASS_BYTES[(k.1 & 15) as int] as int
}

/// Where the extent key `k` names starts: its index's place on its page.
pub(in crate::store::page_store) open spec fn key_start(k: Key) -> int {
    link_spec(k.0, 0) + k.2 * key_len(k)
}

/// Where partial list `l`'s head is.
pub(in crate::store::page_store) open spec fn head_spec(l: u64) -> int {
    12 + 4 * l
}

/// The directory bytes `b` hold, `minted` pages taken.
pub(in crate::store::page_store) open spec fn decoded(b: spec_fn(int) -> u8, minted: nat) -> DirView {
    DirView {
        minted,
        free_head: link_of(window(b, 8, 4)),
        free_count: 0,
        heads: |l: u64| if l < lanes() { link_of(window(b, head_spec(l), 4)) } else { None },
        records: |p: u32| record_of(window(b, record_spec(p), 32)),
        links: |k: (u32, u16)| if k.1 < 256 { slab_of(window(b, link_spec(k.0, k.1), 2)) } else { None },
        cells: |k: (u32, u16)| if k.1 < 256 { window(b, link_spec(k.0, k.1), 16) } else { Seq::empty() },
    }
}

/// The partial list heads mirror `c` holds, four bytes each.
pub(in crate::store::page_store) open spec fn mirrored(c: Seq<u8>) -> spec_fn(u64) -> Option<PageId> {
    |l: u64| if l < lanes() { link_of(c.subrange(4 * l as int, 4 * l as int + 4)) } else { None }
}

/// Mirror `c` with partial list `lane`'s head set to `data`.
pub(in crate::store::page_store) open spec fn mirror_set(c: Seq<u8>, lane: u64, data: Seq<u8>) -> Seq<u8> {
    Seq::new(c.len(), |i: int| if 4 * lane <= i < 4 * lane + 4 { data[i - 4 * lane] } else { c[i] })
}

/// The directory store `s` holds: its memory's, but for the partial lists' heads and the free
/// list's length, which it mirrors in the heap and reads from there. The memory's copy is written
/// through, for reopening.
pub(in crate::store::page_store) open spec fn store_view<M: Memory>(s: &PageStore<M>) -> DirView {
    DirView { heads: mirrored(s.heads@), free_count: s.free as nat, ..decoded(bytes(s), s.minted as nat) }
}

/// Setting a head in the mirror sets that head alone.
pub(super) proof fn lemma_mirror_set(c: Seq<u8>, lane: u64, data: Seq<u8>)
    requires
        c.len() == 4 * lanes(),
        lane < lanes(),
        data.len() == 4,
    ensures
        mirrored(mirror_set(c, lane, data)) == put(mirrored(c), lane, link_of(data)),
{
    let d = mirror_set(c, lane, data);
    assert forall|l: u64| #[trigger] mirrored(d)(l) == put(mirrored(c), lane, link_of(data))(l) by {
        if l < lanes() {
            let (a, b) = (4 * l as int, 4 * lane as int);
            if l == lane {
                assert(d.subrange(a, a + 4) =~= data);
            } else {
                assert(d.subrange(a, a + 4) =~= c.subrange(a, a + 4));
            }
        }
    }
    assert(mirrored(d) =~= put(mirrored(c), lane, link_of(data)));
}

/// Names the directory a page store holds: the allocator's `view`, left open for any directory,
/// is for a page store what its memory decodes to. A definition, not a claim: nothing else
/// constrains `view` of a page store.
#[verifier::external_body]
pub(in crate::store::page_store) broadcast proof fn lemma_view<M: Memory>(s: &PageStore<M>)
    ensures
        #[trigger] view(s) == store_view(s),
{
}

/// Two ranges of bytes that do not meet.
pub(crate) open spec fn apart(a: int, n: int, c: int, m: int) -> bool {
    a + n <= c || c + m <= a
}

/// A write leaves the bytes apart from it as they were, and reads back as written.
pub(crate) proof fn lemma_write(b: spec_fn(int) -> u8, at: int, data: Seq<u8>)
    ensures
        window(written(b, at, data), at, data.len()) == data,
        forall|c: int, n: nat| #[trigger] apart(at, data.len() as int, c, n as int)
            ==> window(written(b, at, data), c, n) == window(b, c, n),
{
    assert(window(written(b, at, data), at, data.len()) =~= data);
    assert forall|c: int, n: nat| #[trigger] apart(at, data.len() as int, c, n as int)
        implies window(written(b, at, data), c, n) == window(b, c, n) by {
        assert(window(written(b, at, data), c, n) =~= window(b, c, n));
    }
}

/// The bytes of the extent key `k` names, inside its page, stay when each granule they cover
/// does.
pub(in crate::store::page_store) proof fn lemma_key_bytes(b0: spec_fn(int) -> u8, b1: spec_fn(int) -> u8, m0: nat, m1: nat, k: Key)
    requires
        k.2 * key_len(k) + key_len(k) <= 4096,
        forall|g: u16| g < 256 && k.2 * key_len(k) <= 16 * g < k.2 * key_len(k) + key_len(k)
            ==> #[trigger] (decoded(b1, m1).cells)((k.0, g)) == (decoded(b0, m0).cells)((k.0, g)),
    ensures
        window(b1, key_start(k), key_len(k) as nat) == window(b0, key_start(k), key_len(k) as nat),
{
    let n = key_len(k);
    let id = k.1;
    assert(id & 15 < 16) by (bit_vector);
    assert(n % 16 == 0 && n > 0) by {
        assert(CLASS_BYTES[0] == 16 && CLASS_BYTES[1] == 32 && CLASS_BYTES[2] == 48);
        assert(CLASS_BYTES[3] == 64 && CLASS_BYTES[4] == 96 && CLASS_BYTES[5] == 128);
        assert(CLASS_BYTES[6] == 192 && CLASS_BYTES[7] == 256 && CLASS_BYTES[8] == 384);
        assert(CLASS_BYTES[9] == 512 && CLASS_BYTES[10] == 768 && CLASS_BYTES[11] == 1024);
        assert(CLASS_BYTES[12] == 2048 && CLASS_BYTES[13] == 4096 && CLASS_BYTES[14] == 4096);
        assert(CLASS_BYTES[15] == 4096);
    }
    let q = k.2 * (n / 16);
    let a = k.2 * n;
    assert(a == 16 * q) by (nonlinear_arith)
        requires
            n % 16 == 0,
            q == k.2 * (n / 16),
            a == k.2 * n,
    ;
    assert forall|i: int| 0 <= i < n implies #[trigger] window(b1, key_start(k), n as nat)[i] == window(b0, key_start(k), n as nat)[i] by {
        let o = a + i;
        let g = o / 16;
        let j = o % 16;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(o, 16);
        assert(a <= 16 * g < a + n && 0 <= g < 256) by (nonlinear_arith)
            requires
                o == 16 * g + j,
                0 <= j < 16,
                o == a + i,
                0 <= i < n,
                a == 16 * q,
                n % 16 == 0,
                a + n <= 4096,
                q >= 0,
        ;
        let gg = g as u16;
        assert((decoded(b1, m1).cells)((k.0, gg)) == (decoded(b0, m0).cells)((k.0, gg)));
        assert(window(b1, link_spec(k.0, gg), 16)[j] == window(b0, link_spec(k.0, gg), 16)[j]);
        assert(link_spec(k.0, gg) + j == key_start(k) + i);
    }
    assert(window(b1, key_start(k), n as nat) =~= window(b0, key_start(k), n as nat));
}

// --- where fields lie ----------------------------------------------------------------------------

/// A record lies inside its group's directory page.
proof fn lemma_record_slot(p: u32)
    ensures
        slot_start(directory_slot((p / 128) as int)) <= record_spec(p),
        record_spec(p) + 32 <= slot_start(directory_slot((p / 128) as int)) + 4096,
        128 <= record_spec(p),
{
}

/// A slab link's granule lies inside its data page, past the header and the first directory
/// page.
proof fn lemma_link_slot(p: u32, i: u16)
    requires
        i < 256,
    ensures
        slot_start(data_slot(p)) <= link_spec(p, i),
        link_spec(p, i) + 16 <= slot_start(data_slot(p)) + 4096,
        128 + 4096 <= link_spec(p, i),
{
    lemma_data_not_directory(p, 0);
}

/// A record's links lie within the reach of a `u64` offset.
pub(super) proof fn lemma_record_start_bound(p: u32)
    ensures
        record_spec(p) + 8 <= u64::MAX,
{
    let g = (p / 128) as int;
    assert(g * 528384 <= 33554432 * 528384) by (nonlinear_arith)
        requires
            0 <= g <= 33554432,
    ;
}

/// Different records do not meet.
proof fn lemma_records_meet(p: u32, q: u32)
    requires
        p != q,
    ensures
        apart(record_spec(p), 32, record_spec(q), 32),
{
    if p < q {
        lemma_records_apart(p, q);
    } else {
        lemma_records_apart(q, p);
    }
}

/// A record and a slab link's granule do not meet.
proof fn lemma_record_link(p: u32, q: u32, i: u16)
    requires
        i < 256,
    ensures
        apart(record_spec(p), 32, link_spec(q, i), 16),
{
    let g = (p / 128) as int;
    lemma_record_slot(p);
    lemma_link_slot(q, i);
    lemma_data_not_directory(q, g);
    if data_slot(q) < directory_slot(g) {
        lemma_slots_apart(data_slot(q), directory_slot(g));
    } else {
        lemma_slots_apart(directory_slot(g), data_slot(q));
    }
}

/// Different granules, so their slab links, do not meet.
proof fn lemma_links_meet(p: u32, i: u16, q: u32, j: u16)
    requires
        i < 256,
        j < 256,
        (p, i) != (q, j),
    ensures
        apart(link_spec(p, i), 16, link_spec(q, j), 16),
{
    lemma_link_slot(p, i);
    lemma_link_slot(q, j);
    if p < q {
        lemma_data_apart(p, q);
        lemma_slots_apart(data_slot(p), data_slot(q));
    } else if q < p {
        lemma_data_apart(q, p);
        lemma_slots_apart(data_slot(q), data_slot(p));
    }
}

// --- what a write does to the directory --------------------------------------------------------

/// Writing the minted count changes no field the directory decodes.
pub(super) proof fn lemma_write_minted(b: spec_fn(int) -> u8, data: Seq<u8>, m: nat)
    requires
        data.len() == 4,
    ensures
        decoded(written(b, 4, data), m) == decoded(b, m),
{
    let (o, f) = (decoded(b, m), decoded(written(b, 4, data), m));
    lemma_write(b, 4, data);
    assert(apart(4, 4, 8, 4));
    assert forall|l: u64| #[trigger] (f.heads)(l) == (o.heads)(l) by {
        assert(apart(4, 4, head_spec(l), 4));
    }
    assert forall|p: u32| #[trigger] (f.records)(p) == (o.records)(p) by {
        lemma_record_slot(p);
        assert(apart(4, 4, record_spec(p), 32));
    }
    assert forall|k: (u32, u16)| #[trigger] (f.links)(k) == (o.links)(k) by {
        if k.1 < 256 {
            lemma_link_slot(k.0, k.1);
            assert(apart(4, 4, link_spec(k.0, k.1), 2));
        }
    }
    assert forall|k: (u32, u16)| #[trigger] (f.cells)(k) == (o.cells)(k) by {
        if k.1 < 256 {
            lemma_link_slot(k.0, k.1);
            assert(apart(4, 4, link_spec(k.0, k.1), 16));
        }
    }
    assert(f.cells =~= o.cells);
    assert(f.heads =~= o.heads);
    assert(f.records =~= o.records);
    assert(f.links =~= o.links);
}

/// Writing the free list's length, which the heap mirrors, changes nothing the directory decodes.
pub(super) proof fn lemma_write_free_count(b: spec_fn(int) -> u8, data: Seq<u8>, m: nat)
    requires
        data.len() == 4,
    ensures
        decoded(written(b, 116, data), m) == decoded(b, m),
{
    let (o, f) = (decoded(b, m), decoded(written(b, 116, data), m));
    lemma_write(b, 116, data);
    assert(apart(116, 4, 8, 4));
    assert forall|l: u64| #[trigger] (f.heads)(l) == (o.heads)(l) by {
        if l < lanes() {
            assert(apart(116, 4, head_spec(l), 4));
        }
    }
    assert forall|p: u32| #[trigger] (f.records)(p) == (o.records)(p) by {
        lemma_record_slot(p);
        assert(apart(116, 4, record_spec(p), 32));
    }
    assert forall|k: (u32, u16)| #[trigger] (f.links)(k) == (o.links)(k) by {
        if k.1 < 256 {
            lemma_link_slot(k.0, k.1);
            assert(apart(116, 4, link_spec(k.0, k.1), 2));
        }
    }
    assert forall|k: (u32, u16)| #[trigger] (f.cells)(k) == (o.cells)(k) by {
        if k.1 < 256 {
            lemma_link_slot(k.0, k.1);
            assert(apart(116, 4, link_spec(k.0, k.1), 16));
        }
    }
    assert(f.cells =~= o.cells);
    assert(f.heads =~= o.heads);
    assert(f.records =~= o.records);
    assert(f.links =~= o.links);
}

/// Writing the free list's head changes that alone.
pub(super) proof fn lemma_write_free_head(b: spec_fn(int) -> u8, data: Seq<u8>, m: nat)
    requires
        data.len() == 4,
    ensures
        decoded(written(b, 8, data), m) == (DirView { free_head: link_of(data), ..decoded(b, m) }),
{
    let (o, f) = (decoded(b, m), decoded(written(b, 8, data), m));
    lemma_write(b, 8, data);
    assert forall|l: u64| #[trigger] (f.heads)(l) == (o.heads)(l) by {
        assert(apart(8, 4, head_spec(l), 4));
    }
    assert forall|p: u32| #[trigger] (f.records)(p) == (o.records)(p) by {
        lemma_record_slot(p);
        assert(apart(8, 4, record_spec(p), 32));
    }
    assert forall|k: (u32, u16)| #[trigger] (f.links)(k) == (o.links)(k) by {
        if k.1 < 256 {
            lemma_link_slot(k.0, k.1);
            assert(apart(8, 4, link_spec(k.0, k.1), 2));
        }
    }
    assert forall|k: (u32, u16)| #[trigger] (f.cells)(k) == (o.cells)(k) by {
        if k.1 < 256 {
            lemma_link_slot(k.0, k.1);
            assert(apart(8, 4, link_spec(k.0, k.1), 16));
        }
    }
    assert(f.cells =~= o.cells);
    assert(f.heads =~= o.heads);
    assert(f.records =~= o.records);
    assert(f.links =~= o.links);
}

/// Writing partial list `lane`'s head changes that alone.
pub(super) proof fn lemma_write_head(b: spec_fn(int) -> u8, lane: u64, data: Seq<u8>, m: nat)
    requires
        lane < lanes(),
        data.len() == 4,
    ensures
        decoded(written(b, head_spec(lane), data), m)
            == (DirView { heads: put(decoded(b, m).heads, lane, link_of(data)), ..decoded(b, m) }),
{
    let at = head_spec(lane);
    let (o, f) = (decoded(b, m), decoded(written(b, at, data), m));
    lemma_write(b, at, data);
    assert(apart(at, 4, 8, 4));
    assert forall|l: u64| #[trigger] (f.heads)(l) == (put(o.heads, lane, link_of(data)))(l) by {
        if l != lane {
            assert(apart(at, 4, head_spec(l), 4));
        }
    }
    assert forall|p: u32| #[trigger] (f.records)(p) == (o.records)(p) by {
        lemma_record_slot(p);
        assert(apart(at, 4, record_spec(p), 32));
    }
    assert forall|k: (u32, u16)| #[trigger] (f.links)(k) == (o.links)(k) by {
        if k.1 < 256 {
            lemma_link_slot(k.0, k.1);
            assert(apart(at, 4, link_spec(k.0, k.1), 2));
        }
    }
    assert forall|k: (u32, u16)| #[trigger] (f.cells)(k) == (o.cells)(k) by {
        if k.1 < 256 {
            lemma_link_slot(k.0, k.1);
            assert(apart(at, 4, link_spec(k.0, k.1), 16));
        }
    }
    assert(f.cells =~= o.cells);
    assert(f.heads =~= put(o.heads, lane, link_of(data)));
    assert(f.records =~= o.records);
    assert(f.links =~= o.links);
}

/// Writing page `page`'s record changes that alone.
pub(super) proof fn lemma_write_record(b: spec_fn(int) -> u8, page: u32, data: Seq<u8>, m: nat)
    requires
        data.len() == 32,
    ensures
        decoded(written(b, record_spec(page), data), m) == with_record(decoded(b, m), page, record_of(data)),
{
    let at = record_spec(page);
    let (o, f) = (decoded(b, m), decoded(written(b, at, data), m));
    lemma_write(b, at, data);
    lemma_record_slot(page);
    assert(apart(at, 32, 8, 4));
    assert forall|l: u64| #[trigger] (f.heads)(l) == (o.heads)(l) by {
        if l < lanes() {
            assert(apart(at, 32, head_spec(l), 4));
        }
    }
    assert forall|p: u32| #[trigger] (f.records)(p) == (put(o.records, page, record_of(data)))(p) by {
        if p != page {
            lemma_records_meet(page, p);
        }
    }
    assert forall|k: (u32, u16)| #[trigger] (f.links)(k) == (o.links)(k) by {
        if k.1 < 256 {
            lemma_record_link(page, k.0, k.1);
            assert(apart(at, 32, link_spec(k.0, k.1), 2));
        }
    }
    assert(f.heads =~= o.heads);
    assert forall|k: (u32, u16)| #[trigger] (f.cells)(k) == (o.cells)(k) by {
        if k.1 < 256 {
            lemma_record_link(page, k.0, k.1);
        }
    }
    assert(f.cells =~= o.cells);
    assert(f.records =~= put(o.records, page, record_of(data)));
    assert(f.links =~= o.links);
}

/// Writing one link of chunk page `page`'s record, at `at` in it, changes that link alone.
pub(super) proof fn lemma_write_record_link(b: spec_fn(int) -> u8, page: u32, at: int, data: Seq<u8>, m: nat)
    requires
        data.len() == 4,
        at == 4 || at == 8,
        (decoded(b, m).records)(page) is Chunk,
    ensures
        decoded(written(b, record_spec(page) + at, data), m) == with_record(decoded(b, m), page, relinked(
            (decoded(b, m).records)(page),
            if at == 4 { Link::Prev(link_of(data)) } else { Link::Next(link_of(data)) },
        )),
{
    let start = record_spec(page);
    let old = window(b, start, 32);
    let new = Seq::new(32, |i: int| if at <= i < at + 4 { data[i - at] } else { old[i] });
    assert(written(b, start + at, data) =~= written(b, start, new));
    lemma_write_record(b, page, new, m);
    lemma_link_in_place(old, at, data);
}

/// Writing chunk page `page`'s state, its bytes from `STATE_AT`, changes that state alone.
pub(super) proof fn lemma_write_record_state(b: spec_fn(int) -> u8, page: u32, s: ChunkState, data: Seq<u8>, m: nat)
    requires
        data.len() == 27,
        data == state_bytes(s),
        (decoded(b, m).records)(page) matches PageRecord::Chunk { class, .. } && state_canon(class, s),
    ensures
        decoded(written(b, record_spec(page) + 2, data), m)
            == with_record(decoded(b, m), page, restated((decoded(b, m).records)(page), s)),
{
    let start = record_spec(page);
    let old = window(b, start, 32);
    let new = Seq::new(32, |i: int| if 2 <= i < 2 + 27 { data[i - 2] } else { old[i] });
    assert(written(b, start + 2, data) =~= written(b, start, new));
    lemma_write_record(b, page, new, m);
    lemma_state_in_place(old, s, data);
}

/// Writing a slab link changes that alone.
pub(super) proof fn lemma_write_link(b: spec_fn(int) -> u8, page: u32, index: u16, data: Seq<u8>, m: nat)
    requires
        index < 256,
        data.len() == 2,
    ensures
        decoded(written(b, link_spec(page, index), data), m) == (DirView {
            links: put(decoded(b, m).links, (page, index), slab_of(data)),
            cells: decoded(written(b, link_spec(page, index), data), m).cells,
            ..decoded(b, m)
        }),
        forall|k: (u32, u16)| k != (page, index) ==> #[trigger] (decoded(written(b, link_spec(page, index), data), m).cells)(k)
            == (decoded(b, m).cells)(k),
{
    let at = link_spec(page, index);
    let (o, f) = (decoded(b, m), decoded(written(b, at, data), m));
    lemma_write(b, at, data);
    lemma_link_slot(page, index);
    assert(apart(at, 2, 8, 4));
    assert forall|l: u64| #[trigger] (f.heads)(l) == (o.heads)(l) by {
        if l < lanes() {
            assert(apart(at, 2, head_spec(l), 4));
        }
    }
    assert forall|p: u32| #[trigger] (f.records)(p) == (o.records)(p) by {
        lemma_record_link(p, page, index);
        assert(apart(at, 2, record_spec(p), 32));
    }
    assert forall|k: (u32, u16)| #[trigger] (f.links)(k) == (put(o.links, (page, index), slab_of(data)))(k) by {
        if k.1 < 256 && k != (page, index) {
            lemma_links_meet(page, index, k.0, k.1);
            assert(apart(at, 2, link_spec(k.0, k.1), 2));
        }
    }
    assert(f.heads =~= o.heads);
    assert(f.records =~= o.records);
    assert forall|k: (u32, u16)| k != (page, index) implies #[trigger] (f.cells)(k) == (o.cells)(k) by {
        if k.1 < 256 {
            lemma_links_meet(page, index, k.0, k.1);
            assert(apart(at, 2, link_spec(k.0, k.1), 16));
        }
    }
    assert(f.links =~= put(o.links, (page, index), slab_of(data)));
}


/// Writing inside data page `page` changes no header field, no record and no slab link but that
/// page's ones it meets.
pub(in crate::store::page_store) proof fn lemma_write_data(b: spec_fn(int) -> u8, page: u32, at: int, data: Seq<u8>, m: nat)
    requires
        slot_start(data_slot(page)) <= at,
        at + data.len() <= slot_start(data_slot(page)) + 4096,
    ensures
        ({
            let (o, f) = (decoded(b, m), decoded(written(b, at, data), m));
            &&& f.minted == o.minted
            &&& f.free_head == o.free_head
            &&& f.heads == o.heads
            &&& f.records == o.records
            &&& forall|k: (u32, u16)| (k.0 != page || apart(link_spec(page, k.1), 2, at, data.len() as int))
                ==> #[trigger] (f.links)(k) == (o.links)(k)
        }),
{
    let (o, f) = (decoded(b, m), decoded(written(b, at, data), m));
    let n = data.len() as int;
    lemma_write(b, at, data);
    lemma_data_not_directory(page, 0);
    assert(apart(at, n, 8, 4));
    assert forall|l: u64| #[trigger] (f.heads)(l) == (o.heads)(l) by {
        if l < lanes() {
            assert(apart(at, n, head_spec(l), 4));
        }
    }
    assert forall|p: u32| #[trigger] (f.records)(p) == (o.records)(p) by {
        let g = (p / 128) as int;
        lemma_record_slot(p);
        lemma_data_not_directory(page, g);
        if data_slot(page) < directory_slot(g) {
            lemma_slots_apart(data_slot(page), directory_slot(g));
        } else {
            lemma_slots_apart(directory_slot(g), data_slot(page));
        }
        assert(apart(at, n, record_spec(p), 32));
    }
    assert forall|k: (u32, u16)| (k.0 != page || apart(link_spec(page, k.1), 2, at, n))
        implies #[trigger] (f.links)(k) == (o.links)(k) by {
        if k.1 < 256 {
            lemma_link_slot(k.0, k.1);
            if k.0 < page {
                lemma_data_apart(k.0, page);
                lemma_slots_apart(data_slot(k.0), data_slot(page));
            } else if page < k.0 {
                lemma_data_apart(page, k.0);
                lemma_slots_apart(data_slot(page), data_slot(k.0));
            }
            assert(apart(at, n, link_spec(k.0, k.1), 2));
        }
    }
    assert(f.heads =~= o.heads);
    assert(f.records =~= o.records);
}

} // verus!
