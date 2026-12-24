//! Pages held aside from the graph's records, for the label postings and the columns: a fresh
//! one, zeroed, and one `u32` or `u64` slot of one written, the others kept.

#[cfg(verus_keep_ghost)]
use crate::node::listed::aside_written;
#[cfg(verus_keep_ghost)]
use crate::store::le::{
    lemma_u32, lemma_u64, lemma_zeros, u32_bytes, u32_of, u64_bytes, u64_of, window,
};
use crate::store::memory::Memory;
use crate::store::{Marks, PAGE, PageId, Store, le};
#[cfg(verus_keep_ghost)]
use crate::store::{
    Span, agrees, bytes_of, lemma_written_inside, lemma_written_outside, range, same_but_owned,
    shrunk, written,
};
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The `u32` at slot `i` of `bytes`.
pub(crate) open spec fn u32_in(bytes: Seq<u8>, i: int) -> u32 {
    u32_of(bytes.subrange(4 * i, 4 * i + 4))
}

/// The `u64` at slot `i` of `bytes`.
pub(crate) open spec fn u64_in(bytes: Seq<u8>, i: int) -> u64 {
    u64_of(bytes.subrange(8 * i, 8 * i + 8))
}

/// Whether bit `x` of `bytes` is set: bit `x % 8` of byte `x / 8`.
pub(crate) open spec fn bit_in(bytes: Seq<u8>, x: int) -> bool {
    (bytes[x / 8] >> ((x % 8) as u8)) & 1 == 1
}

/// Byte `b` with bit `s` made as `bit` says.
pub(crate) open spec fn spec_marked(b: u8, s: u8, bit: Bit) -> u8 {
    match bit {
        Bit::Set => b | (1u8 << s),
        Bit::Clear => b & !(1u8 << s),
    }
}

/// Making bit `s` of a byte changes bit `s` alone.
proof fn lemma_byte(b: u8, s: u8, t: u8, bit: Bit)
    requires
        s < 8,
        t < 8,
    ensures
        (spec_marked(b, s, bit) >> t) & 1 == 1 <==> if t == s { bit is Set } else { (b >> t) & 1 == 1 },
{
    match bit {
        Bit::Set => {
            if t == s {
                assert(((b | (1u8 << s)) >> s) & 1 == 1) by (bit_vector)
                    requires s < 8u8;
            } else {
                assert(((b | (1u8 << s)) >> t) & 1 == (b >> t) & 1) by (bit_vector)
                    requires s < 8u8, t < 8u8, t != s;
            }
        }
        Bit::Clear => {
            if t == s {
                assert(((b & !(1u8 << s)) >> s) & 1 == 0) by (bit_vector)
                    requires s < 8u8;
            } else {
                assert(((b & !(1u8 << s)) >> t) & 1 == (b >> t) & 1) by (bit_vector)
                    requires s < 8u8, t < 8u8, t != s;
            }
        }
    }
}

/// Making bit `x` of a bitmap's byte changes bit `x` alone.
pub(crate) proof fn lemma_marked(bytes: Seq<u8>, x: int, bit: Bit)
    requires
        0 <= x < 8 * bytes.len(),
    ensures
        forall|y: int| 0 <= y < 8 * bytes.len() ==> #[trigger] bit_in(bytes.update(x / 8, spec_marked(bytes[x / 8], (x % 8) as u8, bit)), y)
            == if y == x { bit is Set } else { bit_in(bytes, y) },
{
    let after = bytes.update(x / 8, spec_marked(bytes[x / 8], (x % 8) as u8, bit));
    assert forall|y: int| 0 <= y < 8 * bytes.len() implies #[trigger] bit_in(after, y)
        == if y == x { bit is Set } else { bit_in(bytes, y) } by {
        if y / 8 == x / 8 {
            lemma_byte(bytes[x / 8], (x % 8) as u8, (y % 8) as u8, bit);
        }
    }
}

/// `after` is `before` but for bytes held aside and the room left: the same owned bytes and
/// records.
pub(crate) open spec fn aside_kept<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.owned() == before.owned()
    &&& after.nodes() == before.nodes()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
}

/// Whether every byte of `bytes` is zero.
pub(crate) open spec fn zeroed(bytes: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < bytes.len() ==> #[trigger] bytes[i] == 0
}

/// Every slot of zeroed bytes reads zero.
pub(crate) proof fn lemma_zeroed(bytes: Seq<u8>)
    requires
        zeroed(bytes),
    ensures
        forall|i: int| 0 <= i && 4 * i + 4 <= bytes.len() ==> #[trigger] u32_in(bytes, i) == 0,
        forall|i: int| 0 <= i && 8 * i + 8 <= bytes.len() ==> #[trigger] u64_in(bytes, i) == 0,
{
    assert forall|i: int| 0 <= i && 4 * i + 4 <= bytes.len() implies #[trigger] u32_in(bytes, i) == 0 by {
        lemma_zeros(bytes.subrange(4 * i, 4 * i + 4));
    }
    assert forall|i: int| 0 <= i && 8 * i + 8 <= bytes.len() implies #[trigger] u64_in(bytes, i) == 0 by {
        lemma_zeros(bytes.subrange(8 * i, 8 * i + 8));
    }
}

/// Unit `u` lies in token `t`.
pub(crate) open spec fn in_token(t: Span, u: int) -> bool {
    t.start() / 16 <= u < (t.start() + t.bytes().len()) / 16
}

/// Token `t` covers whole units, at least one.
pub(crate) open spec fn whole_units(t: Span) -> bool {
    &&& t.start() % 16 == 0
    &&& t.bytes().len() % 16 == 0
    &&& t.bytes().len() > 0
}

/// No two tokens of `kept` share a unit.
pub(crate) open spec fn apart<K>(kept: Map<K, Span>) -> bool {
    forall|a: K, b: K, u: int| #![trigger in_token(kept[a], u), in_token(kept[b], u)]
        kept.contains_key(a) && kept.contains_key(b) && a != b && in_token(kept[a], u) ==> !in_token(kept[b], u)
}

/// Token `t` lies in whole units untaken in `marks`, where memory bytes `contents` hold what it
/// does.
pub(crate) open spec fn free_token(t: Span, marks: Marks, contents: Seq<u8>) -> bool {
    &&& marks.fits(t.start() as int, t.bytes().len() as int)
    &&& t.end() <= contents.len()
    &&& t.bytes() == contents.subrange(t.start() as int, t.end() as int)
}

/// Every token of `kept` but those of `got` is free in `marks`, as [`free_token`] says.
pub(crate) open spec fn free_of<K>(kept: Map<K, Span>, got: Set<K>, marks: Marks, contents: Seq<u8>) -> bool {
    forall|k: K| #[trigger] kept.contains_key(k) && !got.contains(k) ==> free_token(kept[k], marks, contents)
}

/// Every token of `got` sits where the one of `kept` under its key does, holding the same bytes.
pub(crate) open spec fn within<K>(got: Map<K, Span>, kept: Map<K, Span>) -> bool {
    forall|k: K| #[trigger] got.contains_key(k) ==> {
        &&& kept.contains_key(k)
        &&& got[k].id() == kept[k].id()
        &&& got[k].start() == kept[k].start()
        &&& got[k].bytes() == kept[k].bytes()
    }
}

/// Unit `u` lies in some token of `kept`.
pub(crate) open spec fn in_some<K>(kept: Map<K, Span>, u: int) -> bool {
    exists|k: K| kept.contains_key(k) && #[trigger] in_token(kept[k], u)
}

/// Marks `after` took, beyond `before`, only units of tokens of `kept`.
pub(crate) open spec fn took_within<K>(before: Marks, after: Marks, kept: Map<K, Span>) -> bool {
    &&& after.len() == before.len()
    &&& forall|u: int| 0 <= u < before.len() / 16 && #[trigger] after.taken(u) ==> before.taken(u) || in_some(kept, u)
}

/// Taking only units of `kept`'s tokens, one step after another, takes only those.
pub(crate) proof fn lemma_took_trans<K>(m0: Marks, m1: Marks, m2: Marks, kept: Map<K, Span>)
    requires
        took_within(m0, m1, kept),
        took_within(m1, m2, kept),
        m1.grew(&m0),
    ensures
        took_within(m0, m2, kept),
{
}

/// Taking the units of kept token `k`, from marks `before` to `after`, leaves free every other
/// token of `kept` that was, and takes only units of `kept`'s tokens.
pub(crate) proof fn lemma_take<K>(kept: Map<K, Span>, got: Set<K>, before: Marks, after: Marks, contents: Seq<u8>, k: K)
    requires
        apart(kept),
        free_of(kept, got, before, contents),
        kept.contains_key(k),
        after.len() == before.len(),
        forall|u: int| 0 <= u < before.len() / 16 ==> #[trigger] after.taken(u) == (before.taken(u) || in_token(kept[k], u)),
    ensures
        free_of(kept, got.insert(k), after, contents),
        took_within(before, after, kept),
{
    assert forall|u: int| 0 <= u < before.len() / 16 && #[trigger] after.taken(u) implies before.taken(u) || in_some(kept, u) by {
        if !before.taken(u) {
            assert(in_token(kept[k], u));
        }
    }
    assert forall|j: K| #[trigger] kept.contains_key(j) && !got.insert(k).contains(j)
        implies free_token(kept[j], after, contents) by {
        let t = kept[j];
        assert(free_token(t, before, contents));
        let (a, n) = (t.start() as int, t.bytes().len() as int);
        assert forall|u: int| a / 16 <= u < (a + n) / 16 implies !#[trigger] after.taken(u) by {
            assert(in_token(t, u));
            assert(!in_token(kept[k], u));
            before.lemma_len();
            assert(u < before.len() / 16) by (nonlinear_arith)
                requires u < (a + n) / 16, a + n <= before.len(), before.len() % 16 == 0;
        }
    }
}

/// What a token cut from bytes `owned` that agree with memory bytes `contents` holds, they hold.
pub(crate) proof fn lemma_took_bytes(owned: Map<nat, u8>, contents: Seq<u8>, offset: nat, len: nat)
    requires
        agrees(owned, contents),
        crate::store::owned(owned, offset as int, len as int),
        len > 0,
    ensures
        offset + len <= contents.len(),
        bytes_of(owned, offset, len) == contents.subrange(offset as int, (offset + len) as int),
{
    assert(owned.dom().contains((offset + len - 1) as nat));
    assert forall|i: int| 0 <= i < len implies #[trigger] bytes_of(owned, offset, len)[i] == contents[offset + i] by {
        assert(owned.dom().contains((offset + i) as nat));
    }
    assert(bytes_of(owned, offset, len) =~= contents.subrange(offset as int, (offset + len) as int));
}

/// The tokens of an index's pages, but their root's slot in page 0 (key -2), under `(0, key)`,
/// and of its other tokens under `(1, key)`.
pub(crate) closed spec fn joined(pages: Map<int, Span>, lists: Map<int, Span>) -> Map<(int, int), Span> {
    Map::new(
        pages.dom().remove(-2).map(|k: int| (0int, k)).union(lists.dom().map(|k: int| (1int, k))),
        |k: (int, int)| if k.0 == 0 { pages[k.1] } else { lists[k.1] },
    )
}

/// What [`joined`] holds: each page's token but the slot's, and each other.
pub(crate) proof fn lemma_joined(pages: Map<int, Span>, lists: Map<int, Span>)
    ensures
        forall|k: (int, int)| #[trigger] joined(pages, lists).contains_key(k)
            <==> (k.0 == 0 && k.1 != -2 && pages.contains_key(k.1)) || (k.0 == 1 && lists.contains_key(k.1)),
        forall|k: int| k != -2 && pages.contains_key(k) ==> #[trigger] joined(pages, lists)[(0int, k)] == pages[k],
        forall|k: int| lists.contains_key(k) ==> #[trigger] joined(pages, lists)[(1int, k)] == lists[k],
{
    broadcast use Set::lemma_map_contains;
    let (f, g) = (|k: int| (0int, k), |k: int| (1int, k));
    assert forall|k: (int, int)| #[trigger] joined(pages, lists).contains_key(k)
        <==> (k.0 == 0 && k.1 != -2 && pages.contains_key(k.1)) || (k.0 == 1 && lists.contains_key(k.1)) by {
        if k.0 == 0 && k.1 != -2 && pages.contains_key(k.1) {
            assert(pages.dom().remove(-2).contains(k.1) && k == f(k.1));
        }
        if k.0 == 1 && lists.contains_key(k.1) {
            assert(lists.dom().contains(k.1) && k == g(k.1));
        }
    }
    assert forall|k: int| k != -2 && pages.contains_key(k) implies #[trigger] joined(pages, lists)[(0int, k)] == pages[k] by {
        assert(pages.dom().remove(-2).contains(k) && (0int, k) == f(k));
    }
    assert forall|k: int| lists.contains_key(k) implies #[trigger] joined(pages, lists)[(1int, k)] == lists[k] by {
        assert(lists.dom().contains(k) && (1int, k) == g(k));
    }
}

/// Whether an index holding tokens `parts`, with marks `marks`, can take the tokens `kept`
/// holds: what it holds is where and what `kept`'s is; `kept`'s tokens share no unit, and each
/// not yet taken lies in units untaken holding what memory bytes `contents` do.
pub(crate) open spec fn held_left(
    parts: (Map<int, Span>, Map<int, Span>),
    kept: (Map<int, Span>, Map<int, Span>),
    marks: Marks,
    contents: Seq<u8>,
) -> bool {
    &&& within(parts.0, kept.0)
    &&& within(parts.1, kept.1)
    &&& apart(joined(kept.0, kept.1))
    &&& free_of(joined(kept.0, kept.1), joined(parts.0, parts.1).dom(), marks, contents)
}

/// Tokens `new` are `old` with `kept`'s token under `key`, which `old` lacked, set aside from
/// bytes `owned`.
pub(crate) open spec fn took_one(
    old: (Map<int, Span>, Map<int, Span>),
    new: (Map<int, Span>, Map<int, Span>),
    kept: (Map<int, Span>, Map<int, Span>),
    owned: Map<nat, u8>,
    key: (int, int),
) -> bool {
    let t = joined(kept.0, kept.1)[key];
    let n = if key.0 == 0 { new.0[key.1] } else { new.1[key.1] };
    &&& key.0 == 0 ==> key.1 != -2 && !old.0.contains_key(key.1) && new.1 == old.1
        && new.0 == old.0.insert(key.1, new.0[key.1])
    &&& key.0 == 1 ==> !old.1.contains_key(key.1) && new.0 == old.0
        && new.1 == old.1.insert(key.1, new.1[key.1])
    &&& key.0 == 0 || key.0 == 1
    &&& joined(kept.0, kept.1).contains_key(key)
    &&& n.id() == t.id()
    &&& n.start() == t.start()
    &&& n.bytes() == bytes_of(owned, t.start(), t.bytes().len())
    &&& t.bytes().len() > 0
    &&& crate::store::owned(owned, t.start() as int, t.bytes().len() as int)
}

/// A token `kept` holds and `parts` has yet to take lies in units untaken, holding what memory
/// bytes `contents` do.
pub(crate) proof fn lemma_held_free(
    parts: (Map<int, Span>, Map<int, Span>),
    kept: (Map<int, Span>, Map<int, Span>),
    marks: Marks,
    contents: Seq<u8>,
    key: (int, int),
)
    requires
        held_left(parts, kept, marks, contents),
        joined(kept.0, kept.1).contains_key(key),
        !joined(parts.0, parts.1).contains_key(key),
    ensures
        free_token(joined(kept.0, kept.1)[key], marks, contents),
{
}

/// Taking `kept`'s token under `key`, set aside from bytes `owned` that agree with memory bytes
/// `contents` as marks went from `marks.0` to `marks.1`, leaves what is left.
pub(crate) proof fn lemma_held_took(
    old: (Map<int, Span>, Map<int, Span>),
    new: (Map<int, Span>, Map<int, Span>),
    kept: (Map<int, Span>, Map<int, Span>),
    marks: (Marks, Marks),
    contents: Seq<u8>,
    owned: Map<nat, u8>,
    key: (int, int),
)
    requires
        held_left(old, kept, marks.0, contents),
        took_one(old, new, kept, owned, key),
        agrees(owned, contents),
        marks.1.len() == marks.0.len(),
        forall|u: int| 0 <= u < marks.0.len() / 16 ==> #[trigger] marks.1.taken(u)
            == (marks.0.taken(u) || in_token(joined(kept.0, kept.1)[key], u)),
    ensures
        held_left(new, kept, marks.1, contents),
        took_within(marks.0, marks.1, joined(kept.0, kept.1)),
{
    lemma_joined(new.0, new.1);
    lemma_joined(old.0, old.1);
    lemma_joined(kept.0, kept.1);
    let t = joined(kept.0, kept.1)[key];
    assert(joined(new.0, new.1).dom() =~= joined(old.0, old.1).dom().insert(key));
    lemma_took_bytes(owned, contents, t.start(), t.bytes().len());
    assert(free_token(t, marks.0, contents));
    lemma_take(joined(kept.0, kept.1), joined(old.0, old.1).dom(), marks.0, marks.1, contents, key);
    if key.0 == 0 {
        lemma_within_insert(old.0, new.0, kept.0, key.1);
    } else {
        lemma_within_insert(old.1, new.1, kept.1, key.1);
    }
}

/// Tokens within `kept`, with one more where and as `kept` holds it, are within `kept`.
proof fn lemma_within_insert(old: Map<int, Span>, new: Map<int, Span>, kept: Map<int, Span>, key: int)
    requires
        within(old, kept),
        new == old.insert(key, new[key]),
        kept.contains_key(key),
        new[key].id() == kept[key].id(),
        new[key].start() == kept[key].start(),
        new[key].bytes() == kept[key].bytes(),
    ensures
        within(new, kept),
{
    assert forall|k: int| #[trigger] new.contains_key(k) implies {
        &&& kept.contains_key(k)
        &&& new[k].id() == kept[k].id()
        &&& new[k].start() == kept[k].start()
        &&& new[k].bytes() == kept[k].bytes()
    } by {
        if k != key {
            assert(old.contains_key(k));
        }
    }
}

/// Whether an index holding only its root's slot, `slot`, can take the tokens `kept` holds:
/// `kept` holds the slot's where and as `slot` is, its tokens share no unit, and each lies in
/// units untaken in `marks` holding what memory bytes `contents` do.
pub(crate) open spec fn held_from(
    kept: (Map<int, Span>, Map<int, Span>),
    slot: Span,
    marks: Marks,
    contents: Seq<u8>,
) -> bool {
    &&& kept.0.contains_key(-2)
    &&& slot.id() == kept.0[-2].id()
    &&& slot.start() == kept.0[-2].start()
    &&& slot.bytes() == kept.0[-2].bytes()
    &&& apart(joined(kept.0, kept.1))
    &&& free_of(joined(kept.0, kept.1), Set::empty(), marks, contents)
}

/// An index holding only its root's slot can take what `kept` holds when [`held_from`] says so.
pub(crate) proof fn lemma_held_from(
    parts: (Map<int, Span>, Map<int, Span>),
    kept: (Map<int, Span>, Map<int, Span>),
    marks: Marks,
    contents: Seq<u8>,
)
    requires
        held_from(kept, parts.0[-2], marks, contents),
        parts.0.dom() =~= Set::empty().insert(-2),
        parts.1.dom() =~= Set::<int>::empty(),
    ensures
        held_left(parts, kept, marks, contents),
{
    lemma_joined(parts.0, parts.1);
    assert(joined(parts.0, parts.1).dom() =~= Set::empty());
}

/// A page `kept` holds at `at`, under `key`, that `parts` has yet to take lies in units untaken.
pub(crate) proof fn lemma_held_page(
    parts: (Map<int, Span>, Map<int, Span>),
    kept: (Map<int, Span>, Map<int, Span>),
    marks: Marks,
    contents: Seq<u8>,
    key: int,
    at: int,
)
    requires
        held_left(parts, kept, marks, contents),
        !parts.0.contains_key(key),
        key != -2,
        kept.0.contains_key(key),
        kept.0[key].start() == at,
        kept.0[key].bytes().len() == PAGE,
    ensures
        marks.fits(at, PAGE as int),
{
    lemma_joined(parts.0, parts.1);
    lemma_joined(kept.0, kept.1);
    lemma_held_free(parts, kept, marks, contents, (0int, key));
}

} // verus!

/// Word `i` of page `page`, held aside with the token `span`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
    requires
        store.wf(),
        span.id() == store.id(),
        span.start() == page * PAGE,
        span.bytes().len() == PAGE,
        i < 1024,
    ensures
        r == u32_in(span.bytes(), i as int),
))]
pub(crate) fn page_word<M: Memory>(store: &Store<M>, page: u32, i: u64) -> u32 {
    let mut four = [0; 4];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(span));
    store.read_aside(u64::from(page) * 4096 + 4 * i, &mut four);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(four@ =~= span.bytes().subrange(4 * i as int, 4 * i + 4));
        assert(window(four@, 0, 4) =~= four@);
    }
    le::u32_at(&four, 0)
}

/// What to make of a bit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Bit {
    /// Set it.
    Set,
    /// Clear it.
    Clear,
}

/// Byte `b` with bit `x % 8` made as `bit` says.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == spec_marked(b, (x % 8) as u8, bit),
))]
#[expect(
    clippy::as_conversions,
    reason = "below 8; Verus has no `u8::try_from`"
)]
pub(crate) fn marked(b: u8, x: u64, bit: Bit) -> u8 {
    let s = (x % 8) as u8;
    match bit {
        Bit::Set => b | (1 << s),
        Bit::Clear => b & !(1 << s),
    }
}

/// Makes bit `x` of the bitmap at `at` as `bit` says.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        at < 0x10_0000_0000_0000,
        x / 8 < old(span).bytes().len(),
    ensures
        aside_written(final(store), old(store)),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == old(span).bytes().len(),
        forall|y: int| 0 <= y < 8 * old(span).bytes().len() ==> #[trigger] bit_in(final(span).bytes(), y)
            == if y == x { bit is Set } else { bit_in(old(span).bytes(), y) },
        final(span).bytes() == old(span).bytes().update((x / 8) as int, final(span).bytes()[(x / 8) as int]),
))]
pub(crate) fn put_bit<M: Memory>(store: &mut Store<M>, at: u64, x: u64, bit: Bit) {
    let mut one = [0; 1];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&*span));
    store.read_aside(at + x / 8, &mut one);
    let [b] = one;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(b == span.bytes()[(x / 8) as int]);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(span));
    put_bit_in(store, at, x, b, bit);
}

/// Makes bit `x` of the bitmap at `at` as `bit` says, whose byte is `b`, and returns that
/// byte. A byte that stays as it is is not written.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        at < 0x10_0000_0000_0000,
        x / 8 < old(span).bytes().len(),
        b == old(span).bytes()[(x / 8) as int],
    ensures
        r == final(span).bytes()[(x / 8) as int],
        aside_written(final(store), old(store)),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == old(span).bytes().len(),
        forall|y: int| 0 <= y < 8 * old(span).bytes().len() ==> #[trigger] bit_in(final(span).bytes(), y)
            == if y == x { bit is Set } else { bit_in(old(span).bytes(), y) },
        final(span).bytes() == old(span).bytes().update((x / 8) as int, final(span).bytes()[(x / 8) as int]),
))]
pub(crate) fn put_bit_in<M: Memory>(store: &mut Store<M>, at: u64, x: u64, b: u8, bit: Bit) -> u8 {
    let made = marked(b, x, bit);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = span.bytes();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_marked(was, x as int, bit);
        assert(was.update((x / 8) as int, b) =~= was);
    }
    if made == b {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(was.update((x / 8) as int, made) =~= was);
        }
        return b;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + x / 8, &[made]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(span.bytes() =~= was.update((x / 8) as int, made));
    }
    made
}

/// A page taken aside and zeroed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with -> page: Tracked<Span>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
    ensures
        aside_kept(final(store), old(store)),
        final(store).spare() + 1 == old(store).spare(),
        r.id() != 0,
        page@.id() == old(store).id(),
        page@.start() == r.id() * PAGE,
        page@.bytes().len() == PAGE,
        zeroed(page@.bytes()),
))]
pub(crate) fn fresh_page<M: Memory>(store: &mut Store<M>) -> PageId {
    #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
    let page = store.take_page();
    let zeros = vec![0; 4096];
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let tracked mut span = span;
        let ghost was = span.bytes();
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut span));
    store.write_aside(page.offset(), &zeros);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(span.bytes() =~= zeros@);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Tracked(span));
    page
}

/// A value for one slot of a page: a `u32` or a `u64`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Word {
    /// A `u32`, in slot `k` of 1024.
    Narrow(u32),
    /// A `u64`, in slot `k` of 512.
    Wide(u64),
}

#[cfg(verus_keep_ghost)]
verus! {

/// The bytes a word takes.
pub(crate) open spec fn width(w: Word) -> int {
    match w {
        Word::Narrow(_) => 4,
        Word::Wide(_) => 8,
    }
}

/// The bytes a word is written as.
spec fn data(w: Word) -> Seq<u8> {
    match w {
        Word::Narrow(v) => u32_bytes(v),
        Word::Wide(v) => u64_bytes(v),
    }
}

/// Writing `data` at slot `k` of width `w` changes slot `k` alone.
proof fn lemma_slot(was: Seq<u8>, w: int, k: int, data: Seq<u8>, j: int)
    requires
        w == 4 || w == 8,
        data.len() == w,
        0 <= k,
        0 <= j,
        w * k + w <= was.len(),
        w * j + w <= was.len(),
    ensures
        written(was, w * k, data).subrange(w * j, w * j + w)
            == if j == k { data } else { was.subrange(w * j, w * j + w) },
{
    if j == k {
        lemma_written_inside(was, w * k, data);
    } else {
        if j < k {
            assert(w * j + w <= w * k) by (nonlinear_arith) requires j < k, w > 0;
        } else {
            assert(w * k + w <= w * j) by (nonlinear_arith) requires k < j, w > 0;
        }
        lemma_written_outside(was, w * k, data, w * j, w);
    }
}

} // verus!

/// Writes `word` at slot `k` of the page at `at`, whose token is `span`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        old(span).bytes().len() == PAGE,
        at < 0x10_0000_0000_0000,
        width(word) * (k + 1) <= PAGE,
    ensures
        aside_written(final(store), old(store)),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == PAGE,
        word matches Word::Narrow(v) ==> forall|j: int| 0 <= j < 1024 ==> #[trigger] u32_in(final(span).bytes(), j)
            == if j == k { v } else { u32_in(old(span).bytes(), j) },
        word matches Word::Wide(v) ==> forall|j: int| 0 <= j < 512 ==> #[trigger] u64_in(final(span).bytes(), j)
            == if j == k { v } else { u64_in(old(span).bytes(), j) },
))]
pub(crate) fn put<M: Memory>(store: &mut Store<M>, at: u64, k: u64, word: Word) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = span.bytes();
    }
    match word {
        Word::Narrow(v) => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut *span));
            store.write_aside(at + 4 * k, &le::u32_to(v));
        }
        Word::Wide(v) => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut *span));
            store.write_aside(at + 8 * k, &le::u64_to(v));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32();
        lemma_u64();
        let w = width(word);
        let now = span.bytes();
        assert(now == written(was, w * k, data(word)));
        match word {
            Word::Narrow(v) => {
                assert forall|j: int| 0 <= j < 1024 implies #[trigger] u32_in(now, j)
                    == if j == k { v } else { u32_in(was, j) } by {
                    lemma_slot(was, 4, k as int, data(word), j);
                }
            }
            Word::Wide(v) => {
                assert forall|j: int| 0 <= j < 512 implies #[trigger] u64_in(now, j)
                    == if j == k { v } else { u64_in(was, j) } by {
                    lemma_slot(was, 8, k as int, data(word), j);
                }
            }
        }
    }
}

/// The page at `at`, whose token is `span`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
    requires
        store.wf(),
        span.id() == store.id(),
        span.start() == at,
        span.bytes().len() == PAGE,
    ensures
        r@ == span.bytes(),
))]
pub(crate) fn page_bytes<M: Memory>(store: &Store<M>, at: u64) -> Vec<u8> {
    let mut page = vec![0; 4096];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(span));
    store.read_aside(at, &mut page);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(page@ =~= span.bytes());
    }
    page
}

/// The page `page` names, held aside under `key` in `spans` once taken from the store and
/// marked in `marks`: no bytes if `page` is 0, which names none, and none if the page is not the
/// store's to hold aside.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Tracked(spans): Tracked<&mut Map<int, Span>>, Ghost(key): Ghost<int>
    requires
        old(store).wf(),
        old(marks).spares(old(store).owned()),
    ensures
        final(store).wf(),
        same_but_owned(final(store), old(store)),
        shrunk(final(store), old(store)),
        final(marks).spares(final(store).owned()),
        final(marks).grew(old(marks)),
        page == 0 ==> r is Some,
        old(marks).fits(page * PAGE, PAGE as int) ==> r is Some,
        page == 0 || r is None ==> *final(store) == *old(store) && *final(marks) == *old(marks) && *final(spans) == *old(spans),
        r matches Some(bytes) ==> {
            &&& page == 0 ==> bytes@.len() == 0
            &&& page != 0 ==> {
                let (offset, len) = (page * PAGE, PAGE);
                &&& old(store).owns(offset as int, len as int)
                &&& final(store).owned() == old(store).owned().remove_keys(range(offset as nat, len as nat))
                &&& *final(spans) == old(spans).insert(key, final(spans)[key])
                &&& final(spans)[key].id() == old(store).id()
                &&& final(spans)[key].start() == offset
                &&& final(spans)[key].bytes() == bytes_of(old(store).owned(), offset as nat, len as nat)
                &&& final(spans)[key].bytes() == bytes@
                &&& offset + len <= old(marks).len()
                &&& forall|u: int| offset / 16 <= u < (offset + len) / 16 ==> !#[trigger] old(marks).taken(u)
                &&& forall|u: int| 0 <= u < old(marks).len() / 16 ==>
                    #[trigger] final(marks).taken(u) == (old(marks).taken(u) || offset / 16 <= u < (offset + len) / 16)
            }
        },
))]
pub(crate) fn page_aside<M: Memory>(
    store: &mut Store<M>,
    marks: &mut Marks,
    page: u32,
) -> Option<Vec<u8>> {
    if page == 0 {
        return Some(Vec::new());
    }
    let at = u64::from(page) * PAGE;
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *spans), Ghost(key));
    let taken = store.set_aside(marks, at, PAGE);
    if !taken {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(spans.tracked_borrow(key)));
    let read = page_bytes(&*store, at);
    Some(read)
}
