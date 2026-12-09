//! A chunk's bitmap: one bit per node of the chunk, bit `x % 8` of byte `x / 8`, held aside in a
//! page or built in memory from a list.

#[cfg(verus_keep_ghost)]
use super::bit_in;
#[cfg(verus_keep_ghost)]
use crate::node::listed::{aside_written, listed};
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::{PAGE, Store, le};
#[cfg(verus_keep_ghost)]
use crate::store::{Span, written};
use alloc::vec;
use alloc::vec::Vec;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What to make of a bit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) enum Bit {
    /// Set it.
    Set,
    /// Clear it.
    Clear,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Byte `b` with bit `s` made as `bit` says.
pub(super) open spec fn spec_marked(b: u8, s: u8, bit: Bit) -> u8 {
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
pub(super) proof fn lemma_marked(bytes: Seq<u8>, x: int, bit: Bit)
    requires
        bytes.len() == PAGE,
        0 <= x < 32768,
    ensures
        forall|y: int| 0 <= y < 32768 ==> #[trigger] bit_in(bytes.update(x / 8, spec_marked(bytes[x / 8], (x % 8) as u8, bit)), y)
            == if y == x { bit is Set } else { bit_in(bytes, y) },
{
    let after = bytes.update(x / 8, spec_marked(bytes[x / 8], (x % 8) as u8, bit));
    assert forall|y: int| 0 <= y < 32768 implies #[trigger] bit_in(after, y)
        == if y == x { bit is Set } else { bit_in(bytes, y) } by {
        if y / 8 == x / 8 {
            lemma_byte(bytes[x / 8], (x % 8) as u8, (y % 8) as u8, bit);
        }
    }
}

/// Whether `ls[..i]` holds `v`, given whether `ls[..i - 1]` does.
proof fn lemma_prefix(ls: Seq<u16>, i: int, v: u16)
    requires
        0 < i <= ls.len(),
    ensures
        ls.subrange(0, i).contains(v) <==> ls.subrange(0, i - 1).contains(v) || ls[i - 1] == v,
{
    if ls.subrange(0, i).contains(v) {
        let j = choose|j: int| 0 <= j < i && #[trigger] ls.subrange(0, i)[j] == v;
        if j < i - 1 {
            assert(ls.subrange(0, i - 1)[j] == v);
        }
    }
    if ls.subrange(0, i - 1).contains(v) {
        let j = choose|j: int| 0 <= j < i - 1 && #[trigger] ls.subrange(0, i - 1)[j] == v;
        assert(ls.subrange(0, i)[j] == v);
    }
    if ls[i - 1] == v {
        assert(ls.subrange(0, i)[i - 1] == v);
    }
}

} // verus!

/// Byte `b` with bit `x % 8` made as `bit` says.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == spec_marked(b, (x % 8) as u8, bit),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "below 8; Verus has no `u8::try_from`"
)]
fn marked(b: u8, x: u64, bit: Bit) -> u8 {
    let s = (x % 8) as u8;
    match bit {
        Bit::Set => b | (1 << s),
        Bit::Clear => b & !(1 << s),
    }
}

/// Whether bit `x` of the bitmap at `at` is set.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
    requires
        store.wf(),
        span.id() == store.id(),
        span.start() == at,
        span.bytes().len() == PAGE,
        at < 0x10_0000_0000_0000,
        x < 32768,
    ensures
        r == bit_in(span.bytes(), x as int),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "below 8; Verus has no `u8::try_from`"
)]
pub(super) fn bit_at<M: Memory>(store: &Store<M>, at: u64, x: u64) -> bool {
    let mut one = [0; 1];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(span));
    store.read_aside(at + x / 8, &mut one);
    let [b] = one;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(b == one@[0]);
        assert(one@[0] == span.bytes()[(x / 8) as int]);
    }
    (b >> ((x % 8) as u8)) & 1 == 1
}

/// Makes bit `x` of the bitmap at `at` as `bit` says.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        old(span).start() == at,
        old(span).bytes().len() == PAGE,
        at < 0x10_0000_0000_0000,
        x < 32768,
    ensures
        aside_written(final(store), old(store)),
        final(span).id() == old(span).id(),
        final(span).start() == at,
        final(span).bytes().len() == PAGE,
        forall|y: int| 0 <= y < 32768 ==> #[trigger] bit_in(final(span).bytes(), y)
            == if y == x { bit is Set } else { bit_in(old(span).bytes(), y) },
))]
pub(super) fn put_bit<M: Memory>(store: &mut Store<M>, at: u64, x: u64, bit: Bit) {
    let mut one = [0; 1];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&*span));
    store.read_aside(at + x / 8, &mut one);
    let [b] = one;
    let made = [marked(b, x, bit)];
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = span.bytes();
        assert(b == was[(x / 8) as int]);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + x / 8, &made);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(written(was, (x / 8) as int, made@) =~= was.update((x / 8) as int, made@[0]));
        lemma_marked(was, x as int, bit);
    }
}

/// Makes bit `x` of `bits` as `bit` says.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(bits)@.len() == PAGE,
        x < 32768,
    ensures
        final(bits)@.len() == PAGE,
        forall|y: int| 0 <= y < 32768 ==> #[trigger] bit_in(final(bits)@, y)
            == if y == x { bit is Set } else { bit_in(old(bits)@, y) },
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "below 4096; Verus has no `usize::try_from`"
)]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn mark(bits: &mut Vec<u8>, x: u64, bit: Bit) {
    let i = (x / 8) as usize;
    let b = bits[i];
    bits[i] = marked(b, x, bit);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_marked(old(bits)@, x as int, bit);
        assert(bits@ =~= old(bits)@.update((x / 8) as int, spec_marked(b, (x % 8) as u8, bit)));
    }
}

/// A bitmap of the `count` offsets listed at `at`, and `x`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
    requires
        store.wf(),
        span.id() == store.id(),
        span.start() == at,
        count <= 2048,
        2 * count <= span.bytes().len(),
        forall|j: int| 0 <= j < count ==> (#[trigger] listed(span.bytes(), count as nat)[j]) < 32768,
        x < 32768,
    ensures
        r@.len() == PAGE,
        forall|y: int| 0 <= y < 32768 ==> #[trigger] bit_in(r@, y)
            == (listed(span.bytes(), count as nat).contains(y as u16) || y == x),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "at most 4096; Verus has no `usize::try_from`"
)]
pub(super) fn bitmap_of<M: Memory>(store: &Store<M>, at: u64, count: u64, x: u64) -> Vec<u8> {
    let mut list = vec![0; 2 * count as usize];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(span));
    store.read_aside(at, &mut list);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ls = listed(span.bytes(), count as nat);
        assert(list@ == span.bytes().subrange(0, 2 * count as int));
    }
    let mut bits = vec![0; PAGE as usize];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|y: int| 0 <= y < 32768 implies !#[trigger] bit_in(bits@, y) by {
            let b = bits@[y / 8];
            assert(b == 0);
            let s = (y % 8) as u8;
            assert((0u8 >> s) & 1 == 0) by (bit_vector);
        }
    }
    let mut i: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= count,
            count <= 2048,
            2 * count <= span.bytes().len(),
            bits@.len() == PAGE,
            list@ == span.bytes().subrange(0, 2 * count as int),
            ls == listed(span.bytes(), count as nat),
            forall|j: int| 0 <= j < count ==> (#[trigger] ls[j]) < 32768,
            forall|y: int| 0 <= y < 32768 ==> #[trigger] bit_in(bits@, y) == ls.subrange(0, i as int).contains(y as u16),
        decreases count - i,
    ))]
    while i < count {
        let v = le::u16_at(&list, 2 * i as usize);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(list@, 2 * i as int, 2) =~= span.bytes().subrange(2 * i as int, 2 * i + 2));
            assert(v == ls[i as int]);
        }
        mark(&mut bits, u64::from(v), Bit::Set);
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|y: int| 0 <= y < 32768 implies #[trigger] bit_in(bits@, y) == ls.subrange(0, i as int).contains(y as u16) by {
                lemma_prefix(ls, i as int, y as u16);
            }
        }
    }
    mark(&mut bits, x, Bit::Set);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ls.subrange(0, count as int) =~= ls);
    }
    bits
}
