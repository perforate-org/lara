//! Bit streams for packed index segments: Rice codes and fixed widths. Bits go least
//! significant first. Both ends work a 64-bit word at a time: the writer flushes whole bytes
//! from an accumulator, the reader loads eight bytes at its bit position, so a reader's input
//! must be followed by [`PADDING`] bytes.
//!
//! Both ends are proved with Verus (`--features verus`): the writer appends exactly the bits of
//! each field and Rice code (`rice_bits`), and the reader, at a position where a code's bits
//! and eight bytes after them lie, returns that value and moves past it. Trusted: the
//! little-endian byte conversions in `low_bytes`, `extend_low` and `load`.

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes of zeros a reader needs past its input.
pub(super) const PADDING: usize = 8;

#[cfg(verus_keep_ghost)]
verus! {

/// Bit `i` of `x`.
pub(super) open spec fn bit(x: u64, i: int) -> bool {
    0 <= i < 64 && (x >> (i as u64)) & 1 == 1
}

/// The low `n` bits of `x`, the least significant first.
pub(super) open spec fn low_bits(x: u64, n: nat) -> Seq<bool> {
    Seq::new(n, |i: int| bit(x, i))
}

/// The bits of `bytes`, each byte's least significant first.
pub(super) open spec fn byte_bits(bytes: Seq<u8>) -> Seq<bool> {
    Seq::new(8 * bytes.len(), |i: int| (bytes[i / 8] >> ((i % 8) as u8)) & 1 == 1)
}

/// `n` ones.
pub(super) open spec fn ones(n: nat) -> Seq<bool> {
    Seq::new(n, |i: int| true)
}

/// The Rice code of `value` with parameter `k`: the quotient in unary (ones, then a zero), then
/// the remainder in `k` bits.
pub(super) open spec fn rice_bits(value: u32, k: u32) -> Seq<bool> {
    ones((value >> k) as nat).push(false) + low_bits(value as u64, k as nat)
}

/// Bits a writer may hold in all: its byte count times eight stays far from overflowing.
pub(super) open spec fn roomy(bits: nat) -> bool {
    bits + 64 <= usize::MAX / 2
}

proof fn lemma_or_shifted(w: u64, u: u64, f: u64, n: u64, i: u64)
    requires
        u < 32,
        n <= 32,
        w >> u == 0,
        f >> n == 0,
        i < 64,
    ensures
        ((w | (f << u)) >> i) & 1 == 1 <==> (i < u && (w >> i) & 1 == 1) || (u <= i < u + n && (f
            >> (i - u) as u64) & 1 == 1),
        (w | (f << u)) >> (u + n) == 0,
{
    assert(((w | (f << u)) >> i) & 1 == 1 <==> (i < u && (w >> i) & 1 == 1) || (u <= i < u + n
        && (f >> (i - u) as u64) & 1 == 1)) by (bit_vector)
        requires
            u < 32,
            n <= 32,
            w >> u == 0,
            f >> n == 0,
            i < 64,
    ;
    assert((w | (f << u)) >> (u + n) == 0) by (bit_vector)
        requires
            u < 32,
            n <= 32,
            w >> u == 0,
            f >> n == 0,
    ;
}

proof fn lemma_low_byte(w: u64, j: u64, m: u64)
    requires
        j < 4,
        m < 8,
    ensures
        (((w >> (8 * j)) as u8) >> (m as u8)) & 1 == 1 <==> (w >> (8 * j + m)) & 1 == 1,
{
    assert((((w >> (8 * j)) as u8) >> (m as u8)) & 1 == 1 <==> (w >> (8 * j + m)) & 1 == 1)
        by (bit_vector)
        requires
            j < 4,
            m < 8,
    ;
}

proof fn lemma_word_byte(w: u64, j: u64, m: u64)
    requires
        j < 8,
        m < 8,
    ensures
        (((w >> (8 * j)) as u8) >> (m as u8)) & 1 == 1 <==> (w >> (8 * j + m)) & 1 == 1,
{
    assert((((w >> (8 * j)) as u8) >> (m as u8)) & 1 == 1 <==> (w >> (8 * j + m)) & 1 == 1)
        by (bit_vector)
        requires
            j < 8,
            m < 8,
    ;
}

proof fn lemma_shift_down(w: u64, u: u64, i: u64)
    requires
        32 <= u < 64,
        w >> u == 0,
        i < 32,
    ensures
        ((w >> 32) >> i) & 1 == 1 <==> (w >> (i + 32)) & 1 == 1,
        (w >> 32) >> sub(u, 32) == 0,
{
    assert(((w >> 32) >> i) & 1 == 1 <==> (w >> (i + 32)) & 1 == 1) by (bit_vector)
        requires
            i < 32,
    ;
    assert((w >> 32) >> sub(u, 32) == 0) by (bit_vector)
        requires
            32 <= u < 64,
            w >> u == 0,
    ;
}

proof fn lemma_byte_bits_add(a: Seq<u8>, b: Seq<u8>)
    ensures
        byte_bits(a + b) == byte_bits(a) + byte_bits(b),
{
    let l = byte_bits(a + b);
    let r = byte_bits(a) + byte_bits(b);
    assert forall|i: int| 0 <= i < l.len() implies l[i] == r[i] by {
        if i >= 8 * a.len() {
            let j = i - 8 * a.len();
            assert(i / 8 == j / 8 + a.len() && i % 8 == j % 8) by (nonlinear_arith)
                requires
                    j == i - 8 * a.len(),
                    j >= 0,
            ;
        } else {
            assert(i / 8 < a.len()) by (nonlinear_arith)
                requires
                    0 <= i < 8 * a.len(),
            ;
        }
    }
    assert(l =~= r);
}


/// The bits of a short Rice code's field: `q` ones, a zero, then the low `k` bits of `v`.
proof fn lemma_rice_field(v: u64, q: u64, k: u64, low: u64, field: u64, j: u64)
    requires
        q < 32,
        k <= 32,
        add(add(q, 1), k) <= 32,
        low == v & sub(1u64 << k, 1),
        field == sub(1u64 << q, 1) | (low << add(q, 1)),
    ensures
        field >> add(add(q, 1), k) == 0,
        j < add(add(q, 1), k) ==> ((field >> j) & 1 == 1 <==> (j < q || (q < j && (v >> sub(
            sub(j, q),
            1,
        )) & 1 == 1))),
{
    assert(field >> add(add(q, 1), k) == 0) by (bit_vector)
        requires
            q < 32,
            k <= 32,
            add(add(q, 1), k) <= 32,
            low == v & sub(1u64 << k, 1),
            field == sub(1u64 << q, 1) | (low << add(q, 1)),
    ;
    assert(j < add(add(q, 1), k) ==> ((field >> j) & 1 == 1 <==> (j < q || (q < j && (v >> sub(
        sub(j, q),
        1,
    )) & 1 == 1)))) by (bit_vector)
        requires
            q < 32,
            k <= 32,
            add(add(q, 1), k) <= 32,
            low == v & sub(1u64 << k, 1),
            field == sub(1u64 << q, 1) | (low << add(q, 1)),
    ;
}

} // verus!

/// Appends bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Writer {
    bytes: Vec<u8>,
    word: u64,
    used: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Writer {
    /// The bits written so far.
    pub(super) closed spec fn written(&self) -> Seq<bool> {
        byte_bits(self.bytes@) + low_bits(self.word, self.used as nat)
    }

    /// The accumulator holds fewer than 32 bits and nothing above them.
    pub(super) closed spec fn sound(&self) -> bool {
        self.used < 32 && self.word >> (self.used as u64) == 0 && roomy(self.written().len())
    }
}

} // verus!

/// The low four bytes of `word`, the least significant first. Trusted: `to_le_bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@ == seq![word as u8, (word >> 8) as u8, (word >> 16) as u8, (word >> 24) as u8],
))]
#[inline]
const fn low_bytes(word: u64) -> [u8; 4] {
    let [b0, b1, b2, b3, ..] = word.to_le_bytes();
    [b0, b1, b2, b3]
}

/// Appends the low `n` bytes of `word` (at most eight), the least significant first. Trusted:
/// `to_le_bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        n <= 8,
    ensures
        final(bytes)@ == old(bytes)@ + Seq::new(n as nat, |j: int| (word >> (8 * j) as u64) as u8),
))]
#[inline]
fn extend_low(bytes: &mut Vec<u8>, word: u64, n: usize) {
    bytes.extend_from_slice(word.to_le_bytes().get(..n).unwrap_or_default());
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Writer {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            bytes <= usize::MAX / 64,
        ensures
            r.sound(),
            r.written() == Seq::<bool>::empty(),
    ))]
    pub(super) fn with_capacity(bytes: usize) -> Self {
        let w = Self {
            bytes: Vec::with_capacity(bytes),
            word: 0,
            used: 0,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(0u64 >> 0u64 == 0) by (bit_vector);
            assert(w.written() =~= Seq::<bool>::empty());
        }
        w
    }

    /// The low `width` bits of `value` (`width` at most 32).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).sound(),
            width <= 32,
            roomy((old(self).written().len() + width) as nat),
        ensures
            final(self).sound(),
            final(self).written() == old(self).written() + low_bits(value as u64, width as nat),
    ))]
    pub(super) fn fixed(&mut self, value: u32, width: u32) {
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = width as u64;
            assert(1u64 << n >= 1) by (bit_vector)
                requires
                    n <= 32,
            ;
        }
        let field = u64::from(value) & ((1u64 << width) - 1);
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = value as u64;
            let n = width as u64;
            assert(field >> n == 0) by (bit_vector)
                requires
                    n <= 32,
                    field == v & sub(1u64 << n, 1),
            ;
            assert forall|i: int| 0 <= i < width implies #[trigger] bit(field, i) == bit(v, i) by {
                let j = i as u64;
                assert((field >> j) & 1 == 1 <==> (v >> j) & 1 == 1) by (bit_vector)
                    requires
                        n <= 32,
                        j < n,
                        field == v & sub(1u64 << n, 1),
                ;
            }
            assert(low_bits(field, width as nat) =~= low_bits(v, width as nat));
        }
        self.put(field, width);
    }

    /// `width` bits (at most 32) that `field` holds, none above them.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).sound(),
            width <= 32,
            field >> (width as u64) == 0,
            roomy((old(self).written().len() + width) as nat),
        ensures
            final(self).sound(),
            final(self).written() == old(self).written() + low_bits(field, width as nat),
    ))]
    #[inline]
    fn put(&mut self, field: u64, width: u32) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.written();
            let ghost w0 = self.word;
            let ghost u0 = self.used as u64;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(field << u0 == field << (self.used as u64));
        }
        self.word |= field << self.used;
        self.used += width;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost w1 = self.word;
            let ghost u1 = self.used as u64;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = width as u64;
            assert forall|i: int| 0 <= i < u1 implies #[trigger] bit(w1, i) == (if i < u0 {
                bit(w0, i)
            } else {
                bit(field, i - u0)
            }) by {
                lemma_or_shifted(w0, u0, field, n, i as u64);
            }
            lemma_or_shifted(w0, u0, field, n, 0);
            assert(low_bits(w1, u1 as nat) =~= low_bits(w0, u0 as nat) + low_bits(field, width as nat));
            assert(byte_bits(self.bytes@) + low_bits(w1, u1 as nat) =~= before + low_bits(field, width as nat));
        }
        if self.used >= 32 {
            let low = low_bytes(self.word);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost b0 = self.bytes@;
            }
            self.bytes.extend_from_slice(&low);
            self.word >>= 32;
            self.used -= 32;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_byte_bits_add(b0, low@);
                let u2 = self.used as u64;
                assert(low@[0] == (w1 >> 0u64) as u8 && low@[1] == (w1 >> 8u64) as u8 && low@[2] == (
                w1 >> 16u64) as u8 && low@[3] == (w1 >> 24u64) as u8) by {
                    assert(w1 >> 0u64 == w1) by (bit_vector);
                }
                assert forall|i: int| 0 <= i < 32 implies #[trigger] byte_bits(low@)[i] == bit(w1, i) by {
                    let j = (i / 8) as u64;
                    let m = (i % 8) as u64;
                    lemma_low_byte(w1, j, m);
                    assert(8 * j + m == i);
                    assert(low@[j as int] == (w1 >> (8 * j)) as u8);
                }
                assert forall|i: int| 0 <= i < u2 implies #[trigger] bit(self.word, i) == bit(w1, i + 32) by {
                    lemma_shift_down(w1, u1, i as u64);
                }
                lemma_shift_down(w1, u1, 0);
                assert(low_bits(w1, u1 as nat) =~= byte_bits(low@) + low_bits(self.word, u2 as nat));
                assert(self.written() =~= before + low_bits(field, width as nat));
            }
        }
    }

    /// Rice code with parameter `k`: the quotient in unary (ones, then a zero), the remainder in
    /// `k` bits.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).sound(),
            k < 32,
            roomy((old(self).written().len() + rice_bits(value, k).len()) as nat),
        ensures
            final(self).sound(),
            final(self).written() == old(self).written() + rice_bits(value, k),
    ))]
    #[expect(
        clippy::inline_always,
        reason = "measured: as a call, a fold's coding paid a sixth of its instructions in calls"
    )]
    #[inline(always)]
    pub(super) fn rice(&mut self, value: u32, k: u32) {
        let mut q = value >> k;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.written();
            let ghost q0 = q;
        }
        // The usual code fits one field: the ones, the zero, then the remainder above them.
        if q < 32 && q + 1 + k <= 32 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let (qq, kk) = (q as u64, k as u64);
                assert((1u64 << kk) >= 1 && (1u64 << qq) >= 1) by (bit_vector)
                    requires
                        qq < 32,
                        kk <= 32,
                ;
            }
            let low = u64::from(value) & ((1u64 << k) - 1);
            let field = ((1u64 << q) - 1) | (low << (q + 1));
            #[cfg(verus_keep_ghost)]
            proof! {
                let v = value as u64;
                let (qq, kk) = (q as u64, k as u64);
                let n = add(add(qq, 1), kk);
                lemma_rice_field(v, qq, kk, low, field, 0);
                assert forall|i: int| 0 <= i < n implies #[trigger] bit(field, i) == rice_bits(value, k)[i] by {
                    lemma_rice_field(v, qq, kk, low, field, i as u64);
                }
                assert(low_bits(field, n as nat) =~= rice_bits(value, k));
            }
            self.put(field, q + 1 + k);
            return;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.sound(),
                q <= q0,
                q0 == value >> k,
                k < 32,
                self.written() == before + ones((q0 - q) as nat),
                roomy((before.len() + rice_bits(value, k).len()) as nat),
                rice_bits(value, k).len() == q0 + 1 + k,
            decreases q,
        ))]
        while q >= 31 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(low_bits((u32::MAX >> 1) as u64, 31) =~= ones(31)) by {
                    assert forall|i: int| 0 <= i < 31 implies #[trigger] bit((u32::MAX >> 1) as u64, i) by {
                        let j = i as u64;
                        assert((((u32::MAX >> 1) as u64) >> j) & 1 == 1) by (bit_vector)
                            requires j < 31;
                    }
                }
                assert(ones((q0 - q) as nat) + ones(31) =~= ones((q0 - q + 31) as nat));
            }
            self.fixed(u32::MAX >> 1, 31);
            q -= 31;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let qq = q as u64;
            assert(1u64 << qq >= 1) by (bit_vector)
                requires
                    qq < 31,
            ;
        }
        let unary = (1u64 << q) - 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            let qq = q as u64;
            assert(unary >> add(qq, 1) == 0) by (bit_vector)
                requires
                    qq < 31,
                    unary == sub(1u64 << qq, 1),
            ;
            assert forall|i: int| 0 <= i < q + 1 implies #[trigger] bit(unary, i) == (i < q) by {
                let j = i as u64;
                assert(((unary >> j) & 1 == 1) == (j < qq)) by (bit_vector)
                    requires
                        qq < 31,
                        j <= qq,
                        unary == sub(1u64 << qq, 1),
                ;
            }
            assert(low_bits(unary, (q + 1) as nat) =~= ones(q as nat).push(false));
            assert(ones((q0 - q) as nat) + ones(q as nat).push(false) =~= ones(q0 as nat).push(false));
        }
        self.put(unary, q + 1);
        self.fixed(value, k);
    }

    /// Bits written so far.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.sound(),
        ensures
            r == self.written().len(),
    ))]
    pub(super) fn bits(&self) -> usize {
        self.bytes.len() * 8 + usize::try_from(self.used).unwrap_or(0)
    }

    /// The bytes written, the last one padded with zeros.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.sound(),
        ensures
            byte_bits(r@).len() >= self.written().len(),
            byte_bits(r@).take(self.written().len() as int) == self.written(),
            forall|i: int| self.written().len() <= i < byte_bits(r@).len() ==> !#[trigger] byte_bits(r@)[i],
            r@.len() * 8 < self.written().len() + 8,
    ))]
    #[expect(
        clippy::manual_div_ceil,
        reason = "Verus has no specification of `div_ceil`"
    )]
    pub(super) fn into_bytes(mut self) -> Vec<u8> {
        let tail = usize::try_from((self.used + 7) / 8).unwrap_or(0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b0 = self.bytes@;
            let ghost w = self.word;
            let ghost u = self.used as u64;
        }
        extend_low(&mut self.bytes, self.word, tail);
        #[cfg(verus_keep_ghost)]
        proof! {
            let t = Seq::new(tail as nat, |j: int| (w >> (8 * j) as u64) as u8);
            lemma_byte_bits_add(b0, t);
            assert forall|i: int| 0 <= i < 8 * tail implies #[trigger] byte_bits(t)[i] == bit(w, i) by {
                let j = (i / 8) as u64;
                let m = (i % 8) as u64;
                lemma_word_byte(w, j, m);
                assert(8 * j + m == i);
            }
            assert forall|i: int| u <= i < 64 implies !#[trigger] bit(w, i) by {
                let j = i as u64;
                assert((w >> j) & 1 == 0) by (bit_vector)
                    requires
                        w >> u == 0,
                        u <= j,
                        j < 64,
                ;
            }
            let all = byte_bits(self.bytes@);
            assert(all.take(b0.len() * 8 + u) =~= byte_bits(b0) + low_bits(w, u as nat));
        }
        self.bytes
    }
}

/// Bits a Rice code of `value` takes.
pub(super) fn rice_len(value: u32, k: u32) -> usize {
    usize::try_from(u64::from(value >> k) + 1 + u64::from(k)).unwrap_or(usize::MAX)
}

/// Reads bits written by [`Writer`] from input followed by [`PADDING`] bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Reader<'a> {
    bytes: &'a [u8],
    /// The next bit to read.
    at: usize,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<'a> Reader<'a> {
    /// The bits of its input.
    pub(super) closed spec fn stream(&self) -> Seq<bool> {
        byte_bits(self.bytes@)
    }

    /// The next bit to read.
    pub(super) closed spec fn spec_at(&self) -> int {
        self.at as int
    }

    /// Its input and position are small enough that no count overflows: a segment's code is a
    /// few kilobytes.
    pub(super) closed spec fn sound(&self) -> bool {
        self.bytes@.len() < 0x10_0000 && self.at < 0x1000_0000
    }
}

/// `n` bits from `at` of `s` can be read a window at a time: eight bytes follow them.
pub(super) open spec fn readable(s: Seq<bool>, at: int, n: int) -> bool {
    0 <= at && 0 <= n && at + n + 64 <= s.len()
}

/// The Rice code of `v` with parameter `k` lies at `at` in `s`, with eight bytes after it.
pub(super) open spec fn rice_at(s: Seq<bool>, at: int, v: u32, k: u32) -> bool {
    readable(s, at, rice_bits(v, k).len() as int) && s.subrange(at, at + rice_bits(v, k).len())
        == rice_bits(v, k)
}

proof fn lemma_shifted(x: u64, s: u64, i: u64)
    requires
        s < 8,
        i < 57,
    ensures
        ((x >> s) >> i) & 1 == 1 <==> (x >> add(s, i)) & 1 == 1,
{
    assert(((x >> s) >> i) & 1 == 1 <==> (x >> add(s, i)) & 1 == 1) by (bit_vector)
        requires
            s < 8,
            i < 57,
    ;
}

/// What a window at `at` shows of the Rice code of `v` there: its first `n` bits (`n` at most 57)
/// are the code's, so its trailing ones are the quotient when that is below `n`, and at least
/// `n` otherwise.
proof fn lemma_rice_window(window: u64, v: u32, k: u32, n: int, s: Seq<bool>, at: int)
    requires
        0 < n <= 57,
        rice_at(s, at, v, k),
        forall|i: int| 0 <= i < 57 ==> #[trigger] bit(window, i) == s[at + i],
    ensures
        (v >> k) < n ==> window.trailing_ones() == v >> k,
        (v >> k) >= n ==> window.trailing_ones() >= n,
{
    let q = (v >> k) as int;
    let code = rice_bits(v, k);
    broadcast use vstd::std_specs::bits::axiom_u64_trailing_ones;
    assert forall|i: int| 0 <= i < 57 && i < code.len() implies #[trigger] bit(window, i) == code[i] by {
        assert(s.subrange(at, at + code.len())[i] == s[at + i]);
    }
    let t = window.trailing_ones() as int;
    if q < n {
        // Bits below q are ones, bit q is zero.
        assert(code[q] == false);
        assert(!bit(window, q));
        if t < q {
            assert(code[t] == true);
            assert(bit(window, t));
            assert((window >> (t as u64)) & 1 == 0);
        }
        if t > q {
            assert((window >> (q as u64)) & 1 == 1);
        }
    } else {
        if t < n {
            assert(code[t] == true);
            assert(bit(window, t));
            assert((window >> (t as u64)) & 1 == 0);
        }
    }
}

/// A window `q` bits into the Rice code of `v`, `q` at most its quotient: its trailing ones are
/// the quotient's ones left when fewer than 32 are, and at least 32 otherwise.
proof fn lemma_rice_rest(window: u64, v: u32, k: u32, q: int, s: Seq<bool>, at: int)
    requires
        0 <= q <= (v >> k),
        rice_at(s, at, v, k),
        forall|i: int| 0 <= i < 57 ==> #[trigger] bit(window, i) == s[at + q + i],
    ensures
        (v >> k) - q < 32 ==> window.trailing_ones() == (v >> k) - q,
        (v >> k) - q >= 32 ==> window.trailing_ones() >= 32,
{
    let r = (v >> k) - q;
    let code = rice_bits(v, k);
    broadcast use vstd::std_specs::bits::axiom_u64_trailing_ones;
    assert forall|i: int| 0 <= i < 57 && q + i < code.len() implies #[trigger] bit(window, i)
        == code[q + i] by {
        assert(s.subrange(at, at + code.len())[q + i] == s[at + q + i]);
    }
    let t = window.trailing_ones() as int;
    if r < 32 {
        assert(code[q + r] == false);
        assert(!bit(window, r));
        if t < r {
            assert(code[q + t] == true);
            assert(bit(window, t));
            assert((window >> (t as u64)) & 1 == 0);
        }
        if t > r {
            assert((window >> (r as u64)) & 1 == 1);
        }
    } else if t < 32 {
        assert(code[q + t] == true);
        assert(bit(window, t));
        assert((window >> (t as u64)) & 1 == 0);
    }
}

/// The remainder read after the quotient's ones and zero is the low `k` bits of `v`, and with the
/// quotient makes `v`.
proof fn lemma_rice_tail(rest: u32, v: u32, k: u32, s: Seq<bool>, at: int)
    requires
        k < 32,
        rice_at(s, at, v, k),
        low_bits(rest as u64, k as nat) == s.subrange(at + (v >> k) + 1, at + (v >> k) + 1 + k),
        (rest as u64) >> (k as u64) == 0,
    ensures
        ((v >> k) << k) | rest == v,
{
    let code = rice_bits(v, k);
    let q = (v >> k) as int;
    let kk = k as u64;
    let r = rest as u64;
    let vv = v as u64;
    assert forall|j: u64| j < 64 implies ((r >> j) & 1 == 1) == (((vv & sub(1u64 << kk, 1)) >> j) & 1
        == 1) by {
        if j < kk {
            let i = j as int;
            assert(low_bits(r, k as nat)[i] == bit(r, i));
            assert(s.subrange(at + q + 1, at + q + 1 + k)[i] == s[at + q + 1 + i]);
            assert(s.subrange(at, at + code.len())[q + 1 + i] == s[at + q + 1 + i]);
            assert(code[q + 1 + i] == bit(vv, i));
            assert((((vv & sub(1u64 << kk, 1)) >> j) & 1 == 1) == ((vv >> j) & 1 == 1)) by (bit_vector)
                requires
                    j < kk,
                    kk < 32,
            ;
        } else {
            assert(((r >> j) & 1 == 0) && (((vv & sub(1u64 << kk, 1)) >> j) & 1 == 0)) by (bit_vector)
                requires
                    kk <= j,
                    j < 64,
                    r >> kk == 0,
            ;
        }
    }
    lemma_bits_equal(r, vv & sub(1u64 << kk, 1));
    lemma_quotient_and_rest(v, k);
    assert(rest == (v & sub(1u32 << k, 1))) by (bit_vector)
        requires
            k < 32,
            (rest as u64) == (v as u64) & sub(1u64 << (k as u64), 1),
    ;
}

/// The fast path's remainder: the `k` bits after the quotient's ones and zero are the low bits of
/// `v`, and with the quotient they make `v`.
proof fn lemma_rice_low(window: u64, ones: u32, low: u64, v: u32, k: u32, s: Seq<bool>, at: int)
    requires
        k < 32,
        ones < 32,
        ones + 1 + k <= 57,
        ones == v >> k,
        low == (window >> add(ones as u64, 1)) & sub(1u64 << (k as u64), 1),
        rice_at(s, at, v, k),
        forall|i: int| 0 <= i < 57 ==> #[trigger] bit(window, i) == s[at + i],
    ensures
        (ones << k) | (low as u32) == v,
        low < 0x1_0000_0000,
{
    let code = rice_bits(v, k);
    let q = ones as int;
    let kk = k as u64;
    let o = ones as u64;
    assert(low < 0x1_0000_0000 && low >> kk == 0) by (bit_vector)
        requires
            kk < 32,
            low == (window >> add(o, 1)) & sub(1u64 << kk, 1),
    ;
    assert forall|j: int| 0 <= j < k implies #[trigger] bit(low, j) == bit(v as u64, j) by {
        let jj = j as u64;
        assert(((low >> jj) & 1 == 1) == ((window >> add(add(o, 1), jj)) & 1 == 1)) by (bit_vector)
            requires
                kk < 32,
                o < 32,
                jj < kk,
                low == (window >> add(o, 1)) & sub(1u64 << kk, 1),
        ;
        assert(code[q + 1 + j] == bit(v as u64, j));
        assert(s.subrange(at, at + code.len())[q + 1 + j] == s[at + q + 1 + j]);
        assert(bit(window, q + 1 + j) == s[at + q + 1 + j]);
        assert((q + 1 + j) as u64 == add(add(o, 1), jj));
    }
    let vv = v as u64;
    assert(low == vv & sub(1u64 << kk, 1)) by {
        assert forall|j: u64| j < 64 implies ((low >> j) & 1 == 1) == (((vv & sub(1u64 << kk, 1)) >> j) & 1 == 1) by {
            if j < kk {
                assert(bit(low, j as int) == bit(vv, j as int));
                assert((((vv & sub(1u64 << kk, 1)) >> j) & 1 == 1) == ((vv >> j) & 1 == 1)) by (bit_vector)
                    requires
                        j < kk,
                        kk < 32,
                ;
            } else {
                assert(((low >> j) & 1 == 0) && (((vv & sub(1u64 << kk, 1)) >> j) & 1 == 0)) by (bit_vector)
                    requires
                        kk <= j,
                        j < 64,
                        low >> kk == 0,
                ;
            }
        }
        lemma_bits_equal(low, vv & sub(1u64 << kk, 1));
    }
    lemma_quotient_and_rest(v, k);
    assert((low as u32) == (v & sub(1u32 << k, 1))) by (bit_vector)
        requires
            k < 32,
            low == (v as u64) & sub(1u64 << (k as u64), 1),
    ;
}

/// Two words with the same bits are equal.
proof fn lemma_bits_equal(a: u64, b: u64)
    requires
        forall|j: u64| j < 64 ==> ((a >> j) & 1 == 1) == ((b >> j) & 1 == 1),
    ensures
        a == b,
{
    assert(a == b) by (bit_vector)
        requires
            forall|j: u64| j < 64 ==> ((a >> j) & 1 == 1) == ((b >> j) & 1 == 1),
    ;
}

/// Two values below `2^n` with the same low `n` bits are equal.
pub(super) proof fn lemma_low_bits_equal(a: u64, b: u64, n: nat)
    requires
        n <= 64,
        a >> (n as u64) == 0,
        b >> (n as u64) == 0,
        low_bits(a, n) == low_bits(b, n),
    ensures
        a == b,
{
    assert forall|j: u64| j < 64 implies ((a >> j) & 1 == 1) == ((b >> j) & 1 == 1) by {
        let m = n as u64;
        if (j as nat) < n {
            let i = j as int;
            assert(0 <= i < n);
            assert(low_bits(a, n)[i] == bit(a, i));
            assert(low_bits(b, n)[i] == bit(b, i));
            assert(bit(a, i) == bit(b, i));
            assert(((j as int) as u64) == j);
        } else {
            assert((a >> j) & 1 == 0) by (bit_vector)
                requires
                    a >> m == 0,
                    j >= m,
                    j < 64,
            ;
            assert((b >> j) & 1 == 0) by (bit_vector)
                requires
                    b >> m == 0,
                    j >= m,
                    j < 64,
            ;
        }
    }
    lemma_bits_equal(a, b);
}

/// A value is its quotient shifted back above its remainder.
proof fn lemma_quotient_and_rest(v: u32, k: u32)
    requires
        k < 32,
    ensures
        v == ((v >> k) << k) | (v & sub(1u32 << k, 1)),
{
    assert(v == ((v >> k) << k) | (v & sub(1u32 << k, 1))) by (bit_vector)
        requires
            k < 32,
    ;
}

} // verus!

/// The eight bytes of `bytes` from `byte` as a little-endian word; zero when fewer follow.
/// Trusted: `from_le_bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        byte + 8 <= bytes@.len() ==> forall|i: int| 0 <= i < 64 ==> #[trigger] bit(r, i)
            == byte_bits(bytes@)[8 * byte + i],
        byte + 8 > bytes@.len() ==> r == 0,
))]
#[inline]
fn load(bytes: &[u8], byte: usize) -> u64 {
    bytes
        .get(byte..)
        .and_then(|b| b.first_chunk::<8>())
        .map_or(0, |&b| u64::from_le_bytes(b))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Reader<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.stream() == byte_bits(bytes@),
            r.spec_at() == 0,
            bytes@.len() < 0x10_0000 ==> r.sound(),
    ))]
    pub(super) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    /// A reader starting at bit `at`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.stream() == byte_bits(bytes@),
            r.spec_at() == at,
    ))]
    pub(super) const fn at(bytes: &'a [u8], at: usize) -> Self {
        Self { bytes, at }
    }

    /// At least 57 bits from the current position: the stream's when eight bytes follow them,
    /// else none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.sound(),
        ensures
            self.at / 8 + 8 <= self.bytes@.len() ==> forall|i: int| 0 <= i < 57 ==> #[trigger] bit(r, i)
                == self.stream()[self.spec_at() + i],
            self.at / 8 + 8 > self.bytes@.len() ==> r == 0,
            readable(self.stream(), self.spec_at(), 0) ==> self.at / 8 + 8 <= self.bytes@.len(),
    ))]
    #[inline]
    fn window(&self) -> u64 {
        let word = load(self.bytes, self.at / 8);
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = (self.at % 8) as u64;
            if self.at / 8 + 8 <= self.bytes@.len() {
                assert forall|i: int| 0 <= i < 57 implies #[trigger] bit(word >> s, i) == self.stream()[self.spec_at() + i] by {
                    lemma_shifted(word, s, i as u64);
                    assert((s + i) as u64 == add(s, i as u64));
                    assert(bit(word, s + i) == byte_bits(self.bytes@)[8 * (self.at / 8) + (s + i)]);
                    assert(8 * (self.at / 8) + (s + i) == self.at + i);
                }
            } else {
                assert(word >> s == 0) by (bit_vector)
                    requires
                        word == 0,
                ;
            }
        }
        word >> (self.at % 8)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).sound(),
            old(self).at + bits < 0x1000_0000,
        ensures
            final(self).sound(),
            final(self).stream() == old(self).stream(),
            final(self).spec_at() == old(self).spec_at() + bits,
    ))]
    fn skip(&mut self, bits: u32) {
        self.at += usize::try_from(bits).unwrap_or(0);
    }

    /// `width` bits (at most 32).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).sound(),
            width <= 32,
            old(self).spec_at() + width < 0x1000_0000,
        ensures
            final(self).sound(),
            final(self).stream() == old(self).stream(),
            final(self).spec_at() == old(self).spec_at() + width,
            readable(old(self).stream(), old(self).spec_at(), width as int) ==> low_bits(r as u64, width as nat)
                == old(self).stream().subrange(old(self).spec_at(), old(self).spec_at() + width),
            (r as u64) >> (width as u64) == 0,
    ))]
    pub(super) fn fixed(&mut self, width: u32) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = width as u64;
            assert(1u64 << n >= 1) by (bit_vector)
                requires
                    n <= 32,
            ;
        }
        let window = self.window();
        let value = window & ((1u64 << width) - 1);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.stream();
            let ghost at0 = self.spec_at();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = width as u64;
            assert(value >> n == 0 && value < 0x1_0000_0000) by (bit_vector)
                requires
                    n <= 32,
                    value == window & sub(1u64 << n, 1),
            ;
            assert forall|i: int| 0 <= i < width implies #[trigger] bit(value, i) == bit(window, i) by {
                let j = i as u64;
                assert((value >> j) & 1 == 1 <==> (window >> j) & 1 == 1) by (bit_vector)
                    requires
                        n <= 32,
                        j < n,
                        value == window & sub(1u64 << n, 1),
                ;
            }
        }
        self.skip(width);
        let r = u32::try_from(value).unwrap_or(0);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r as u64 == value);
            if readable(s0, at0, width as int) {
                assert(low_bits(r as u64, width as nat) =~= s0.subrange(at0, at0 + width));
            }
        }
        r
    }

    /// The next bit to read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_at(),
    ))]
    pub(super) const fn position(&self) -> usize {
        self.at
    }

    /// A Rice code with parameter `k`: the value whose code is at the current position, and the
    /// position after it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).sound(),
            k < 32,
            old(self).spec_at() + 64 < 0x1000_0000,
        ensures
            final(self).sound(),
            final(self).stream() == old(self).stream(),
            forall|v: u32| #[trigger] rice_at(old(self).stream(), old(self).spec_at(), v, k) ==> r == v
                && final(self).spec_at() == old(self).spec_at() + rice_bits(v, k).len(),
    ))]
    #[expect(
        clippy::inline_always,
        reason = "measured: as a call, decoding a segment paid a fifth of its instructions in calls"
    )]
    #[inline(always)]
    pub(super) fn rice(&mut self, k: u32) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.stream();
            let ghost at0 = self.spec_at();
        }
        // The usual code lies in one window: the ones, the zero and the remainder read at once.
        let window = self.window();
        let ones = window.trailing_ones();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|v: u32| #[trigger] rice_at(s0, at0, v, k) implies ones >= 57 && v >> k >= 57
                || ones == v >> k by {
                lemma_rice_window(window, v, k, 57, s0, at0);
            }
        }
        if ones + 1 + k <= 57 && ones < 32 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let kk = k as u64;
                assert(1u64 << kk >= 1) by (bit_vector)
                    requires
                        kk < 32,
                ;
            }
            let low = (window >> (ones + 1)) & ((1u64 << k) - 1);
            self.skip(ones + 1 + k);
            let r = ones << k | u32::try_from(low).unwrap_or(0);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|v: u32| #[trigger] rice_at(s0, at0, v, k) implies r == v && self.spec_at()
                    == at0 + rice_bits(v, k).len() by {
                    lemma_rice_low(window, ones, low, v, k, s0, at0);
                }
            }
            return r;
        }
        let mut q = 0u32;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant_except_break
                self.sound(),
                self.stream() == s0,
                self.spec_at() == at0 + q,
                0 <= at0,
                self.at + 64 < 0x1000_0000,
                k < 32,
                forall|v: u32| #[trigger] rice_at(s0, at0, v, k) ==> q <= (v >> k),
            ensures
                self.sound(),
                self.stream() == s0,
                self.spec_at() == at0 + q,
                self.at + 64 < 0x1000_0000,
                forall|v: u32| #[trigger] rice_at(s0, at0, v, k) ==> q == v >> k,
            decreases 0x1000_0000 - self.at,
        ))]
        loop {
            let window = self.window();
            let ones = window.trailing_ones().min(32);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::std_specs::bits::axiom_u64_trailing_ones;
                if self.at / 8 + 8 > self.bytes@.len() {
                    assert((window >> 0u64) & 1 == 0) by (bit_vector)
                        requires
                            window == 0,
                    ;
                }
                if ones > 0 {
                    assert(self.at / 8 + 8 <= self.bytes@.len());
                }
                assert forall|v: u32| #[trigger] rice_at(s0, at0, v, k) implies (if (v >> k) - q < 32 {
                    ones == (v >> k) - q
                } else {
                    ones == 32
                }) by {
                    assert(self.at / 8 + 8 <= self.bytes@.len());
                    lemma_rice_rest(window, v, k, q as int, s0, at0);
                }
            }
            q += ones;
            self.skip(ones);
            if ones < 32 {
                break;
            }
        }
        // The terminating zero.
        self.skip(1);
        let rest = self.fixed(k);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|v: u32| #[trigger] rice_at(s0, at0, v, k) implies (q << k) | rest == v
                && self.spec_at() == at0 + rice_bits(v, k).len() by {
                assert(readable(s0, at0 + q + 1, k as int));
                lemma_rice_tail(rest, v, k, s0, at0);
            }
        }
        q << k | rest
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Rice codes round-trip between fixed fields, long quotients included (runs of ones past a
    /// 32-bit window), and `rice_len` tells the bits each takes.
    #[test]
    fn rice_codes_round_trip_with_long_quotients() {
        let cases: Vec<(u32, u32)> = [0, 1, 2, 30, 31, 32, 33, 63, 64, 65, 100, 1000]
            .into_iter()
            .flat_map(|q| [0u32, 1, 5].map(|k| ((q << k) | ((1 << k) - 1), k)))
            .collect();
        let mut out = Writer::with_capacity(64);
        for &(value, k) in &cases {
            out.fixed(0b101, 3);
            out.rice(value, k);
        }
        let mut bytes = out.into_bytes();
        bytes.extend([0; PADDING]);
        let mut reader = Reader::new(&bytes);
        for &(value, k) in &cases {
            assert_eq!(reader.fixed(3), 0b101);
            let start = reader.position();
            assert_eq!(reader.rice(k), value, "rice({value}, {k})");
            assert_eq!(
                reader.position() - start,
                rice_len(value, k),
                "length of rice({value}, {k})"
            );
        }
    }
}
