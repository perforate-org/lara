//! Segments: runs of sorted postings coded together, and the table entries that describe them.

use super::{ENTRY_BYTES, Read};
use crate::bucket::target_index::Change;
use crate::bucket::target_index::Posting;
use crate::bucket::target_index::bits::{PADDING, Reader, Writer, rice_len};
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::bits::{
    byte_bits, lemma_low_bits_equal, low_bits, readable, rice_at, rice_bits,
};
use crate::bucket::target_index::counted::at_or_below;
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::counted::{
    all_before, before, lemma_before_step, lemma_before_stop, lemma_units_step, picks, sorted,
    units,
};
use crate::store::corrupt::corrupt;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use model::{
    bare, codable, code_of, gap_of, lemma_code_prefix, lemma_parts, lemma_unzigzag, starts, zigzag,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod model;
mod patch;

pub(super) use patch::{Lowered, Patched, lower, lower_one, raise, raise_each};

/// Postings a segment is cut to when it is rebuilt. Against 16, the index takes 16 % fewer pages
/// for distinct targets and 8 % fewer for random ones, for a removal from the leaf's side 7 %
/// dearer; 32 saved 17 % more space but made pairing and deleting a satellite 16-23 % dearer.
const SEGMENT_TARGET: usize = 24;
/// Postings a segment may grow to before it is cut.
const SEGMENT_MAX: usize = 2 * SEGMENT_TARGET;
const MAX_K: u32 = 24;
/// The longest code a segment may have: one that fits a leaf alone, with a length in bits that
/// its entry's field holds (`PACKED`).
const MAX_CODE_BITS: usize = {
    let leaf = (super::CAPACITY - super::HEAD_BYTES - ENTRY_BYTES) * 8;
    let field = (1 << 15) - 1;
    if leaf < field { leaf } else { field }
};
/// Bytes of code up to which a walk reads a segment onto the stack.
const STACK_CODE: usize = 248;

/// A coded segment. Verus cannot take a derived `Clone` of its bytes, which only tests use.
#[derive(Debug, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Coded {
    /// The first posting's key.
    pub(super) first: (u32, u32),
    pub(super) total: u32,
    pub(super) k: u32,
    pub(super) w: u32,
    /// Bits of each count: a count changes in place while it fits. None when every count is
    /// one.
    pub(super) c: u32,
    pub(super) head: Head,
    pub(super) n: usize,
    /// The length of the code in bits.
    pub(super) bits: usize,
    pub(super) bytes: Vec<u8>,
}

/// The first posting's count in a segment without count bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum Head {
    /// As the count bits say: one when there are none.
    Counted,
    /// Zero: it stays as the others' block base until the segment is rewritten.
    Zero,
}

/// Bits a count field takes for counts up to `max`.
fn count_bits(max: u32) -> u32 {
    bits_of(max).max(1)
}

/// Bits that hold `value`: none for zero.
const fn bits_of(value: u32) -> u32 {
    32 - value.leading_zeros()
}

/// A block as a segment codes it: its offset from the segment's first block, zigzagged so that a
/// small offset either way is a small number. Blocks of targets inserted about together are near
/// each other, so these take a few bits where the blocks themselves take many.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        zigzag(block, base) < 0x1_0000_0000,
    ensures
        r as int == zigzag(block, base),
))]
fn block_code(block: u32, base: u32) -> u32 {
    let offset = i64::from(block) - i64::from(base);
    let zigzag = if offset >= 0 {
        2 * offset
    } else {
        -2 * offset - 1
    };
    match u32::try_from(zigzag) {
        Ok(code) => code,
        Err(_) => corrupt("an index block offset"),
    }
}

/// The block that `code` stands for in a segment whose first block is `base`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        exists|b: u32| zigzag(b, base) == code,
    ensures
        forall|b: u32| zigzag(b, base) == code ==> r == b,
))]
fn block_of(code: u32, base: u32) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        let b = choose|b: u32| zigzag(b, base) == code;
        lemma_unzigzag(b, base);
    }
    let half = i64::from(code >> 1);
    let offset = if code & 1 == 0 { half } else { -half - 1 };
    #[cfg(verus_keep_ghost)]
    proof! {
        let b = choose|b: u32| zigzag(b, base) == code;
        assert(code & 1 == code % 2) by (bit_vector);
        assert(code >> 1 == code / 2) by (bit_vector);
        assert forall|x: u32| zigzag(x, base) == code implies x == b by {
            lemma_unzigzag(x, base);
        }
    }
    match u32::try_from(i64::from(base) + offset) {
        Ok(block) => block,
        Err(_) => corrupt("an index block"),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Coded {
    /// Codes sorted postings (at most [`SEGMENT_MAX`]): each target gap after the first in
    /// Rice(`k`), each count in `c` bits, each block's code ([`block_code`]) in `w` bits.
    #[cfg_attr(verus_keep_ghost, verus_verify(external))]
    fn encode(postings: &[Posting]) -> Self {
        let base = postings.first().map_or(0, |p| p.block);
        let widest = postings.iter().map(|p| block_code(p.block, base)).max();
        let w = bits_of(widest.unwrap_or(0));
        let k = best_k(postings);
        // Counts of one, the usual case, take no bits.
        let c = match postings.iter().map(|p| p.count).max().unwrap_or(1) {
            0 | 1 => 0,
            most => bits_of(most),
        };
        Self::code(postings, (k, w, c))
    }

    /// Codes sorted postings with the parameters given; each count and block must fit its width.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            1 <= postings.len() <= 0x1_0000,
            params.0 < 32,
            params.1 <= 32,
            params.2 <= 32,
            forall|i: int| 0 < i < postings.len() ==> postings[i - 1].target <= #[trigger] postings[i].target,
            forall|i: int| 0 <= i < postings.len() ==> zigzag(#[trigger] postings[i].block, postings[0].block) < 0x1_0000_0000,
            code_of(postings@, postings.len() as nat, params.0, params.1, params.2).len() + 64 <= usize::MAX / 2,
        ensures
            r.bits == code_of(postings@, postings.len() as nat, params.0, params.1, params.2).len(),
            byte_bits(r.bytes@).len() >= r.bits,
            byte_bits(r.bytes@).take(r.bits as int) == code_of(postings@, postings.len() as nat, params.0, params.1, params.2),
            r.bytes@.len() * 8 < r.bits + 8,
            r.first == (postings[0].target, postings[0].block),
            r.k == params.0 && r.w == params.1 && r.c == params.2 && r.head == Head::Counted && r.n == postings.len(),
    ))]
    #[inline]
    fn code(postings: &[Posting], params: (u32, u32, u32)) -> Self {
        let (k, w, c) = params;
        let Some(head) = postings.first() else {
            corrupt("an empty index segment")
        };
        let first = (head.target, head.block);
        let mut out = Writer::with_capacity(postings.len() * 4);
        let mut previous = first.0;
        let mut done = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                done <= postings.len(),
                1 <= postings.len() <= 0x1_0000,
                k < 32,
                w <= 32,
                c <= 32,
                first == (postings[0].target, postings[0].block),
                forall|j: int| 0 < j < postings.len() ==> postings[j - 1].target <= #[trigger] postings[j].target,
                forall|j: int| 0 <= j < postings.len() ==> zigzag(#[trigger] postings[j].block, postings[0].block) < 0x1_0000_0000,
                code_of(postings@, postings.len() as nat, k, w, c).len() + 64 <= usize::MAX / 2,
                out.sound(),
                out.written() == code_of(postings@, done as nat, k, w, c),
                done > 0 ==> previous == postings[done - 1].target,
            decreases
                postings.len() - done,
        ))]
        while done < postings.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_code_prefix(postings@, (done + 1) as nat, postings.len() as nat, k, w, c);
            }
            #[expect(
                clippy::indexing_slicing,
                reason = "Verus proves the index within the postings"
            )]
            let p = postings[done];
            if done > 0 {
                out.rice(p.target - previous, k);
            }
            previous = p.target;
            out.fixed(p.count, c);
            out.fixed(block_code(p.block, first.1), w);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(out.written() =~= code_of(postings@, (done + 1) as nat, k, w, c));
            }
            done += 1;
        }
        Self {
            first,
            total: total_of(postings),
            k,
            w,
            c,
            head: Head::Counted,
            n: postings.len(),
            bits: out.bits(),
            bytes: out.into_bytes(),
        }
    }
}

/// The total count of `postings`. Not proved: the code's proofs do not need it.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
fn total_of(postings: &[Posting]) -> u32 {
    postings.iter().map(|p| p.count).sum()
}

/// The Rice parameter for the target gaps of sorted `postings`: near log2 of their mean, the best
/// of it and its neighbours.
fn best_k(postings: &[Posting]) -> u32 {
    let gaps = || {
        postings.windows(2).map(|pair| match pair {
            [a, b] => b.target - a.target,
            _ => 0,
        })
    };
    let bits = |k: u32| -> usize { gaps().map(|g| rice_len(g, k)).sum() };
    let span = match (postings.first(), postings.last()) {
        (Some(a), Some(b)) => u64::from(b.target - a.target),
        _ => 0,
    };
    let mean = span / u64::try_from(postings.len().saturating_sub(1).max(1)).unwrap_or(1);
    // Gaps past 2^MAX_K on average take MAX_K: the range must not start above its end, which
    // would leave k at zero and code each gap in as many bits as it is large.
    let guess = mean.max(1).ilog2().min(MAX_K);
    (guess.saturating_sub(1)..=(guess + 1).min(MAX_K))
        .min_by_key(|&k| bits(k))
        .unwrap_or(0)
}

/// A segment's table entry: its first posting's key, its total count, its slot, the length of
/// its code in bits, and its coding parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Entry {
    pub(super) first: (u32, u32),
    pub(super) total: u32,
    pub(super) offset: usize,
    pub(super) cap: usize,
    bits: usize,
    k: u32,
    w: u32,
    c: u32,
    head: Head,
    n: usize,
}

/// Bit widths of the packed fields after an entry's total: offset and capacity (12 bits each, as
/// a leaf is at most 4096 bytes), the code's length in bits (15), `k` (5), `w` (6), the count
/// width (6), `n` (7), and whether the first posting is at zero without count bits (1).
const PACKED: [u32; 8] = [12, 12, 15, 5, 6, 6, 7, 1];

impl Entry {
    /// The segment this entry describes, with the code read from its slot.
    pub(super) fn kept(&self, read: Read<'_>) -> Coded {
        let mut bytes = alloc::vec![0u8; self.len()];
        read(self.offset, &mut bytes);
        self.coded(bytes)
    }

    /// The segment this entry describes, with its code `bytes`.
    fn coded(&self, bytes: Vec<u8>) -> Coded {
        Coded {
            first: self.first,
            total: self.total,
            k: self.k,
            w: self.w,
            c: self.c,
            head: self.head,
            n: self.n,
            bits: self.bits,
            bytes,
        }
    }

    /// The entry of `c` placed in the slot `(offset, cap)`.
    pub(super) fn placed(c: &Coded, (offset, cap): (usize, usize)) -> Self {
        Self {
            first: c.first,
            total: c.total,
            offset,
            cap,
            bits: c.bits,
            k: c.k,
            w: c.w,
            c: c.c,
            head: c.head,
            n: c.n,
        }
    }

    pub(super) const fn slot(&self) -> (usize, usize) {
        (self.offset, self.cap)
    }

    pub(super) fn to_bytes(self) -> [u8; ENTRY_BYTES] {
        let wide = |v: usize| u64::try_from(v).unwrap_or(u64::MAX);
        let fields = [
            wide(self.offset),
            wide(self.cap),
            wide(self.bits),
            u64::from(self.k),
            u64::from(self.w),
            u64::from(self.c),
            wide(self.n),
            u64::from(self.head == Head::Zero),
        ];
        let mut packed = 0u64;
        let mut shift = 0;
        for (value, width) in fields.into_iter().zip(PACKED) {
            if value >> width != 0 {
                corrupt("an index entry field out of range");
            }
            packed |= value << shift;
            shift += width;
        }
        let [t0, t1, t2, t3] = self.first.0.to_le_bytes();
        let [b0, b1, b2, b3] = self.first.1.to_le_bytes();
        let [c0, c1, c2, c3] = self.total.to_le_bytes();
        let [p0, p1, p2, p3, p4, p5, p6, p7] = packed.to_le_bytes();
        [
            t0, t1, t2, t3, b0, b1, b2, b3, c0, c1, c2, c3, p0, p1, p2, p3, p4, p5, p6, p7,
        ]
    }

    pub(super) fn from_bytes(bytes: [u8; ENTRY_BYTES]) -> Self {
        let [
            t0,
            t1,
            t2,
            t3,
            b0,
            b1,
            b2,
            b3,
            c0,
            c1,
            c2,
            c3,
            p0,
            p1,
            p2,
            p3,
            p4,
            p5,
            p6,
            p7,
        ] = bytes;
        let mut packed = u64::from_le_bytes([p0, p1, p2, p3, p4, p5, p6, p7]);
        let mut field = |width: u32| {
            let value = packed & ((1 << width) - 1);
            packed >>= width;
            value
        };
        let [offset, cap, bits, k, w, c, n, zero] = PACKED.map(&mut field);
        let narrow = |v: u64| usize::try_from(v).unwrap_or(usize::MAX);
        let small = |v: u64| u32::try_from(v).unwrap_or(u32::MAX);
        Self {
            first: (
                u32::from_le_bytes([t0, t1, t2, t3]),
                u32::from_le_bytes([b0, b1, b2, b3]),
            ),
            total: u32::from_le_bytes([c0, c1, c2, c3]),
            offset: narrow(offset),
            cap: narrow(cap),
            bits: narrow(bits),
            k: small(k),
            w: small(w),
            c: small(c),
            head: if zero == 1 { Head::Zero } else { Head::Counted },
            n: narrow(n),
        }
    }

    /// Bytes of the code.
    const fn len(&self) -> usize {
        self.bits.div_ceil(8)
    }

    /// The slot's code, followed by zeros that let a reader load whole words.
    fn padded(&self, read: Read<'_>) -> Vec<u8> {
        let mut slot = alloc::vec![0u8; self.len() + PADDING];
        if let Some(code) = slot.get_mut(..self.len()) {
            read(self.offset, code);
        }
        slot
    }

    /// Calls `f` with each posting of `code` (from [`Self::padded`]) in order and the bit its
    /// count starts at, until it returns true.
    #[inline]
    fn scan(&self, code: &[u8], mut f: impl FnMut(Posting, usize) -> bool) {
        let mut reader = Reader::new(code);
        let mut postings = Scan::new(self);
        while postings.left() {
            let (p, at) = postings.next(&mut reader);
            if f(p, at) {
                return;
            }
        }
    }

    /// The count of posting `i`, whose count bits read `bits`.
    #[inline]
    const fn count(&self, i: usize, bits: u32) -> u32 {
        count_read(self.c, self.head, i, bits)
    }

    /// Reads the segment's code onto `stack`, zero-padded, when it is short; whether it was.
    #[inline]
    fn onto_stack(&self, read: Read<'_>, stack: &mut [u8; STACK_CODE + PADDING]) -> bool {
        match stack
            .get_mut(..self.len())
            .filter(|_| self.len() <= STACK_CODE)
        {
            Some(code) => {
                read(self.offset, code);
                true
            }
            None => false,
        }
    }

    /// Calls `g` with the segment's code, followed by zeros that let a reader load whole words.
    #[inline]
    fn with_code<R>(&self, read: Read<'_>, g: impl FnOnce(&[u8]) -> R) -> R {
        // A segment's code is short: read onto the stack unless it is long.
        let mut stack = [0u8; STACK_CODE + PADDING];
        if self.onto_stack(read, &mut stack) {
            g(&stack)
        } else {
            g(&self.padded(read))
        }
    }

    /// Calls `f` with the segment's postings in order, until it returns true. Not through
    /// [`Self::with_code`]: walks through its closure paid 2-3 % more on index reads.
    #[inline]
    pub(super) fn walk(&self, read: Read<'_>, mut f: impl FnMut(Posting) -> bool) {
        let mut stack = [0u8; STACK_CODE + PADDING];
        if self.onto_stack(read, &mut stack) {
            self.scan(&stack, |p, _| f(p));
        } else {
            self.scan(&self.padded(read), |p, _| f(p));
        }
    }

    /// The units of count before `key` in the segment.
    #[inline]
    pub(super) fn count_before(&self, read: Read<'_>, key: (u32, u32)) -> u32 {
        self.with_code(read, |code| {
            units_before(&mut Scan::new(self), &mut Reader::new(code), key)
        })
    }

    /// The posting holding unit `rank` of the segment's count and the unit within it, or the
    /// segment's units when `rank` is past them.
    #[inline]
    pub(super) fn select(&self, read: Read<'_>, rank: u32) -> Result<(Posting, u32), u32> {
        self.with_code(read, |code| {
            pick_unit(&mut Scan::new(self), &mut Reader::new(code), rank)
        })
    }

    /// Checks that the recorded length is where the last posting ends (test checks).
    #[cfg(test)]
    pub(super) fn check_length(&self, read: Read<'_>) {
        let fields = usize::try_from(self.c + self.w).unwrap();
        let mut end = 0;
        self.scan(&self.padded(read), |_, at| {
            end = at + fields;
            false
        });
        assert_eq!(end, self.bits, "a segment's length in bits");
    }

    /// The segment's postings, read from its slot.
    #[inline]
    pub(super) fn decode(&self, read: Read<'_>) -> Vec<Posting> {
        let mut out = Vec::with_capacity(self.n + 1);
        self.walk(read, |p| {
            out.push(p);
            false
        });
        out
    }
}

/// The count of a segment's posting `i` whose count bits (`c` of them) read `bits`: without
/// count bits, one, or zero for a first posting marked so.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        c == 0 ==> r == bare(head, i as int),
        c != 0 ==> r == bits,
))]
#[inline]
const fn count_read(c: u32, head: Head, i: usize, bits: u32) -> u32 {
    if c != 0 {
        bits
    } else if i == 0 && matches!(head, Head::Zero) {
        0
    } else {
        1
    }
}

/// Reads a segment's postings in order, each with the bit its count starts at.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Scan {
    /// The last target read: the first posting's before any.
    target: u32,
    base: u32,
    /// Postings read.
    i: usize,
    n: usize,
    k: u32,
    w: u32,
    c: u32,
    head: Head,
}

#[cfg(verus_keep_ghost)]
verus! {

/// `s` begins with the code of `ps` as `e` describes it, followed by eight bytes.
spec fn holds(e: Entry, s: Seq<bool>, ps: Seq<Posting>) -> bool {
    &&& codable(ps, e.k, e.w, e.c, e.head)
    &&& ps.len() == e.n
    &&& e.first == (ps[0].target, ps[0].block)
    &&& sorted(ps)
    &&& units(ps) <= u32::MAX
    &&& s.len() < 0x80_0000
    &&& starts(s, ps, e.n as nat, e.k, e.w, e.c)
}

impl Scan {
    /// The scan has read the first `i` postings of `ps` from `s`, which begins with a code of
    /// all of them.
    spec fn on_track(&self, s: Seq<bool>, ps: Seq<Posting>) -> bool {
        &&& codable(ps, self.k, self.w, self.c, self.head)
        &&& ps.len() == self.n
        &&& self.i <= self.n
        &&& self.base == ps[0].block
        &&& self.target == ps[if self.i == 0 { 0 } else { self.i - 1 }].target
        &&& s.len() < 0x80_0000
        &&& starts(s, ps, self.n as nat, self.k, self.w, self.c)
    }

    /// As [`Self::on_track`], with `reader` at the next posting.
    spec fn reads(&self, reader: Reader<'_>, ps: Seq<Posting>) -> bool {
        &&& self.on_track(reader.stream(), ps)
        &&& reader.sound()
        &&& reader.spec_at() == code_of(ps, self.i as nat, self.k, self.w, self.c).len()
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Scan {
    /// A scan of the segment `e` describes, from its first posting: on track for any code that
    /// holds it, read from the start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.i == 0,
            forall|s: Seq<bool>, ps: Seq<Posting>| #[trigger] holds(*e, s, ps) ==> r.on_track(s, ps),
    ))]
    #[inline]
    const fn new(e: &Entry) -> Self {
        Self {
            target: e.first.0,
            base: e.first.1,
            i: 0,
            n: e.n,
            k: e.k,
            w: e.w,
            c: e.c,
            head: e.head,
        }
    }

    /// Whether postings are left to read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self.i < self.n),
    ))]
    #[inline]
    const fn left(&self) -> bool {
        self.i < self.n
    }

    /// The next posting and the bit its count starts at, while [`Self::left`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            exists|ps: Seq<Posting>| old(self).reads(*old(reader), ps),
            old(self).i < old(self).n,
        ensures
            final(self).i == old(self).i + 1,
            final(self).n == old(self).n,
            forall|ps: Seq<Posting>| #[trigger] old(self).reads(*old(reader), ps) ==> final(self).reads(*final(reader), ps)
                && r == (ps[old(self).i as int], (code_of(ps, final(self).i as nat, old(self).k, old(self).w, old(self).c).len()
                    - old(self).c - old(self).w) as usize),
    ))]
    #[expect(
        clippy::inline_always,
        reason = "measured: as a call, reading a hub's parallel edges paid 3 % more"
    )]
    #[inline(always)]
    fn next(&mut self, reader: &mut Reader<'_>) -> (Posting, usize) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ps0 = choose|ps: Seq<Posting>| self.reads(*reader, ps);
            let ghost r0 = *reader;
            let ghost before = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|ps: Seq<Posting>| #[trigger] before.reads(r0, ps) implies ({
                let at = code_of(ps, before.i as nat, before.k, before.w, before.c).len() as int;
                let g = gap_of(ps, before.i as int, before.k).len() as int;
                let p = ps[before.i as int];
                &&& before.i > 0 ==> rice_at(r0.stream(), at, (p.target - ps[before.i - 1].target) as u32, before.k)
                &&& readable(r0.stream(), at + g, before.c as int)
                &&& r0.stream().subrange(at + g, at + g + before.c) == low_bits(p.count as u64, before.c as nat)
                &&& readable(r0.stream(), at + g + before.c, before.w as int)
                &&& r0.stream().subrange(at + g + before.c, at + g + before.c + before.w)
                    == low_bits(zigzag(p.block, ps[0].block) as u64, before.w as nat)
                &&& at + g + before.c + before.w == code_of(ps, (before.i + 1) as nat, before.k, before.w, before.c).len()
                &&& at + g + before.c + before.w + 64 <= r0.stream().len()
            }) by {
                lemma_parts(r0.stream(), ps, before.i as nat, before.n as nat, before.k, before.w, before.c);
                lemma_code_prefix(ps, (before.i + 1) as nat, before.n as nat, before.k, before.w, before.c);
            }
        }
        if self.i > 0 {
            self.target += reader.rice(self.k);
        }
        let at = reader.position();
        // Counts of one, the usual case, have no bits to read.
        let bits = if self.c == 0 { 0 } else { reader.fixed(self.c) };
        let count = count_read(self.c, self.head, self.i, bits);
        let code = reader.fixed(self.w);
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = ps0[before.i as int];
            lemma_low_bits_equal(code as u64, zigzag(p.block, ps0[0].block) as u64, self.w as nat);
        }
        let block = block_of(code, self.base);
        self.i += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|ps: Seq<Posting>| #[trigger] before.reads(r0, ps) implies self.reads(*reader, ps) && ps[before.i as int]
                == (Posting { target: self.target, block, count }) by {
                let p = ps[before.i as int];
                if before.c != 0 {
                    lemma_low_bits_equal(bits as u64, p.count as u64, before.c as nat);
                }
                lemma_low_bits_equal(code as u64, zigzag(p.block, ps[0].block) as u64, before.w as nat);
            }
        }
        (
            Posting {
                target: self.target,
                block,
                count,
            },
            at,
        )
    }
}

/// The units of count before `k` in a segment, scanned from its start.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        exists|ps: Seq<Posting>| old(scan).reads(*old(reader), ps),
        forall|ps: Seq<Posting>| #[trigger] old(scan).reads(*old(reader), ps) ==> sorted(ps) && units(ps) <= u32::MAX,
        old(scan).i == 0,
    ensures
        forall|ps: Seq<Posting>| #[trigger] old(scan).reads(*old(reader), ps) ==> r == before(ps, k),
))]
#[inline]
fn units_before(scan: &mut Scan, reader: &mut Reader<'_>, k: (u32, u32)) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *scan;
        let ghost r0 = *reader;
    }
    let mut within = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s0 == *old(scan),
            r0 == *old(reader),
            exists|ps: Seq<Posting>| s0.reads(r0, ps),
            forall|ps: Seq<Posting>| #[trigger] s0.reads(r0, ps) ==> sorted(ps) && units(ps) <= u32::MAX,
            scan.n == s0.n,
            forall|ps: Seq<Posting>| #[trigger] s0.reads(r0, ps) ==> scan.reads(*reader, ps)
                && within == before(ps.take(scan.i as int), k) && all_before(ps.take(scan.i as int), k),
        decreases
            scan.n - scan.i,
    ))]
    while scan.left() {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *scan;
            let ghost r1 = *reader;
        }
        let (p, _) = scan.next(reader);
        if at_or_below(k, (p.target, p.block)) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|ps: Seq<Posting>| #[trigger] s0.reads(r0, ps) implies within == before(ps, k) by {
                    assert(s1.reads(r1, ps));
                    lemma_before_stop(ps, s1.i as int, k);
                }
            }
            return within;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|ps: Seq<Posting>| #[trigger] s0.reads(r0, ps) implies within + p.count <= u32::MAX
                && within + p.count == before(ps.take(scan.i as int), k) && all_before(ps.take(scan.i as int), k) by {
                assert(s1.reads(r1, ps));
                lemma_before_step(ps, s1.i as int, k);
            }
        }
        within += p.count;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|ps: Seq<Posting>| #[trigger] s0.reads(r0, ps) implies within == before(ps, k) by {
            assert(ps.take(scan.i as int) =~= ps);
        }
    }
    within
}

/// The posting of a segment holding unit `rank` of its count, and the unit within it; `None` past
/// its count, with the units it has.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        exists|ps: Seq<Posting>| old(scan).reads(*old(reader), ps),
        old(scan).i == 0,
    ensures
        forall|ps: Seq<Posting>| #[trigger] old(scan).reads(*old(reader), ps) ==> match r {
            Ok((p, within)) => picks(ps, rank as nat, p, within as nat),
            Err(all) => all == units(ps) && units(ps) <= rank,
        },
))]
#[inline]
fn pick_unit(scan: &mut Scan, reader: &mut Reader<'_>, rank: u32) -> Result<(Posting, u32), u32> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *scan;
        let ghost r0 = *reader;
    }
    let mut left = rank;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s0 == *old(scan),
            r0 == *old(reader),
            exists|ps: Seq<Posting>| s0.reads(r0, ps),
            scan.n == s0.n,
            forall|ps: Seq<Posting>| #[trigger] s0.reads(r0, ps) ==> scan.reads(*reader, ps)
                && units(ps.take(scan.i as int)) + left == rank,
        decreases
            scan.n - scan.i,
    ))]
    while scan.left() {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *scan;
            let ghost r1 = *reader;
        }
        let (p, _) = scan.next(reader);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|ps: Seq<Posting>| #[trigger] s0.reads(r0, ps) implies ps[s1.i as int] == p
                && units(ps.take(s1.i + 1)) == units(ps.take(s1.i as int)) + p.count by {
                assert(s1.reads(r1, ps));
                lemma_units_step(ps, s1.i as int);
            }
        }
        if left < p.count {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|ps: Seq<Posting>| #[trigger] s0.reads(r0, ps) implies picks(ps, rank as nat, p, left as nat) by {
                    assert(s1.reads(r1, ps));
                    assert(ps[s1.i as int] == p);
                    assert(units(ps.take(s1.i as int)) + left == rank);
                }
            }
            return Ok((p, left));
        }
        left -= p.count;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|ps: Seq<Posting>| #[trigger] s0.reads(r0, ps) implies rank - left == units(ps) by {
            assert(ps.take(scan.i as int) =~= ps);
        }
    }
    Err(rank - left)
}

/// Segments of [`SEGMENT_TARGET`] postings for `postings`, unless they fit one segment.
pub(super) fn rebuild(postings: &[Posting]) -> Vec<Coded> {
    let per = if postings.len() <= SEGMENT_MAX {
        SEGMENT_MAX
    } else {
        SEGMENT_TARGET
    };
    postings.chunks(per).map(Coded::encode).collect()
}

/// Postings with changes applied; a count that reaches zero drops.
pub(super) fn merge(postings: &[Posting], changes: &[Change]) -> Vec<Posting> {
    let mut out = Vec::with_capacity(postings.len() + changes.len());
    let mut changes = changes.iter().peekable();
    let mut push = |key: (u32, u32), count: i64| {
        let count = u32::try_from(count).unwrap_or_else(|_| corrupt("an index count below zero"));
        if count > 0 {
            out.push(Posting {
                target: key.0,
                block: key.1,
                count,
            });
        }
    };
    for p in postings {
        while let Some(c) = changes.next_if(|c| c.key < p.key()) {
            push(c.key, c.delta);
        }
        let delta = changes.next_if(|c| c.key == p.key()).map_or(0, |c| c.delta);
        push(p.key(), i64::from(p.count) + delta);
    }
    for c in changes {
        push(c.key, c.delta);
    }
    out
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;
    use crate::bucket::target_index::BLOCK;

    /// A block's code gives the block back, for any two blocks a bucket's positions can name.
    #[kani::proof]
    fn block_codes_round_trip() {
        let (block, base): (u32, u32) = (kani::any(), kani::any());
        kani::assume(block <= u32::MAX / BLOCK && base <= u32::MAX / BLOCK);
        assert_eq!(block_of(block_code(block, base), base), block);
    }
}
