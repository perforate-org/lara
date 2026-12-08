//! A segment's code as the proofs see it: the bits each posting takes, and what a run of
//! postings must satisfy to be coded and read back. Nothing here runs.

#[cfg(verus_keep_ghost)]
use super::Head;
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::Posting;
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::bits::{low_bits, readable, rice_at, rice_bits};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// A block's offset from the segment's first block, zigzagged: `2 * offset` at or above it,
/// `-2 * offset - 1` below.
pub(in crate::bucket::target_index::leaf) open spec fn zigzag(block: u32, base: u32) -> int {
    let offset = block - base;
    if offset >= 0 {
        2 * offset
    } else {
        -2 * offset - 1
    }
}

/// A posting's count and block code: `c` and `w` bits.
pub(in crate::bucket::target_index::leaf) open spec fn fields(p: Posting, base: u32, c: u32, w: u32) -> Seq<bool> {
    low_bits(p.count as u64, c as nat) + low_bits(zigzag(p.block, base) as u64, w as nat)
}

/// Posting `i`'s target gap in `ps`: from the target before it, in Rice(`k`); none for the
/// first.
pub(in crate::bucket::target_index::leaf) open spec fn gap_of(ps: Seq<Posting>, i: int, k: u32) -> Seq<bool> {
    if i > 0 {
        rice_bits((ps[i].target - ps[i - 1].target) as u32, k)
    } else {
        Seq::empty()
    }
}

/// Posting `i`'s bits in `ps`: its gap, then its fields.
pub(in crate::bucket::target_index::leaf) open spec fn piece(ps: Seq<Posting>, i: int, k: u32, w: u32, c: u32) -> Seq<bool> {
    gap_of(ps, i, k) + fields(ps[i], ps[0].block, c, w)
}

/// The code of the first `j` postings of `ps`.
pub(in crate::bucket::target_index::leaf) open spec fn code_of(ps: Seq<Posting>, j: nat, k: u32, w: u32, c: u32) -> Seq<bool>
    decreases j,
{
    if j == 0 {
        Seq::empty()
    } else {
        code_of(ps, (j - 1) as nat, k, w, c) + piece(ps, j - 1, k, w, c)
    }
}

/// The count a segment's posting `i` reads without count bits: zero for a first posting marked
/// so, else one.
pub(in crate::bucket::target_index::leaf) open spec fn bare(head: Head, i: int) -> u32 {
    if i == 0 && head == Head::Zero {
        0
    } else {
        1
    }
}

/// `ps` can be coded with these parameters and read back: targets never fall, each count fits
/// `c` bits (or is what a posting without them reads), each block code fits `w` bits.
pub(in crate::bucket::target_index::leaf) open spec fn codable(ps: Seq<Posting>, k: u32, w: u32, c: u32, head: Head) -> bool {
    &&& 1 <= ps.len()
    &&& k < 32
    &&& w <= 32
    &&& c <= 32
    &&& forall|i: int| 0 < i < ps.len() ==> ps[i - 1].target <= #[trigger] ps[i].target
    &&& forall|i: int| 0 <= i < ps.len() ==> 0 <= zigzag(#[trigger] ps[i].block, ps[0].block)
        && (zigzag(ps[i].block, ps[0].block) as u64) >> (w as u64) == 0
        && zigzag(ps[i].block, ps[0].block) < 0x1_0000_0000
    &&& forall|i: int| 0 <= i < ps.len() ==> if c == 0 {
        #[trigger] ps[i].count == bare(head, i)
    } else {
        (ps[i].count as u64) >> (c as u64) == 0
    }
}

/// The code of the first `j` postings begins the code of the first `m`.
pub(in crate::bucket::target_index::leaf) proof fn lemma_code_prefix(ps: Seq<Posting>, j: nat, m: nat, k: u32, w: u32, c: u32)
    requires
        j <= m,
    ensures
        code_of(ps, j, k, w, c).len() <= code_of(ps, m, k, w, c).len(),
        code_of(ps, m, k, w, c).take(code_of(ps, j, k, w, c).len() as int) =~= code_of(ps, j, k, w, c),
    decreases m,
{
    if j < m {
        lemma_code_prefix(ps, j, (m - 1) as nat, k, w, c);
        let head = code_of(ps, (m - 1) as nat, k, w, c);
        assert((head + piece(ps, m - 1, k, w, c)).take(head.len() as int) =~= head);
        assert((head + piece(ps, m - 1, k, w, c)).take(code_of(ps, j, k, w, c).len() as int)
            =~= head.take(code_of(ps, j, k, w, c).len() as int));
    }
}

/// A zigzagged offset gives its block back.
pub(in crate::bucket::target_index::leaf) proof fn lemma_unzigzag(block: u32, base: u32)
    ensures
        zigzag(block, base) >= 0,
        zigzag(block, base) % 2 == 0 ==> base + zigzag(block, base) / 2 == block,
        zigzag(block, base) % 2 == 1 ==> base - zigzag(block, base) / 2 - 1 == block,
{
}

/// `s` begins with the code of the `n` postings of `ps`, and eight bytes follow it.
pub(in crate::bucket::target_index::leaf) open spec fn starts(s: Seq<bool>, ps: Seq<Posting>, n: nat, k: u32, w: u32, c: u32) -> bool {
    code_of(ps, n, k, w, c).len() + 64 <= s.len() && s.take(code_of(ps, n, k, w, c).len() as int)
        == code_of(ps, n, k, w, c)
}

/// Where posting `i`'s parts lie in a stream that begins with the code: its gap, its count and
/// its block code, each with eight bytes after it.
pub(in crate::bucket::target_index::leaf) proof fn lemma_parts(s: Seq<bool>, ps: Seq<Posting>, i: nat, n: nat, k: u32, w: u32, c: u32)
    requires
        i < n <= ps.len(),
        starts(s, ps, n, k, w, c),
    ensures
        ({
            let at = code_of(ps, i, k, w, c).len() as int;
            let g = gap_of(ps, i as int, k).len() as int;
            let p = ps[i as int];
            &&& i > 0 ==> rice_at(s, at, (p.target - ps[i - 1].target) as u32, k)
            &&& readable(s, at + g, c as int)
            &&& s.subrange(at + g, at + g + c) == low_bits(p.count as u64, c as nat)
            &&& readable(s, at + g + c, w as int)
            &&& s.subrange(at + g + c, at + g + c + w) == low_bits(zigzag(p.block, ps[0].block) as u64, w as nat)
            &&& at + g + c + w == code_of(ps, i + 1, k, w, c).len()
        }),
{
    lemma_code_prefix(ps, i + 1, n, k, w, c);
    let all = code_of(ps, n, k, w, c);
    let before = code_of(ps, i, k, w, c);
    let next = code_of(ps, i + 1, k, w, c);
    let at = before.len() as int;
    let gap = gap_of(ps, i as int, k);
    let p = ps[i as int];
    let count = low_bits(p.count as u64, c as nat);
    let block = low_bits(zigzag(p.block, ps[0].block) as u64, w as nat);
    let g = gap.len() as int;
    assert(next =~= before + (gap + (count + block)));
    assert(s.take(next.len() as int) =~= all.take(next.len() as int));
    assert(s.take(next.len() as int) == next);
    assert forall|j: int| 0 <= j < next.len() implies s[j] == #[trigger] next[j] by {
        assert(s.take(next.len() as int)[j] == s[j]);
    }
    let rest = count + block;
    assert forall|j: int| 0 <= j < g implies s[at + j] == #[trigger] gap[j] by {
        assert(next[at + j] == (gap + rest)[j]);
    }
    assert forall|j: int| 0 <= j < c implies s[at + g + j] == #[trigger] count[j] by {
        assert(next[at + g + j] == (gap + rest)[g + j]);
        assert(rest[j] == count[j]);
    }
    assert forall|j: int| 0 <= j < w implies s[at + g + c + j] == #[trigger] block[j] by {
        assert(next[at + g + c + j] == (gap + rest)[g + c + j]);
        assert(rest[c + j] == block[j]);
    }
    assert(s.subrange(at, at + g) =~= gap);
    assert(s.subrange(at + g, at + g + c) =~= count);
    assert(s.subrange(at + g + c, at + g + c + w) =~= block);
}

} // verus!
