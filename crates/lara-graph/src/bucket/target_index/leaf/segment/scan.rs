//! Reading a segment's code back: its postings in order, the units before a key and the posting
//! holding a unit, each proved against the code's model.

#[cfg(verus_keep_ghost)]
use super::model::{
    bare, codable, code_of, gap_of, lemma_code_prefix, lemma_parts, starts, zigzag,
};
use super::{Head, block_of};
use crate::bucket::target_index::Posting;
use crate::bucket::target_index::bits::Reader;
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::bits::{lemma_low_bits_equal, low_bits, readable, rice_at};
use crate::bucket::target_index::counted::at_or_below;
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::counted::{
    all_before, before, lemma_before_step, lemma_before_stop, lemma_units_step, picks, sorted,
    units,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The count of a segment's posting `i` whose count bits (`c` of them) read `bits`: without
/// count bits, one, or zero for a first posting marked so.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        c == 0 ==> r == bare(head, i as int),
        c != 0 ==> r == bits,
))]
#[inline]
pub(super) const fn count_read(c: u32, head: Head, i: usize, bits: u32) -> u32 {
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
pub(super) struct Scan {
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

/// `s` begins with the code of `ps` as a segment's entry describes it (its first key, posting
/// count, `(k, w, c)` and head), followed by eight bytes.
pub(super) open spec fn holds(
    first: (u32, u32),
    n: usize,
    params: (u32, u32, u32),
    head: Head,
    s: Seq<bool>,
    ps: Seq<Posting>,
) -> bool {
    &&& codable(ps, params.0, params.1, params.2, head)
    &&& ps.len() == n
    &&& first == (ps[0].target, ps[0].block)
    &&& sorted(ps)
    &&& units(ps) <= u32::MAX
    &&& s.len() < 0x80_0000
    &&& starts(s, ps, n as nat, params.0, params.1, params.2)
}

impl Scan {
    /// The scan has read the first `i` postings of `ps` from `s`, which begins with a code of
    /// all of them.
    pub(super) closed spec fn on_track(&self, s: Seq<bool>, ps: Seq<Posting>) -> bool {
        &&& codable(ps, self.k, self.w, self.c, self.head)
        &&& ps.len() == self.n
        &&& self.i <= self.n
        &&& self.base == ps[0].block
        &&& self.target == ps[if self.i == 0 { 0 } else { self.i - 1 }].target
        &&& s.len() < 0x80_0000
        &&& starts(s, ps, self.n as nat, self.k, self.w, self.c)
    }

    /// As [`Self::on_track`], with `reader` at the next posting.
    pub(super) closed spec fn reads(&self, reader: Reader<'_>, ps: Seq<Posting>) -> bool {
        &&& self.on_track(reader.stream(), ps)
        &&& reader.sound()
        &&& reader.spec_at() == code_of(ps, self.i as nat, self.k, self.w, self.c).len()
    }

    /// No posting has been read.
    pub(super) closed spec fn fresh(&self) -> bool {
        self.i == 0
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Scan {
    /// A scan of a segment from its first posting, given what its entry says: its first key,
    /// posting count, `(k, w, c)` and head. On track for any code that holds it, read from the
    /// start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.fresh(),
            forall|s: Seq<bool>, ps: Seq<Posting>| #[trigger] holds(first, n, params, head, s, ps) ==> r.on_track(s, ps),
    ))]
    #[inline]
    pub(super) const fn new(
        first: (u32, u32),
        n: usize,
        params: (u32, u32, u32),
        head: Head,
    ) -> Self {
        let (k, w, c) = params;
        Self {
            target: first.0,
            base: first.1,
            i: 0,
            n,
            k,
            w,
            c,
            head,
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
        old(scan).fresh(),
    ensures
        forall|ps: Seq<Posting>| #[trigger] old(scan).reads(*old(reader), ps) ==> r == before(ps, k),
))]
#[inline]
pub(super) fn units_before(scan: &mut Scan, reader: &mut Reader<'_>, k: (u32, u32)) -> u32 {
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
        old(scan).fresh(),
    ensures
        forall|ps: Seq<Posting>| #[trigger] old(scan).reads(*old(reader), ps) ==> match r {
            Ok((p, within)) => picks(ps, rank as nat, p, within as nat),
            Err(all) => all == units(ps) && units(ps) <= rank,
        },
))]
#[inline]
pub(super) fn pick_unit(
    scan: &mut Scan,
    reader: &mut Reader<'_>,
    rank: u32,
) -> Result<(Posting, u32), u32> {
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

/// Calls `f` with each posting of `code` in order and the bit its count starts at, until it
/// returns true.
#[inline]
pub(super) fn each(mut scan: Scan, code: &[u8], mut f: impl FnMut(Posting, usize) -> bool) {
    let mut reader = Reader::new(code);
    while scan.left() {
        let (p, at) = scan.next(&mut reader);
        if f(p, at) {
            return;
        }
    }
}
