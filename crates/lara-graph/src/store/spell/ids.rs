//! How wide a bucket's targets are kept.
//!
//! A bucket whose targets are all below 2^16 keeps them in two bytes each; one with a target past
//! that keeps them all in four. The width is the bucket's, named in its head: a target that needs
//! more rewrites that bucket alone.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): bytes in either width spell a sequence of targets, `Ids::all`,
//! and every proof about a bucket's edges is about that sequence. The lemmas here say what joining,
//! cutting and overwriting bytes does to it, for both widths at once.

#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, lemma_u32, placed, u16_bytes, u16_of, u32_bytes, u32_of, window};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The bytes each target of a bucket takes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Ids {
    /// Two: every target is below 2^16.
    Short,
    /// Four.
    Long,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Ids {
    /// Bytes of a target.
    pub(crate) open spec fn size(self) -> int {
        match self {
            Ids::Short => 2,
            Ids::Long => 4,
        }
    }

    /// Where target `k` starts: the bytes of the `k` before it.
    pub(crate) open spec fn off(self, k: int) -> int {
        match self {
            Ids::Short => 2 * k,
            Ids::Long => 4 * k,
        }
    }

    /// How many targets `len` bytes hold.
    pub(crate) open spec fn fit(self, len: int) -> int {
        match self {
            Ids::Short => len / 2,
            Ids::Long => len / 4,
        }
    }

    /// Whether targets this wide spell `target`.
    pub(crate) open spec fn holds(self, target: u32) -> bool {
        self is Long || target < 0x1_0000
    }

    /// Whether targets this wide spell each of `targets`.
    pub(crate) open spec fn holds_all(self, targets: Seq<u32>) -> bool {
        forall|k: int| 0 <= k < targets.len() ==> self.holds(#[trigger] targets[k])
    }

    /// The target `b` spells.
    pub(crate) open spec fn word(self, b: Seq<u8>) -> u32 {
        match self {
            Ids::Short => u16_of(b) as u32,
            Ids::Long => u32_of(b),
        }
    }

    /// The bytes of `target`.
    pub(crate) open spec fn spelled(self, target: u32) -> Seq<u8> {
        match self {
            Ids::Short => u16_bytes(target as u16),
            Ids::Long => u32_bytes(target),
        }
    }

    /// The targets `bytes` spell, in order.
    pub(crate) open spec fn all(self, bytes: Seq<u8>) -> Seq<u32> {
        Seq::new(self.fit(bytes.len() as int) as nat, |k: int| self.word(bytes.subrange(self.off(k), self.off(k) + self.size())))
    }

    /// The width [`Self::holding`] picks.
    pub(crate) open spec fn holding_spec(last: u32) -> Self {
        if last < 0x1_0000 { Ids::Short } else { Ids::Long }
    }

    /// The width [`Self::or`] picks.
    pub(crate) open spec fn or_spec(self, other: Self) -> Self {
        if self is Long { Ids::Long } else { other }
    }

    /// The width [`Self::of_few`] picks.
    pub(crate) open spec fn of_few_spec(self, count: int) -> Self {
        if count == 0 { Ids::Short } else { self }
    }

    /// Offsets are products.
    pub(crate) proof fn lemma_off(self, k: int)
        ensures
            self.off(k) == self.size() * k,
            self.off(k) == k * self.size(),
            self.off(k + 1) == self.off(k) + self.size(),
    {
        assert(2 * k == k * 2 && 4 * k == k * 4) by (nonlinear_arith);
    }

    /// A target's bytes spell it, when it is held; and any target spelled is held.
    pub(crate) proof fn lemma_spelled(self)
        ensures
            forall|t: u32| (#[trigger] self.spelled(t)).len() == self.size(),
            forall|t: u32| self.holds(t) ==> self.word(#[trigger] self.spelled(t)) == t,
            forall|b: Seq<u8>| self.holds(#[trigger] self.word(b)),
            forall|b: Seq<u8>| b.len() == self.size() ==> self.spelled(#[trigger] self.word(b)) == b,
    {
        lemma_u32();
        le::lemma_u16();
        assert forall|t: u32| self.holds(t) implies self.word(#[trigger] self.spelled(t)) == t by {
            if self is Short {
                assert(u16_bytes(t as u16).len() == 2);
                assert(u16_of(u16_bytes(t as u16)) == t as u16);
            } else {
                assert(u32_bytes(t).len() == 4);
            }
        }
        assert forall|b: Seq<u8>| b.len() == self.size() implies self.spelled(#[trigger] self.word(b)) == b by {
            if self is Short {
                assert(u16_bytes(u16_of(b)) == b);
                assert((u16_of(b) as u32) as u16 == u16_of(b));
            } else {
                assert(u32_bytes(u32_of(b)) == b);
            }
        }
    }

    /// Bytes spell targets that are held.
    pub(crate) proof fn lemma_held(self, bytes: Seq<u8>)
        ensures
            self.holds_all(self.all(bytes)),
    {
        self.lemma_spelled();
    }

    /// Bytes joined spell what each spells.
    pub(crate) proof fn lemma_joined(self, a: Seq<u8>, n: int, b: Seq<u8>)
        requires
            a.len() == self.off(n),
        ensures
            self.all(a + b) == self.all(a) + self.all(b),
            self.all(a).len() == n,
    {
        let (l, r) = (self.all(a + b), self.all(a) + self.all(b));
        assert forall|k: int| 0 <= k < l.len() implies l[k] == r[k] by {
            let word = (a + b).subrange(self.off(k), self.off(k) + self.size());
            if k < n {
                assert(word =~= a.subrange(self.off(k), self.off(k) + self.size()));
            } else {
                assert(word =~= b.subrange(self.off(k - n), self.off(k - n) + self.size()));
            }
        }
        assert(l =~= r);
    }

    /// The bytes of targets `from` to `to` spell those.
    pub(crate) proof fn lemma_part(self, bytes: Seq<u8>, from: int, to: int)
        requires
            0 <= from <= to,
            self.off(to) <= bytes.len(),
        ensures
            self.all(bytes.subrange(self.off(from), self.off(to))) == self.all(bytes).subrange(from, to),
    {
        let part = bytes.subrange(self.off(from), self.off(to));
        let (l, r) = (self.all(part), self.all(bytes).subrange(from, to));
        assert forall|k: int| 0 <= k < l.len() implies l[k] == r[k] by {
            assert(part.subrange(self.off(k), self.off(k) + self.size())
                =~= bytes.subrange(self.off(from + k), self.off(from + k) + self.size()));
        }
        assert(l =~= r);
    }

    /// Writing the bytes of `n` targets as targets `k` on puts them there.
    pub(crate) proof fn lemma_placed(self, bytes: Seq<u8>, k: int, data: Seq<u8>, n: int)
        requires
            0 <= k,
            0 <= n,
            data.len() == self.off(n),
            self.off(k + n) <= bytes.len(),
        ensures
            self.all(data).len() == n,
            self.all(placed(bytes, self.off(k), data)).len() == self.all(bytes).len(),
            self.all(placed(bytes, self.off(k), data)) == self.all(bytes).take(k) + self.all(data) + self.all(bytes).skip(k + n),
    {
        let after = placed(bytes, self.off(k), data);
        let (l, r) = (self.all(after), self.all(bytes).take(k) + self.all(data) + self.all(bytes).skip(k + n));
        assert forall|j: int| 0 <= j < l.len() implies l[j] == r[j] by {
            let word = after.subrange(self.off(j), self.off(j) + self.size());
            if k <= j < k + n {
                assert(word =~= data.subrange(self.off(j - k), self.off(j - k) + self.size()));
            } else {
                assert(word =~= bytes.subrange(self.off(j), self.off(j) + self.size()));
            }
        }
        assert(l =~= r);
    }

    /// The first of a held target's four bytes are its own.
    pub(crate) proof fn lemma_word(self, target: u32)
        requires
            self.holds(target),
        ensures
            u32_bytes(target).len() == 4,
            u32_bytes(target).subrange(0, self.size()) == self.spelled(target),
    {
        lemma_u32();
        if self is Short {
            le::lemma_u32_low(target);
        } else {
            assert(u32_bytes(target).subrange(0, 4) =~= u32_bytes(target));
        }
    }

    /// The bytes of one target spell it.
    pub(crate) proof fn lemma_one(self, target: u32)
        requires
            self.holds(target),
        ensures
            self.all(self.spelled(target)) == seq![target],
    {
        self.lemma_spelled();
        let b = self.spelled(target);
        assert(b.subrange(0, self.size()) =~= b);
        assert(self.all(b) =~= seq![target]);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Ids {
    /// The narrowest that holds every target up to `last`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == Self::holding_spec(last),
            forall|t: u32| t <= last ==> #[trigger] r.holds(t),
    ))]
    #[inline]
    pub(crate) const fn holding(last: u32) -> Self {
        if last < 0x1_0000 {
            Self::Short
        } else {
            Self::Long
        }
    }

    /// How wide the targets of an inline head are that these are, once it holds `count` edges:
    /// one that holds none is two bytes wide, so that its bytes say one thing.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.of_few_spec(count as int),
    ))]
    #[inline]
    pub(crate) const fn of_few(self, count: u8) -> Self {
        if count == 0 { Self::Short } else { self }
    }

    /// Whether `other` is this width.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self == other),
    ))]
    #[inline]
    pub(crate) const fn same(self, other: Self) -> bool {
        matches!(
            (self, other),
            (Self::Short, Self::Short) | (Self::Long, Self::Long)
        )
    }

    /// How wide targets are that hold both what these do and what `other`'s do.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.or_spec(other),
            forall|t: u32| self.holds(t) || other.holds(t) ==> #[trigger] r.holds(t),
    ))]
    #[inline]
    pub(crate) const fn or(self, other: Self) -> Self {
        match self {
            Self::Short => other,
            Self::Long => Self::Long,
        }
    }

    /// Bytes of a target.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.size(),
    ))]
    #[inline]
    pub(crate) const fn len(self) -> usize {
        match self {
            Self::Short => 2,
            Self::Long => 4,
        }
    }

    /// [`Self::len`], as an offset.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.size(),
    ))]
    #[inline]
    pub(crate) const fn bytes(self) -> u64 {
        match self {
            Self::Short => 2,
            Self::Long => 4,
        }
    }

    /// Bytes of `n` targets.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.off(n as int) <= usize::MAX,
        ensures
            r == self.off(n as int),
    ))]
    #[inline]
    pub(crate) const fn span(self, n: usize) -> usize {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_off(n as int);
        }
        n * self.len()
    }

    /// How many edges `room` bytes hold with values of `width` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            room <= u32::MAX,
            width <= MAX_WIDTH,
        ensures
            r == room as int / (self.size() + width),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus has no `u64::from(usize)`, and `From` is not const; widths are below 33, and `room` fits 32 bits, as required"
    )]
    #[inline]
    pub(crate) const fn edges_in(self, room: u64, width: usize) -> u64 {
        // Every insert and removal in an array asks: without values, no division; with them, one
        // of 32 bits, where each fits.
        if width == 0 {
            match self {
                Self::Short => room / 2,
                Self::Long => room / 4,
            }
        } else {
            (room as u32 / (self.bytes() as u32 + width as u32)) as u64
        }
    }

    /// Where target `k` of a run is from its start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.off(k as int),
    ))]
    #[inline]
    pub(crate) fn offset(self, k: u32) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_off(k as int);
        }
        u64::from(k) * self.bytes()
    }

    /// How many targets `bytes` bytes hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.fit(bytes as int),
    ))]
    #[inline]
    pub(crate) const fn count(self, bytes: usize) -> usize {
        match self {
            Self::Short => bytes / 2,
            Self::Long => bytes / 4,
        }
    }

    /// The target that starts at byte `at` of `bytes`, or 0 past their end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (if fits(bytes@, at as int, self.size()) { self.word(window(bytes@, at as int, self.size())) } else { 0 }),
    ))]
    #[inline]
    pub(crate) fn at(self, bytes: &[u8], at: usize) -> u32 {
        match self {
            Self::Short => u32::from(le::u16_at(bytes, at)),
            Self::Long => le::u32_at(bytes, at),
        }
    }

    /// Writes `target` as target `k` of `bytes`, which hold as many.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            k < self.all(old(bytes)@).len(),
            self.holds(target),
        ensures
            final(bytes)@.len() == old(bytes)@.len(),
            final(bytes)@ == placed(old(bytes)@, self.off(k as int), self.spelled(target)),
            self.all(final(bytes)@) == self.all(old(bytes)@).update(k as int, target),
    ))]
    #[inline]
    pub(crate) fn put(self, bytes: &mut [u8], k: usize, target: u32) {
        let _len = bytes.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            let before = bytes@;
            self.lemma_spelled();
            self.lemma_one(target);
            self.lemma_word(target);
            self.lemma_placed(before, k as int, self.spelled(target), 1);
            assert(self.all(before).take(k as int) + seq![target] + self.all(before).skip(k + 1)
                =~= self.all(before).update(k as int, target));
        }
        let word = le::u32_to(target);
        match self {
            Self::Short => le::put(bytes, k * 2, le::slice(word.as_slice(), 0, 2)),
            Self::Long => le::put(bytes, k * 4, word.as_slice()),
        }
    }

    /// Target `k` of `bytes`, which hold it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            k < self.all(bytes@).len(),
        ensures
            r == self.all(bytes@)[k as int],
    ))]
    #[inline]
    pub(crate) fn key(self, bytes: &[u8], k: usize) -> u32 {
        let _len = bytes.len();
        self.at(bytes, self.span(k))
    }
}

/// Targets of one width, where they lie: in the store, the read buffer, or a head.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct Targets<'a> {
    bytes: &'a [u8],
    ids: Ids,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<'a> Targets<'a> {
    /// The targets, in order.
    pub(crate) open spec fn view(self) -> Seq<u32> {
        self.width_spec().all(self.spelled())
    }

    /// The bytes that spell them.
    pub(crate) closed spec fn spelled(self) -> Seq<u8> {
        self.bytes@
    }

    /// How wide each is.
    pub(crate) closed spec fn width_spec(self) -> Ids {
        self.ids
    }

    /// The bytes spell whole targets, with none left over.
    pub(crate) open spec fn whole(self) -> bool {
        self.spelled().len() == self.width_spec().off(self@.len() as int)
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Targets<'a> {
    /// The targets that `bytes` spell in `ids` each.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.spelled() == bytes@,
            r.width_spec() == ids,
    ))]
    #[inline]
    pub(crate) const fn new(bytes: &'a [u8], ids: Ids) -> Self {
        Self { bytes, ids }
    }

    /// The `n` targets in `ids` each that `bytes` holds from `at` on.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            at + ids.off(n as int) <= bytes@.len(),
        ensures
            r.spelled() == bytes@.subrange(at as int, at + ids.off(n as int)),
            r.width_spec() == ids,
            r@.len() == n,
    ))]
    #[inline]
    pub(crate) fn within(bytes: &'a [u8], at: usize, n: usize, ids: Ids) -> Self {
        let _len = bytes.len();
        Self::new(le::slice(bytes, at, ids.span(n)), ids)
    }

    /// No targets.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == Seq::<u32>::empty(),
            r.spelled().len() == 0,
            r.width_spec() is Long,
    ))]
    #[inline]
    pub(crate) const fn none() -> Self {
        let r = Self::new(&[], Ids::Long);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r@ =~= Seq::<u32>::empty());
        }
        r
    }

    /// The bytes, and how wide each target in them is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.0@ == self.spelled(),
            r.1 == self.width_spec(),
    ))]
    #[inline]
    pub(crate) const fn parts(self) -> (&'a [u8], Ids) {
        (self.bytes, self.ids)
    }

    /// How many there are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self@.len(),
    ))]
    #[inline]
    pub(crate) const fn len(self) -> usize {
        self.ids.count(self.bytes.len())
    }

    /// Target `k`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            k < self@.len(),
        ensures
            r == self@[k as int],
    ))]
    #[inline]
    pub(crate) fn key(self, k: usize) -> u32 {
        self.ids.key(self.bytes, k)
    }

    /// The `n` targets from `from` on.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            from + n <= self@.len(),
        ensures
            r.width_spec() == self.width_spec(),
            r.spelled() == self.spelled().subrange(self.width_spec().off(from as int), self.width_spec().off(from + n)),
            r@ == self@.subrange(from as int, from + n),
    ))]
    #[inline]
    pub(crate) fn part(self, from: usize, n: usize) -> Self {
        let _len = self.bytes.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            self.ids.lemma_part(self.bytes@, from as int, from + n);
        }
        Self::within(self.bytes, self.ids.span(from), n, self.ids)
    }

    /// The first target and the rest, if there are any.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            match r {
                Some((first, rest)) => {
                    &&& self@.len() > 0
                    &&& first == self@[0]
                    &&& rest@ == self@.skip(1)
                    &&& rest.width_spec() == self.width_spec()
                    &&& rest.spelled() == self.spelled().skip(self.width_spec().size())
                },
                None => self@.len() == 0,
            },
    ))]
    #[inline]
    pub(crate) fn split_first(self) -> Option<(u32, Self)> {
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = self@.len() as int;
            let (ids, bytes) = (self.ids, self.bytes@);
            if n > 0 {
                let rest = bytes.skip(ids.size());
                ids.lemma_joined(bytes.take(ids.size()), 1, rest);
                assert(bytes.take(ids.size()) + rest =~= bytes);
                assert(self@.skip(1) =~= ids.all(rest));
            }
        }
        match self.ids {
            Ids::Short => {
                let (first, rest) = self.bytes.split_at_checked(2)?;
                // Copied whole, LLVM reads both bytes at once, also in a loop it lays out in vectors.
                let mut word = [0; 2];
                let copy: &mut [u8] = &mut word;
                copy.copy_from_slice(first);
                let target = le::short_from(word);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(first@ =~= self.bytes@.subrange(0, 2));
                }
                Some((target, Self::new(rest, Ids::Short)))
            }
            Ids::Long => {
                let (first, rest) = self.bytes.split_at_checked(4)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(window(first@, 0, 4) =~= self.bytes@.subrange(0, 4));
                }
                Some((le::u32_at(first, 0), Self::new(rest, Ids::Long)))
            }
        }
    }

    /// Writes the targets to `room`, which has their size, in four bytes each.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(room)@.len() == 4 * self@.len(),
            self.whole(),
        ensures
            final(room)@.len() == old(room)@.len(),
            Ids::Long.all(final(room)@) == self@,
    ))]
    pub(crate) fn spell_long(self, room: &mut [u8]) {
        let _len = (self.bytes.len(), room.len());
        let n = self.len();
        let mut k = 0;
        // Bound: slice: the targets lie in `bytes`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= n,
                n == self@.len(),
                room@.len() == 4 * n,
                room@.len() <= usize::MAX,
                forall|j: int| 0 <= j < k ==> #[trigger] Ids::Long.all(room@)[j] == self@[j],
            decreases n - k,
        ))]
        while k < n {
            Ids::Long.put(room, k, self.key(k));
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(Ids::Long.all(room@) =~= self@);
        }
    }
}

impl Targets<'_> {
    /// Folds `f` over the targets, in order.
    #[inline]
    pub(crate) fn fold<B>(self, init: B, mut f: impl FnMut(B, u32) -> B) -> B {
        match self.ids {
            Ids::Short => self
                .bytes
                .as_chunks::<2>()
                .0
                .iter()
                .fold(init, |acc, word| {
                    f(acc, u32::from(u16::from_le_bytes(*word)))
                }),
            Ids::Long => self
                .bytes
                .as_chunks::<4>()
                .0
                .iter()
                .fold(init, |acc, word| f(acc, u32::from_le_bytes(*word))),
        }
    }
}

/// Spreads the two-byte targets in the second half of `bytes` over all of it, four bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(bytes)@.len() % 4 == 0,
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        Ids::Long.all(final(bytes)@) == Ids::Short.all(old(bytes)@.skip(old(bytes)@.len() as int / 2)),
))]
pub(crate) fn widen(bytes: &mut [u8]) {
    let len = bytes.len();
    let half = len / 2;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = bytes@;
        let ghost want = Ids::Short.all(before.skip(half as int));
    }
    let mut at = 0;
    // Bound: slice: `at` walks half of `bytes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == before.len(),
            len % 4 == 0,
            half == len / 2,
            at <= half,
            at % 2 == 0,
            bytes@.len() == len,
            want == Ids::Short.all(before.skip(half as int)),
            forall|x: int| 2 * at <= x < len ==> #[trigger] bytes@[x] == before[x],
            forall|j: int| 0 <= j < at / 2 ==> #[trigger] Ids::Long.all(bytes@)[j] == want[j],
        decreases half - at,
    ))]
    while at < half {
        let one = u32::from(le::u16_at(bytes, half + at));
        #[cfg(verus_keep_ghost)]
        proof! {
            let k = at as int / 2;
            assert(window(bytes@, half + at, 2) =~= before.skip(half as int).subrange(2 * k, 2 * k + 2));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost now = bytes@;
        }
        Ids::Long.put(bytes, at / 2, one);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_u32();
            assert forall|x: int| 2 * (at + 2) <= x < len implies #[trigger] bytes@[x] == before[x] by {
                assert(bytes@[x] == now[x]);
            }
        }
        at += 2;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(Ids::Long.all(bytes@) =~= want);
    }
}

/// Writes the four-byte targets `words`, each below 2^16, into `out` in two bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        words@.len() == 2 * old(out)@.len(),
        Ids::Short.holds_all(Ids::Long.all(words@)),
        old(out)@.len() % 2 == 0,
    ensures
        final(out)@.len() == old(out)@.len(),
        Ids::Short.all(final(out)@) == Ids::Long.all(words@),
))]
pub(crate) fn narrow(words: &[u8], out: &mut [u8]) {
    let n = out.len() / 2;
    let _len = words.len();
    let mut k = 0;
    // Bound: slice: the targets lie in `words`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            words@.len() == 4 * n,
            words@.len() <= usize::MAX,
            out@.len() == 2 * n,
            Ids::Short.holds_all(Ids::Long.all(words@)),
            forall|j: int| 0 <= j < k ==> #[trigger] Ids::Short.all(out@)[j] == Ids::Long.all(words@)[j],
        decreases n - k,
    ))]
    while k < n {
        Ids::Short.put(out, k, Ids::Long.key(words, k));
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(Ids::Short.all(out@) =~= Ids::Long.all(words@));
    }
}
