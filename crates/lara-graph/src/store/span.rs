//! Owning bytes of the memory, for the proofs.
//!
//! A `Span` is a token for a range of the memory's bytes and what they hold: a piece of a
//! `vstd` ghost map from addresses to bytes, whose authority [`super::bytes::Bytes`] holds and
//! keeps equal to what the memory holds. Pieces are linear: one cannot be copied, only split into
//! two that cover its range or joined from two that are adjacent, and two pieces of one authority
//! never overlap (`Span::disjoint`). Every read of the memory needs a token covering what it
//! reads, and every write a token covering what it writes, held mutably; a write changes the bytes
//! of that token alone. Whoever holds a token therefore knows the bytes under it, and nothing it
//! does not hold can change them.
//!
//! Everything here is proved from `vstd`'s resource algebra: nothing is assumed.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::{GhostMapAuth, GhostSubmap};

#[cfg(verus_keep_ghost)]
verus! {

/// The addresses `[start, start + len)`.
pub(crate) open spec fn range(start: nat, len: nat) -> Set<nat> {
    Set::<nat>::range(start, start + len)
}

/// `contents` holds what `map` holds, at every address `map` holds.
pub(crate) open spec fn agrees(map: Map<nat, u8>, contents: Seq<u8>) -> bool {
    forall|a: nat| #[trigger] map.dom().contains(a) ==> a < contents.len() && contents[a as int] == map[a]
}

/// What `map` holds at the `len` addresses from `start`.
pub(crate) open spec fn bytes_of(map: Map<nat, u8>, start: nat, len: nat) -> Seq<u8> {
    Seq::new(len, |i: int| map[(start + i) as nat])
}

/// Token `t` as of the authority of `map`, holding what `map` holds over its range: how a token
/// a graph saved compares with what a check of the memory opened again takes.
pub(crate) closed spec fn rebased(t: Span, map: GhostSubmap<nat, u8>) -> Span {
    Span { start: t.start, len: t.len, map }
}

/// What [`rebased`] gives.
pub(crate) proof fn lemma_rebased(t: Span, map: GhostSubmap<nat, u8>)
    ensures
        rebased(t, map).id() == map.id(),
        rebased(t, map).start() == t.start(),
        rebased(t, map).bytes() == bytes_of(map@, t.start(), t.bytes().len()),
{
}

/// Owning bytes `[start, start + len)` of the memory: the piece of the memory's ghost map at
/// those addresses.
pub(crate) tracked struct Span {
    ghost start: nat,
    ghost len: nat,
    tracked map: GhostSubmap<nat, u8>,
}

impl Span {
    /// The piece covers exactly the token's range.
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        self.map@.dom() == range(self.start, self.len)
    }

    /// The authority the token is a piece of.
    pub(crate) closed spec fn id(self) -> Loc {
        self.map.id()
    }

    /// The first byte owned.
    pub(crate) closed spec fn start(self) -> nat {
        self.start
    }

    /// What the bytes owned hold.
    pub(crate) closed spec fn bytes(self) -> Seq<u8> {
        bytes_of(self.map@, self.start, self.len)
    }

    /// One past the last byte owned.
    pub(crate) open spec fn end(self) -> nat {
        self.start() + self.bytes().len()
    }

    /// Whether the token owns the `len` bytes at `offset`.
    pub(crate) open spec fn covers(self, offset: int, len: int) -> bool {
        &&& 0 <= len
        &&& self.start() <= offset
        &&& offset + len <= self.end()
    }

    /// What the `len` bytes at `offset` hold, for a token that covers them.
    pub(crate) open spec fn at(self, offset: int, len: int) -> Seq<u8> {
        self.bytes().subrange(offset - self.start(), offset - self.start() + len)
    }

    /// The token for a piece covering `[start, start + len)`.
    pub(crate) proof fn of(tracked map: GhostSubmap<nat, u8>, start: nat, len: nat) -> (tracked r: Span)
        requires
            map@.dom() == range(start, len),
        ensures
            r.id() == map.id(),
            r.start() == start,
            r.bytes() == bytes_of(map@, start, len),
    {
        Span { start, len, map }
    }

    /// The token's parts: its range and its piece.
    pub(crate) proof fn into_parts(tracked self) -> (tracked r: (Ghost<nat>, Ghost<nat>, GhostSubmap<nat, u8>))
        ensures
            r.0@ == self.start(),
            r.1@ == self.bytes().len(),
            r.2.id() == self.id(),
            r.2@.dom() == range(r.0@, r.1@),
            self.bytes() == bytes_of(r.2@, r.0@, r.1@),
    {
        use_type_invariant(&self);
        let tracked Span { start, len, map } = self;
        (Ghost(start), Ghost(len), map)
    }

    /// A token that owns no bytes, of the same authority: it grants nothing.
    pub(crate) proof fn empty(tracked &self) -> (tracked r: Span)
        ensures
            r.id() == self.id(),
            r.bytes().len() == 0,
    {
        let tracked map = self.map.empty();
        assert(map@.dom() =~= range(0, 0));
        Span { start: 0, len: 0, map }
    }

    /// The two tokens for the bytes before `at` and from it.
    pub(crate) proof fn split(tracked self, at: nat) -> (tracked r: (Span, Span))
        requires
            at <= self.bytes().len(),
        ensures
            r.0.id() == self.id(),
            r.1.id() == self.id(),
            r.0.start() == self.start(),
            r.0.bytes() == self.bytes().take(at as int),
            r.1.start() == self.start() + at,
            r.1.bytes() == self.bytes().skip(at as int),
    {
        let ghost whole = self.bytes();
        let tracked (Ghost(start), Ghost(len), mut low) = self.into_parts();
        let ghost all = low@;
        let tracked high = low.split(range(start + at, (len - at) as nat));
        assert(low@.dom() =~= range(start, at));
        let tracked first = Span::of(low, start, at);
        let tracked second = Span::of(high, start + at, (len - at) as nat);
        assert(first.bytes() =~= whole.take(at as int));
        assert(second.bytes() =~= whole.skip(at as int));
        (first, second)
    }

    /// The token for two adjacent tokens' bytes.
    pub(crate) proof fn join(tracked self, tracked next: Span) -> (tracked r: Span)
        requires
            self.id() == next.id(),
            self.end() == next.start(),
        ensures
            r.id() == self.id(),
            r.start() == self.start(),
            r.bytes() == self.bytes() + next.bytes(),
    {
        let ghost (a, b) = (self.bytes(), next.bytes());
        let tracked (Ghost(start), Ghost(len), mut low) = self.into_parts();
        let tracked (Ghost(_mid), Ghost(more), high) = next.into_parts();
        let ghost (l, h) = (low@, high@);
        low.combine(high);
        assert(low@.dom() =~= range(start, len + more));
        let tracked r = Span::of(low, start, len + more);
        assert forall|i: int| 0 <= i < len + more implies #[trigger] r.bytes()[i] == (a + b)[i] by {
            if i < len {
                assert(l.contains_key((start + i) as nat));
            } else {
                assert(h.contains_key((start + i) as nat));
            }
        }
        assert(r.bytes() =~= a + b);
        r
    }

    /// Gives the token's bytes to `into`, which held none of them.
    #[verifier::spinoff_prover]
    pub(crate) proof fn gather(tracked self, tracked into: &mut GhostSubmap<nat, u8>)
        requires
            old(into).id() == self.id(),
        ensures
            final(into).id() == old(into).id(),
            old(into)@.dom().disjoint(range(self.start(), self.bytes().len())),
            final(into)@.dom() == old(into)@.dom() + range(self.start(), self.bytes().len()),
            forall|a: nat| #[trigger] old(into)@.dom().contains(a) ==> final(into)@[a] == old(into)@[a],
            forall|i: int| 0 <= i < self.bytes().len()
                ==> #[trigger] final(into)@[(self.start() + i) as nat] == self.bytes()[i],
    {
        let ghost bytes = self.bytes();
        let tracked (Ghost(start), Ghost(len), map) = self.into_parts();
        let ghost (before, piece) = (into@, map@);
        into.combine(map);
        assert(into@.dom() =~= before.dom() + range(start, len));
        assert forall|i: int| 0 <= i < len implies #[trigger] into@[(start + i) as nat] == bytes[i] by {
            assert(piece.contains_key((start + i) as nat));
        }
    }

    /// Two tokens of one authority held at once do not overlap, unless one is empty.
    pub(crate) proof fn disjoint(tracked &mut self, tracked other: &Span)
        requires
            old(self).id() == other.id(),
            old(self).bytes().len() > 0,
            other.bytes().len() > 0,
        ensures
            final(self).same(*old(self)),
            final(self).end() <= other.start() || other.end() <= final(self).start(),
    {
        use_type_invariant(other);
        let tracked (Ghost(start), Ghost(len), mut map) = take(self).into_parts();
        map.disjoint(&other.map);
        let tracked mut back = Span::of(map, start, len);
        vstd::modes::tracked_swap(self, &mut back);
        let t = other.start;
        assert(map@.dom().contains(start));
        assert(other.map@.dom().contains(t));
        if !(self.end() <= other.start() || other.end() <= self.start()) {
            if start <= t {
                assert(map@.dom().contains(t));
            } else {
                assert(other.map@.dom().contains(start));
            }
        }
    }

    /// The same authority, range and bytes as `other`.
    pub(crate) open spec fn same(self, other: Span) -> bool {
        &&& self.id() == other.id()
        &&& self.start() == other.start()
        &&& self.bytes() == other.bytes()
    }

    /// The token's bytes are what the authority holds there.
    #[verifier::spinoff_prover]
    pub(crate) proof fn agree(tracked &self, tracked auth: &GhostMapAuth<nat, u8>)
        requires
            self.id() == auth.id(),
        ensures
            forall|i: int| 0 <= i < self.bytes().len() ==> {
                &&& #[trigger] auth@.contains_key((self.start() + i) as nat)
                &&& auth@[(self.start() + i) as nat] == self.bytes()[i]
            },
    {
        use_type_invariant(self);
        self.map.agree(auth);
        assert forall|i: int| 0 <= i < self.bytes().len() implies {
            &&& #[trigger] auth@.contains_key((self.start() + i) as nat)
            &&& auth@[(self.start() + i) as nat] == self.bytes()[i]
        } by {
            let a = (self.start + i) as nat;
            assert(self.map@.contains_key(a));
        }
    }

    /// A token of an authority holding exactly `contents` holds those of them in its range.
    pub(crate) proof fn lemma_in(tracked &self, tracked auth: &GhostMapAuth<nat, u8>, contents: Seq<u8>)
        requires
            self.id() == auth.id(),
            auth@ == crate::store::bytes::as_map(contents),
            self.bytes().len() > 0,
        ensures
            self.end() <= contents.len(),
            self.bytes() == contents.subrange(self.start() as int, self.end() as int),
    {
        self.agree(auth);
        let last = (self.bytes().len() - 1) as int;
        assert(auth@.contains_key((self.start() + last) as nat));
        assert(Set::<nat>::range(0, contents.len()).contains((self.start() + last) as nat));
        assert forall|i: int| 0 <= i < self.bytes().len()
            implies #[trigger] self.bytes()[i] == contents.subrange(self.start() as int, self.end() as int)[i] by {
            assert(auth@.contains_key((self.start() + i) as nat));
        }
        assert(self.bytes() =~= contents.subrange(self.start() as int, self.end() as int));
    }

    /// Writes `data` at `at` of the token's bytes, in the authority too.
    pub(crate) proof fn update(tracked &mut self, tracked auth: &mut GhostMapAuth<nat, u8>, at: int, data: Seq<u8>)
        requires
            old(self).id() == old(auth).id(),
            0 <= at,
            at + data.len() <= old(self).bytes().len(),
        ensures
            final(self).id() == old(self).id(),
            final(auth).id() == old(auth).id(),
            final(self).start() == old(self).start(),
            final(self).bytes() == written(old(self).bytes(), at, data),
            final(auth)@ == old(auth)@.union_prefer_right(changes(old(self).start() + at, data)),
    {
        let ghost before = self.bytes();
        let tracked (Ghost(start), Ghost(len), mut map) = take(self).into_parts();
        let ghost m = changes(start + at, data);
        assert(m.dom() =~= range((start + at) as nat, data.len()));
        let ghost old_map = map@;
        map.update(auth, m);
        assert(map@.dom() =~= old_map.dom());
        let tracked mut back = Span::of(map, start, len);
        vstd::modes::tracked_swap(self, &mut back);
        assert(self.bytes() =~= written(before, at, data));
    }
}

/// The map that writes `data` at address `at` (not negative).
pub(crate) open spec fn changes(at: int, data: Seq<u8>) -> Map<nat, u8> {
    Map::new(Set::<nat>::range(at as nat, (at + data.len()) as nat), |i: nat| data[i - at])
}

/// The start of each token of `map` at `keys`, and its length.
pub(crate) open spec fn reach<K>(map: Map<K, Span>, k: K) -> Set<nat> {
    range(map[k].start(), map[k].bytes().len())
}

/// Gives the bytes of the tokens of `map` at `keys`, none of the same authority as another, to
/// `into`, which held none of them.
#[verifier::spinoff_prover]
pub(crate) proof fn gather_all<K>(tracked map: Map<K, Span>, keys: Seq<K>, tracked into: &mut GhostSubmap<nat, u8>)
    requires
        keys.no_duplicates(),
        forall|i: int| 0 <= i < keys.len() ==> #[trigger] map.contains_key(keys[i]) && map[keys[i]].id() == old(into).id(),
    ensures
        final(into).id() == old(into).id(),
        forall|i: int| 0 <= i < keys.len() ==> old(into)@.dom().disjoint(#[trigger] reach(map, keys[i])),
        forall|i: int, j: int| 0 <= i < j < keys.len() ==> #[trigger] reach(map, keys[i]).disjoint(#[trigger] reach(map, keys[j])),
        forall|a: nat| #[trigger] old(into)@.dom().contains(a) ==> final(into)@.dom().contains(a) && final(into)@[a] == old(into)@[a],
        forall|i: int, a: nat| 0 <= i < keys.len() && #[trigger] reach(map, keys[i]).contains(a)
            ==> final(into)@.dom().contains(a) && final(into)@[a] == map[keys[i]].bytes()[a - map[keys[i]].start()],
    decreases keys.len(),
{
    if keys.len() > 0 {
        let ghost n = keys.len() - 1;
        let ghost k = keys[n];
        let ghost rest = keys.take(n);
        let ghost first = into@;
        let ghost first_id = into.id();
        let tracked mut others = map;
        let tracked span = others.tracked_remove(k);
        assert(map.contains_key(keys[n]));
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] others.contains_key(rest[i]) && others[rest[i]] == map[keys[i]] by {
            assert(rest[i] == keys[i]);
            assert(keys[i] != keys[n]);
            assert(map.contains_key(keys[i]));
        }
        assert(rest.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < j < rest.len() implies rest[i] != rest[j] by {
                assert(rest[i] == keys[i] && rest[j] == keys[j]);
            }
        }
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] others[rest[i]].id() == into.id() by {
            assert(others[rest[i]] == map[keys[i]]);
            assert(map.contains_key(keys[i]));
        }
        gather_all(others, rest, into);
        let ghost mid = into@;
        assert(span == map[k]);
        assert(map.contains_key(keys[n]) && map[keys[n]].id() == first_id);
        span.gather(into);
        assert forall|i: int| 0 <= i < n implies #[trigger] reach(map, keys[i]) == reach(others, rest[i]) by {
            assert(rest[i] == keys[i]);
        }
        assert forall|i: int| 0 <= i < keys.len() implies first.dom().disjoint(#[trigger] reach(map, keys[i])) by {
            if i < n {
                assert(reach(map, keys[i]) == reach(others, rest[i]));
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < keys.len() implies #[trigger] reach(map, keys[i]).disjoint(#[trigger] reach(map, keys[j])) by {
            assert(reach(map, keys[i]) == reach(others, rest[i]));
            if j < n {
                assert(reach(map, keys[j]) == reach(others, rest[j]));
            } else {
                assert forall|a: nat| reach(map, keys[i]).contains(a) implies mid.dom().contains(a) by {
                    assert(reach(others, rest[i]).contains(a));
                }
            }
        }
        assert forall|i: int, a: nat| 0 <= i < keys.len() && #[trigger] reach(map, keys[i]).contains(a)
            implies into@.dom().contains(a) && into@[a] == map[keys[i]].bytes()[a - map[keys[i]].start()] by {
            if i < n {
                assert(reach(others, rest[i]).contains(a));
                assert(mid.dom().contains(a));
            } else {
                let x = a - span.start();
                assert(into@[(span.start() + x) as nat] == span.bytes()[x]);
            }
        }
    }
}

/// Gives the bytes of every token of `map` of `into`'s authority to `into`, which held none of
/// them.
#[verifier::spinoff_prover]
pub(crate) proof fn gather_map<K>(tracked map: Map<K, Span>, tracked into: &mut GhostSubmap<nat, u8>)
    ensures
        final(into).id() == old(into).id(),
        forall|k: K| #[trigger] map.contains_key(k) && map[k].id() == old(into).id() ==> old(into)@.dom().disjoint(reach(map, k)),
        forall|k: K, j: K| map.contains_key(k) && map.contains_key(j) && k != j
            && map[k].id() == old(into).id() && map[j].id() == old(into).id()
            ==> #[trigger] reach(map, k).disjoint(#[trigger] reach(map, j)),
        forall|a: nat| #[trigger] old(into)@.dom().contains(a) ==> final(into)@.dom().contains(a) && final(into)@[a] == old(into)@[a],
        forall|k: K, a: nat| map.contains_key(k) && map[k].id() == old(into).id() && #[trigger] reach(map, k).contains(a)
            ==> final(into)@.dom().contains(a) && final(into)@[a] == map[k].bytes()[a - map[k].start()],
    decreases map.dom().len(),
{
    broadcast use vstd::set::lemma_set_empty_len, vstd::set::lemma_set_choose_len, vstd::set::lemma_set_remove_len;
    if map.dom().len() != 0 {
        let ghost k = map.dom().choose();
        let ghost first = into@;
        let ghost id = into.id();
        let tracked mut others = map;
        let tracked span = others.tracked_remove(k);
        assert(others.dom() == map.dom().remove(k));
        gather_map(others, into);
        let ghost mid = into@;
        if span.id() == id {
            span.gather(into);
        }
        assert forall|j: K| #[trigger] map.contains_key(j) && map[j].id() == id implies first.dom().disjoint(reach(map, j)) by {
            if j != k {
                assert(others.contains_key(j));
                assert(reach(map, j) == reach(others, j));
            }
        }
        assert forall|i: K, j: K| map.contains_key(i) && map.contains_key(j) && i != j && map[i].id() == id && map[j].id() == id
            implies #[trigger] reach(map, i).disjoint(#[trigger] reach(map, j)) by {
            if i != k && j != k {
                assert(reach(map, i) == reach(others, i));
                assert(reach(map, j) == reach(others, j));
            } else if i == k {
                assert(reach(map, j) == reach(others, j));
                assert forall|a: nat| reach(map, j).contains(a) implies mid.dom().contains(a) by {
                    assert(others.contains_key(j));
                }
            } else {
                assert(reach(map, i) == reach(others, i));
                assert forall|a: nat| reach(map, i).contains(a) implies mid.dom().contains(a) by {
                    assert(others.contains_key(i));
                }
            }
        }
        assert forall|j: K, a: nat| map.contains_key(j) && map[j].id() == id && #[trigger] reach(map, j).contains(a)
            implies into@.dom().contains(a) && into@[a] == map[j].bytes()[a - map[j].start()] by {
            if j != k {
                assert(others.contains_key(j));
                assert(reach(others, j).contains(a));
                assert(mid.dom().contains(a));
            } else {
                let x = a - span.start();
                assert(into@[(span.start() + x) as nat] == span.bytes()[x]);
            }
        }
    }
}

/// The keys of class `c`'s entries on `lists`, in order.
pub(crate) open spec fn keyed(lists: Seq<Seq<u64>>, c: int) -> Seq<(int, u64)> {
    Seq::new(lists[c].len(), |i: int| (c, lists[c][i]))
}

/// The token of entry `i` of class `c` on `lists`, in `map`.
pub(crate) open spec fn reach_at(map: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, c: int, i: int) -> Set<nat> {
    reach(map, (c, lists[c][i]))
}

/// Gives the bytes of the tokens of `map` at every entry of the first `n` classes of `lists`,
/// each class's entries distinct, to `into`, which held none of them.
#[verifier::spinoff_prover]
pub(crate) proof fn gather_lists(tracked map: Map<(int, u64), Span>, lists: Seq<Seq<u64>>, n: int, tracked into: &mut GhostSubmap<nat, u8>)
    requires
        0 <= n <= lists.len(),
        forall|c: int| 0 <= c < n ==> (#[trigger] lists[c]).no_duplicates(),
        forall|c: int, i: int| #![trigger lists[c][i]] 0 <= c < n && 0 <= i < lists[c].len()
            ==> map.contains_key((c, lists[c][i])) && map[(c, lists[c][i])].id() == old(into).id(),
    ensures
        final(into).id() == old(into).id(),
        forall|a: nat| #[trigger] old(into)@.dom().contains(a) ==> final(into)@.dom().contains(a) && final(into)@[a] == old(into)@[a],
        forall|c: int, i: int| 0 <= c < n && 0 <= i < lists[c].len() ==> old(into)@.dom().disjoint(#[trigger] reach_at(map, lists, c, i)),
        forall|c: int, i: int, d: int, j: int| 0 <= c < n && 0 <= i < lists[c].len() && 0 <= d < n && 0 <= j < lists[d].len()
            && (c != d || i != j) ==> #[trigger] reach_at(map, lists, c, i).disjoint(#[trigger] reach_at(map, lists, d, j)),
        forall|c: int, i: int, a: nat| 0 <= c < n && 0 <= i < lists[c].len() && #[trigger] reach_at(map, lists, c, i).contains(a)
            ==> final(into)@.dom().contains(a) && final(into)@[a] == map[(c, lists[c][i])].bytes()[a - map[(c, lists[c][i])].start()],
    decreases n,
{
    if n > 0 {
        let c = n - 1;
        let ghost keys = keyed(lists, c);
        let ghost first = into@;
        let ghost id = into.id();
        assert forall|k: (int, u64)| keys.to_set().contains(k) implies map.dom().contains(k) by {
            let i = choose|i: int| 0 <= i < keys.len() && keys[i] == k;
            assert(lists[c][i] == k.1);
        }
        let tracked mut others = map;
        let tracked mine = others.tracked_remove_keys(keys.to_set());
        assert forall|d: int, i: int| #![trigger lists[d][i]] 0 <= d < c && 0 <= i < lists[d].len()
            implies others.contains_key((d, lists[d][i])) && others[(d, lists[d][i])] == map[(d, lists[d][i])] by {
            if keys.to_set().contains((d, lists[d][i])) {
                let x = choose|x: int| 0 <= x < keys.len() && keys[x] == (d, lists[d][i]);
            }
        }
        gather_lists(others, lists, c, into);
        let ghost mid = into@;
        assert(keys.no_duplicates()) by {
            assert forall|x: int, y: int| 0 <= x < y < keys.len() implies keys[x] != keys[y] by {
                assert(lists[c][x] != lists[c][y]);
            }
        }
        assert forall|x: int| 0 <= x < keys.len() implies #[trigger] mine.contains_key(keys[x]) && mine[keys[x]].id() == id by {
            assert(keys[x] == (c, lists[c][x]));
            assert(keys.to_set().contains(keys[x]));
        }
        gather_all(mine, keys, into);
        assert forall|d: int, i: int| 0 <= d < c && 0 <= i < lists[d].len()
            implies #[trigger] reach_at(map, lists, d, i) == reach_at(others, lists, d, i) by {
            assert(others[(d, lists[d][i])] == map[(d, lists[d][i])]);
        }
        assert forall|x: int| 0 <= x < keys.len() implies #[trigger] reach(mine, keys[x]) == reach_at(map, lists, c, x) by {
            assert(keys[x] == (c, lists[c][x]));
            assert(keys.to_set().contains(keys[x]));
        }
        assert forall|d: int, i: int| 0 <= d < n && 0 <= i < lists[d].len()
            implies first.dom().disjoint(#[trigger] reach_at(map, lists, d, i)) by {
            if d < c {
                assert(reach_at(map, lists, d, i) == reach_at(others, lists, d, i));
            } else {
                assert(reach(mine, keys[i]) == reach_at(map, lists, c, i));
                assert(mid.dom().disjoint(reach(mine, keys[i])));
            }
        }
        assert forall|d: int, i: int| 0 <= d < c && 0 <= i < lists[d].len()
            implies #[trigger] reach_at(map, lists, d, i).subset_of(mid.dom()) by {
            assert(reach_at(map, lists, d, i) == reach_at(others, lists, d, i));
            assert forall|a: nat| reach_at(map, lists, d, i).contains(a) implies mid.dom().contains(a) by {
                assert(reach_at(others, lists, d, i).contains(a));
            }
        }
        assert forall|e: int, i: int, d: int, j: int| 0 <= e < n && 0 <= i < lists[e].len() && 0 <= d < n && 0 <= j < lists[d].len()
            && (e != d || i != j) implies #[trigger] reach_at(map, lists, e, i).disjoint(#[trigger] reach_at(map, lists, d, j)) by {
            if e < c && d < c {
                assert(reach_at(map, lists, e, i) == reach_at(others, lists, e, i));
                assert(reach_at(map, lists, d, j) == reach_at(others, lists, d, j));
            } else if e == c && d == c {
                assert(reach(mine, keys[i]) == reach_at(map, lists, c, i));
                assert(reach(mine, keys[j]) == reach_at(map, lists, c, j));
                if i < j {
                    assert(reach(mine, keys[i]).disjoint(reach(mine, keys[j])));
                } else {
                    assert(reach(mine, keys[j]).disjoint(reach(mine, keys[i])));
                }
            } else if e == c {
                assert(reach(mine, keys[i]) == reach_at(map, lists, c, i));
                assert(mid.dom().disjoint(reach(mine, keys[i])));
                assert(reach_at(map, lists, d, j).subset_of(mid.dom()));
            } else {
                assert(reach(mine, keys[j]) == reach_at(map, lists, c, j));
                assert(mid.dom().disjoint(reach(mine, keys[j])));
                assert(reach_at(map, lists, e, i).subset_of(mid.dom()));
            }
        }
        assert forall|d: int, i: int, a: nat| 0 <= d < n && 0 <= i < lists[d].len() && #[trigger] reach_at(map, lists, d, i).contains(a)
            implies into@.dom().contains(a) && into@[a] == map[(d, lists[d][i])].bytes()[a - map[(d, lists[d][i])].start()] by {
            if d < c {
                assert(reach_at(others, lists, d, i).contains(a));
                assert(mid.dom().contains(a));
            } else {
                assert(reach(mine, keys[i]) == reach_at(map, lists, c, i));
                assert(keys[i] == (c, lists[c][i]));
                assert(keys.to_set().contains(keys[i]));
                assert(reach(mine, keys[i]).contains(a));
            }
        }
    }
}

/// Gives the bytes of the tokens of `map` at keys below `n` to `into`, which held none of them.
#[verifier::spinoff_prover]
pub(crate) proof fn gather_some(tracked map: Map<int, Span>, n: int, tracked into: &mut GhostSubmap<nat, u8>)
    requires
        0 <= n,
        forall|c: int| 0 <= c < n && #[trigger] map.contains_key(c) ==> map[c].id() == old(into).id(),
    ensures
        final(into).id() == old(into).id(),
        forall|a: nat| #[trigger] old(into)@.dom().contains(a) ==> final(into)@.dom().contains(a) && final(into)@[a] == old(into)@[a],
        forall|c: int| 0 <= c < n && map.contains_key(c) ==> old(into)@.dom().disjoint(#[trigger] reach(map, c)),
        forall|c: int, d: int| 0 <= c < n && 0 <= d < n && c != d && map.contains_key(c) && map.contains_key(d)
            ==> #[trigger] reach(map, c).disjoint(#[trigger] reach(map, d)),
        forall|c: int, a: nat| 0 <= c < n && map.contains_key(c) && #[trigger] reach(map, c).contains(a)
            ==> final(into)@.dom().contains(a) && final(into)@[a] == map[c].bytes()[a - map[c].start()],
    decreases n,
{
    if n > 0 {
        let c = n - 1;
        let ghost first = into@;
        let tracked mut others = map;
        if others.contains_key(c) {
            let tracked span = others.tracked_remove(c);
            assert forall|d: int| 0 <= d < c && #[trigger] others.contains_key(d) implies others[d].id() == into.id() by {
                assert(map.contains_key(d));
            }
            gather_some(others, c, into);
            let ghost mid = into@;
            span.gather(into);
            assert forall|d: int| 0 <= d < c && map.contains_key(d) implies #[trigger] reach(map, d) == reach(others, d) && others.contains_key(d) by {}
            assert forall|d: int| 0 <= d < c && map.contains_key(d) implies #[trigger] reach(map, d).subset_of(mid.dom()) by {
                assert(reach(map, d) == reach(others, d));
                assert forall|a: nat| reach(map, d).contains(a) implies mid.dom().contains(a) by {
                    assert(reach(others, d).contains(a));
                }
            }
            assert forall|d: int| 0 <= d < n && map.contains_key(d) implies first.dom().disjoint(#[trigger] reach(map, d)) by {
                if d < c {
                    assert(reach(map, d) == reach(others, d));
                }
            }
            assert forall|e: int, d: int| 0 <= e < n && 0 <= d < n && e != d && map.contains_key(e) && map.contains_key(d)
                implies #[trigger] reach(map, e).disjoint(#[trigger] reach(map, d)) by {
                if e < c && d < c {
                    assert(reach(map, e) == reach(others, e));
                    assert(reach(map, d) == reach(others, d));
                } else if e == c {
                    assert(reach(map, d).subset_of(mid.dom()));
                } else {
                    assert(reach(map, e).subset_of(mid.dom()));
                }
            }
            assert forall|d: int, a: nat| 0 <= d < n && map.contains_key(d) && #[trigger] reach(map, d).contains(a)
                implies into@.dom().contains(a) && into@[a] == map[d].bytes()[a - map[d].start()] by {
                if d < c {
                    assert(reach(others, d).contains(a));
                    assert(mid.dom().contains(a));
                } else {
                    let x = a - span.start();
                    assert(into@[(span.start() + x) as nat] == span.bytes()[x]);
                }
            }
        } else {
            gather_some(others, c, into);
        }
    }
}

/// Distinct numbers in `[lo, hi)` are at most `hi - lo`.
pub(crate) proof fn lemma_few(s: Seq<int>, lo: int, hi: int)
    requires
        s.no_duplicates(),
        lo <= hi,
        forall|i: int| 0 <= i < s.len() ==> lo <= #[trigger] s[i] < hi,
    ensures
        s.len() <= hi - lo,
{
    s.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(lo, hi);
    assert(s.to_set().subset_of(vstd::set_lib::set_int_range(lo, hi)));
    vstd::set_lib::lemma_len_subset(s.to_set(), vstd::set_lib::set_int_range(lo, hi));
}

/// Takes the token out of `slot`, leaving an empty one.
pub(crate) proof fn take(tracked slot: &mut Span) -> (tracked r: Span)
    ensures
        r == *old(slot),
        final(slot).id() == old(slot).id(),
        final(slot).bytes().len() == 0,
{
    let tracked mut out = slot.empty();
    vstd::modes::tracked_swap(slot, &mut out);
    out
}

/// What `bytes` hold after `data` is written at `at` (`at + data.len()` within them).
pub(crate) open spec fn written(bytes: Seq<u8>, at: int, data: Seq<u8>) -> Seq<u8> {
    bytes.take(at) + data + bytes.skip(at + data.len())
}

/// A write leaves the bytes outside it as they were.
pub(crate) proof fn lemma_written_outside(bytes: Seq<u8>, at: int, data: Seq<u8>, from: int, len: int)
    requires
        0 <= at,
        at + data.len() <= bytes.len(),
        0 <= from,
        0 <= len,
        from + len <= bytes.len(),
        from + len <= at || at + data.len() <= from,
    ensures
        written(bytes, at, data).subrange(from, from + len) == bytes.subrange(from, from + len),
        written(bytes, at, data).len() == bytes.len(),
{
    assert(written(bytes, at, data).subrange(from, from + len) =~= bytes.subrange(from, from + len));
}

/// A write puts `data` where it was written.
pub(crate) proof fn lemma_written_inside(bytes: Seq<u8>, at: int, data: Seq<u8>)
    requires
        0 <= at,
        at + data.len() <= bytes.len(),
    ensures
        written(bytes, at, data).subrange(at, at + data.len()) == data,
        written(bytes, at, data).len() == bytes.len(),
{
    assert(written(bytes, at, data).subrange(at, at + data.len()) =~= data);
}

} // verus!
