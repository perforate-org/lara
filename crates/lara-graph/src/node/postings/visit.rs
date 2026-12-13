//! Visiting the nodes a label's postings hold, rising: chunk by chunk, each list or bitmap in
//! turn.

use super::add::Fields;
use super::{BITMAP, CHUNK, Postings};
#[cfg(verus_keep_ghost)]
use super::{at_of, bit_in, class_of, count_of, held, kept_as, list_key};
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::node::listed::listed;
#[cfg(verus_keep_ghost)]
use crate::store::PAGE;
#[cfg(verus_keep_ghost)]
use crate::store::Span;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Store, le};
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u8_trailing_zeros, u8_trailing_zeros};

#[cfg(verus_keep_ghost)]
verus! {

/// Which numbers are marked.
type Marks = spec_fn(int) -> bool;

/// `s` holds, rising, the numbers in `[lo, hi)` that `marked` says: all of them, or when `broke`,
/// all up to its last.
pub open spec fn visited(s: Seq<u32>, marked: spec_fn(int) -> bool, lo: int, hi: int, broke: bool) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]
    &&& forall|i: int| 0 <= i < s.len() ==> lo <= #[trigger] s[i] < hi && marked(s[i] as int)
    &&& forall|n: int| lo <= n < hi && #[trigger] marked(n) && (!broke || n <= s.last()) ==> s.contains(n as u32)
    &&& broke ==> s.len() > 0
}

/// Nothing is visited of an empty stretch.
pub(crate) proof fn lemma_none(marked: spec_fn(int) -> bool, lo: int)
    ensures
        visited(Seq::empty(), marked, lo, lo, false),
{
}

/// A stretch where nothing is marked adds nothing to visit.
pub(crate) proof fn lemma_skip(s: Seq<u32>, marked: spec_fn(int) -> bool, lo: int, a: int, b: int)
    requires
        visited(s, marked, lo, a, false),
        a <= b,
        forall|n: int| a <= n < b ==> !#[trigger] marked(n),
    ensures
        visited(s, marked, lo, b, false),
{
}

/// Visiting a marked `x` past a stretch where nothing is marked.
pub(crate) proof fn lemma_push(s: Seq<u32>, marked: spec_fn(int) -> bool, lo: int, a: int, x: u32)
    requires
        visited(s, marked, lo, a, false),
        lo <= a <= x,
        marked(x as int),
        forall|n: int| a <= n < x ==> !#[trigger] marked(n),
    ensures
        visited(s.push(x), marked, lo, x + 1, false),
{
    let t = s.push(x);
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies #[trigger] t[i] < #[trigger] t[j] by {
        if j == s.len() {
            assert(t[i] == s[i]);
        } else {
            assert(t[i] == s[i] && t[j] == s[j]);
        }
    }
    assert forall|i: int| 0 <= i < t.len() implies lo <= #[trigger] t[i] < x + 1 && marked(t[i] as int) by {
        if i < s.len() {
            assert(t[i] == s[i]);
        }
    }
    assert forall|n: int| lo <= n < x + 1 && #[trigger] marked(n) implies t.contains(n as u32) by {
        if n < a {
            let k = choose|k: int| 0 <= k < s.len() && s[k] == n as u32;
            assert(t[k] == s[k]);
        } else {
            assert(t[s.len() as int] == x);
        }
    }
}

/// Stopping just after the last visited.
pub(crate) proof fn lemma_broke(s: Seq<u32>, marked: spec_fn(int) -> bool, lo: int, a: int, hi: int)
    requires
        visited(s, marked, lo, a, false),
        s.len() > 0,
        s.last() + 1 == a,
        a <= hi,
    ensures
        visited(s, marked, lo, hi, true),
{
    assert forall|i: int| 0 <= i < s.len() implies lo <= #[trigger] s[i] < hi && marked(s[i] as int) by {}
}

/// Stopping within a stretch stops within any wider one.
pub(crate) proof fn lemma_broke_within(s: Seq<u32>, marked: spec_fn(int) -> bool, lo: int, a: int, hi: int)
    requires
        visited(s, marked, lo, a, true),
        a <= hi,
    ensures
        visited(s, marked, lo, hi, true),
{
    assert(s[s.len() - 1] < a);
}

/// `y` and `x` are in the same byte where `y` is between `x` and the byte's end.
proof fn lemma_same_byte(x: int, y: int)
    requires
        0 <= x <= y < (x / 8 + 1) * 8,
    ensures
        y / 8 == x / 8,
        y % 8 == x % 8 + (y - x),
{
    lemma_fundamental_div_mod_converse(y, 8, x / 8, y - x / 8 * 8);
    lemma_fundamental_div_mod_converse(x, 8, x / 8, x - x / 8 * 8);
}

/// The bits of `b` are those of `byte` from bit `s` on, but those below `k`.
spec fn rest(b: u8, byte: u8, s: u8, k: u8) -> bool {
    forall|j: u8| j < 8 ==> (#[trigger] ((b >> j) & 1) == 1) == (j >= k && s + j < 8 && (byte >> ((s + j) as u8)) & 1 == 1)
}

/// `byte` shifted down by `s` holds its bits from `s` on.
proof fn lemma_shifted(byte: u8, s: u8)
    requires
        s < 8,
    ensures
        rest(byte >> s, byte, s, 0),
{
    assert forall|j: u8| j < 8 implies (#[trigger] (((byte >> s) >> j) & 1) == 1)
        == (j >= 0 && s + j < 8 && (byte >> ((s + j) as u8)) & 1 == 1) by {
        if s + j < 8 {
            let sj = (s + j) as u8;
            assert(((byte >> s) >> j) & 1 == (byte >> sj) & 1) by (bit_vector)
                requires s < 8u8, j < 8u8, sj == s + j, sj < 8u8;
        } else {
            assert(((byte >> s) >> j) & 1 == 0) by (bit_vector)
                requires s < 8u8, j < 8u8, s + j >= 8;
        }
    }
}

/// A byte's lowest set bit is `t`.
proof fn lemma_lowest(b: u8, t: u8)
    requires
        b != 0,
        t as u32 == u8_trailing_zeros(b),
    ensures
        t < 8,
        (b >> t) & 1 == 1,
        forall|j: u8| j < t ==> #[trigger] ((b >> j) & 1) == 0,
        b & sub(b, 1) == b ^ (1u8 << t),
{
    axiom_u8_trailing_zeros(b);
    assert(b & sub(b, 1u8) == b ^ (1u8 << t)) by (bit_vector)
        requires t < 8u8, b != 0u8, (b >> t) & 1u8 == 1u8, b << sub(8u8, t) == 0u8;
}

/// No bit of zero is set.
proof fn lemma_zero_bits()
    ensures
        forall|j: u8| j < 8 ==> #[trigger] ((0u8 >> j) & 1) == 0,
{
    assert forall|j: u8| j < 8 implies #[trigger] ((0u8 >> j) & 1) == 0 by {
        assert((0u8 >> j) & 1 == 0) by (bit_vector);
    }
}

/// Nothing is marked from bit `k` up to `lim` where `b`, the rest of `byte`, has no bit below
/// `t`.
proof fn lemma_none_before(b: u8, byte: u8, s: u8, k: u8, t: u8, x: int, lim: int, base: int, marked: spec_fn(int) -> bool, bytes: Seq<u8>)
    requires
        rest(b, byte, s, k),
        t <= 8,
        forall|j: u8| j < t ==> #[trigger] ((b >> j) & 1) == 0,
        0 <= x,
        lim <= x + t,
        lim <= (x / 8 + 1) * 8,
        s == x % 8,
        0 <= x / 8 < bytes.len(),
        byte == bytes[x / 8],
        forall|n: int| base + x <= n < base + lim ==> #[trigger] marked(n) == bit_in(bytes, n - base),
    ensures
        forall|n: int| base + x + k <= n < base + lim ==> !#[trigger] marked(n),
{
    assert forall|n: int| base + x + k <= n < base + lim implies !#[trigger] marked(n) by {
        let p = n - base;
        lemma_same_byte(x, p);
        let j = (p - x) as u8;
        assert(j < t);
        assert((b >> j) & 1 == 0);
        assert(p % 8 == s + j);
    }
}

/// Clearing `b`'s lowest bit `t` leaves the rest of `byte` from `t + 1`.
proof fn lemma_cleared(b0: u8, b: u8, byte: u8, s: u8, k: u8, t: u8)
    requires
        rest(b0, byte, s, k),
        t < 8,
        (b0 >> t) & 1 == 1,
        forall|j: u8| j < t ==> #[trigger] ((b0 >> j) & 1) == 0,
        b == b0 ^ (1u8 << t),
    ensures
        rest(b, byte, s, (t + 1) as u8),
{
    assert((b0 >> t) & 1 == 1);
    assert forall|j: u8| j < 8 implies (#[trigger] ((b >> j) & 1) == 1)
        == (j >= (t + 1) as u8 && s + j < 8 && (byte >> ((s + j) as u8)) & 1 == 1) by {
        if j == t {
            assert(((b0 ^ (1u8 << t)) >> j) & 1 == 0) by (bit_vector)
                requires t < 8u8, j == t, (b0 >> t) & 1 == 1;
        } else {
            assert(((b0 ^ (1u8 << t)) >> j) & 1 == (b0 >> j) & 1) by (bit_vector)
                requires t < 8u8, j < 8u8, j != t;
            if j > t {
                assert(((b0 >> t) & 1) == 1);
            }
        }
    }
}

/// Node `n`, in chunk `c`, is offset `n - c * CHUNK` of it.
pub(crate) proof fn lemma_in_chunk(n: int, c: int)
    requires
        c * CHUNK <= n < c * CHUNK + CHUNK,
    ensures
        n / CHUNK as int == c,
        n % CHUNK as int == n - c * CHUNK,
{
    lemma_fundamental_div_mod_converse(n, CHUNK as int, c, n - c * CHUNK);
}

} // verus!

/// A stretch of a chunk to visit: entry `e`'s list or bitmap, offsets `lo` up to `hi`, of the
/// chunk whose first node is `base`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Stretch {
    e: u64,
    base: u64,
    lo: u64,
    hi: u64,
}

/// Part of a label's chunk to visit: `label`'s chunk `c`, offsets `lo` up to `hi`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Part {
    label: u16,
    c: u64,
    lo: u64,
    hi: u64,
}

/// What to visit: label `label`'s nodes from `from` up to `upto`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Among {
    /// The label.
    pub(crate) label: u16,
    /// The first node.
    pub(crate) from: u64,
    /// Past the last node.
    pub(crate) upto: u64,
}

/// Calls `f` with the nodes listed in `run`'s stretch, rising, until it breaks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>, Ghost(marked): Ghost<Marks>, Ghost(from): Ghost<int>, Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
    requires
        store.wf(),
        span.id() == store.id(),
        span.start() == at_of(run.e),
        class_of(run.e) != BITMAP,
        kept_as(run.e, span.bytes()),
        run.lo <= run.hi <= CHUNK,
        run.base + CHUNK <= 0x1_0000_0000,
        from <= run.base + run.lo,
        visited(old(log)@, marked, from, run.base + run.lo, false),
        forall|n: int| run.base + run.lo <= n < run.base + run.hi
            ==> #[trigger] marked(n) == held(run.e, span.bytes(), n - run.base),
        forall|t: NodeId| call_requires(*old(f), (t,)),
        old(buffer)@.len() >= PAGE,
    ensures
        visited(final(log)@, marked, from, run.base + run.hi, r is Some),
        r is None ==> final(buffer)@.len() == old(buffer)@.len(),
        forall|t: NodeId| call_requires(*final(f), (t,)),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "within a chunk and below 2^27; Verus has no `usize::try_from`"
)]
fn visit_list<M: Memory, B>(
    store: &Store<M>,
    run: &Stretch,
    buffer: &mut [u8],
    f: &mut impl FnMut(NodeId) -> ControlFlow<B>,
) -> Option<B> {
    let fields = Fields::of(run.e);
    let (list, _) = buffer.split_at_mut(2 * fields.count as usize);
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(span));
    store.read_aside(fields.at, list);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ls = listed(span.bytes(), count_of(run.e));
        assert(list@ == span.bytes().subrange(0, 2 * fields.count as int));
    }
    let base = run.base;
    let mut cur = run.lo;
    let mut i: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        i <= fields.count <= 2048,
        fields.count == count_of(run.e),
        list@ == span.bytes().subrange(0, 2 * fields.count as int),
        ls == listed(span.bytes(), count_of(run.e)),
        kept_as(run.e, span.bytes()),
        class_of(run.e) != BITMAP,
        run.lo <= cur <= run.hi <= CHUNK,
        base == run.base,
        run.base + CHUNK <= 0x1_0000_0000,
        from <= run.base + run.lo,
        forall|j: int| 0 <= j < i ==> #[trigger] ls[j] < cur,
        visited(log@, marked, from, base + cur, false),
        forall|n: int| run.base + run.lo <= n < run.base + run.hi
            ==> #[trigger] marked(n) == held(run.e, span.bytes(), n - run.base),
        forall|t: NodeId| call_requires(*f, (t,)),
    ensures
        visited(log@, marked, from, base + run.hi, false),
    decreases fields.count - i,
    ))]
    while i < fields.count {
        let x = le::u16_at(list, 2 * i as usize);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(list@, 2 * i as int, 2) =~= span.bytes().subrange(2 * i as int, 2 * i + 2));
            assert(x == ls[i as int]);
        }
        let x = u64::from(x);
        if x >= run.hi {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_gap(ls, i as int, cur as int, run.hi as int);
                assert forall|n: int| base + cur <= n < base + run.hi implies !#[trigger] marked(n) by {
                    assert(!ls.contains((n - base) as u16));
                }
                lemma_skip(log@, marked, from, base + cur, base + run.hi);
            }
            break;
        }
        if x >= cur {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_gap(ls, i as int, cur as int, x as int);
                assert forall|n: int| base + cur <= n < base + x implies !#[trigger] marked(n) by {
                    assert(!ls.contains((n - base) as u16));
                }
                assert(ls.contains(x as u16));
                assert(marked(base + x));
                lemma_push(log@, marked, from, base + cur, (base + x) as u32);
                *log = Ghost(log@.push((base + x) as u32));
            }
            let flow = f(NodeId::new((base + x) as u32));
            cur = x + 1;
            if let ControlFlow::Break(b) = flow {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_broke(log@, marked, from, base + cur, base + run.hi);
                }
                return Some(b);
            }
        }
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < i implies #[trigger] ls[j] < cur by {
                if j < i - 1 {
                    assert(ls[j] < ls[i - 1]);
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if i == fields.count {
            assert forall|n: int| base + cur <= n < base + run.hi implies !#[trigger] marked(n) by {
                if ls.contains((n - base) as u16) {
                    let k = choose|k: int| 0 <= k < ls.len() && ls[k] == (n - base) as u16;
                    assert(ls[k] < cur);
                }
            }
            lemma_skip(log@, marked, from, base + cur, base + run.hi);
        }
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {

/// No value of rising `ls` from `i` on lies in `[a, b)` where `ls[i] >= b`, nor before `i` where
/// those are below `a`.
proof fn lemma_gap(ls: Seq<u16>, i: int, a: int, b: int)
    requires
        crate::node::label::rising(ls),
        0 <= i < ls.len(),
        0 <= a,
        ls[i] >= b,
        forall|j: int| 0 <= j < i ==> #[trigger] ls[j] < a,
    ensures
        forall|y: int| a <= y < b ==> !#[trigger] ls.contains(y as u16),
{
    assert forall|y: int| a <= y < b implies !#[trigger] ls.contains(y as u16) by {
        assert(y < 65536);
        assert((y as u16) as int == y);
        if ls.contains(y as u16) {
            let k = choose|k: int| 0 <= k < ls.len() && ls[k] == y as u16;
            assert(ls[k] as int == y);
            if k > i {
                assert(ls[i] < ls[k]);
            } else if k < i {
                assert(ls[k] < a);
            }
        }
    }
}

} // verus!

/// Calls `f` with the nodes `run`'s bitmap marks in its stretch, rising, until it breaks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>, Ghost(marked): Ghost<Marks>, Ghost(from): Ghost<int>, Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
    requires
        store.wf(),
        span.id() == store.id(),
        span.start() == at_of(run.e),
        class_of(run.e) == BITMAP,
        kept_as(run.e, span.bytes()),
        run.lo < run.hi <= CHUNK,
        run.base + CHUNK <= 0x1_0000_0000,
        from <= run.base + run.lo,
        visited(old(log)@, marked, from, run.base + run.lo, false),
        forall|n: int| run.base + run.lo <= n < run.base + run.hi
            ==> #[trigger] marked(n) == bit_in(span.bytes(), n - run.base),
        forall|t: NodeId| call_requires(*old(f), (t,)),
        old(buffer)@.len() >= PAGE,
    ensures
        visited(final(log)@, marked, from, run.base + run.hi, r is Some),
        r is None ==> final(buffer)@.len() == old(buffer)@.len(),
        forall|t: NodeId| call_requires(*final(f), (t,)),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "within a page and below 2^27; Verus has no `usize::try_from`"
)]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn visit_bitmap<M: Memory, B>(
    store: &Store<M>,
    run: &Stretch,
    buffer: &mut [u8],
    f: &mut impl FnMut(NodeId) -> ControlFlow<B>,
) -> Option<B> {
    let fields = Fields::of(run.e);
    let first = run.lo / 8;
    let (bits, _) = buffer.split_at_mut(((run.hi - 1) / 8 + 1 - first) as usize);
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(span));
    store.read_aside(fields.at + first, bits);
    let base = run.base;
    let hi = run.hi;
    let mut x = run.lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        run.lo <= x <= hi,
        hi == run.hi <= CHUNK,
        first == run.lo / 8,
        base == run.base,
        run.base + CHUNK <= 0x1_0000_0000,
        from <= run.base + run.lo,
        bits@.len() == (hi - 1) / 8 + 1 - first,
        span.bytes().len() == PAGE,
        forall|k: int| 0 <= k < bits@.len() ==> #[trigger] bits@[k] == span.bytes()[first + k],
        visited(log@, marked, from, base + x, false),
        forall|n: int| run.base + run.lo <= n < run.base + run.hi
            ==> #[trigger] marked(n) == bit_in(span.bytes(), n - run.base),
        forall|t: NodeId| call_requires(*f, (t,)),
    decreases hi - x,
    ))]
    while x < hi {
        let byte = bits[(x / 8 - first) as usize];
        let end = (x / 8 + 1) * 8;
        let end = if end < hi { end } else { hi };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(byte == span.bytes()[(x / 8) as int]);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(span.bytes()),
            Ghost(marked),
            Ghost(from),
            Tracked(log)
        );
        let flow = byte_nodes(byte, x, end, base, f);
        if flow.is_some() {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_broke_within(log@, marked, from, base + end, base + hi);
            }
            return flow;
        }
        x = end;
    }
    None
}

/// Calls `f` with the nodes `byte`, bits of offsets from `x` to `end` of the chunk at `base`,
/// marks, rising, until it breaks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(bytes): Ghost<Seq<u8>>, Ghost(marked): Ghost<Marks>, Ghost(from): Ghost<int>, Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
    requires
        x < end <= (x / 8 + 1) * 8,
        end <= CHUNK,
        base + CHUNK <= 0x1_0000_0000,
        from <= base + x,
        bytes.len() == PAGE,
        byte == bytes[(x / 8) as int],
        visited(old(log)@, marked, from, base + x, false),
        forall|n: int| base + x <= n < base + end ==> #[trigger] marked(n) == bit_in(bytes, n - base),
        forall|t: NodeId| call_requires(*old(f), (t,)),
    ensures
        visited(final(log)@, marked, from, base + end, r is Some),
        forall|t: NodeId| call_requires(*final(f), (t,)),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "below 8 and 2^27; Verus has no `u8::try_from`"
)]
fn byte_nodes<B>(
    byte: u8,
    x: u64,
    end: u64,
    base: u64,
    f: &mut impl FnMut(NodeId) -> ControlFlow<B>,
) -> Option<B> {
    let shift = (x % 8) as u8;
    let mut pending = byte >> shift;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut k: u8 = 0;
        lemma_shifted(byte, shift);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        x < end <= (x / 8 + 1) * 8,
        end <= CHUNK,
        base + CHUNK <= 0x1_0000_0000,
        from <= base + x,
        shift == x % 8,
        bytes.len() == PAGE,
        byte == bytes[(x / 8) as int],
        k <= 8,
        x + k <= end,
        rest(pending, byte, shift, k),
        visited(log@, marked, from, base + x + k, false),
        forall|n: int| base + x <= n < base + end ==> #[trigger] marked(n) == bit_in(bytes, n - base),
        forall|t: NodeId| call_requires(*f, (t,)),
    ensures
        visited(log@, marked, from, base + x + k, false),
        x + k == end || (pending == 0 && rest(pending, byte, shift, k) && x + k <= end && k <= 8),
    decreases 8 - k,
    ))]
    while pending != 0 {
        let t = pending.trailing_zeros() as u8;
        let y = x + u64::from(t);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b0 = pending;
            lemma_lowest(pending, t);
        }
        if y >= end {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_none_before(pending, byte, shift, k, t, x as int, end as int, base as int, marked, bytes);
                lemma_skip(log@, marked, from, base + x + k, base + end);
                k = (end - x) as u8;
            }
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_none_before(pending, byte, shift, k, t, x as int, y as int, base as int, marked, bytes);
            lemma_same_byte(x as int, y as int);
            assert(marked(base + y));
            lemma_push(log@, marked, from, base + x + k, (base + y) as u32);
            *log = Ghost(log@.push((base + y) as u32));
        }
        let flow = f(NodeId::new((base + y) as u32));
        if let ControlFlow::Break(v) = flow {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_broke(log@, marked, from, base + y + 1, base + end);
            }
            return Some(v);
        }
        pending &= pending - 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_cleared(b0, pending, byte, shift, k, t);
            k = (t + 1) as u8;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if x + k != end {
            lemma_zero_bits();
            lemma_none_before(pending, byte, shift, k, 8, x as int, end as int, base as int, marked, bytes);
            lemma_skip(log@, marked, from, base + x + k, base + end);
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Calls `f` with the nodes of `part`'s stretch that have its label, rising, until it breaks.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(marked): Ghost<Marks>, Ghost(from): Ghost<int>, Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
        requires
            store.wf(),
            self.wf(store),
            part.c < 131072,
            part.lo < part.hi <= CHUNK,
            from <= part.c * CHUNK + part.lo,
            marked == (|n: int| self.has(part.label as int, n)),
            visited(old(log)@, marked, from, part.c * CHUNK + part.lo, false),
            forall|t: NodeId| call_requires(*old(f), (t,)),
            old(buffer)@.len() >= PAGE,
        ensures
            visited(final(log)@, marked, from, part.c * CHUNK + part.hi, r is Some),
            r is None ==> final(buffer)@.len() == old(buffer)@.len(),
            forall|t: NodeId| call_requires(*final(f), (t,)),
    ))]
    fn visit_chunk<M: Memory, B>(
        &self,
        store: &Store<M>,
        part: &Part,
        buffer: &mut [u8],
        f: &mut impl FnMut(NodeId) -> ControlFlow<B>,
    ) -> Option<B> {
        let c = part.c;
        let e = self.read_entry(store, part.label, c);
        let fields = Fields::of(e);
        let run = Stretch {
            e,
            base: c * CHUNK,
            lo: part.lo,
            hi: part.hi,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = part.label as int;
            assert(self.list_ok(store.id(), l, c as int));
        }
        if fields.count == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|n: int| run.base + run.lo <= n < run.base + run.hi implies !#[trigger] marked(n) by {
                    lemma_in_chunk(n, c as int);
                }
                lemma_skip(log@, marked, from, run.base + run.lo, run.base + run.hi);
            }
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked span = self.lists.borrow().tracked_borrow(list_key(l, c as int));
            assert forall|n: int| run.base + run.lo <= n < run.base + run.hi
                implies #[trigger] marked(n) == held(e, span.bytes(), n - run.base) by {
                lemma_in_chunk(n, c as int);
            }
        }
        if fields.class == BITMAP {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(span), Ghost(marked), Ghost(from), Tracked(log));
            visit_bitmap(store, &run, buffer, f)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(span), Ghost(marked), Ghost(from), Tracked(log));
            visit_list(store, &run, buffer, f)
        }
    }

    /// Calls `f` with each node `among` asks for that has its label, rising, until it breaks;
    /// returns the break value.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
        requires
            store.wf(),
            self.wf(store),
            among.from <= among.upto <= 0x1_0000_0000,
            old(log)@.len() == 0,
            forall|t: NodeId| call_requires(*old(f), (t,)),
            old(buffer)@.len() >= PAGE,
        ensures
            visited(final(log)@, |n: int| self.has(among.label as int, n), among.from as int, among.upto as int, r is Some),
            forall|t: NodeId| call_requires(*final(f), (t,)),
    ))]
    pub(crate) fn visit<M: Memory, B>(
        &self,
        store: &Store<M>,
        among: &Among,
        buffer: &mut [u8],
        f: &mut impl FnMut(NodeId) -> ControlFlow<B>,
    ) -> Option<B> {
        let label = among.label;
        let upto = among.upto;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost from = among.from as int;
            let ghost marked = |n: int| self.has(l, n);
            lemma_none(marked, from);
        }
        let mut done = among.from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            self.wf(store),
            from <= done <= upto <= 0x1_0000_0000,
            from == among.from as int,
            upto == among.upto,
            label == among.label,
            l == label as int,
            marked == (|n: int| self.has(l, n)),
            visited(log@, marked, from, done as int, false),
            forall|t: NodeId| call_requires(*f, (t,)),
            buffer@.len() == old(buffer)@.len(),
            old(buffer)@.len() >= PAGE,
        decreases upto - done,
        ))]
        while done < upto {
            let c = done / CHUNK;
            let base = c * CHUNK;
            let end = base + CHUNK;
            let hi = if end < upto { end } else { upto };
            let part = Part {
                label,
                c,
                lo: done - base,
                hi: hi - base,
            };
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(marked), Ghost(from), Tracked(log));
            let flow = self.visit_chunk(store, &part, buffer, f);
            if flow.is_some() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_broke_within(log@, marked, from, hi as int, upto as int);
                }
                return flow;
            }
            done = hi;
        }
        None
    }
}
