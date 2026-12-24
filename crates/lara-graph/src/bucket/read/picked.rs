//! The values of a bucket's edges to one node, in storage order, and the steps that find them:
//! past the leaves of a hub that cannot hold them, and through a chunk read into the buffer.

#[cfg(verus_keep_ghost)]
use super::Values;
#[cfg(verus_keep_ghost)]
use super::ascend::kept;
#[cfg(verus_keep_ghost)]
use super::{BUFFER, chunk_targets, holds_part, target_at, value_at, value_read};
use super::{Chunk, Cursor, VALUES};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::{bucket_edges, lemma_values_wide};
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
#[cfg(verus_keep_ghost)]
use crate::store::PAGE;
use crate::store::Store;
use crate::store::le;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The values of the edges of `es` to `t`, in order.
pub(crate) open spec fn picked(es: Seq<(u32, Seq<u8>)>, t: u32) -> Seq<Seq<u8>>
    decreases es.len(),
{
    if es.len() == 0 {
        Seq::empty()
    } else if es.last().0 == t {
        picked(es.drop_last(), t).push(es.last().1)
    } else {
        picked(es.drop_last(), t)
    }
}

/// The edges to `t` carry each value as often as the values picked hold it.
pub(crate) proof fn lemma_picked_count(es: Seq<(u32, Seq<u8>)>, t: u32)
    ensures
        forall|v: Seq<u8>| #[trigger] picked(es, t).to_multiset().count(v) == es.to_multiset().count((t, v)),
    decreases es.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    if es.len() > 0 {
        let rest = es.drop_last();
        lemma_picked_count(rest, t);
        assert(es =~= rest.push(es.last()));
        assert forall|v: Seq<u8>| #[trigger] picked(es, t).to_multiset().count(v) == es.to_multiset().count((t, v)) by {
            assert(rest.push(es.last()).to_multiset() == rest.to_multiset().insert(es.last()));
            if es.last().0 == t {
                assert(picked(es, t) == picked(rest, t).push(es.last().1));
                assert(picked(rest, t).push(es.last().1).to_multiset() == picked(rest, t).to_multiset().insert(es.last().1));
                assert(es.last() == (t, es.last().1));
            } else {
                assert(es.last() != (t, v));
            }
        }
    } else {
        assert(picked(es, t).to_multiset() =~= Multiset::empty());
        assert(es.to_multiset() =~= Multiset::empty());
    }
}

/// The values picked are as wide as the edges' values.
pub(crate) proof fn lemma_picked_wide(es: Seq<(u32, Seq<u8>)>, t: u32, w: int)
    requires
        forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k]).1.len() == w,
    ensures
        forall|k: int| 0 <= k < picked(es, t).len() ==> (#[trigger] picked(es, t)[k]).len() == w,
        picked(es, t).len() <= es.len(),
    decreases es.len(),
{
    if es.len() > 0 {
        let rest = es.drop_last();
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]).1.len() == w by {
            assert(rest[k] == es[k]);
        }
        lemma_picked_wide(rest, t, w);
        assert(es.last() == es[es.len() - 1]);
    }
}

/// The values picked from `a + b` are `a`'s, then `b`'s.
pub(super) proof fn lemma_picked_add(a: Seq<(u32, Seq<u8>)>, b: Seq<(u32, Seq<u8>)>, t: u32)
    ensures
        picked(a + b, t) == picked(a, t) + picked(b, t),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(picked(a, t) + picked(b, t) =~= picked(a, t));
    } else {
        let rest = b.drop_last();
        lemma_picked_add(a, rest, t);
        assert((a + b).drop_last() =~= a + rest);
        assert((a + b).last() == b.last());
        if b.last().0 == t {
            assert(picked(a, t) + picked(rest, t).push(b.last().1)
                =~= (picked(a, t) + picked(rest, t)).push(b.last().1));
        }
    }
}

/// Each of `c`'s edges, all to `t` and without values, is picked after `a`'s, adding nothing
/// to their bytes.
proof fn lemma_picked_bare(a: Seq<(u32, Seq<u8>)>, c: Seq<(u32, Seq<u8>)>, t: u32)
    requires
        forall|i: int| 0 <= i < c.len() ==> (#[trigger] c[i]).0 == t && c[i].1.len() == 0,
    ensures
        picked(a + c, t).len() == picked(a, t).len() + c.len(),
        picked(a + c, t).flatten() == picked(a, t).flatten(),
    decreases c.len(),
{
    if c.len() == 0 {
        assert(a + c =~= a);
    } else {
        let rest = c.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).0 == t && rest[i].1.len() == 0 by {
            assert(rest[i] == c[i]);
        }
        lemma_picked_bare(a, rest, t);
        assert((a + c).drop_last() =~= a + rest);
        assert((a + c).last() == c.last());
        assert(c.last() == c[c.len() - 1]);
        let ghost before = picked(a + rest, t);
        before.lemma_flatten_push(c.last().1);
        assert(before.flatten() + c.last().1 =~= before.flatten());
    }
}

/// No values are picked from edges none of which goes to `t`.
pub(super) proof fn lemma_picked_none(es: Seq<(u32, Seq<u8>)>, t: u32)
    requires
        forall|i: int| 0 <= i < es.len() ==> #[trigger] es[i].0 != t,
    ensures
        picked(es, t) == Seq::<Seq<u8>>::empty(),
    decreases es.len(),
{
    if es.len() > 0 {
        let rest = es.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i].0 != t by {
            assert(rest[i] == es[i]);
        }
        lemma_picked_none(rest, t);
        assert(es.last() == es[es.len() - 1]);
    }
}

/// The values picked from `b`, which begins with `a` and holds each edge to `t` as often as
/// `a`, are `a`'s.
proof fn lemma_picked_same(a: Seq<(u32, Seq<u8>)>, b: Seq<(u32, Seq<u8>)>, t: u32)
    requires
        a.len() <= b.len(),
        b.take(a.len() as int) == a,
        forall|v: Seq<u8>| #[trigger] b.to_multiset().count((t, v)) == a.to_multiset().count((t, v)),
    ensures
        picked(b, t) == picked(a, t),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let c = b.skip(a.len() as int);
    assert(b =~= a + c);
    vstd::seq_lib::lemma_multiset_commutative(a, c);
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i].0 != t by {
        if c[i].0 == t {
            let v = c[i].1;
            assert(c[i] == (t, v));
            assert(c.contains((t, v)));
            assert(c.to_multiset().count((t, v)) > 0);
            assert(b.to_multiset().count((t, v)) == a.to_multiset().count((t, v)) + c.to_multiset().count((t, v)));
        }
    }
    lemma_picked_none(c, t);
    lemma_picked_add(a, c, t);
    assert(picked(a, t) + Seq::<Seq<u8>>::empty() =~= picked(a, t));
}

/// A run of empty values flattens to none.
pub(super) proof fn lemma_flat_empty(s: Seq<Seq<u8>>)
    requires
        forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k]).len() == 0,
    ensures
        s.flatten() == Seq::<u8>::empty(),
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.drop_first();
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]).len() == 0 by {
            assert(rest[k] == s[k + 1]);
        }
        lemma_flat_empty(rest);
        assert(s[0] + rest.flatten() =~= Seq::<u8>::empty());
    }
}

/// No more values are picked than there are edges.
pub(super) proof fn lemma_picked_len(es: Seq<(u32, Seq<u8>)>, t: u32)
    ensures
        picked(es, t).len() <= es.len(),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_picked_len(es.drop_last(), t);
    }
}

} // verus!

/// Moves `cursor` past what it need not read for the edges to `sought.0`, values of `sought.1`
/// bytes: through a hub, the leaves whose edges all go below, and, without values, those that
/// hold edges to `sought.0` alone, returning how many of those there are; none when no edge
/// left goes to `sought.0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        old(cursor).wf(store, node, model, buffer@),
        bucket_edges(store, old(cursor).bucket, model).len() <= u32::MAX,
        sought.1 == model.size(),
    ensures
        final(cursor).wf(store, node, model, buffer@),
        final(cursor).bucket == old(cursor).bucket,
        0 <= final(cursor).left(store) <= old(cursor).left(store),
        r is None ==> picked(bucket_edges(store, old(cursor).bucket, model), sought.0)
            == picked(old(cursor).done(store, model), sought.0),
        r matches Some(n) ==> picked(final(cursor).done(store, model), sought.0).len()
            == picked(old(cursor).done(store, model), sought.0).len() + n,
        r is Some ==> picked(final(cursor).done(store, model), sought.0).flatten()
            == picked(old(cursor).done(store, model), sought.0).flatten(),
))]
pub(super) fn seek<M: Memory>(
    cursor: &mut Cursor,
    store: &Store<M>,
    buffer: &[u8],
    sought: (u32, usize),
) -> Option<usize> {
    let (target, width) = sought;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = cursor.done(store, model);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    cursor.pass_below(store, buffer, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        let ghost passed = cursor.done(store, model);
        assert forall|v: Seq<u8>| #[trigger] passed.to_multiset().count((target, v))
            == before.to_multiset().count((target, v)) by {
            assert(kept(passed, target as int, (target, v)) == kept(before, target as int, (target, v)));
        }
        lemma_picked_same(before, passed, target);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let past = cursor.beyond(store, buffer, target);
    if past {
        #[cfg(verus_keep_ghost)]
        proof! {
            let ghost done = cursor.done(store, model);
            let ghost all = bucket_edges(store, cursor.bucket, model);
            cursor.lemma_rest(store, node, model, buffer@);
            cursor.lemma_done_bounded(store, node, model, buffer@);
            assert forall|v: Seq<u8>| #[trigger] all.to_multiset().count((target, v))
                == done.to_multiset().count((target, v)) by {
                assert((target, v).0 < cursor.floor(store));
            }
            lemma_picked_same(done, all, target);
        }
        return None;
    }
    if width == 0 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ahead = cursor.done(store, model);
            cursor.lemma_done_bounded(store, node, model, buffer@);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        let alone = cursor.pass_alone(store, buffer, target);
        #[cfg(verus_keep_ghost)]
        proof! {
            let ghost all = bucket_edges(store, cursor.bucket, model);
            let ghost passed = cursor.done(store, model);
            let ghost bare = passed.skip(ahead.len() as int);
            cursor.lemma_done_bounded(store, node, model, buffer@);
            lemma_values_wide(store, node, cursor.bucket, model);
            assert(passed =~= ahead + bare);
            assert forall|i: int| 0 <= i < bare.len() implies (#[trigger] bare[i]).0 == target && bare[i].1.len() == 0 by {
                assert(bare[i] == passed[ahead.len() + i]);
                assert(passed[ahead.len() + i] == all[ahead.len() + i]);
            }
            lemma_picked_bare(ahead, bare, target);
            lemma_picked_len(passed, target);
        }
        return Some(alone);
    }
    Some(0)
}

/// Appends the value of each of the chunk's edges in the read buffer to `target`,
/// of `sizes.1` bytes, to `out`, after those `done` picked, and returns how many there are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(o): Ghost<Seq<u8>>, Ghost(done): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>
    requires
        bytes@.len() == BUFFER,
        sizes.0.len <= 2048,
        sizes.0.ids.off(sizes.0.len as int) <= PAGE,
        VALUES + sizes.1 * sizes.0.len <= BUFFER,
        sizes.1 <= 32,
        part.len() == sizes.0.len,
        holds_part(bytes@, part, Values::Read(sizes.1), sizes.0.ids),
        old(out)@ == o + picked(done, target).flatten(),
    ensures
        final(out)@ == o + picked(done + part, target).flatten(),
        r + picked(done, target).len() == picked(done + part, target).len(),
))]
pub(super) fn pick_chunk(
    bytes: &[u8],
    sizes: (Chunk, usize),
    target: u32,
    out: &mut Vec<u8>,
) -> usize {
    let (chunk, width) = sizes;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (n, ids) = (chunk.len, chunk.ids);
        assert(width * n >= 0 && width * 0 == 0) by (nonlinear_arith)
            requires width >= 0, n >= 0;
        assert(done + part.take(0) =~= done);
    }
    let mut targets = chunk.targets(bytes);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(targets@ =~= targets@.skip(0));
    }
    let mut values = le::slice(bytes, VALUES, width * chunk.len);
    let mut found: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut i: int = 0;
    }
    // Bound: slice: the part lies in `words`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        0 <= i <= n <= 2048 && VALUES + width * n <= BUFFER && width <= 32 && bytes@.len() == BUFFER,
        part.len() == n,
        holds_part(bytes@, part, Values::Read(width), ids),
        targets@ == chunk_targets(bytes@, n as int, ids).skip(i),
        values@ == bytes@.subrange(VALUES + width * i, VALUES + width * n),
        out@ == o + picked(done + part.take(i), target).flatten(),
        found + picked(done, target).len() == picked(done + part.take(i), target).len() && found <= i,
    ensures
        i == n,
        out@ == o + picked(done + part.take(i), target).flatten(),
        found + picked(done, target).len() == picked(done + part.take(i), target).len(),
    decreases n - i,
    ))]
    #[expect(clippy::while_let_loop, reason = "Verus has no while let")]
    loop {
        let Some((t, rest)) = targets.split_first() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if i < n {
                    assert(targets@.len() == n - i);
                    assert(false);
                }
            }
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(width * i + width <= width * n) by (nonlinear_arith)
                requires i < n, width >= 0;
            assert(width * (i + 1) == width * i + width) by (nonlinear_arith);
        }
        let (value, others) = le::split(values, width);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost seen = done + part.take(i);
            let ghost now = done + part.take(i + 1);
            assert(target_at(bytes@, i, ids) == t);
            assert(value_read(bytes@, i, Values::Read(width), part[i].1));
            assert(value@ =~= value_at(bytes@, i, width as int));
            assert(part[i] == (t, value@));
            assert(now =~= seen.push(part[i]));
            assert(now.drop_last() =~= seen);
            assert(now.last() == part[i]);
        }
        if t == target {
            if width != 0 {
                out.extend_from_slice(value);
            }
            found += 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use Seq::lemma_flatten_push;
                assert(picked(now, target) == picked(seen, target).push(value@));
                if width == 0 {
                    assert(value@ =~= Seq::<u8>::empty());
                }
                assert(picked(now, target).flatten() == picked(seen, target).flatten() + value@);
                assert(out@ =~= o + picked(now, target).flatten());
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(picked(now, target) == picked(seen, target));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rest@ =~= chunk_targets(bytes@, n as int, ids).skip(i + 1));
            assert(others@ =~= bytes@.subrange(VALUES + width * (i + 1), VALUES + width * n));
            i = i + 1;
        }
        targets = rest;
        values = others;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(part.take(n as int) =~= part);
    }
    found
}
