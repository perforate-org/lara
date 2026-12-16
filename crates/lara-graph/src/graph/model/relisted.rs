//! A node that laid its list anew holds the graph as it was.

use super::*;
use crate::record::{fresh_list, relisted};
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;

verus! {

/// A store where node `n` laid its list anew, its heads now `later`, holds the same graph:
/// every bucket carried where it was, and the same edges.
pub(in crate::graph) proof fn lemma_relisted<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, later: Seq<Head>, key: Key)
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        relisted(after, before, labels, n, heads[n], later),
    ensures
        sound(after, labels, heads.update(n, later)),
        forall|d: Direction| #[trigger] half(after, labels, heads.update(n, later), d) == half(before, labels, heads, d),
        marks_kept(after, before),
        labeled(labels, heads) ==> labeled(labels, heads.update(n, later)),
        forall|m: int| 0 <= m < heads.len() && m != n ==> #[trigger] places(after, m) == places(before, m)
            && after.record_bytes(m) == before.record_bytes(m),
        forall|m: int, j: int| is_at(heads, m, j) ==> #[trigger] carried(after, before, labels, heads.update(n, later), heads, m, j, j),
        stays_at(after, before, heads.update(n, later), heads, n, key, 0),
{
    let hs = heads.update(n, later);
    assert(hs[n] == later);
    assert forall|m: int| 0 <= m < before.nodes() implies #[trigger] mark_of(after, m) == mark_of(before, m) && tail_of(after, m) == tail_of(before, m) by {
        if m == n {
            assert(node_ok(before, labels, heads, n));
            assert(after.record_bytes(n).subrange(RECORD as int, NODE_RECORD as int)[0] == mark_of(after, n));
        }
    }
    let ca = contents(after, labels, n, later);
    let cb = contents(before, labels, n, heads[n]);
    assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] places(after, m) == places(before, m)
        && after.record_bytes(m) == before.record_bytes(m)
        && forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
        lemma_list_apart(after, before, labels, heads, n, m);
    }
    // Every bucket is one of `heads`, carried where it was.
    assert forall|m: int, i: int| is_at(heads, m, i) implies #[trigger] carried(after, before, labels, hs, heads, m, i, i) by {
        if m == n {
            assert(ca[i] == cb[i]);
            lemma_made_moved(after, before, labels, heads, n, later, (i, i));
        } else {
            assert(hs[m] == heads[m]);
            lemma_made_other(after, before, labels, heads, n, (m, i));
        }
    }
    // Each node is right.
    assert forall|m: int| 0 <= m < hs.len() implies #[trigger] node_ok(after, labels, hs, m) by {
        if m == n {
            assert forall|i: int| 0 <= i < hs[m].len() implies
                #[trigger] bucket_at(after, hs, m, i).ok(after, m, width_at(labels, hs, m, i)) by {
                assert(is_at(heads, m, i));
                assert(carried(after, before, labels, hs, heads, m, i, i));
            }
        } else {
            assert forall|j: int| 0 <= j < heads[m].len() implies #[trigger] carried(after, before, labels, hs, heads, m, j, j) by {
                assert(is_at(heads, m, j));
            }
            lemma_made_node(after, before, labels, heads, n, later, m);
        }
    }
    // And apart.
    assert forall|n1: int, i1: int, n2: int, i2: int, x: nat|
        is_at(hs, n1, i1) && is_at(hs, n2, i2) && (n1 != n2 || i1 != i2)
            && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] set_at(after, hs, n2, i2).contains(x) by {
        assert(is_at(heads, n1, i1));
        assert(is_at(heads, n2, i2));
        assert(carried(after, before, labels, hs, heads, n1, i1, i1));
        assert(carried(after, before, labels, hs, heads, n2, i2, i2));
    }
    assert forall|n1: int, i1: int, n2: int, x: nat|
        is_at(hs, n1, i1) && 0 <= n2 < hs.len() && #[trigger] set_at(after, hs, n1, i1).contains(x)
            implies !#[trigger] listed_at(after, n2, x as int) by {
        assert(is_at(heads, n1, i1));
        assert(carried(after, before, labels, hs, heads, n1, i1, i1));
        assert(set_at(before, heads, n1, i1).contains(x));
        lemma_set_owned(before, labels, heads, n1, i1);
        assert(before.owned().contains_key(x));
        if n2 == n {
            assert(!listed_at(before, n, x as int));
            if listed_at(after, n, x as int) {
                assert(in_list(after.owned(), after.record_bytes(n), x as int));
                assert(in_list(before.owned(), before.record_bytes(n), x as int) || !before.owned().contains_key((x as int) as nat));
            }
        } else {
            assert(places(after, n2) == places(before, n2));
            assert(listed_at(after, n2, x as int) == listed_at(before, n2, x as int));
        }
    }
    lemma_lists_apart(after, before, labels, heads, n);
    // The edges are as they were.
    assert forall|d: Direction| #[trigger] half(after, labels, hs, d) == half(before, labels, heads, d) by {
        let f = |m: int, i: int| half_at(after, labels, hs, d, m, i);
        let g = |m: int, j: int| half_at(before, labels, heads, d, m, j);
        let lens = |m: int| heads[m].len() as int;
        let lens2 = |m: int| hs[m].len() as int;
        assert forall|m: int, i: int| 0 <= m < heads.len() && 0 <= i < lens(m) implies #[trigger] f(m, i) == g(m, i) by {
            assert(is_at(heads, m, i));
            assert(carried(after, before, labels, hs, heads, m, i, i));
        }
        lemma_rows_same(f, g, lens, heads.len() as int);
        assert forall|m: int| 0 <= m < heads.len() implies #[trigger] lens2(m) == lens(m) by {}
        lemma_rows_lens(f, lens, lens2, heads.len() as int);
    }
    if labeled(labels, heads) {
        assert forall|m: int, i: int| is_at(hs, m, i) implies #[trigger] labels.used(hs[m][i].spec_key().label_of()) by {
            assert(is_at(heads, m, i));
            assert(carried(after, before, labels, hs, heads, m, i, i));
        }
    }
    assert forall|j: int| 0 <= j < heads[n].len()
        implies hs[n][#[trigger] moved_to(hs, heads, (n, j), (n, 0))].spec_key() == heads[n][j].spec_key() by {
        assert(is_at(heads, n, j));
        assert(carried(after, before, labels, hs, heads, n, j, j));
    }
    assert forall|m: int, j: int| is_at(heads, m, j) && !(m == n && heads[m][j].spec_key() == key)
        implies roomy_moved(after, before, hs, heads, (m, j), #[trigger] moved_to(hs, heads, (m, j), (n, 0))) by {
        assert(carried(after, before, labels, hs, heads, m, j, j));
    }
    assert forall|m: int| 0 <= m < heads.len() && m != n implies #[trigger] hs[m] == heads[m] by {}
}

/// Node `n` widened its head `j`, of `key`, to `wide` by laying its list anew: the heads it
/// now has, with which the graph is the same and `key` still at `j`.
pub(in crate::graph) proof fn lemma_widened<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, at: (int, int), key: Key, wide: Bucket) -> (later: Seq<Head>)
    requires
        sound(before, labels, heads),
        is_at(heads, at.0, at.1),
        heads[at.0][at.1].spec_key() == key,
        exists|later: Seq<Head>| {
            &&& #[trigger] relisted(after, before, labels, at.0, heads[at.0], later)
            &&& later[at.1] == wide.head_of()
            &&& places(after, at.0)[at.1] == wide.place_of()
        },
    ensures
        relisted(after, before, labels, at.0, heads[at.0], later),
        later[at.1] == wide.head_of(),
        places(after, at.0)[at.1] == wide.place_of(),
        sound(after, labels, heads.update(at.0, later)),
        forall|d: Direction| #[trigger] half(after, labels, heads.update(at.0, later), d) == half(before, labels, heads, d),
        marks_kept(after, before),
        labeled(labels, heads) ==> labeled(labels, heads.update(at.0, later)),
        forall|m: int| 0 <= m < heads.len() && m != at.0 ==> #[trigger] places(after, m) == places(before, m)
            && after.record_bytes(m) == before.record_bytes(m),
        forall|m: int, i: int| is_at(heads, m, i) ==> #[trigger] carried(after, before, labels, heads.update(at.0, later), heads, m, i, i),
        stays_at(after, before, heads.update(at.0, later), heads, at.0, key, 0),
        has_key(heads.update(at.0, later), at.0, key),
        key_at(heads.update(at.0, later), at.0, key) == at.1,
        carried(after, before, labels, heads.update(at.0, later), heads, at.0, at.1, at.1),
        is_at(heads.update(at.0, later), at.0, at.1) && later[at.1].spec_key() == key,
        wide == Bucket::of(wide.place_of(), wide.head_of()),
{
    let (n, j) = at;
    let later = choose|later: Seq<Head>| {
        &&& #[trigger] relisted(after, before, labels, n, heads[n], later)
        &&& later[j] == wide.head_of()
        &&& places(after, n)[j] == wide.place_of()
    };
    lemma_relisted(after, before, labels, heads, n, later, key);
    assert(carried(after, before, labels, heads.update(n, later), heads, n, j, j));
    lemma_key_at(after, labels, heads.update(n, later), n, j);
    wide.lemma_parts();
    later
}


/// Node `n`'s list laid anew, every other node's record as it was: no two nodes list one byte.
pub(super) proof fn lemma_lists_apart<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int)
    requires
        sound(before, labels, heads),
        0 <= n < heads.len(),
        fresh_list(after.owned(), after.record_bytes(n), before.owned(), before.record_bytes(n)),
        forall|m: int| 0 <= m < heads.len() && m != n ==> #[trigger] places(after, m) == places(before, m)
            && after.record_bytes(m) == before.record_bytes(m)
            && forall|x: int| #[trigger] listed_at(after, m, x) == listed_at(before, m, x),
    ensures
        forall|n1: int, n2: int, x: int|
            0 <= n1 < heads.len() && 0 <= n2 < heads.len() && n1 != n2 && #[trigger] listed_at(after, n1, x)
                ==> !#[trigger] listed_at(after, n2, x),
{
    assert forall|n1: int, n2: int, x: int|
        0 <= n1 < heads.len() && 0 <= n2 < heads.len() && n1 != n2 && #[trigger] listed_at(after, n1, x)
            implies !#[trigger] listed_at(after, n2, x) by {
        if n1 == n {
            assert(places(after, n2) == places(before, n2));
            assert(in_list(after.owned(), after.record_bytes(n), x));
            assert(in_list(before.owned(), before.record_bytes(n), x) || !before.owned().contains_key(x as nat));
            if listed_at(after, n2, x) {
                assert(listed_at(before, n2, x));
                lemma_listed_owned(before, labels, heads, n2, x);
                if in_list(before.owned(), before.record_bytes(n), x) {
                    assert(listed_at(before, n, x));
                }
            }
        } else if n2 == n {
            assert(places(after, n1) == places(before, n1));
            assert(listed_at(before, n1, x));
            lemma_listed_owned(before, labels, heads, n1, x);
            if listed_at(after, n2, x) {
                assert(in_list(after.owned(), after.record_bytes(n), x));
                assert(in_list(before.owned(), before.record_bytes(n), x) || !before.owned().contains_key(x as nat));
                if in_list(before.owned(), before.record_bytes(n), x) {
                    assert(listed_at(before, n, x));
                }
            }
        } else {
            assert(places(after, n1) == places(before, n1));
            assert(places(after, n2) == places(before, n2));
            assert(listed_at(before, n1, x));
        }
    }
}

} // verus!
