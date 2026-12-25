//! The rows of the edges whose values one kind of number keeps, each side apart: a graph's edges
//! are checked a class at a time, so that rows of narrow values stay small.

use super::rows::{Row, alive, grouped, loops_in, same, sorted};
#[cfg(verus_keep_ghost)]
use super::rows::{
    edge, edges, lemma_edges_held, lemma_edges_len, lemma_edges_push, mirrored, row_ok, rows_ok,
};
use crate::bucket::Bucket;
use crate::bucket::read::collect;
use crate::edge::{Direction, Key};
#[cfg(verus_keep_ghost)]
use crate::edge::{MAX_WIDTH, Width};
#[cfg(verus_keep_ghost)]
use crate::graph::count::loops;
#[cfg(verus_keep_ghost)]
use crate::graph::model::{Edge, edge_of, edges_from, mirror};
#[cfg(verus_keep_ghost)]
use crate::node::NodeState;
use crate::store::Store;
use crate::store::memory::Memory;
use crate::store::spell::Keep;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use collect::spelled;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The edges bucket `b` of node `n`, its values of `model`, holds, if its direction is `d`.
pub(in crate::graph::nodes) open spec fn held_by<M: Memory>(store: &Store<M>, b: Bucket, model: Width, n: int, d: Direction) -> Multiset<Edge> {
    let key = b.head_of().spec_key();
    if key.direction_of() == d {
        edges_from(n, key, b.edges_in(store, model))
    } else {
        Multiset::empty()
    }
}

/// Both ends of `x` are among the nodes, whose marks are `marks`, and neither is deleted.
pub(in crate::graph::nodes) open spec fn ends_kept(x: Edge, marks: Seq<u8>) -> bool {
    &&& x.0 < marks.len() && x.2 < marks.len()
    &&& NodeState::of_mark(marks[x.0 as int]) != NodeState::Deleted
    &&& NodeState::of_mark(marks[x.2 as int]) != NodeState::Deleted
}

/// The edges the out-buckets hold, `s.0`, are those the in-buckets do, `s.1`; the undirected
/// ones, `s.2`, are held as often as their mirrors; and every edge has its ends among the nodes,
/// whose marks are `marks`, neither deleted.
pub(super) open spec fn matched(s: (Multiset<Edge>, Multiset<Edge>, Multiset<Edge>), marks: Seq<u8>) -> bool {
    &&& s.0 == s.1
    &&& forall|x: Edge| #[trigger] s.2.count(x) == s.2.count(mirror(x))
    &&& forall|x: Edge| #[trigger] s.0.count(x) > 0 ==> ends_kept(x, marks)
    &&& forall|x: Edge| #[trigger] s.2.count(x) > 0 ==> ends_kept(x, marks)
}

/// One edge more in `m` and its mirror in `n` keep `n` the mirror of `m`.
proof fn lemma_mirrored_insert(m: Multiset<Edge>, n: Multiset<Edge>, e: Edge)
    requires
        mirrored(m, n),
    ensures
        mirrored(m.insert(e), n.insert(mirror(e))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|x: Edge| #[trigger] n.insert(mirror(e)).count(x) == m.insert(e).count(mirror(x)) by {
        assert(mirror(mirror(x)) == x);
        assert(mirror(mirror(e)) == e);
    }
}

/// The mirrors of edges held as often as their own mirrors are those edges.
proof fn lemma_mirrors_alike(m: Multiset<Edge>, n: Multiset<Edge>)
    requires
        mirrored(m, n),
        forall|x: Edge| #[trigger] m.count(x) == m.count(mirror(x)),
    ensures
        n == m,
{
    assert forall|x: Edge| #[trigger] n.count(x) == m.count(x) by {
        assert(m.count(x) == m.count(mirror(x)));
    }
    assert(n =~= m);
}

} // verus!

/// Whether an edge's rows are kept from its other end too: those of an undirected edge are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Turn {
    /// Only the edge's rows, as its bucket holds it.
    Kept,
    /// Its mirror's rows too.
    Mirrored,
}

/// Appends the rows of the edges `pairs` spells, `es`, held at node `from.0` in its bucket of key
/// `from.1` with values of `from.2` bytes, to `rows`; with [`Turn::Mirrored`], each one's mirror to
/// `mirrors` too.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(es): Ghost<Seq<(u32, Seq<u8>)>>
    requires
        spelled(pairs@, 0, es, from.2 as int),
        N::holds(from.2 as nat),
        rows_ok(old(rows)@),
        rows_ok(old(mirrors)@),
        turn is Mirrored ==> mirrored(edges(old(rows)@), edges(old(mirrors)@)),
    ensures
        rows_ok(final(rows)@),
        rows_ok(final(mirrors)@),
        edges(final(rows)@) == edges(old(rows)@).add(edges_from(from.0 as int, from.1, es)),
        turn is Kept ==> final(mirrors)@ == old(mirrors)@,
        turn is Mirrored ==> mirrored(edges(final(rows)@), edges(final(mirrors)@)),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn push_rows<N: Keep>(
    pairs: &[(u32, N)],
    from: (u32, Key, u8),
    turn: Turn,
    rows: &mut Vec<Row<N>>,
    mirrors: &mut Vec<Row<N>>,
) {
    let (n, key, size) = from;
    let label = key.label();
    let into = matches!(key.direction(), Direction::Incoming);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost r0 = rows@;
        let ghost m0 = mirrors@;
        assert(es.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= pairs@.len() == es.len(),
            spelled(pairs@, 0, es, size as int),
            N::holds(size as nat),
            label == key.label_of(),
            into == (key.direction_of() == Direction::Incoming),
            rows_ok(rows@),
            rows_ok(mirrors@),
            edges(rows@) == edges(r0).add(edges_from(n as int, key, es.take(k as int))),
            turn is Kept ==> mirrors@ == m0,
            turn is Mirrored ==> mirrored(edges(rows@), edges(mirrors@)),
        decreases pairs@.len() - k,
    ))]
    while k < pairs.len() {
        let (t, v) = pairs[k];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost e = es[k as int];
            assert(pairs@[0 + k as int] == pairs@[k as int]);
            let ghost before = rows@;
        }
        let row = if into {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(e.1));
            Row::new(t, n, label, size, v)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(e.1));
            Row::new(n, t, label, size, v)
        };
        rows.push(row);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert(row_ok(rows@.last()));
            assert(rows_ok(rows@)) by {
                assert forall|l: int| 0 <= l < rows@.len() implies row_ok(#[trigger] rows@[l]) by {
                    if l < before.len() {
                        assert(rows@[l] == before[l]);
                    }
                }
            }
            assert(edge(row) == edge_of(n as int, key, e));
            assert(es.take(k + 1).drop_last() =~= es.take(k as int));
            lemma_edges_push(before, row);
            assert(edges(rows@) =~= edges(r0).add(edges_from(n as int, key, es.take(k + 1))));
        }
        if matches!(turn, Turn::Mirrored) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost had = mirrors@;
                lemma_mirrored_insert(edges(before), edges(had), edge(row));
            }
            let turned = row.mirror();
            mirrors.push(turned);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_edges_push(had, turned);
                assert forall|l: int| 0 <= l < mirrors@.len() implies row_ok(#[trigger] mirrors@[l]) by {
                    if l < had.len() {
                        assert(mirrors@[l] == had[l]);
                    }
                }
            }
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(es.take(es.len() as int) =~= es);
    }
}

/// The rows of the edges whose values `N` keeps, each side apart.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Class<N> {
    /// The edges as the out-buckets hold them.
    out: Vec<Row<N>>,
    /// As the in-buckets hold them.
    into: Vec<Row<N>>,
    /// As the undirected buckets hold them.
    both: Vec<Row<N>>,
    /// The mirrors of those.
    mirrors: Vec<Row<N>>,
    /// A bucket's edges, read.
    pairs: Vec<(u32, N)>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<N: Keep> Class<N> {
    /// The edges of direction `d`.
    pub(super) closed spec fn side(self, d: Direction) -> Multiset<Edge> {
        match d {
            Direction::Outgoing => edges(self.out@),
            Direction::Incoming => edges(self.into@),
            Direction::Undirected => edges(self.both@),
        }
    }

    /// The edges of the out-buckets, the in-buckets and the undirected ones.
    pub(super) open spec fn sides(self) -> (Multiset<Edge>, Multiset<Edge>, Multiset<Edge>) {
        (self.side(Direction::Outgoing), self.side(Direction::Incoming), self.side(Direction::Undirected))
    }

    /// Every row spells its value, and the mirrors are those of the undirected edges.
    pub(super) closed spec fn wf(self) -> bool {
        &&& rows_ok(self.out@)
        &&& rows_ok(self.into@)
        &&& rows_ok(self.both@)
        &&& rows_ok(self.mirrors@)
        &&& mirrored(edges(self.both@), edges(self.mirrors@))
    }

    /// The value of every edge is of a width `N` keeps.
    pub(super) proof fn lemma_held(self)
        requires
            self.wf(),
        ensures
            forall|d: Direction, x: Edge| #[trigger] self.side(d).count(x) > 0 ==> N::holds(x.3.len()),
    {
        assert forall|d: Direction, x: Edge| #[trigger] self.side(d).count(x) > 0 implies N::holds(x.3.len()) by {
            match d {
                Direction::Outgoing => lemma_edges_held(self.out@, x),
                Direction::Incoming => lemma_edges_held(self.into@, x),
                Direction::Undirected => lemma_edges_held(self.both@, x),
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<N: Keep> Class<N> {
    /// No rows.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.wf(),
            forall|d: Direction| #[trigger] r.side(d) == Multiset::<Edge>::empty(),
    ))]
    pub(super) fn new() -> Self {
        let r = Self {
            out: Vec::new(),
            into: Vec::new(),
            both: Vec::new(),
            mirrors: Vec::new(),
            pairs: Vec::new(),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert(mirrored(edges(r.both@), edges(r.mirrors@)));
        }
        r
    }

    /// Adds the rows of `bucket`'s edges, at node `at.0`, their values of `at.1` bytes, read
    /// through `buffer`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(model): Ghost<Width>
        requires
            old(self).wf(),
            store.wf(),
            bucket.ok(store, at.0 as int, model),
            at.1 == model.size(),
            at.1 <= MAX_WIDTH,
            N::holds(at.1 as nat),
        ensures
            final(self).wf(),
            forall|d: Direction| #[trigger] final(self).side(d)
                == old(self).side(d).add(held_by(store, *bucket, model, at.0 as int, d)),
    ))]
    pub(super) fn take<M: Memory>(
        &mut self,
        store: &Store<M>,
        bucket: &Bucket,
        at: (u32, u8),
        buffer: &mut Vec<u8>,
    ) {
        let (n, size) = at;
        let key = bucket.key();
        self.pairs.clear();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost es = bucket.edges_in(store, model);
            let ghost was = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n as int), Ghost(model));
        collect::collect(bucket, store, buffer, usize::from(size), &mut self.pairs);
        let (rows, turn) = match key.direction() {
            Direction::Outgoing => (&mut self.out, Turn::Kept),
            Direction::Incoming => (&mut self.into, Turn::Kept),
            Direction::Undirected => (&mut self.both, Turn::Mirrored),
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(es));
        push_rows(&self.pairs, (n, key, size), turn, rows, &mut self.mirrors);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert forall|d: Direction| #[trigger] self.side(d)
                == was.side(d).add(held_by(store, *bucket, model, n as int, d)) by {
                assert(was.side(d).add(Multiset::empty()) =~= was.side(d));
            }
        }
    }

    /// Whether the sides agree, the nodes' marks being `marks`: the out-buckets hold the edges
    /// the in-buckets do, each undirected edge is held as often from both ends, and every edge
    /// has both ends among the nodes, neither deleted. The directed edges, undirected ends and
    /// self-loops, when they do.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r is Some ==> matched(self.sides(), marks@),
            r matches Some(c) ==> {
                &&& c.0 == self.side(Direction::Outgoing).len()
                &&& c.1 == self.side(Direction::Undirected).len()
                &&& c.2 == loops(self.side(Direction::Undirected))
            },
            matched(self.sides(), marks@) && marks@.len() < usize::MAX ==> r is Some,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "a `usize` fits a `u64` where this builds; Verus has no `u64::try_from`"
    )]
    pub(super) fn agree(self, marks: &[u8]) -> Option<(u64, u64, u64)> {
        let Self {
            out,
            into,
            both,
            mirrors,
            ..
        } = self;
        // The out-rows and the undirected ones come grouped by the node they start at, the
        // in-rows and the mirrors by the node they end at: group those by where they start too.
        let nodes = marks.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            if matched(self.sides(), marks@) {
                lemma_mirrors_alike(edges(both@), edges(mirrors@));
            }
        }
        let out = sorted(out);
        let into = sorted(grouped(into, nodes)?);
        if !same(&out, &into) || !alive(&out, marks) {
            return None;
        }
        let both = sorted(both);
        let mirrors = sorted(grouped(mirrors, nodes)?);
        if !same(&both, &mirrors) || !alive(&both, marks) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_edges_len(out@);
            lemma_edges_len(both@);
        }
        Some((out.len() as u64, both.len() as u64, loops_in(&both)))
    }
}
