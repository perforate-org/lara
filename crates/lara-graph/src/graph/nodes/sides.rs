//! The check that a graph's buckets agree with each other, for a graph opened with nothing saved:
//! the edges the out-buckets hold are those the in-buckets hold, as often; each undirected edge
//! is held from both its ends; no edge has a deleted end or one past the last node.
//!
//! Every edge is read into a row as each bucket holds it, the rows of each side are sorted, and
//! the sides are compared row by row. The sort is proved to keep the rows, not to order them:
//! sides that match after it hold the same edges, whatever order it left them in.

use crate::bucket::Bucket;
use crate::bucket::read::collect;
use crate::edge::{Direction, Key};
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_insert, lemma_no_loops, loops, one_in};
#[cfg(verus_keep_ghost)]
use crate::graph::model::{Edge, edge_of, edges_from, mirror};
use crate::labels::Labels;
use crate::node::NodeState;
#[cfg(verus_keep_ghost)]
use crate::record::width_for;
use crate::store::Store;
use crate::store::memory::Memory;
use crate::store::spell::Number;
#[cfg(verus_keep_ghost)]
use crate::store::spell::{be, lemma_be_order};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use collect::spelled;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod rows;

#[cfg(verus_keep_ghost)]
pub(super) use rows::marked;
use rows::{Row, alive, grouped, loops_in, same, sorted};
#[cfg(verus_keep_ghost)]
use rows::{edge, edges, lemma_edges_len, lemma_edges_push, mirrored, row_ok, rows_ok};

#[cfg(verus_keep_ghost)]
verus! {

/// The edges bucket `b` of node `n` holds, if its direction is `d`: what it adds to that half.
pub(super) open spec fn held_as<M: Memory>(store: &Store<M>, labels: &Labels, b: Bucket, n: int, d: Direction) -> Multiset<Edge> {
    let key = b.head_of().spec_key();
    if key.direction_of() == d {
        edges_from(n, key, b.edges_in(store, width_for(labels, b.head_of())))
    } else {
        Multiset::empty()
    }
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
fn push_rows(
    pairs: &[(u32, Number)],
    from: (u32, Key, u8),
    turn: Turn,
    rows: &mut Vec<Row>,
    mirrors: &mut Vec<Row>,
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

/// How many of `marks` mark a node being deleted, and how many a deleted one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 == marked(marks@, marks@.len() as int, NodeState::Deleting),
        r.1 == marked(marks@, marks@.len() as int, NodeState::Deleted),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn census(marks: &[u8]) -> (u64, u64) {
    let mut deleting: u64 = 0;
    let mut deleted: u64 = 0;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= marks@.len(),
            deleting + deleted <= k,
            deleting == marked(marks@, k as int, NodeState::Deleting),
            deleted == marked(marks@, k as int, NodeState::Deleted),
        decreases marks@.len() - k,
    ))]
    while k < marks.len() {
        match NodeState::of(marks[k]) {
            NodeState::Deleting => deleting += 1,
            NodeState::Deleted => deleted += 1,
            NodeState::Live => {}
        }
        k += 1;
    }
    (deleting, deleted)
}

/// What the graph's buckets and marks count: its directed edges, undirected ends and self-loops,
/// then its nodes being deleted and deleted.
pub(in crate::graph) type Recount = ((u64, u64, u64), (u64, u64));

/// The rows of every edge the buckets checked so far hold, each side apart, and the marks of
/// their nodes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Sides {
    /// The edges as the out-buckets hold them.
    out: Vec<Row>,
    /// As the in-buckets hold them.
    into: Vec<Row>,
    /// As the undirected buckets hold them.
    both: Vec<Row>,
    /// The mirrors of those.
    mirrors: Vec<Row>,
    /// Each node's mark, in order.
    marks: Vec<u8>,
    /// A bucket's edges, read.
    pairs: Vec<(u32, Number)>,
    /// The buffer reads go through.
    buffer: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Sides {
    /// The edges of direction `d`.
    pub(super) closed spec fn side(self, d: Direction) -> Multiset<Edge> {
        match d {
            Direction::Outgoing => edges(self.out@),
            Direction::Incoming => edges(self.into@),
            Direction::Undirected => edges(self.both@),
        }
    }

    /// The nodes' marks.
    pub(super) closed spec fn marks_of(self) -> Seq<u8> {
        self.marks@
    }

    /// What the sides of a graph the library wrote hold: the out-buckets the edges the
    /// in-buckets hold, the undirected edges each as often as its mirror, every edge with both
    /// ends among the nodes and neither deleted, and fewer nodes than `usize` counts.
    pub(super) open spec fn fits(self) -> bool {
        &&& self.side(Direction::Outgoing) == self.side(Direction::Incoming)
        &&& forall|x: Edge| #[trigger] self.side(Direction::Undirected).count(x)
            == self.side(Direction::Undirected).count(mirror(x))
        &&& forall|d: Direction, x: Edge| d != Direction::Incoming && #[trigger] self.side(d).count(x) > 0 ==> {
            &&& x.0 < self.marks_of().len() && x.2 < self.marks_of().len()
            &&& NodeState::of_mark(self.marks_of()[x.0 as int]) != NodeState::Deleted
            &&& NodeState::of_mark(self.marks_of()[x.2 as int]) != NodeState::Deleted
        }
        &&& self.marks_of().len() < usize::MAX
    }

    /// Every row spells its value, and the mirrors are those of the undirected edges.
    pub(super) closed spec fn wf(self) -> bool {
        &&& rows_ok(self.out@)
        &&& rows_ok(self.into@)
        &&& rows_ok(self.both@)
        &&& rows_ok(self.mirrors@)
        &&& mirrored(edges(self.both@), edges(self.mirrors@))
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Sides {
    /// No rows and no marks.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.wf(),
            r.marks_of() == Seq::<u8>::empty(),
            forall|d: Direction| #[trigger] r.side(d) == Multiset::<Edge>::empty(),
    ))]
    pub(super) fn new() -> Self {
        let r = Self {
            out: Vec::new(),
            into: Vec::new(),
            both: Vec::new(),
            mirrors: Vec::new(),
            marks: Vec::new(),
            pairs: Vec::new(),
            buffer: Vec::new(),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert(mirrored(edges(r.both@), edges(r.mirrors@)));
        }
        r
    }

    /// Notes the next node's mark.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).wf() == old(self).wf(),
            final(self).marks_of() == old(self).marks_of().push(mark),
            forall|d: Direction| #[trigger] final(self).side(d) == old(self).side(d),
    ))]
    pub(super) fn note(&mut self, mark: u8) {
        self.marks.push(mark);
    }

    /// Adds the rows of `bucket`'s edges, at node `n`, if its label is one the table marks
    /// used; whether it is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            store.wf(),
            bucket.ok(store, n as int, width_for(labels, bucket.head_of())),
        ensures
            final(self).wf(),
            final(self).marks_of() == old(self).marks_of(),
            r <==> labels.used(bucket.head_of().spec_key().label_of()),
            r ==> forall|d: Direction| #[trigger] final(self).side(d)
                == old(self).side(d).add(held_as(store, labels, *bucket, n as int, d)),
    ))]
    pub(super) fn take<M: Memory>(
        &mut self,
        store: &Store<M>,
        labels: &Labels,
        bucket: &Bucket,
        n: u32,
    ) -> bool {
        let key = bucket.key();
        let label = key.label();
        if !labels.is_used(label) {
            return false;
        }
        let width = labels.width(label);
        let size = width.bytes();
        self.pairs.clear();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost model = width_for(labels, bucket.head_of());
            let ghost es = bucket.edges_in(store, model);
            let ghost was = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n as int), Ghost(model));
        collect::collect(
            bucket,
            store,
            &mut self.buffer,
            usize::from(size),
            &mut self.pairs,
        );
        match key.direction() {
            Direction::Outgoing => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(es));
                push_rows(
                    &self.pairs,
                    (n, key, size),
                    Turn::Kept,
                    &mut self.out,
                    &mut self.mirrors,
                );
            }
            Direction::Incoming => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(es));
                push_rows(
                    &self.pairs,
                    (n, key, size),
                    Turn::Kept,
                    &mut self.into,
                    &mut self.mirrors,
                );
            }
            Direction::Undirected => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(es));
                push_rows(
                    &self.pairs,
                    (n, key, size),
                    Turn::Mirrored,
                    &mut self.both,
                    &mut self.mirrors,
                );
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert forall|d: Direction| #[trigger] self.side(d)
                == was.side(d).add(held_as(store, labels, *bucket, n as int, d)) by {
                assert(was.side(d).add(Multiset::empty()) =~= was.side(d));
            }
        }
        true
    }

    /// Whether the sides agree: the out-buckets hold the edges the in-buckets do, each
    /// undirected edge is held as often from both ends, and every edge has both ends among the
    /// nodes, neither deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r is Some ==> self.side(Direction::Outgoing) == self.side(Direction::Incoming),
            r is Some ==> forall|x: Edge| #[trigger] self.side(Direction::Undirected).count(x)
                == self.side(Direction::Undirected).count(mirror(x)),
            r is Some ==> forall|d: Direction, x: Edge| d != Direction::Incoming && #[trigger] self.side(d).count(x) > 0 ==> {
                &&& x.0 < self.marks_of().len() && x.2 < self.marks_of().len()
                &&& NodeState::of_mark(self.marks_of()[x.0 as int]) != NodeState::Deleted
                &&& NodeState::of_mark(self.marks_of()[x.2 as int]) != NodeState::Deleted
            },
            r matches Some(c) ==> {
                &&& c.0.0 == self.side(Direction::Outgoing).len()
                &&& c.0.1 == self.side(Direction::Undirected).len()
                &&& c.0.2 == loops(self.side(Direction::Undirected))
                &&& c.1.0 == marked(self.marks_of(), self.marks_of().len() as int, NodeState::Deleting)
                &&& c.1.1 == marked(self.marks_of(), self.marks_of().len() as int, NodeState::Deleted)
            },
            self.fits() ==> r is Some,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "a `usize` fits a `u64` where this builds; Verus has no `u64::try_from`"
    )]
    pub(super) fn agree(self) -> Option<Recount> {
        let Self {
            out,
            into,
            both,
            mirrors,
            marks,
            ..
        } = self;
        // The out-rows and the undirected ones come grouped by the node they start at, the
        // in-rows and the mirrors by the node they end at: group those by where they start too.
        let nodes = marks.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost fits = self.fits();
            if fits {
                lemma_mirrors_alike(edges(both@), edges(mirrors@));
            }
        }
        let out = sorted(out);
        let into = sorted(grouped(into, nodes)?);
        if !same(&out, &into) || !alive(&out, &marks) {
            return None;
        }
        let both = sorted(both);
        let mirrors = sorted(grouped(mirrors, nodes)?);
        if !same(&both, &mirrors) || !alive(&both, &marks) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_edges_len(out@);
            lemma_edges_len(both@);
        }
        Some((
            (out.len() as u64, both.len() as u64, loops_in(&both)),
            census(&marks),
        ))
    }
}
