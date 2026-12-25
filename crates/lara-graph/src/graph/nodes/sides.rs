//! The check that a graph's buckets agree with each other, for a graph opened with nothing saved:
//! the edges the out-buckets hold are those the in-buckets hold, as often; each undirected edge
//! is held from both its ends; no edge has a deleted end or one past the last node.
//!
//! Every edge is read into a row as each bucket holds it, the rows of each side are sorted, and
//! the sides are compared row by row, those of edges with no value, with a short one and with a
//! wide one each apart, so that a row takes no more room than its value. The sort is proved to keep the rows, not to order them:
//! sides that match after it hold the same edges, whatever order it left them in.

use crate::bucket::Bucket;
#[cfg(verus_keep_ghost)]
use crate::edge::Direction;
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_add, loops};
#[cfg(verus_keep_ghost)]
use crate::graph::model::{Edge, mirror};
use crate::labels::Labels;
use crate::node::NodeState;
#[cfg(verus_keep_ghost)]
use crate::record::width_for;
use crate::store::Store;
use crate::store::memory::Memory;
use crate::store::spell::{Nothing, Number, Short};
use alloc::vec::Vec;
use class::Class;
#[cfg(verus_keep_ghost)]
use class::{ends_kept, held_by, matched};
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod class;
mod rows;

#[cfg(verus_keep_ghost)]
pub(super) use rows::marked;

#[cfg(verus_keep_ghost)]
verus! {

/// The edges bucket `b` of node `n` holds, if its direction is `d`: what it adds to that half.
pub(super) open spec fn held_as<M: Memory>(store: &Store<M>, labels: &Labels, b: Bucket, n: int, d: Direction) -> Multiset<Edge> {
    held_by(store, b, width_for(labels, b.head_of()), n, d)
}

/// The value of every edge `s` holds, in any of its three sides, is of a width `p` takes.
spec fn all_wide(s: (Multiset<Edge>, Multiset<Edge>, Multiset<Edge>), p: spec_fn(nat) -> bool) -> bool {
    &&& forall|x: Edge| #[trigger] s.0.count(x) > 0 ==> p(x.3.len())
    &&& forall|x: Edge| #[trigger] s.1.count(x) > 0 ==> p(x.3.len())
    &&& forall|x: Edge| #[trigger] s.2.count(x) > 0 ==> p(x.3.len())
}

/// The sides of `a` and `b` together.
spec fn joined(
    a: (Multiset<Edge>, Multiset<Edge>, Multiset<Edge>),
    b: (Multiset<Edge>, Multiset<Edge>, Multiset<Edge>),
) -> (Multiset<Edge>, Multiset<Edge>, Multiset<Edge>) {
    (a.0.add(b.0), a.1.add(b.1), a.2.add(b.2))
}

/// Sides whose edges carry values of different widths match together exactly when each do.
proof fn lemma_joined(
    a: (Multiset<Edge>, Multiset<Edge>, Multiset<Edge>),
    b: (Multiset<Edge>, Multiset<Edge>, Multiset<Edge>),
    p: spec_fn(nat) -> bool,
    marks: Seq<u8>,
)
    requires
        all_wide(a, p),
        all_wide(b, |w: nat| !p(w)),
    ensures
        matched(joined(a, b), marks) <==> matched(a, marks) && matched(b, marks),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let s = joined(a, b);
    assert forall|x: Edge| a.0.count(x) == (if p(x.3.len()) { #[trigger] s.0.count(x) } else { 0 })
        && b.0.count(x) == (if p(x.3.len()) { 0 } else { s.0.count(x) }) by {}
    assert forall|x: Edge| a.1.count(x) == (if p(x.3.len()) { #[trigger] s.1.count(x) } else { 0 })
        && b.1.count(x) == (if p(x.3.len()) { 0 } else { s.1.count(x) }) by {}
    assert forall|x: Edge| a.2.count(x) == (if p(x.3.len()) { #[trigger] s.2.count(x) } else { 0 })
        && b.2.count(x) == (if p(x.3.len()) { 0 } else { s.2.count(x) }) by {}
    if matched(s, marks) {
        assert forall|x: Edge| #[trigger] a.0.count(x) == a.1.count(x) by {
            assert(s.0.count(x) == s.1.count(x));
        }
        assert(a.0 =~= a.1);
        assert forall|x: Edge| #[trigger] b.0.count(x) == b.1.count(x) by {
            assert(s.0.count(x) == s.1.count(x));
        }
        assert(b.0 =~= b.1);
        assert forall|x: Edge| #[trigger] a.2.count(x) == a.2.count(mirror(x)) by {
            assert(s.2.count(x) == s.2.count(mirror(x)));
        }
        assert forall|x: Edge| #[trigger] b.2.count(x) == b.2.count(mirror(x)) by {
            assert(s.2.count(x) == s.2.count(mirror(x)));
        }
        assert forall|x: Edge| #[trigger] a.0.count(x) > 0 implies ends_kept(x, marks) by {
            assert(s.0.count(x) > 0);
        }
        assert forall|x: Edge| #[trigger] b.0.count(x) > 0 implies ends_kept(x, marks) by {
            assert(s.0.count(x) > 0);
        }
        assert forall|x: Edge| #[trigger] a.2.count(x) > 0 implies ends_kept(x, marks) by {
            assert(s.2.count(x) > 0);
        }
        assert forall|x: Edge| #[trigger] b.2.count(x) > 0 implies ends_kept(x, marks) by {
            assert(s.2.count(x) > 0);
        }
    }
    if matched(a, marks) && matched(b, marks) {
        assert forall|x: Edge| #[trigger] s.2.count(x) == s.2.count(mirror(x)) by {
            assert(a.2.count(x) == a.2.count(mirror(x)));
            assert(b.2.count(x) == b.2.count(mirror(x)));
        }
        assert forall|x: Edge| #[trigger] s.0.count(x) > 0 implies ends_kept(x, marks) by {
            assert(a.0.count(x) > 0 || b.0.count(x) > 0);
        }
        assert forall|x: Edge| #[trigger] s.2.count(x) > 0 implies ends_kept(x, marks) by {
            assert(a.2.count(x) > 0 || b.2.count(x) > 0);
        }
    }
}

} // verus!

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

/// The three together.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == a + b + c,
))]
fn sum(a: u64, b: u64, c: u64) -> u128 {
    u128::from(a) + u128::from(b) + u128::from(c)
}

/// What the graph's buckets and marks count: its directed edges, undirected ends and self-loops,
/// then its nodes being deleted and deleted.
///
/// The edges' counts are sums of the classes', which no `u64` is proved to hold.
pub(in crate::graph) type Recount = ((u128, u128, u128), (u64, u64));

/// The rows of every edge the buckets checked so far hold, by how wide a value it carries, and
/// the marks of their nodes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Sides {
    /// Those of the edges that carry no value.
    plain: Class<Nothing>,
    /// Those whose value is of 1 to 8 bytes.
    short: Class<Short>,
    /// Those of the wider ones.
    wide: Class<Number>,
    /// Each node's mark, in order.
    marks: Vec<u8>,
    /// The buffer reads go through.
    buffer: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Sides {
    /// The edges of direction `d`.
    pub(super) closed spec fn side(self, d: Direction) -> Multiset<Edge> {
        self.plain.side(d).add(self.short.side(d)).add(self.wide.side(d))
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

    /// The rows of each class are as it keeps them.
    pub(super) closed spec fn wf(self) -> bool {
        &&& self.plain.wf()
        &&& self.short.wf()
        &&& self.wide.wf()
    }

    /// The sides match exactly when each class's do, and hold as many edges and loops as the
    /// classes together.
    proof fn lemma_classes(self)
        requires
            self.wf(),
        ensures
            matched(
                (self.side(Direction::Outgoing), self.side(Direction::Incoming), self.side(Direction::Undirected)),
                self.marks_of(),
            ) <==> {
                &&& matched(self.plain.sides(), self.marks_of())
                &&& matched(self.short.sides(), self.marks_of())
                &&& matched(self.wide.sides(), self.marks_of())
            },
            forall|d: Direction| #[trigger] self.side(d).len()
                == self.plain.side(d).len() + self.short.side(d).len() + self.wide.side(d).len(),
            forall|d: Direction| loops(#[trigger] self.side(d))
                == loops(self.plain.side(d)) + loops(self.short.side(d)) + loops(self.wide.side(d)),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        self.plain.lemma_held();
        self.short.lemma_held();
        self.wide.lemma_held();
        let (a, b, c) = (self.plain.sides(), self.short.sides(), self.wide.sides());
        assert forall|d: Direction, x: Edge| #[trigger] self.plain.side(d).count(x) > 0 implies x.3.len() == 0 by {}
        assert forall|d: Direction, x: Edge| #[trigger] self.short.side(d).count(x) > 0 implies 0 < x.3.len() <= 8 by {}
        assert forall|d: Direction, x: Edge| #[trigger] self.wide.side(d).count(x) > 0 implies x.3.len() > 8 by {}
        lemma_joined(a, b, |w: nat| w == 0, self.marks_of());
        lemma_joined(joined(a, b), c, |w: nat| w <= 8, self.marks_of());
        assert forall|d: Direction| #[trigger] self.side(d).len()
            == self.plain.side(d).len() + self.short.side(d).len() + self.wide.side(d).len() by {
            lemma_loops_add(self.plain.side(d), self.short.side(d));
            lemma_loops_add(self.plain.side(d).add(self.short.side(d)), self.wide.side(d));
        }
        assert forall|d: Direction| loops(#[trigger] self.side(d))
            == loops(self.plain.side(d)) + loops(self.short.side(d)) + loops(self.wide.side(d)) by {
            lemma_loops_add(self.plain.side(d), self.short.side(d));
            lemma_loops_add(self.plain.side(d).add(self.short.side(d)), self.wide.side(d));
        }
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
            plain: Class::new(),
            short: Class::new(),
            wide: Class::new(),
            marks: Vec::new(),
            buffer: Vec::new(),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert forall|d: Direction| #[trigger] r.side(d) == Multiset::<Edge>::empty() by {
                assert(r.side(d) =~= Multiset::<Edge>::empty());
            }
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost model = width_for(labels, bucket.head_of());
            let ghost was = *self;
        }
        if size == 0 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(model));
            self.plain.take(store, bucket, (n, size), &mut self.buffer);
        } else if size <= 8 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(model));
            self.short.take(store, bucket, (n, size), &mut self.buffer);
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(model));
            self.wide.take(store, bucket, (n, size), &mut self.buffer);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert forall|d: Direction| #[trigger] self.side(d)
                == was.side(d).add(held_as(store, labels, *bucket, n as int, d)) by {
                assert(self.side(d) =~= was.side(d).add(held_as(store, labels, *bucket, n as int, d)));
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
    pub(super) fn agree(self) -> Option<Recount> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_classes();
        }
        let Self {
            plain,
            short,
            wide,
            marks,
            ..
        } = self;
        let (a, b, c) = (
            plain.agree(&marks)?,
            short.agree(&marks)?,
            wide.agree(&marks)?,
        );
        Some((
            (sum(a.0, b.0, c.0), sum(a.1, b.1, c.1), sum(a.2, b.2, c.2)),
            census(&marks),
        ))
    }
}
