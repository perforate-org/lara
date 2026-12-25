//! Keeping the label postings as a node's labels change: the labels it gains are recorded before
//! its record changes, those it loses after; on error the gains are taken back.

use super::Tail;
use crate::edge::NodeId;
use crate::error::Error;
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::count::lemma_states_kept;
#[cfg(verus_keep_ghost)]
use crate::graph::model::indexed::*;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::node::label::{NodeLabel, lacks};
#[cfg(verus_keep_ghost)]
use crate::node::label::{label_numbers, rising};
#[cfg(verus_keep_ghost)]
use crate::node::postings::aside_kept;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{Span, Store};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Whether node `n` has label `l`, as the records say of every node but `v`, whose labels `s`
/// says.
pub(super) open spec fn labeled_as<M: Memory>(store: &Store<M>, spills: Map<int, Span>, v: int, s: spec_fn(u16) -> bool)
    -> spec_fn(int, int) -> bool {
    |n: int, l: int| if n == v { s(l as u16) } else { node_labels(store, spills, n).contains(l as u16) }
}

/// The labels of `a`, or of `b[j..k]`.
pub(super) open spec fn joined(a: Seq<u16>, b: Seq<u16>, j: int, k: int) -> spec_fn(u16) -> bool {
    |l: u16| a.contains(l) || b.subrange(j, k).contains(l)
}

/// `b[j..k]` holds `b[k]` besides what `b[j..k]` holds, and a rising `b` holds it once.
proof fn lemma_grows(b: Seq<u16>, j: int, k: int)
    requires
        0 <= j <= k < b.len(),
    ensures
        forall|l: u16| #[trigger] b.subrange(j, k + 1).contains(l) == (b.subrange(j, k).contains(l) || b[k] == l),
        rising(b) ==> !b.subrange(j, k).contains(b[k]),
{
    assert forall|l: u16| #[trigger] b.subrange(j, k + 1).contains(l) == (b.subrange(j, k).contains(l) || b[k] == l) by {
        if b.subrange(j, k + 1).contains(l) {
            let i = choose|i: int| 0 <= i < k + 1 - j && #[trigger] b.subrange(j, k + 1)[i] == l;
            if i < k - j {
                assert(b.subrange(j, k)[i] == l);
            }
        }
        if b.subrange(j, k).contains(l) {
            let i = choose|i: int| 0 <= i < k - j && #[trigger] b.subrange(j, k)[i] == l;
            assert(b.subrange(j, k + 1)[i] == l);
        }
        if b[k] == l {
            assert(b.subrange(j, k + 1)[k - j] == l);
        }
    }
    if rising(b) && b.subrange(j, k).contains(b[k]) {
        let i = choose|i: int| 0 <= i < k - j && #[trigger] b.subrange(j, k)[i] == b[k];
        assert(b[j + i] < b[k]);
    }
}

/// `b[j..k]` holds `b[j]` besides what `b[j + 1..k]` holds, and a rising `b` holds it once.
proof fn lemma_shrinks(b: Seq<u16>, j: int, k: int)
    requires
        0 <= j < k <= b.len(),
    ensures
        forall|l: u16| #[trigger] b.subrange(j, k).contains(l) == (b.subrange(j + 1, k).contains(l) || b[j] == l),
        rising(b) ==> !b.subrange(j + 1, k).contains(b[j]),
{
    assert forall|l: u16| #[trigger] b.subrange(j, k).contains(l) == (b.subrange(j + 1, k).contains(l) || b[j] == l) by {
        if b.subrange(j, k).contains(l) {
            let i = choose|i: int| 0 <= i < k - j && #[trigger] b.subrange(j, k)[i] == l;
            if i > 0 {
                assert(b.subrange(j + 1, k)[i - 1] == l);
            }
        }
        if b.subrange(j + 1, k).contains(l) {
            let i = choose|i: int| 0 <= i < k - j - 1 && #[trigger] b.subrange(j + 1, k)[i] == l;
            assert(b.subrange(j, k)[i + 1] == l);
        }
        if b[j] == l {
            assert(b.subrange(j, k)[0] == l);
        }
    }
    if rising(b) && b.subrange(j + 1, k).contains(b[j]) {
        let i = choose|i: int| 0 <= i < k - j - 1 && #[trigger] b.subrange(j + 1, k)[i] == b[j];
        assert(b[j] < b[j + 1 + i]);
    }
}

impl<M: Memory> Graph<M> {
    /// The postings are held and say which nodes have each label, node `v`'s as `s` says.
    pub(super) open spec fn indexed_as(&self, v: int, s: spec_fn(u16) -> bool) -> bool {
        &&& self.postings.wf(&self.store)
        &&& index_by(&self.postings, self.nodes(), labeled_as(&self.store, self.spills@, v, s))
    }

    /// The graph is `before` but for bytes held aside, its postings and its room.
    pub(super) open spec fn aside_only(&self, before: &Self) -> bool {
        &&& self.store.id() == before.store.id()
        &&& self.nodes() == before.nodes()
        &&& self.edges() == before.edges()
        &&& self.undirected() == before.undirected()
        &&& self.labels == before.labels
        &&& self.heads@ == before.heads@
        &&& self.spills@ == before.spills@
        &&& self.tally == before.tally
        &&& forall|m: int| 0 <= m < before.nodes() ==> #[trigger] mark_of(&self.store, m) == mark_of(&before.store, m)
        &&& forall|m: int| 0 <= m < before.nodes() ==> #[trigger] word_of(&self.store, m) == word_of(&before.store, m)
        &&& forall|i: int| #[trigger] self.store.spec_record_at(i) == before.store.spec_record_at(i)
        &&& forall|m: int| #[trigger] node_labels(&self.store, self.spills@, m) == node_labels(&before.store, before.spills@, m)
    }

    /// A graph whose store changed only aside is right but maybe for its postings, and is the
    /// same graph.
    pub(super) proof fn lemma_aside(&self, before: &Self)
        requires
            before.shaped(),
            aside_kept(&self.store, &before.store),
            self.labels == before.labels,
            self.heads@ == before.heads@,
            self.spills@ == before.spills@,
            self.scratch == before.scratch,
            self.tally == before.tally,
            self.columns == before.columns,
        ensures
            self.shaped(),
            self.aside_only(before),
    {
        self.lemma_aside_held(before);
    }

    /// A graph whose store changed only aside, and whose columns are held there, is right but
    /// maybe for its postings, and is the same graph.
    pub(super) proof fn lemma_aside_held(&self, before: &Self)
        requires
            before.shaped(),
            aside_kept(&self.store, &before.store),
            self.labels == before.labels,
            self.heads@ == before.heads@,
            self.spills@ == before.spills@,
            self.scratch == before.scratch,
            self.tally == before.tally,
            self.columns.held(before.store.id()),
            self.columns.copied(),
        ensures
            self.shaped(),
            self.aside_only(before),
    {
        lemma_room(&self.store, &before.store, &self.labels, self.heads@, self.spills@);
        assert forall|n: int| 0 <= n < self.store.nodes() implies #[trigger] labels_at(&self.store, self.spills@, n) by {
            assert(labels_at(&before.store, before.spills@, n));
        }
    }

    /// Postings that say the same of each node, `v`'s as `s` says, say what `t` says of it where
    /// `s` and `t` agree.
    pub(super) proof fn lemma_as_same(&self, before: &Self, v: int, s: spec_fn(u16) -> bool, t: spec_fn(u16) -> bool)
        requires
            before.indexed_as(v, s),
            self.aside_only(before),
            self.postings == before.postings,
            self.columns == before.columns,
            forall|l: u16| #[trigger] t(l) == s(l),
        ensures
            self.indexed_as(v, t),
    {
        self.postings.lemma_wf_moved(&self.store, &before.store);
        lemma_index_same(&self.postings, self.nodes(), labeled_as(&before.store, before.spills@, v, s), self.nodes(),
            labeled_as(&self.store, self.spills@, v, t));
    }

    /// The postings say as much once node `v`'s record changed, as they say of it what `s` does.
    pub(super) proof fn lemma_as_kept(&self, before: &Self, v: int, s: spec_fn(u16) -> bool)
        requires
            before.indexed_as(v, s),
            self.kept_but(before, v),
        ensures
            self.indexed_as(v, s),
    {
        self.postings.lemma_wf_moved(&self.store, &before.store);
        lemma_index_same(&self.postings, self.nodes(), labeled_as(&before.store, before.spills@, v, s), self.nodes(),
            labeled_as(&self.store, self.spills@, v, s));
    }

    /// The postings say what the records do once they say of node `v` what its record does, as
    /// it says `a`.
    pub(super) proof fn lemma_back(&self, before: &Self, v: int, a: Seq<u16>, b: Seq<u16>)
        requires
            self.aside_only(before),
            0 <= v < self.nodes(),
            node_labels(&before.store, before.spills@, v) == a,
            self.indexed_as(v, joined(a, b, 0, 0)),
            self.shaped(),
            self.tallied(self.tally),
        ensures
            self.inv(),
            node_labels(&self.store, self.spills@, v) == a,
    {
        assert(node_labels(&self.store, self.spills@, v) == a);
        assert forall|l: u16| #[trigger] joined(a, b, 0, 0)(l) == node_labels(&self.store, self.spills@, v).contains(l) by {
            assert(b.subrange(0, 0) =~= Seq::<u16>::empty());
        }
        self.lemma_as_whole(v, joined(a, b, 0, 0));
    }

    /// Postings that say of node `v` what its record does say what the record does.
    pub(super) proof fn lemma_as_whole(&self, v: int, s: spec_fn(u16) -> bool)
        requires
            0 <= v < self.nodes(),
            forall|l: u16| #[trigger] s(l) == node_labels(&self.store, self.spills@, v).contains(l),
        ensures
            self.indexed_as(v, s) == indexed(&self.store, self.spills@, &self.postings),
    {
        assert forall|n: int, l: int| 0 <= n < self.nodes() && 0 <= l < 65536 implies
            #[trigger] labeled_as(&self.store, self.spills@, v, s)(n, l) == has_label(&self.store, self.spills@)(n, l) by {}
        if self.indexed_as(v, s) {
            lemma_index_same(&self.postings, self.nodes(), labeled_as(&self.store, self.spills@, v, s), self.nodes(),
                has_label(&self.store, self.spills@));
        }
        if indexed(&self.store, self.spills@, &self.postings) {
            lemma_index_same(&self.postings, self.nodes(), has_label(&self.store, self.spills@), self.nodes(),
                labeled_as(&self.store, self.spills@, v, s));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Records in the postings that node `v` has `label`, as they did not.
    ///
    /// # Errors
    ///
    /// As [`crate::node::postings::Postings::add`]; the postings are as they were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).shaped(),
            old(self).postings.wf(&old(self).store),
            v < old(self).nodes(),
            !old(self).postings.has(label as int, v as int),
            old(self).postings.spec_count(label as int) < u32::MAX,
        ensures
            final(self).keeps_columns(old(self)),
            final(self).tally == old(self).tally,
            final(self).shaped(),
            final(self).aside_only(old(self)),
            final(self).postings.wf(&final(self).store),
            r is Ok ==> forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 0x1_0000_0000 ==> #[trigger] final(self).postings.has(m, k)
                == (old(self).postings.has(m, k) || (m == label && k == v)),
            r is Ok ==> forall|m: int| 0 <= m < 65536 ==> #[trigger] final(self).postings.spec_count(m)
                == if m == label { old(self).postings.spec_count(m) + 1 } else { old(self).postings.spec_count(m) as int },
            r is Err ==> final(self).postings.same_view(&old(self).postings),
    ))]
    fn index_add(&mut self, v: u64, label: u16) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = *self;
            self.store.lemma_most_nodes();
        }
        let added = self.postings.add(&mut self.store, label, v);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_aside(&g0);
        }
        added
    }

    /// Records in the postings that node `v` no longer has `label`, as they did.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).shaped(),
            old(self).postings.wf(&old(self).store),
            v < old(self).nodes(),
            old(self).postings.has(label as int, v as int),
            old(self).postings.spec_count(label as int) >= 1,
        ensures
            final(self).keeps_columns(old(self)),
            final(self).tally == old(self).tally,
            final(self).shaped(),
            final(self).aside_only(old(self)),
            final(self).postings.wf(&final(self).store),
            forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 0x1_0000_0000 ==> #[trigger] final(self).postings.has(m, k)
                == (old(self).postings.has(m, k) && !(m == label && k == v)),
            forall|m: int| 0 <= m < 65536 ==> #[trigger] final(self).postings.spec_count(m)
                == if m == label { old(self).postings.spec_count(m) - 1 } else { old(self).postings.spec_count(m) as int },
    ))]
    fn index_remove(&mut self, v: u64, label: u16) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = *self;
            self.store.lemma_most_nodes();
        }
        self.postings.remove(&mut self.store, label, v);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_aside(&g0);
        }
    }

    /// Records in the postings that node `v` has each of `ls` but those of `was`, whose
    /// postings say it has; on error, it has `was` again.
    ///
    /// # Errors
    ///
    /// As [`crate::node::postings::Postings::add`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).shaped(),
            v < old(self).nodes(),
            old(self).indexed_as(v as int, joined(label_numbers(was@), label_numbers(ls@), 0, 0)),
            rising(label_numbers(was@)),
            rising(label_numbers(ls@)),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).tally == old(self).tally,
            final(self).shaped(),
            final(self).aside_only(old(self)),
            r is Ok ==> final(self).indexed_as(v as int,
                joined(label_numbers(was@), label_numbers(ls@), 0, ls@.len() as int)),
            ls@.len() == 0 ==> r is Ok,
            r is Err ==> final(self).indexed_as(v as int, joined(label_numbers(was@), label_numbers(ls@), 0, 0)),
    ))]
    fn gain(&mut self, v: u64, was: &[NodeLabel], ls: &[NodeLabel]) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost a = label_numbers(was@);
            let ghost b = label_numbers(ls@);
            let ghost n = v as int;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.keeps_columns(old(self)),
                i <= ls@.len(),
                a == label_numbers(was@),
                b == label_numbers(ls@),
                rising(a),
                rising(b),
                n == v,
                v < old(self).nodes(),
                self.shaped(),
                self.aside_only(old(self)),
                self.indexed_as(n, joined(a, b, 0, i as int)),
            ensures
                self.shaped(),
                self.aside_only(old(self)),
                self.indexed_as(n, joined(a, b, 0, ls@.len() as int)),
            decreases ls@.len() - i,
        ))]
        while i < ls.len() {
            let Some(&label) = ls.get(i) else {
                break;
            };
            if lacks(was, label) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost g0 = *self;
                    let ghost l = label.number() as int;
                    assert(b[i as int] == l);
                    lemma_grows(b, 0, i as int);
                    assert(!joined(a, b, 0, i as int)(label.number()));
                    assert(labeled_as(&self.store, self.spills@, n, joined(a, b, 0, i as int))(n, l) == false);
                    self.store.lemma_most_nodes();
                    lemma_at_most(self.nodes(), labeled_as(&self.store, self.spills@, n, joined(a, b, 0, i as int)), l, n);
                }
                let added = self.index_add(v, label.id());
                if let Err(e) = added {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.postings.lemma_same(&g0.postings);
                        lemma_index_same(&self.postings, self.nodes(), labeled_as(&g0.store, g0.spills@, n, joined(a, b, 0, i as int)),
                            self.nodes(), labeled_as(&self.store, self.spills@, n, joined(a, b, 0, i as int)));
                    }
                    self.shed(v, was, ls, i);
                    return Err(e);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_index_added(&self.postings, &g0.postings, self.nodes(),
                        labeled_as(&g0.store, g0.spills@, n, joined(a, b, 0, i as int)),
                        labeled_as(&self.store, self.spills@, n, joined(a, b, 0, i + 1)), n, l);
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_grows(b, 0, i as int);
                    self.lemma_as_same(self, n, joined(a, b, 0, i as int), joined(a, b, 0, i + 1));
                }
            }
            i += 1;
        }
        Ok(())
    }

    /// Records in the postings that node `v` no longer has each of `extra[..upto]` but those of
    /// `keep`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).shaped(),
            v < old(self).nodes(),
            upto <= extra@.len(),
            rising(label_numbers(keep@)),
            rising(label_numbers(extra@)),
            old(self).indexed_as(v as int, joined(label_numbers(keep@), label_numbers(extra@), 0, upto as int)),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).tally == old(self).tally,
            final(self).shaped(),
            final(self).aside_only(old(self)),
            final(self).indexed_as(v as int, joined(label_numbers(keep@), label_numbers(extra@), 0, 0)),
    ))]
    fn shed(&mut self, v: u64, keep: &[NodeLabel], extra: &[NodeLabel], upto: usize) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost a = label_numbers(keep@);
            let ghost b = label_numbers(extra@);
            let ghost n = v as int;
        }
        let mut j = 0;
        // Bound: slice: `upto` is at most the length of `extra`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.keeps_columns(old(self)),
                j <= upto,
                upto <= extra@.len(),
                a == label_numbers(keep@),
                b == label_numbers(extra@),
                rising(a),
                rising(b),
                n == v,
                v < old(self).nodes(),
                self.shaped(),
                self.aside_only(old(self)),
                self.indexed_as(n, joined(a, b, j as int, upto as int)),
            ensures
                self.shaped(),
                self.aside_only(old(self)),
                self.indexed_as(n, joined(a, b, upto as int, upto as int)),
            decreases upto - j,
        ))]
        while j < upto {
            let Some(&label) = extra.get(j) else {
                break;
            };
            if lacks(keep, label) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost g0 = *self;
                    let ghost l = label.number() as int;
                    assert(b[j as int] == l);
                    lemma_shrinks(b, j as int, upto as int);
                    assert(joined(a, b, j as int, upto as int)(label.number()));
                    assert(labeled_as(&self.store, self.spills@, n, joined(a, b, j as int, upto as int))(n, l));
                    self.store.lemma_most_nodes();
                    assert(self.postings.has(l, n));
                    lemma_counted(&self.postings, self.nodes(), labeled_as(&self.store, self.spills@, n, joined(a, b, j as int, upto as int)), n, l);
                }
                self.index_remove(v, label.id());
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_index_removed(&self.postings, &g0.postings, self.nodes(),
                        labeled_as(&g0.store, g0.spills@, n, joined(a, b, j as int, upto as int)),
                        labeled_as(&self.store, self.spills@, n, joined(a, b, j + 1, upto as int)), n, l);
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_shrinks(b, j as int, upto as int);
                    self.lemma_as_same(self, n, joined(a, b, j as int, upto as int), joined(a, b, j + 1, upto as int));
                }
            }
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|l: u16| #[trigger] joined(a, b, 0, 0)(l) == joined(a, b, upto as int, upto as int)(l) by {
                assert(b.subrange(0, 0) =~= b.subrange(upto as int, upto as int));
            }
            self.lemma_as_same(self, n, joined(a, b, upto as int, upto as int), joined(a, b, 0, 0));
        }
    }

    /// Makes `ls` (rising) node `v`'s labels in place of `was` (rising), its labels now, and the
    /// postings say so; on error, nothing changes but the store's room.
    ///
    /// # Errors
    ///
    /// As [`Self::write_labels`] and [`crate::node::postings::Postings::add`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            v.number() < old(self).nodes(),
            tail.at == old(self).store.spec_record_at(v.number() as int),
            tail.word == word_of(&old(self).store, v.number() as int),
            label_numbers(was@) == old(self).labels_of(v),
            rising(label_numbers(was@)),
            rising(label_numbers(ls@)),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).relabeled(old(self), v),
            r is Ok ==> final(self).labels_of(v) == label_numbers(ls@),
            r is Err ==> final(self).labels_of(v) == old(self).labels_of(v),
            ls@.len() == 0 ==> r is Ok,
    ))]
    pub(super) fn relabel(
        &mut self,
        v: NodeId,
        tail: &Tail,
        was: &[NodeLabel],
        ls: &[NodeLabel],
    ) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost a = label_numbers(was@);
            let ghost b = label_numbers(ls@);
            let ghost n = v.number() as int;
            assert forall|l: u16| #[trigger] joined(a, b, 0, 0)(l) == node_labels(&self.store, self.spills@, n).contains(l) by {
                assert(b.subrange(0, 0) =~= Seq::<u16>::empty());
            }
            self.lemma_as_whole(n, joined(a, b, 0, 0));
        }
        let index = u64::from(v.id());
        let gained = self.gain(index, was, ls);
        #[cfg(verus_keep_ghost)]
        proof! {
            if gained is Err {
                lemma_states_kept(&self.store, &old(self).store);
                self.lemma_back(&old(self), n, a, b);
            }
        }
        gained?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g1 = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        let written = self.write_labels(tail, ls);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_as_kept(&g1, n, joined(a, b, 0, b.len() as int));
        }
        if let Err(e) = written {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost g2 = *self;
            }
            self.shed(index, was, ls, ls.len());
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(node_labels(&g2.store, g2.spills@, n) == a);
                lemma_states_kept(&g2.store, &g1.store);
                lemma_states_kept(&g1.store, &old(self).store);
                lemma_states_kept(&self.store, &g2.store);
                self.lemma_back(&g2, n, a, b);
            }
            return Err(e);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|l: u16| #[trigger] joined(b, a, 0, a.len() as int)(l) == joined(a, b, 0, b.len() as int)(l) by {
                assert(a.subrange(0, a.len() as int) =~= a);
                assert(b.subrange(0, b.len() as int) =~= b);
            }
            self.lemma_as_same(self, n, joined(a, b, 0, b.len() as int), joined(b, a, 0, a.len() as int));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g3 = *self;
        }
        self.shed(index, ls, was, was.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(node_labels(&g3.store, g3.spills@, n) == b);
            lemma_states_kept(&g1.store, &old(self).store);
            lemma_states_kept(&g3.store, &g1.store);
            lemma_states_kept(&self.store, &g3.store);
            self.lemma_back(&g3, n, b, a);
        }
        Ok(())
    }
}
