//! Node labels, and a set of them as a rising list: how one is gathered, sought in, and how
//! putting one in or taking one out keeps it rising and changes its set.

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

numbered!(
    /// A node label.
    NodeLabel,
    "node label"
);

#[cfg(verus_keep_ghost)]
verus! {

/// The label_numbers of `ls`.
pub open spec fn label_numbers(ls: Seq<NodeLabel>) -> Seq<u16> {
    ls.map_values(|l: NodeLabel| l.number())
}

/// Whether `ls` rise.
pub open spec fn rising(ls: Seq<u16>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ls.len() ==> ls[i] < ls[j]
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// Labels rising with one put in where it goes still rise.
pub(crate) proof fn lemma_rising_insert(ls: Seq<u16>, i: int, l: u16)
    requires
        rising(ls),
        0 <= i <= ls.len(),
        forall|j: int| 0 <= j < i ==> ls[j] < l,
        i < ls.len() ==> ls[i] > l,
    ensures
        rising(ls.insert(i, l)),
{
    let more = ls.insert(i, l);
    assert forall|a: int, b: int| 0 <= a < b < more.len() implies more[a] < more[b] by {
        if b < i {
        } else if b == i {
        } else if a < i {
            assert(more[b] == ls[b - 1]);
            if i < ls.len() {
                assert(ls[i] <= ls[b - 1] || i == b - 1);
            }
        } else if a == i {
            assert(more[b] == ls[b - 1]);
            assert(ls[i] <= ls[b - 1] || i == b - 1);
        } else {
            assert(more[a] == ls[a - 1] && more[b] == ls[b - 1]);
        }
    }
}

/// Labels rising with one taken out still rise.
pub(crate) proof fn lemma_rising_remove(ls: Seq<u16>, i: int)
    requires
        rising(ls),
        0 <= i < ls.len(),
    ensures
        rising(ls.remove(i)),
{
    let fewer = ls.remove(i);
    assert forall|a: int, b: int| 0 <= a < b < fewer.len() implies fewer[a] < fewer[b] by {
        let x = if a < i { a } else { a + 1 };
        let y = if b < i { b } else { b + 1 };
        assert(fewer[a] == ls[x] && fewer[b] == ls[y]);
    }
}

/// Putting `l` in a sequence puts it in its set.
pub(crate) proof fn lemma_insert_set(ls: Seq<u16>, i: int, l: u16)
    requires
        0 <= i <= ls.len(),
    ensures
        forall|x: u16| #[trigger] ls.insert(i, l).contains(x) == (ls.contains(x) || x == l),
        ls.insert(i, l).to_set() == ls.to_set().insert(l),
{
    let more = ls.insert(i, l);
    assert forall|x: u16| #[trigger] more.contains(x) == (ls.contains(x) || x == l) by {
        if more.contains(x) {
            let k = choose|k: int| 0 <= k < more.len() && more[k] == x;
            if k < i {
                assert(ls[k] == x);
            } else if k > i {
                assert(ls[k - 1] == x);
            }
        }
        if ls.contains(x) {
            let k = choose|k: int| 0 <= k < ls.len() && ls[k] == x;
            if k < i {
                assert(more[k] == x);
            } else {
                assert(more[k + 1] == x);
            }
        }
        if x == l {
            assert(more[i] == x);
        }
    }
    assert(more.to_set() =~= ls.to_set().insert(l));
}

/// Taking one out of rising labels takes it out of their set.
pub(crate) proof fn lemma_remove_set(ls: Seq<u16>, i: int)
    requires
        rising(ls),
        0 <= i < ls.len(),
    ensures
        ls.remove(i).to_set() == ls.to_set().remove(ls[i]),
{
    let fewer = ls.remove(i);
    assert forall|x: u16| fewer.to_set().contains(x) <==> ls.to_set().remove(ls[i]).contains(x) by {
        if fewer.contains(x) {
            let k = choose|k: int| 0 <= k < fewer.len() && fewer[k] == x;
            if k < i {
                assert(ls[k] == x && ls[k] < ls[i]);
            } else {
                assert(ls[k + 1] == x && ls[i] < ls[k + 1]);
            }
        }
        if ls.contains(x) && x != ls[i] {
            let k = choose|k: int| 0 <= k < ls.len() && ls[k] == x;
            if k < i {
                assert(fewer[k] == x);
            } else {
                assert(k != i);
                assert(fewer[k - 1] == x);
            }
        }
    }
    assert(fewer.to_set() =~= ls.to_set().remove(ls[i]));
}

} // verus!

/// Where `label` goes among `ls`: past every label before the first not below it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= ls@.len(),
        forall|j: int| 0 <= j < r ==> (#[trigger] ls@[j]).number() < label.number(),
        r < ls@.len() ==> ls@[r as int].number() >= label.number(),
))]
pub(crate) fn seek(ls: &[NodeLabel], label: NodeLabel) -> usize {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ls@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] ls@[j]).number() < label.number(),
        ensures
            i <= ls@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] ls@[j]).number() < label.number(),
            i < ls@.len() ==> ls@[i as int].number() >= label.number(),
        decreases ls@.len() - i,
    ))]
    while i < ls.len() {
        let Some(at) = ls.get(i) else {
            break;
        };
        if at.id() >= label.id() {
            break;
        }
        i += 1;
    }
    i
}

/// Whether `ls` has `label` at `i`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (i < ls@.len() && ls@[i as int].number() == label.number()),
))]
pub(crate) fn found(ls: &[NodeLabel], i: usize, label: NodeLabel) -> bool {
    match ls.get(i) {
        Some(at) => at.id() == label.id(),
        None => false,
    }
}

/// Whether `ls` rise.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == rising(label_numbers(ls@)),
))]
pub(crate) fn rises(ls: &[NodeLabel]) -> bool {
    let mut i = 1;
    let mut last = match ls.first() {
        Some(l) => l.id(),
        None => return true,
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= ls@.len(),
            last == ls@[i - 1].number(),
            rising(label_numbers(ls@.subrange(0, i as int))),
        ensures
            i == ls@.len(),
            rising(label_numbers(ls@.subrange(0, i as int))),
        decreases ls@.len() - i,
    ))]
    while i < ls.len() {
        let Some(l) = ls.get(i) else {
            break;
        };
        if l.id() <= last {
            #[cfg(verus_keep_ghost)]
            proof! {
                let ns = label_numbers(ls@);
                assert(ns[i - 1] >= ns[i as int]);
            }
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let was = label_numbers(ls@.subrange(0, i as int));
            let now = label_numbers(ls@.subrange(0, i + 1));
            assert forall|a: int, b: int| 0 <= a < b < now.len() implies now[a] < now[b] by {
                if b < i {
                    assert(now[a] == was[a] && now[b] == was[b]);
                } else if a < i - 1 {
                    assert(now[a] == was[a] && was[a] < was[i - 1]);
                }
            }
        }
        last = l.id();
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ls@.subrange(0, ls@.len() as int) =~= ls@);
    }
    true
}

/// `labels` as a set: rising, each once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        rising(label_numbers(r@)),
        label_numbers(r@).to_set() == label_numbers(labels@).to_set(),
        r@.len() <= labels@.len(),
))]
pub(crate) fn gather(labels: &[NodeLabel]) -> Vec<NodeLabel> {
    let mut set: Vec<NodeLabel> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= labels@.len(),
            set@.len() <= i,
            rising(label_numbers(set@)),
            label_numbers(set@).to_set() == label_numbers(labels@.subrange(0, i as int)).to_set(),
        ensures
            i == labels@.len(),
            set@.len() <= i,
            rising(label_numbers(set@)),
            label_numbers(set@).to_set() == label_numbers(labels@.subrange(0, i as int)).to_set(),
        decreases labels@.len() - i,
    ))]
    while i < labels.len() {
        let Some(&l) = labels.get(i) else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = label_numbers(set@);
            let ghost seen = label_numbers(labels@.subrange(0, i as int));
            assert(label_numbers(labels@.subrange(0, i + 1)) =~= seen.insert(seen.len() as int, l.number()));
            lemma_insert_set(seen, seen.len() as int, l.number());
        }
        let k = seek(&set, l);
        if found(&set, k, l) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(was[k as int] == l.number());
                assert(was.to_set().contains(l.number()));
                assert(was.to_set().insert(l.number()) =~= was.to_set());
            }
        } else {
            set.insert(k, l);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(k < was.len() ==> was[k as int] > l.number());
                assert(label_numbers(set@) =~= was.insert(k as int, l.number()));
                lemma_rising_insert(was, k as int, l.number());
                lemma_insert_set(was, k as int, l.number());
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(labels@.subrange(0, labels@.len() as int) =~= labels@);
    }
    set
}

/// Whether `ls` (rising) lacks `label`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        rising(label_numbers(ls@)),
    ensures
        r == !label_numbers(ls@).contains(label.number()),
))]
pub(crate) fn lacks(ls: &[NodeLabel], label: NodeLabel) -> bool {
    let i = seek(ls, label);
    let r = found(ls, i, label);
    #[cfg(verus_keep_ghost)]
    proof! {
        let ns = label_numbers(ls@);
        if ns.contains(label.number()) {
            let j = choose|j: int| 0 <= j < ns.len() && ns[j] == label.number();
            assert(ls@[j].number() == label.number());
            if (i as int) < j {
                assert(ns[i as int] < ns[j]);
            }
        }
        if r {
            assert(ns[i as int] == label.number());
        }
    }
    !r
}

/// A copy of `ls`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@ == ls@,
))]
pub(crate) fn copied(ls: &[NodeLabel]) -> Vec<NodeLabel> {
    let mut r = Vec::with_capacity(ls.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ls@.len(),
            r@ == ls@.subrange(0, i as int),
        ensures
            r@ == ls@,
        decreases ls@.len() - i,
    ))]
    while i < ls.len() {
        let Some(&label) = ls.get(i) else {
            break;
        };
        r.push(label);
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r@ =~= ls@.subrange(0, i as int));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ls@.subrange(0, ls@.len() as int) =~= ls@);
    }
    r
}
