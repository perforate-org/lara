//! The order of a hub leaf's edges once its unsorted tail merges into its sorted part.
//!
//! # Proof
//!
//! Checked by Verus (`just verus-next`): [`first_above`] finds where the merge starts, every
//! target before it being at most the tail's least; [`merge_order`] lists each index of the
//! sorted part from there and each index the sorted tail names, once each (as multisets), in
//! ascending order of target, the sorted part first among equals. Together: the leaf stays
//! sorted and keeps its edges. [`key`] reads the target at an index. Trusted: [`put`], which
//! copies the edge at an index to a [`Sink`] in the order it is called.

use crate::le;
#[cfg(verus_keep_ghost)]
use crate::le::{fits, u32_of, window};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The target at index `i` of a leaf's targets `bytes`: 0 past their end.
pub(super) closed spec fn key_of(bytes: Seq<u8>, i: int) -> u32 {
    if fits(bytes, 4 * i, 4) { u32_of(window(bytes, 4 * i, 4)) } else { 0 }
}

/// Target `i` of `bytes` is what `word`, their four bytes there, spell.
pub(super) proof fn lemma_key(bytes: Seq<u8>, i: int, word: Seq<u8>)
    requires
        0 <= i,
        4 * i + 4 <= bytes.len(),
        word == seq![bytes[4 * i], bytes[4 * i + 1], bytes[4 * i + 2], bytes[4 * i + 3]],
    ensures
        key_of(bytes, i) == u32_of(word),
{
    assert(window(bytes, 4 * i, 4) =~= word);
}

/// The indices `from..to`.
pub(super) open spec fn indices(from: int, to: int) -> Seq<usize> {
    Seq::new((to - from) as nat, |k: int| (from + k) as usize)
}

/// The indices the first `j` entries of `tail` name.
pub(super) open spec fn named(tail: Seq<(u32, usize)>, j: int) -> Seq<usize> {
    tail.subrange(0, j).map_values(|e: (u32, usize)| e.1)
}

/// Targets `from..to` of `bytes` are in ascending order.
pub(super) open spec fn ascending(bytes: Seq<u8>, from: int, to: int) -> bool {
    forall|a: int, b: int|
        from <= a <= b < to ==> #[trigger] key_of(bytes, a) <= #[trigger] key_of(bytes, b)
}

/// `tail` is sorted by target, and each entry holds the target at the index it names.
pub(super) open spec fn tail_wf(bytes: Seq<u8>, tail: Seq<(u32, usize)>) -> bool {
    &&& forall|k: int| 0 <= k < tail.len() ==> #[trigger] tail[k].0 == key_of(bytes, tail[k].1 as int)
    &&& forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0
}

/// The indices in `out` are in ascending order of target.
pub(super) open spec fn in_order(bytes: Seq<u8>, out: Seq<usize>) -> bool {
    forall|p: int, q: int|
        0 <= p <= q < out.len() ==> #[trigger] key_of(bytes, out[p] as int) <= #[trigger] key_of(
            bytes,
            out[q] as int,
        )
}

} // verus!

/// The target at index `i` of `bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == key_of(bytes@, i as int),
))]
#[inline]
fn key(bytes: &[u8], i: usize) -> u32 {
    let at = i.saturating_mul(4);
    #[cfg(verus_keep_ghost)]
    let _len = bytes.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(at == 4 * i || !fits(bytes@, 4 * i, 4));
    }
    le::u32_at(bytes, at)
}

/// The first index below `sorted` whose target is above `bound`, or `sorted`: where merging a
/// tail whose least target is `bound` starts. The targets below `sorted` are ascending.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ascending(bytes@, 0, sorted as int),
    ensures
        r <= sorted,
        forall|a: int| 0 <= a < r ==> #[trigger] key_of(bytes@, a) <= bound,
        r < sorted ==> key_of(bytes@, r as int) > bound,
))]
pub(super) fn first_above(bytes: &[u8], sorted: usize, bound: u32) -> usize {
    let (mut low, mut high) = (0, sorted);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= sorted,
            ascending(bytes@, 0, sorted as int),
            forall|a: int| 0 <= a < low ==> #[trigger] key_of(bytes@, a) <= bound,
            high < sorted ==> key_of(bytes@, high as int) > bound,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        if key(bytes, mid) <= bound {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|a: int| 0 <= a <= mid implies #[trigger] key_of(bytes@, a) <= bound by {
                    assert(key_of(bytes@, a) <= key_of(bytes@, mid as int));
                }
            }
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    low
}

/// Where a merge copies a leaf's edges to, one after another.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(super) struct Sink<'a> {
    /// The leaf's targets and values as read.
    targets: &'a [u8],
    values: &'a [u8],
    /// Where the merged targets and values go.
    out_targets: &'a mut [u8],
    out_values: &'a mut [u8],
    width: usize,
    /// Edges copied so far.
    written: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Sink<'a> {
    /// A sink copying from `from` (targets, values) to `to`, values of `width` bytes.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    pub(super) fn new(
        from: (&'a [u8], &'a [u8]),
        to: (&'a mut [u8], &'a mut [u8]),
        width: usize,
    ) -> Self {
        let ((targets, values), (out_targets, out_values)) = (from, to);
        Self {
            targets,
            values,
            out_targets,
            out_values,
            width,
            written: 0,
        }
    }

    /// Edges copied so far.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    pub(super) fn written(&self) -> usize {
        self.written
    }
}

/// Copies edge `from` after those copied so far.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[inline]
fn put(sink: &mut Sink<'_>, from: usize) {
    let (written, width) = (sink.written, sink.width);
    le::put(
        sink.out_targets,
        written * 4,
        le::slice(sink.targets, from * 4, 4),
    );
    le::put(
        sink.out_values,
        written * width,
        le::slice(sink.values, from * width, width),
    );
    sink.written += 1;
}

/// Copies to `sink` the edges `start..sorted` and those `tail` names, in ascending order of
/// their targets in `bytes`, returning how many edges `sink` holds; `order` is the indices
/// copied, in order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with -> order: Ghost<Seq<usize>>
    requires
        start <= sorted,
        ascending(bytes@, start as int, sorted as int),
        tail_wf(bytes@, tail@),
    ensures
        order@.len() == sorted - start + tail.len(),
        in_order(bytes@, order@),
        order@.to_multiset() == indices(start as int, sorted as int).to_multiset().add(
            named(tail@, tail.len() as int).to_multiset(),
        ),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the index in bounds, and has no specification for `get`"
)]
pub(super) fn merge_order(
    bytes: &[u8],
    start: usize,
    sorted: usize,
    tail: &[(u32, usize)],
    sink: &mut Sink<'_>,
) -> usize {
    let mut i = start;
    let mut j = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut out: Seq<usize> = Seq::empty();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(indices(start as int, start as int) =~= Seq::<usize>::empty());
        assert(named(tail@, 0) =~= Seq::<usize>::empty());
        assert(out.to_multiset() =~= indices(start as int, i as int).to_multiset().add(
            named(tail@, 0).to_multiset(),
        ));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= sorted,
            j <= tail.len(),
            out.len() == i - start + j,
            ascending(bytes@, start as int, sorted as int),
            tail_wf(bytes@, tail@),
            in_order(bytes@, out),
            forall|p: int| 0 <= p < out.len() ==> {
                &&& (i < sorted ==> #[trigger] key_of(bytes@, out[p] as int) <= key_of(bytes@, i as int))
                &&& (j < tail.len() ==> key_of(bytes@, out[p] as int) <= tail@[j as int].0)
            },
            out.to_multiset() == indices(start as int, i as int).to_multiset().add(
                named(tail@, j as int).to_multiset(),
            ),
        decreases sorted - i + tail.len() - j,
    ))]
    while i < sorted || j < tail.len() {
        let from_tail = j < tail.len() && (i >= sorted || tail[j].0 < key(bytes, i));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = out;
        }
        if from_tail {
            let (_, at) = tail[j];
            put(sink, at);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                out = out.push(at);
                assert(named(tail@, j + 1) =~= named(tail@, j as int).push(at));
                let t = tail@[j as int].0;
                assert(key_of(bytes@, at as int) == t);
                assert forall|p: int| 0 <= p < out.len() implies {
                    &&& (i < sorted ==> #[trigger] key_of(bytes@, out[p] as int) <= key_of(bytes@, i as int))
                    &&& (j + 1 < tail.len() ==> key_of(bytes@, out[p] as int) <= tail@[j + 1].0)
                } by {
                    if j + 1 < tail.len() {
                        assert(tail@[j as int].0 <= tail@[j + 1].0);
                    }
                    if p < before.len() {
                        assert(out[p] == before[p]);
                    }
                }
            }
            j += 1;
        } else {
            put(sink, i);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                out = out.push(i);
                assert(indices(start as int, i + 1) =~= indices(start as int, i as int).push(i));
                assert forall|p: int| 0 <= p < out.len() implies {
                    &&& (i + 1 < sorted ==> #[trigger] key_of(bytes@, out[p] as int) <= key_of(bytes@, i + 1))
                    &&& (j < tail.len() ==> key_of(bytes@, out[p] as int) <= tail@[j as int].0)
                } by {
                    if i + 1 < sorted {
                        assert(key_of(bytes@, i as int) <= key_of(bytes@, i + 1));
                    }
                    if p < before.len() {
                        assert(out[p] == before[p]);
                    }
                }
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert(out.to_multiset() =~= indices(start as int, i as int).to_multiset().add(
                named(tail@, j as int).to_multiset(),
            ));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Ghost(out));
    sink.written()
}
