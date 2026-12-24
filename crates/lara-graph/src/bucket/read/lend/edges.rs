//! A node's edges of a key with their values, handed out one at a time as they are read: each run
//! of targets and values is read where the memory keeps it, and a memory that lends its bytes is
//! never copied from.

#[cfg(verus_keep_ghost)]
use super::super::BUFFER;
use super::super::spot;
#[cfg(verus_keep_ghost)]
use super::super::*;
use super::super::{Cursor, TARGETS, VALUES, Values, read_run};
use super::Lease;
use crate::bucket::head::FULL;
use crate::bucket::hub::Entry;
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::leaf_cap_of;
#[cfg(verus_keep_ghost)]
use crate::bucket::model::lemma_values_wide;
use crate::bucket::read::room::Buffer;
#[cfg(verus_keep_ghost)]
use crate::bucket::run::arrays_wf;
use crate::bucket::{Bucket, Slot, Tier, array, hub, index};
use crate::store::Store;
use crate::store::ids::{Ids, Targets};
use crate::store::le;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Where the run being read keeps its targets and values, when the memory did not lend them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Src {
    /// The read buffer.
    Buffer,
    /// The head read whole.
    Head,
    /// The inline bucket's bytes.
    Few,
}

/// The edges not yet handed out of the run being read, when the memory did not lend them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Run {
    /// Where they lie.
    src: Src,
    /// The offset of the next one's target.
    at: usize,
    /// The offset of the next one's value.
    value: usize,
    /// How many are left.
    left: usize,
    /// How wide each target is.
    ids: Ids,
}

/// The value of an edge handed out: bytes the memory lent, or where the run being read holds it
/// ([`Edges::value`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Value<'g> {
    /// The bytes the memory lent.
    Lent(&'g [u8]),
    /// The offset of the value in the bytes the run lies in.
    Own(Src, usize),
}

/// Edges the memory lent: their targets and their values.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Lent<'g> {
    targets: Targets<'g>,
    values: &'g [u8],
}

/// The numbers of the nodes at the other end of a node's edges of a key, each with its edge's
/// value, in storage order, handed out as they are read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
pub(crate) struct Edges<'g, M: Memory> {
    store: &'g Store<M>,
    /// Bytes of each value.
    width: usize,
    /// The edges the memory lent of the run being read and not yet handed out: read first, and
    /// on their own, so that a lent run is walked as a slice is.
    lent: Lent<'g>,
    run: Run,
    /// The head read whole, if the edges are in it.
    head: [u8; FULL],
    /// The inline bucket's bytes, if the edges are in it.
    few: [u8; 20],
    /// The hub's leaves still to read, if the bucket is a hub.
    cursor: Option<Cursor>,
    /// Where the hub's directory and the runs the memory does not lend are read.
    lease: Lease<'g>,
    /// The node whose edges these are.
    #[cfg(verus_keep_ghost)]
    node: Ghost<int>,
    /// The width of their values.
    #[cfg(verus_keep_ghost)]
    model: Ghost<Width>,
    /// The edges the cursor has not reached.
    #[cfg(verus_keep_ghost)]
    unread: Ghost<Seq<(u32, Seq<u8>)>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The `n` edges whose targets lie in `t` from `at`, in `ids` each, and whose values lie in `v`
/// from `value`, `w` bytes each.
spec fn paired(t: Seq<u8>, v: Seq<u8>, at: int, value: int, n: int, w: int, ids: Ids) -> Seq<(u32, Seq<u8>)> {
    Seq::new(n as nat, |k: int| (ids.word(t.subrange(at + ids.off(k), at + ids.off(k) + ids.size())), v.subrange(value + w * k, value + w * k + w)))
}

/// The edges whose targets are `t` and whose values are the `w` bytes each of `v`.
spec fn lent_edges(t: Seq<u32>, v: Seq<u8>, w: int) -> Seq<(u32, Seq<u8>)> {
    Seq::new(t.len(), |k: int| (t[k], v.subrange(w * k, w * k + w)))
}

/// Targets `t` and values `v` of `w` bytes are whole edges.
spec fn lent_ok(t: Seq<u32>, v: Seq<u8>, w: int) -> bool {
    v.len() == w * t.len()
}

/// The bytes `src` names: the read buffer `buffer`, or the head or the inline bucket of `own`.
spec fn src_bytes(src: Src, buffer: Seq<u8>, own: ([u8; FULL], [u8; 20])) -> Seq<u8> {
    match src {
        Src::Buffer => buffer,
        Src::Head => own.0@,
        Src::Few => own.1@,
    }
}

/// The run's edges, with values of `w` bytes, lie within the bytes it names.
spec fn run_ok(run: Run, w: int, buffer: Seq<u8>, own: ([u8; FULL], [u8; 20])) -> bool {
    let len = src_bytes(run.src, buffer, own).len();
    &&& run.at + run.ids.off(run.left as int) <= len
    &&& run.value + w * run.left <= len
}

/// The run's edges not yet handed out, with values of `w` bytes.
spec fn held_of(run: Run, w: int, buffer: Seq<u8>, own: ([u8; FULL], [u8; 20])) -> Seq<(u32, Seq<u8>)> {
    let bytes = src_bytes(run.src, buffer, own);
    paired(bytes, bytes, run.at as int, run.value as int, run.left as int, w, run.ids)
}

/// A run with nothing left.
spec fn spent() -> Run {
    Run { src: Src::Buffer, at: 0, value: 0, left: 0, ids: Ids::Long }
}

impl<'g, M: Memory> Edges<'g, M> {
    /// The edges of the run the memory did not lend, not yet handed out.
    spec fn held(self) -> Seq<(u32, Seq<u8>)> {
        held_of(self.run, self.width as int, self.lease.buffer@, (self.head, self.few))
    }

    /// The edges not yet handed out: each one's target and value.
    pub(crate) closed spec fn left(self) -> Seq<(u32, Seq<u8>)> {
        lent_edges(self.lent.targets@, self.lent.values@, self.width as int) + self.held() + self.unread@
    }

    /// The bytes of `value`.
    pub(crate) closed spec fn valued(self, value: Value<'g>) -> Seq<u8> {
        match value {
            Value::Lent(bytes) => bytes@,
            Value::Own(src, at) => src_bytes(src, self.lease.buffer@, (self.head, self.few))
                .subrange(at as int, at + self.width),
        }
    }

    /// `value` is a value this read holds.
    pub(crate) closed spec fn names(self, value: Value<'g>) -> bool {
        value matches Value::Own(src, at) ==> at + self.width
            <= src_bytes(src, self.lease.buffer@, (self.head, self.few)).len()
    }

    /// The lent bytes and the run are whole edges, and the cursor, if any, a sound one of the
    /// store whose unread edges are those noted.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        &&& self.width <= 32
        &&& self.lease.buffer@.len() <= BUFFER
        &&& lent_ok(self.lent.targets@, self.lent.values@, self.width as int)
        &&& run_ok(self.run, self.width as int, self.lease.buffer@, (self.head, self.few))
        &&& match self.cursor {
            None => self.unread@ == Seq::<(u32, Seq<u8>)>::empty(),
            Some(c) => {
                &&& c.wf(self.store, self.node@, self.model@, self.lease.buffer@)
                &&& c.bucket.head_of().tier is Hub
                &&& self.width == self.model@.size()
                &&& c.done(self.store, self.model@) + self.unread@
                    == bucket_edges(self.store, c.bucket, self.model@)
            },
        }
    }
}

/// The first of `n` edges, and the rest.
proof fn lemma_first(t: Seq<u8>, v: Seq<u8>, at: int, value: int, n: int, w: int, ids: Ids)
    requires
        1 <= n,
        0 <= w,
    ensures
        paired(t, v, at, value, n, w, ids) == seq![(ids.word(t.subrange(at, at + ids.size())), v.subrange(value, value + w))]
            + paired(t, v, at + ids.size(), value + w, n - 1, w, ids),
{
    let all = paired(t, v, at, value, n, w, ids);
    let rest = paired(t, v, at + ids.size(), value + w, n - 1, w, ids);
    assert forall|k: int| 0 <= k < n - 1 implies #[trigger] rest[k] == all[k + 1] by {
        assert(w * (k + 1) == w + w * k) by (nonlinear_arith);
    }
    assert(w * 0 == 0);
    assert(all =~= seq![(ids.word(t.subrange(at, at + ids.size())), v.subrange(value, value + w))] + rest);
}

/// Lent edges split after the first: what is lent past it is whole edges too.
proof fn lemma_lent_first(t: Seq<u32>, v: Seq<u8>, w: int)
    requires
        lent_ok(t, v, w),
        1 <= t.len(),
        0 <= w,
    ensures
        w <= v.len(),
        lent_ok(t.skip(1), v.subrange(w, v.len() as int), w),
        lent_edges(t, v, w) == seq![(t[0], v.subrange(0, w))] + lent_edges(t.skip(1), v.subrange(w, v.len() as int), w),
{
    let n = t.len() as int;
    let v2 = v.subrange(w, v.len() as int);
    assert(w * n == w + w * (n - 1)) by (nonlinear_arith);
    assert(0 <= w * (n - 1)) by (nonlinear_arith)
        requires 0 <= w, 1 <= n;
    let all = lent_edges(t, v, w);
    let b = lent_edges(t.skip(1), v2, w);
    assert forall|k: int| 0 <= k < n - 1 implies all[k + 1] == #[trigger] b[k] by {
        assert(w * k + w <= w * (n - 1) && 0 <= w * k) by (nonlinear_arith)
            requires 0 <= k < n - 1, 0 <= w;
        assert(w * (k + 1) == w + w * k) by (nonlinear_arith);
        assert(v.subrange(w + w * k, w + w * k + w) =~= v2.subrange(w * k, w * k + w));
    }
    assert(w * 0 == 0);
    assert(all =~= seq![(t[0], v.subrange(0, w))] + b);
}

/// Nothing lent is no edges.
proof fn lemma_none(w: int)
    ensures
        lent_ok(Seq::empty(), Seq::empty(), w),
        lent_edges(Seq::empty(), Seq::empty(), w) == Seq::<(u32, Seq<u8>)>::empty(),
{
    assert(lent_edges(Seq::empty(), Seq::empty(), w) =~= Seq::<(u32, Seq<u8>)>::empty());
}

/// A run with nothing left holds no edges, wherever it lies.
proof fn lemma_spent(w: int, buffer: Seq<u8>, own: ([u8; FULL], [u8; 20]))
    ensures
        run_ok(spent(), w, buffer, own),
        held_of(spent(), w, buffer, own) == Seq::<(u32, Seq<u8>)>::empty(),
{
    assert(held_of(spent(), w, buffer, own) =~= Seq::<(u32, Seq<u8>)>::empty());
}

/// The `n` edges a memory lent from `arrays` are the run's edges there.
proof fn lemma_lent_run<M: Memory>(store: &Store<M>, arrays: (u64, u64), n: int, w: int, t: Seq<u8>, v: Seq<u8>, ids: Ids)
    requires
        0 <= n,
        0 <= w,
        t == bytes_of(store.owned(), arrays.0 as nat, ids.off(n) as nat),
        v.len() == w * n,
        w > 0 && n > 0 ==> v == bytes_of(store.owned(), arrays.1 as nat, (w * n) as nat),
    ensures
        lent_ok(ids.all(t), v, w),
        lent_edges(ids.all(t), v, w) == run_edges(store, arrays, n, w, ids),
{
    let a = lent_edges(ids.all(t), v, w);
    let b = run_edges(store, arrays, n, w, ids);
    lemma_lent(store, arrays.0 as int, n, t, ids);
    assert forall|k: int| 0 <= k < n implies #[trigger] a[k] == b[k] by {
        assert(w * k + w <= w * n && 0 <= w * k) by (nonlinear_arith)
            requires 0 <= k < n, 0 <= w;
        assert(ids.all(t)[k] == run_of(store, arrays.0 as int, n, ids)[k]);
        assert(v.subrange(w * k, w * k + w) =~= bytes_of(store.owned(), (arrays.1 + w * k) as nat, w as nat));
    }
    assert(a =~= b);
}

/// The `n` edges a read put into the read buffer `buf` are those it holds.
proof fn lemma_held_run(buf: Seq<u8>, edges: Seq<(u32, Seq<u8>)>, n: int, w: int, ids: Ids)
    requires
        0 <= w,
        edges.len() == n,
        holds_part(buf, edges, Values::Read(w as usize), ids),
        w <= 32,
    ensures
        paired(buf, buf, TARGETS as int, VALUES as int, n, w, ids) == edges,
{
    let a = paired(buf, buf, TARGETS as int, VALUES as int, n, w, ids);
    assert forall|k: int| 0 <= k < n implies #[trigger] a[k] == edges[k] by {
        assert(target_at(buf, k, ids) == edges[k].0);
        assert(value_read(buf, k, Values::Read(w as usize), edges[k].1));
    }
    assert(a =~= edges);
}

} // verus!

/// The `n` edges at `run.0`, with values of `width` bytes: lent by the memory, or read into the
/// buffer when it does not lend them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        arrays_wf(store, run.0, n as int, width as int, run.1),
        run.1.off(n as int) <= PAGE,
        width * n <= PAGE,
        width <= 32,
    ensures
        lent_ok(r.0@, r.1@, width as int),
        forall|own: ([u8; FULL], [u8; 20])| #[trigger] run_ok(r.2, width as int, final(lease).buffer@, own),
        forall|own: ([u8; FULL], [u8; 20])| lent_edges(r.0@, r.1@, width as int)
            + #[trigger] held_of(r.2, width as int, final(lease).buffer@, own)
            == run_edges(store, run.0, n as int, width as int, run.1),
        final(lease).room == old(lease).room,
        old(lease).buffer@.len() <= BUFFER ==> final(lease).buffer@.len() <= BUFFER,
        old(lease).buffer@.len() == BUFFER ==> {
            &&& final(lease).buffer@.len() == BUFFER
            &&& final(lease).buffer@.subrange(0, TARGETS as int) == old(lease).buffer@.subrange(0, TARGETS as int)
        },
))]
fn read_edges<'g, M: Memory>(
    store: &'g Store<M>,
    run: ((u64, u64), Ids),
    n: usize,
    width: usize,
    lease: &mut Lease<'g>,
) -> (Targets<'g>, &'g [u8], Run) {
    let (arrays, ids) = run;
    let lent = spot::lent(store, arrays, n, width, ids);
    if let Some((targets, values)) = lent {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent_run(store, arrays, n as int, width as int, targets.spelled(), values@, ids);
            assert forall|own: ([u8; FULL], [u8; 20])| lent_edges(targets@, values@, width as int)
                + #[trigger] held_of(spent(), width as int, lease.buffer@, own)
                == run_edges(store, arrays, n as int, width as int, ids) by {
                lemma_spent(width as int, lease.buffer@, own);
                assert(lent_edges(targets@, values@, width as int) + held_of(spent(), width as int, lease.buffer@, own)
                    =~= lent_edges(targets@, values@, width as int));
            }
            assert forall|own: ([u8; FULL], [u8; 20])| #[trigger] run_ok(spent(), width as int, lease.buffer@, own) by {
                lemma_spent(width as int, lease.buffer@, own);
            }
        }
        return (
            targets,
            values,
            Run {
                src: Src::Buffer,
                at: 0,
                value: 0,
                left: 0,
                ids: Ids::Long,
            },
        );
    }
    lease.ready();
    #[cfg(verus_keep_ghost)]
    proof! {
        if width == 0 {
            assert(width * n == 0);
            assert(store.owns(arrays.1 as int, 0));
        }
    }
    read_run(
        store,
        (arrays, ids),
        n,
        Values::Read(width),
        &mut lease.buffer,
    );
    let run = Run {
        src: Src::Buffer,
        at: TARGETS,
        value: VALUES,
        left: n,
        ids,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width as int;
        let edges = run_edges(store, arrays, n as int, w, ids);
        lemma_run_read(store, lease.buffer@, arrays, arrays.1, n as int, w, Values::Read(width), ids);
        lemma_held_run(lease.buffer@, edges, n as int, w, ids);
        lemma_none(w);
        assert forall|own: ([u8; FULL], [u8; 20])| lent_edges(Seq::empty(), Seq::empty(), w)
            + #[trigger] held_of(run, w, lease.buffer@, own) == edges by {
            assert(lent_edges(Seq::empty(), Seq::empty(), w) + held_of(run, w, lease.buffer@, own) =~= edges);
        }
    }
    (Targets::none(), &[], run)
}

/// The edges of the hub's leaf `entry`, with values of `width` bytes, as [`read_edges`] reads
/// them, and how many there are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        leaf_ok(store, entry, width as int),
        width <= 32,
    ensures
        r.0 == leaf_edges(store, entry, width as int).len(),
        lent_ok(r.1.0@, r.1.1@, width as int),
        forall|own: ([u8; FULL], [u8; 20])| #[trigger] run_ok(r.1.2, width as int, final(lease).buffer@, own),
        forall|own: ([u8; FULL], [u8; 20])| lent_edges(r.1.0@, r.1.1@, width as int)
            + #[trigger] held_of(r.1.2, width as int, final(lease).buffer@, own)
            == leaf_edges(store, entry, width as int),
        final(lease).room == old(lease).room,
        old(lease).buffer@.len() <= BUFFER ==> final(lease).buffer@.len() <= BUFFER,
        old(lease).buffer@.len() == BUFFER ==> {
            &&& final(lease).buffer@.len() == BUFFER
            &&& final(lease).buffer@.subrange(0, TARGETS as int) == old(lease).buffer@.subrange(0, TARGETS as int)
        },
))]
fn read_leaf<'g, M: Memory>(
    store: &'g Store<M>,
    entry: Entry,
    width: usize,
    lease: &mut Lease<'g>,
) -> (usize, (Targets<'g>, &'g [u8], Run)) {
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width as int;
        lemma_leaf_arrays(store, entry, w);
        lemma_leaf(w, entry.sorted + entry.tail, entry.ids);
    }
    let n = index(entry.len());
    let values = hub::value_at(entry.run(), 0, width);
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width as int;
        let z = entry.ids.size();
        let cap = leaf_cap_of(w, entry.ids);
        entry.ids.lemma_off(cap);
        assert(values == leaf_arrays(entry.leaf, w, entry.ids).1);
        assert(w * n <= PAGE) by (nonlinear_arith)
            requires z * cap + w * n <= PAGE, 0 <= cap, 2 <= z;
    }
    (
        n,
        read_edges(store, ((entry.leaf, values), entry.ids), n, width, lease),
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'g, M: Memory> Edges<'g, M> {
    /// The edges `part` holds, the lent targets and values and the run read into `lease`'s
    /// buffer or held in `own`, with values of `width` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            at_width.1 <= 32,
            lease.buffer@.len() <= BUFFER,
            lent_ok(part.0@, part.1@, at_width.1 as int),
            run_ok(part.2, at_width.1 as int, lease.buffer@, own),
        ensures
            r.left() == lent_edges(part.0@, part.1@, at_width.1 as int)
                + held_of(part.2, at_width.1 as int, lease.buffer@, own),
    ))]
    fn plain(
        at_width: (&'g Store<M>, usize),
        part: (Targets<'g>, &'g [u8], Run),
        lease: Lease<'g>,
        own: ([u8; FULL], [u8; 20]),
    ) -> Self {
        let (store, width) = at_width;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost buffer = lease.buffer@;
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {node: Ghost(0), model: Ghost(arbitrary()), unread: Ghost(Seq::empty())}
        let r = Self {
            store,
            width,
            lent: Lent {
                targets: part.0,
                values: part.1,
            },
            run: part.2,
            head: own.0,
            few: own.1,
            cursor: None,
            lease,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            node: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            model: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            unread: erased!(Ghost),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r.left() =~= lent_edges(part.0@, part.1@, width as int) + held_of(part.2, width as int, buffer, own));
        }
        r
    }

    /// The edges `part` holds, as [`Self::plain`] takes them, and then those of `unread`, which
    /// the hub's cursor `at.0` has yet to reach.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Ghost(unread): Ghost<Seq<(u32, Seq<u8>)>>
        requires
            at_width.1 <= 32,
            at.1.buffer@.len() <= BUFFER,
            lent_ok(part.0@, part.1@, at_width.1 as int),
            run_ok(part.2, at_width.1 as int, at.1.buffer@, own),
            at.0.wf(at_width.0, node, model, at.1.buffer@),
            at.0.bucket.head_of().tier is Hub,
            at_width.1 == model.size(),
            at.0.done(at_width.0, model) + unread == bucket_edges(at_width.0, at.0.bucket, model),
        ensures
            r.left() == lent_edges(part.0@, part.1@, at_width.1 as int)
                + held_of(part.2, at_width.1 as int, at.1.buffer@, own) + unread,
            r.lent.targets@ == part.0@,
            r.held() == held_of(part.2, at_width.1 as int, at.1.buffer@, own),
    ))]
    fn reading(
        at_width: (&'g Store<M>, usize),
        part: (Targets<'g>, &'g [u8], Run),
        at: (Cursor, Lease<'g>),
        own: ([u8; FULL], [u8; 20]),
    ) -> Self {
        let (store, width) = at_width;
        let (cursor, lease) = at;
        #[cfg(verus_keep_ghost_body)]
        proof_with! {node: Ghost(node), model: Ghost(model), unread: Ghost(unread)}
        let r = Self {
            store,
            width,
            lent: Lent {
                targets: part.0,
                values: part.1,
            },
            run: part.2,
            head: own.0,
            few: own.1,
            cursor: Some(cursor),
            lease,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            node: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            model: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            unread: erased!(Ghost),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r.left() =~= lent_edges(part.0@, part.1@, width as int)
                + held_of(part.2, width as int, r.lease.buffer@, own) + unread);
        }
        r
    }

    /// No edges, of a graph whose read buffer is `room`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.left() == Seq::<(u32, Seq<u8>)>::empty(),
    ))]
    pub(crate) fn none(store: &'g Store<M>, room: &'g Buffer) -> Self {
        let lease = Lease::of(room);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_none(0);
        }
        let r = Self::plain(
            (store, 0),
            (
                Targets::none(),
                &[],
                Run {
                    src: Src::Buffer,
                    at: 0,
                    value: 0,
                    left: 0,
                    ids: Ids::Long,
                },
            ),
            lease,
            ([0; FULL], [0; 20]),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r.left() =~= Seq::<(u32, Seq<u8>)>::empty());
        }
        r
    }

    /// The edges of an inline bucket whose head, `bytes`, holds them in a slot of `shape.0`
    /// bytes, `shape.1.0` of them with targets of `shape.1.1` each and values of `width` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Ghost(bucket): Ghost<Bucket>
        requires
            bucket.ok(at_room.0, node, model),
            bucket.place_of().slot_of().size() == shape.0,
            bucket.head_of().written(Slot::Fit(shape.0), bytes@),
            bucket.head_of().is_inline(),
            shape.1.0 == bucket.head_of().count_spec(),
            shape.1.1 == bucket.head_of().ids_spec(),
            width == model.size(),
        ensures
            r.left() == bucket.edges_in(at_room.0, model),
    ))]
    pub(crate) fn head(
        at_room: (&'g Store<M>, &'g Buffer),
        bytes: [u8; FULL],
        shape: (u8, (usize, Ids)),
        width: usize,
    ) -> Self {
        let (store, room) = at_room;
        let (size, (count, ids)) = shape;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_head_bytes(store, node, bucket, model, bytes@, size);
        }
        let values = 3 + Slot::Fit(size).cap_bytes(ids, width);
        let run = Run {
            src: Src::Head,
            at: 3,
            value: values,
            left: count,
            ids,
        };
        let lease = Lease::of(room);
        let few = [0; 20];
        #[cfg(verus_keep_ghost)]
        proof! {
            let (w, n) = (width as int, count as int);
            ids.lemma_off(n);
            assert(n * w == w * n) by (nonlinear_arith);
            lemma_none(w);
            let e = bucket.edges_in(store, model);
            let held = held_of(run, w, lease.buffer@, (bytes, few));
            assert forall|k: int| 0 <= k < n implies #[trigger] held[k] == e[k] by {
                assert(window(bytes@, 3 + ids.off(k), ids.size()) =~= bytes@.subrange(3 + ids.off(k), 3 + ids.off(k) + ids.size()));
            }
            assert(held =~= e);
            assert(Seq::<(u32, Seq<u8>)>::empty() + held =~= e);
        }
        Self::plain(
            (store, width),
            (Targets::none(), &[], run),
            lease,
            (bytes, few),
        )
    }

    /// The edges of `bucket`, an inline one, with values of `width` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
        requires
            at_room.0.wf(),
            bucket.ok(at_room.0, node, model),
            bucket.head_of().tier is Inline,
            width == model.size(),
        ensures
            r.left() == bucket.edges_in(at_room.0, model),
    ))]
    fn few(at_room: (&'g Store<M>, &'g Buffer), bucket: Bucket, width: usize) -> Self {
        let (store, room) = at_room;
        #[cfg(verus_keep_ghost)]
        proof! {
            bucket.lemma_model(store, node, model);
            bucket.lemma_ok(store, node, model);
            lemma_values_wide(store, node, bucket, model);
        }
        let Tier::Inline { count, ids, data } = bucket.head.tier else {
            return Self::none(store, room);
        };
        let n = usize::from(count);
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::bucket::head::lemma_fitted(bucket.head, bucket.place_of().slot_of());
        }
        let values = bucket.slot().cap_bytes(ids, width);
        let run = Run {
            src: Src::Few,
            at: 0,
            value: values,
            left: n,
            ids,
        };
        let lease = Lease::of(room);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = bucket.place_of().slot_of();
            let w = width as int;
            bucket.head_of().lemma_inline(slot, model);
            slot.lemma_room(n as int, w, ids);
            let z = ids.size();
            ids.lemma_off(n as int);
            bucket.lemma_inline_edges(store, model);
            let edges = bucket.edges_of(model);
            assert(n * w <= 20) by (nonlinear_arith)
                requires n * (z + w) <= 20, 0 <= w, 2 <= z, 0 <= n;
            assert(n * w == w * n) by (nonlinear_arith);
            let words = ids.all(data@.subrange(0, ids.off(n as int)));
            ids.lemma_part(data@, 0, n as int);
            let vals = data@.subrange(values as int, values + n * w);
            let held = held_of(run, w, lease.buffer@, ([0; FULL], data));
            assert(edges.len() == n);
            assert forall|k: int| 0 <= k < n implies #[trigger] held[k] == edges[k] by {
                assert(edges[k] == (words[k], vals.subrange(w * k, w * k + w)));
                assert(words[k] == ids.all(data@)[k]);
                assert(w * k + w <= n * w && 0 <= w * k) by (nonlinear_arith)
                    requires 0 <= k < n, 0 <= w;
                assert(vals.subrange(w * k, w * k + w) =~= data@.subrange(values + w * k, values + w * k + w));
            }
            assert(held =~= edges);
            lemma_none(w);
            assert(Seq::<(u32, Seq<u8>)>::empty() + held =~= edges);
        }
        Self::plain(
            (store, width),
            (Targets::none(), &[], run),
            lease,
            ([0; FULL], data),
        )
    }

    /// The edges of `bucket`, with values of `width` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
        requires
            at_room.0.wf(),
            bucket.ok(at_room.0, node, model),
            width == model.size(),
        ensures
            r.left() == bucket.edges_in(at_room.0, model),
    ))]
    pub(crate) fn bucket(
        at_room: (&'g Store<M>, &'g Buffer),
        bucket: Bucket,
        width: usize,
    ) -> Self {
        let (store, room) = at_room;
        #[cfg(verus_keep_ghost)]
        proof! {
            bucket.lemma_model(store, node, model);
            bucket.lemma_ok(store, node, model);
            lemma_values_wide(store, node, bucket, model);
        }
        match bucket.head.tier {
            Tier::Inline { .. } => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(model));
                Self::few(at_room, bucket, width)
            }
            Tier::Array {
                count,
                class,
                at,
                ids,
            } => {
                let n = usize::from(count);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_arrays(store, bucket.head_of(), width as int, n as int);
                }
                let values = array::values_of(class, at, width, ids);
                let mut lease = Lease::of(room);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let w = width as int;
                    class.lemma_valid();
                    assert(arrays_of(bucket.head_of(), w) == (at, values));
                    ids.lemma_off(n as int);
                    assert(ids.off(n as int) + w * n <= PAGE);
                }
                let (lent, lent_values, run) =
                    read_edges(store, ((at, values), ids), n, width, &mut lease);
                let r = Self::plain(
                    (store, width),
                    (lent, lent_values, run),
                    lease,
                    ([0; FULL], [0; 20]),
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(r.left() =~= bucket.edges_in(store, model));
                }
                r
            }
            Tier::Hub { .. } => {
                let mut lease = Lease::of(room);
                lease.buffer = room.take();
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(model));
                let cursor = Cursor::new(bucket, store, &mut lease.buffer);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_none(width as int);
                }
                let own: ([u8; FULL], [u8; 20]) = ([0; FULL], [0; 20]);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(Seq::<(u32, Seq<u8>)>::empty() + bucket.edges_in(store, model) =~= bucket.edges_in(store, model));
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(
                    Ghost(node),
                    Ghost(model),
                    Ghost(bucket.edges_in(store, model))
                );
                let r = Self::reading(
                    (store, width),
                    (
                        Targets::none(),
                        &[],
                        Run {
                            src: Src::Buffer,
                            at: 0,
                            value: 0,
                            left: 0,
                            ids: Ids::Long,
                        },
                    ),
                    (cursor, lease),
                    own,
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(r.left() =~= bucket.edges_in(store, model));
                }
                r
            }
        }
    }

    /// The bytes `src` names.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == src_bytes(src, self.lease.buffer@, (self.head, self.few)),
    ))]
    #[inline]
    fn bytes(&self, src: Src) -> &[u8] {
        match src {
            Src::Buffer => self.lease.buffer.as_slice(),
            Src::Head => &self.head,
            Src::Few => &self.few,
        }
    }

    /// The bytes of `value`, an edge's value this read handed out.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.names(value),
        ensures
            r@ == self.valued(value),
    ))]
    #[inline]
    pub(crate) fn value(&self, value: Value<'g>) -> &[u8] {
        match value {
            Value::Lent(bytes) => bytes,
            Value::Own(src, at) => le::slice(self.bytes(src), at, self.width),
        }
    }

    /// The next of the lent edges, if there are any.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some((t, v)) ==> old(self).left().len() > 0
                && old(self).left()[0] == (t, final(self).valued(v))
                && final(self).names(v)
                && final(self).left() == old(self).left().drop_first(),
            r is None ==> *final(self) == *old(self) && old(self).lent.targets@.len() == 0,
    ))]
    #[inline]
    fn next_lent(&mut self) -> Option<(u32, Value<'g>)> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&*self);
        }
        let (t, rest) = self.lent.targets.split_first()?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (whole, values) = (self.lent.targets@, self.lent.values@);
            lemma_lent_first(whole, values, self.width as int);
        }
        let (value, others) = self.lent.values.split_at_checked(self.width)?;
        self.lent = Lent {
            targets: rest,
            values: others,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(value@ =~= values.subrange(0, self.width as int));
            assert(others@ =~= values.subrange(self.width as int, values.len() as int));
            assert(old(self).left() =~= seq![(t, value@)] + self.left());
        }
        Some((t, Value::Lent(value)))
    }

    /// The next edge of the run held, if it has any.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).lent.targets@.len() == 0,
        ensures
            r matches Some((t, v)) ==> old(self).left().len() > 0
                && old(self).left()[0] == (t, final(self).valued(v))
                && final(self).names(v)
                && final(self).left() == old(self).left().drop_first()
                && final(self).lent.targets@.len() == 0,
            r is None ==> *final(self) == *old(self) && old(self).held() == Seq::<(u32, Seq<u8>)>::empty(),
    ))]
    #[inline]
    fn pop_run(&mut self) -> Option<(u32, Value<'g>)> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&*self);
            assert(lent_edges(self.lent.targets@, self.lent.values@, self.width as int) =~= Seq::<(u32, Seq<u8>)>::empty());
        }
        let run = self.run;
        if run.left == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.held() =~= Seq::<(u32, Seq<u8>)>::empty());
            }
            return None;
        }
        let bytes = self.bytes(run.src);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (w, n) = (self.width as int, run.left as int);
            assert(w * n == w + w * (n - 1)) by (nonlinear_arith);
            assert(0 <= w * (n - 1)) by (nonlinear_arith)
                requires 0 <= w, 1 <= n;
            use_type_invariant(&*self);
            assert(bytes@.len() <= BUFFER);
            lemma_first(bytes@, bytes@, run.at as int, run.value as int, n, w, run.ids);
            run.ids.lemma_off(n);
            assert(window(bytes@, run.at as int, run.ids.size()) =~= bytes@.subrange(run.at as int, run.at + run.ids.size()));
        }
        let t = run.ids.at(bytes, run.at);
        self.run = Run {
            src: run.src,
            at: run.at + run.ids.len(),
            value: run.value + self.width,
            left: run.left - 1,
            ids: run.ids,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(old(self).left() =~= seq![(t, bytes@.subrange(run.value as int, run.value + w))] + self.left());
        }
        Some((t, Value::Own(run.src, run.value)))
    }

    /// `self` with its cursor moved on to the next run that has edges, if any is left: what is
    /// left to hand out is the same.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.lent.targets@.len() == 0,
            self.held() == Seq::<(u32, Seq<u8>)>::empty(),
            self.cursor is Some,
        ensures
            r.left() == self.left(),
            r.left().len() > 0 ==> r.lent.targets@.len() > 0 || r.held().len() > 0,
    ))]
    #[inline(never)]
    fn refilled(self) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            use_type_invariant(&self);
            let ghost was = self.left();
            lemma_none(self.width as int);
            assert(lent_edges(self.lent.targets@, self.lent.values@, self.width as int) =~= Seq::<(u32, Seq<u8>)>::empty());
            assert(was =~= self.unread@);
            let ghost node = self.node@;
            let ghost model = self.model@;
        }
        let store = self.store;
        let width = self.width;
        let mut lease = self.lease;
        let Some(mut cursor) = self.cursor else {
            return Self::none(store, lease.room);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost bucket = cursor.bucket;
            let ghost all = bucket_edges(store, bucket, model);
        }
        // Bound: fuel: each turn spends a step of the cursor, as in `visit_cursor`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cursor.wf(store, node, model, lease.buffer@),
            cursor.bucket == bucket,
            bucket.head_of().tier is Hub,
            all == bucket_edges(store, bucket, model),
            width == model.size(),
            width <= 32,
            was == self.left(),
            cursor.done(store, model) + was == all,
        decreases cursor.left(store),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost done = cursor.done(store, model);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(model));
            let next = cursor.next_entry(store, &mut lease.buffer);
            let Some(entry) = next else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(was.len() == 0);
                    assert(was =~= Seq::<(u32, Seq<u8>)>::empty());
                }
                return Self::none(store, lease.room);
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost w = width as int;
                let ghost before = lease.buffer@;
            }
            let (n, (lent, lent_values, run)) = read_leaf(store, entry, width, &mut lease);
            let own: ([u8; FULL], [u8; 20]) = ([0; FULL], [0; 20]);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                cursor.lemma_kept(store, node, model, before, lease.buffer@);
                cursor.lemma_done_bounded(store, node, model, lease.buffer@);
                let ghost after = cursor.done(store, model);
                let ghost part = leaf_edges(store, entry, w);
                let ghost rest = all.skip(after.len() as int);
                assert(after =~= done + part);
                assert(all.take(after.len() as int) == after);
                assert(all =~= after + rest);
                assert(all.skip(done.len() as int) =~= was);
                assert(all.skip(done.len() as int) =~= part + rest);
                assert(lent_edges(lent@, lent_values@, w) + held_of(run, w, lease.buffer@, own) == part);
            }
            if n > 0 {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(model), Ghost(rest));
                let r = Self::reading(
                    (store, width),
                    (lent, lent_values, run),
                    (cursor, lease),
                    own,
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(r.left() =~= part + rest);
                    assert(after =~= done + part);
                    assert(r.left().len() > 0 ==> r.lent.targets@.len() > 0 || r.held().len() > 0) by {
                        if r.lent.targets@.len() == 0 {
                            assert(lent_edges(lent@, lent_values@, w).len() == 0);
                        }
                    }
                }
                return r;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(part.len() == 0);
                assert(after =~= done + part);
                assert(after + was =~= all);
            }
        }
    }

    /// The next edge, none once every edge has been handed out.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some((t, v)) ==> old(self).left().len() > 0
                && old(self).left()[0] == (t, final(self).valued(v))
                && final(self).names(v)
                && final(self).left() == old(self).left().drop_first(),
            r is None ==> old(self).left().len() == 0 && final(self).left().len() == 0,
    ))]
    #[inline]
    pub(crate) fn next_edge(&mut self) -> Option<(u32, Value<'g>)> {
        let lent = self.next_lent();
        if lent.is_some() {
            return lent;
        }
        self.next_unlent()
    }

    /// The next edge once the lent ones are spent: from the run held, or the next run.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).lent.targets@.len() == 0,
        ensures
            r matches Some((t, v)) ==> old(self).left().len() > 0
                && old(self).left()[0] == (t, final(self).valued(v))
                && final(self).names(v)
                && final(self).left() == old(self).left().drop_first(),
            r is None ==> old(self).left().len() == 0 && final(self).left().len() == 0,
    ))]
    #[inline(never)]
    fn next_unlent(&mut self) -> Option<(u32, Value<'g>)> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&*self);
        }
        let held = self.pop_run();
        if held.is_some() {
            return held;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_none(self.width as int);
            if self.cursor is None {
                assert(self.left() =~= Seq::<(u32, Seq<u8>)>::empty());
            }
        }
        self.cursor?;
        let mut was = Self::none(self.store, self.lease.room);
        core::mem::swap(self, &mut was);
        *self = was.refilled();
        let lent = self.next_lent();
        if lent.is_some() {
            return lent;
        }
        self.pop_run()
    }

    /// Calls `f` with each edge's target and value left, walking each run the memory lends as
    /// a slice: [`Self::next_edge`] and the lent edges it would hand out, as they are.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[inline]
    pub(crate) fn fold_edges<B>(mut self, init: B, mut f: impl FnMut(B, u32, &[u8]) -> B) -> B {
        let mut acc = init;
        // Bound: fuel: each turn hands out an edge or ends, as `next_edge` does.
        loop {
            let Lent { targets, values } = core::mem::replace(
                &mut self.lent,
                Lent {
                    targets: Targets::none(),
                    values: &[],
                },
            );
            acc = walk((targets, values), self.width, acc, &mut f);
            // The run held in the buffer, the head or the inline bytes, walked as a slice too.
            let run = self.run;
            let bytes = self.bytes(run.src);
            let held = (
                run.left
                    .checked_mul(run.ids.len())
                    .and_then(|n| bytes.get(run.at..run.at.checked_add(n)?)),
                run.left
                    .checked_mul(self.width)
                    .and_then(|n| bytes.get(run.value..run.value.checked_add(n)?)),
            );
            if let (Some(targets), Some(values)) = held {
                let targets = Targets::new(targets, run.ids);
                acc = walk((targets, values), self.width, acc, &mut f);
                self.run.left = 0;
            }
            match self.next_edge() {
                Some((t, v)) => acc = f(acc, t, self.value(v)),
                None => return acc,
            }
        }
    }
}

/// Calls `f` with each of the lent edges whose targets are `lent.0` and whose values, `width`
/// bytes each, are `lent.1`, in turn.
#[cfg_attr(verus_keep_ghost, verifier::external)]
#[inline]
fn walk<B>(
    lent: (Targets<'_>, &[u8]),
    width: usize,
    init: B,
    f: &mut impl FnMut(B, u32, &[u8]) -> B,
) -> B {
    let (targets, values) = lent;
    let (words, ids) = targets.parts();
    match ids {
        Ids::Short => walk_words::<2, B>((words, values), width, init, |word, acc, value| {
            f(acc, u32::from(u16::from_le_bytes(word)), value)
        }),
        Ids::Long => walk_words::<4, B>((words, values), width, init, |word, acc, value| {
            f(acc, u32::from_le_bytes(word), value)
        }),
    }
}

/// [`walk`] over targets of `T` bytes each, a loop for each common width of values.
#[cfg_attr(verus_keep_ghost, verifier::external)]
#[inline]
fn walk_words<const T: usize, B>(
    lent: (&[u8], &[u8]),
    width: usize,
    init: B,
    mut f: impl FnMut([u8; T], B, &[u8]) -> B,
) -> B {
    let words = lent.0.as_chunks::<T>().0.iter();
    match width {
        0 => words.fold(init, |acc, word| f(*word, acc, &[])),
        4 => zipped(words, lent.1.as_chunks::<4>().0.iter(), init, f),
        8 => zipped(words, lent.1.as_chunks::<8>().0.iter(), init, f),
        16 => zipped(words, lent.1.as_chunks::<16>().0.iter(), init, f),
        _ => words
            .zip(lent.1.chunks_exact(width))
            .fold(init, |acc, (word, value)| f(*word, acc, value)),
    }
}

/// [`walk_words`] over values of `W` bytes each, `W` known when compiled.
#[cfg_attr(verus_keep_ghost, verifier::external)]
#[inline]
fn zipped<const T: usize, const W: usize, B>(
    words: core::slice::Iter<'_, [u8; T]>,
    values: core::slice::Iter<'_, [u8; W]>,
    init: B,
    mut f: impl FnMut([u8; T], B, &[u8]) -> B,
) -> B {
    words
        .zip(values)
        .fold(init, |acc, (word, value)| f(*word, acc, value))
}
