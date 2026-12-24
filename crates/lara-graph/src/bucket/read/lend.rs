//! A node's edges of a key handed out one at a time, each run of targets read where the memory
//! keeps it: nothing is gathered first, and a memory that lends its bytes is never copied from.

use super::room::Buffer;
use super::spot::array_spot;
#[cfg(verus_keep_ghost)]
use super::spot::lemma_array_spot;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{BUFFER, Cursor, Spot, TARGETS, Values, read_run};
use crate::bucket::head::FULL;
use crate::bucket::{Bucket, Tier};
use crate::edge::NodeId;
use crate::store::Store;
use crate::store::ids::{Ids, Targets};
use crate::store::memory::Memory;
use alloc::vec::Vec;
use core::fmt;
use core::iter::FusedIterator;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) mod edges;

/// The targets not yet handed out of the run being read, when the memory did not lend them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Run {
    /// None, or all the memory lent.
    Done,
    /// Targets read into the read buffer: the offset of the next and the end.
    Held(usize, usize, Ids),
    /// Targets in the head read whole: the offset of the next and the end.
    Head(usize, usize, Ids),
    /// Targets the inline bucket keeps: the offset of the next and the end.
    Few(usize, usize, Ids),
}

/// The graph's read buffer while a read holds it: taken from the room once it is needed, and put
/// back when the read is dropped.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Lease<'g> {
    buffer: Vec<u8>,
    room: &'g Buffer,
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl Drop for Lease<'_> {
    fn drop(&mut self) {
        if self.buffer.capacity() != 0 {
            self.room.put(core::mem::take(&mut self.buffer));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'g> Lease<'g> {
    /// No buffer yet, of the room `room`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.buffer@.len() == 0,
            r.room == room,
    ))]
    const fn of(room: &'g Buffer) -> Self {
        Self {
            buffer: Vec::new(),
            room,
        }
    }

    /// Makes the buffer one to read into, taking the room's if it has not yet.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).buffer@.len() == BUFFER,
            final(self).room == old(self).room,
            old(self).buffer@.len() == BUFFER ==> final(self).buffer@ == old(self).buffer@,
    ))]
    #[cold]
    #[inline(never)]
    fn ready(&mut self) {
        if self.buffer.len() != BUFFER {
            self.buffer = self.room.take();
            if self.buffer.len() != BUFFER {
                self.buffer.resize(BUFFER, 0);
            }
        }
    }
}

/// The nodes at the other end of a node's edges of a label in a direction, in storage order,
/// handed out as they are read ([`Graph::iter_neighbors`](crate::Graph::iter_neighbors)): nothing is
/// gathered first, and the targets a memory lends ([`Memory::slice`]) are read where they lie.
/// Walked with `for_each`, `fold` or anything built on them, such as `sum`, a run of lent
/// targets is walked as a slice is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
pub struct Adjacent<'g, M: Memory> {
    store: &'g Store<M>,
    /// The targets the memory lent of the run being read and not yet handed out: read first, and
    /// on their own, so that a lent run is walked as a slice is.
    lent: Targets<'g>,
    run: Run,
    /// The head read whole, if the targets are in it.
    head: [u8; FULL],
    /// The inline bucket's bytes, if the targets are in it.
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
    width: Ghost<Width>,
    /// The targets of the edges the cursor has not reached.
    #[cfg(verus_keep_ghost)]
    unread: Ghost<Seq<u32>>,
}

impl<M: Memory> fmt::Debug for Adjacent<'_, M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Adjacent").finish_non_exhaustive()
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The targets that `bytes` spells in `ids` each from `at` to `end`.
spec fn held_in(bytes: Seq<u8>, at: usize, end: usize, ids: Ids) -> Seq<u32> {
    ids.all(bytes.subrange(at as int, end as int))
}

/// Offsets `at` and `end` bound whole targets of `ids` each within `len` bytes.
spec fn bounds(at: usize, end: usize, len: int, ids: Ids) -> bool {
    &&& at <= end <= len
    &&& (end - at) % ids.size() == 0
}

/// The run's offsets bound whole targets, in the buffer for one read into it.
spec fn run_ok(run: Run, buffer: Seq<u8>) -> bool {
    match run {
        Run::Done => true,
        Run::Held(at, end, ids) => bounds(at, end, buffer.len() as int, ids),
        Run::Head(at, end, ids) => bounds(at, end, FULL as int, ids),
        Run::Few(at, end, ids) => bounds(at, end, 20, ids),
    }
}

/// The targets of the run not yet handed out, with `buffer` the read buffer and `own` the head
/// and the inline bucket read whole.
spec fn held_of(run: Run, buffer: Seq<u8>, own: ([u8; FULL], [u8; 20])) -> Seq<u32> {
    match run {
        Run::Done => Seq::empty(),
        Run::Held(at, end, ids) => held_in(buffer, at, end, ids),
        Run::Head(at, end, ids) => held_in(own.0@, at, end, ids),
        Run::Few(at, end, ids) => held_in(own.1@, at, end, ids),
    }
}

impl<'g, M: Memory> Adjacent<'g, M> {
    /// The targets of the run the memory did not lend, not yet handed out.
    spec fn held(self) -> Seq<u32> {
        held_of(self.run, self.lease.buffer@, (self.head, self.few))
    }

    /// The numbers of the nodes not yet handed out.
    pub(crate) closed spec fn left(self) -> Seq<u32> {
        self.lent@ + self.held() + self.unread@
    }

    /// The nodes not yet handed out.
    pub closed spec fn ahead(self) -> Seq<NodeId> {
        self.left().map_values(|n: u32| NodeId::numbered(n))
    }

    /// The nodes not yet handed out are those numbered as [`Self::left`] says.
    pub(crate) proof fn lemma_ahead(self)
        ensures
            self.ahead() == self.left().map_values(|n: u32| NodeId::numbered(n)),
    {
    }

    /// The runs are whole targets, and the cursor, if any, a sound one of the store whose
    /// unread edges' targets are those noted.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        &&& self.lent.whole()
        &&& run_ok(self.run, self.lease.buffer@)
        &&& match self.cursor {
            None => self.unread@ == Seq::<u32>::empty(),
            Some(c) => {
                &&& c.wf(self.store, self.node@, self.width@, self.lease.buffer@)
                &&& !(c.bucket.head_of().tier is Inline)
                &&& targets(c.done(self.store, self.width@)) + self.unread@
                    == targets(bucket_edges(self.store, c.bucket, self.width@))
            },
        }
    }
}

/// A whole number of targets split after the first are that target and the rest.
proof fn lemma_first(whole: Seq<u8>, n: u32, ids: Ids)
    requires
        whole.len() >= ids.size(),
        whole.len() as int % ids.size() == 0,
        n == ids.word(whole.subrange(0, ids.size())),
    ensures
        ids.all(whole) == seq![n] + ids.all(whole.subrange(ids.size(), whole.len() as int)),
{
    let tail = whole.subrange(ids.size(), whole.len() as int);
    let all = seq![n] + ids.all(tail);
    assert forall|k: int| 0 <= k < all.len() implies #[trigger] all[k] == ids.all(whole)[k] by {
        if k > 0 {
            assert(tail.subrange(ids.off(k - 1), ids.off(k - 1) + ids.size())
                =~= whole.subrange(ids.off(k), ids.off(k) + ids.size()));
        }
    }
    assert(all =~= ids.all(whole));
}

/// The targets from `at` to `end` are the one at `at` and those after it.
proof fn lemma_popped(bytes: Seq<u8>, at: usize, end: usize, t: u32, ids: Ids)
    requires
        bounds(at, end, bytes.len() as int, ids),
        at < end,
        t == ids.word(window(bytes, at as int, ids.size())),
    ensures
        bounds((at + ids.size()) as usize, end, bytes.len() as int, ids),
        held_in(bytes, at, end, ids) == seq![t] + held_in(bytes, (at + ids.size()) as usize, end, ids),
{
    let whole = bytes.subrange(at as int, end as int);
    assert(whole.subrange(0, ids.size()) =~= window(bytes, at as int, ids.size()));
    assert(whole.subrange(ids.size(), whole.len() as int) =~= bytes.subrange(at + ids.size(), end as int));
    lemma_first(whole, t, ids);
}

/// No targets lie between equal offsets.
proof fn lemma_spent(bytes: Seq<u8>, at: usize, ids: Ids)
    requires
        at <= bytes.len(),
    ensures
        held_in(bytes, at, at, ids) == Seq::<u32>::empty(),
{
    assert(held_in(bytes, at, at, ids) =~= Seq::<u32>::empty());
}

} // verus!

#[cfg(verus_keep_ghost)]
walks_ahead!(Adjacent<'g, M>, 'g, M: Memory);

/// The `spot.len` targets at `spot.at`, as the bytes the memory lends of them, or as a run read
/// into the buffer when it does not.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(spot.at as int, spot.ids.off(spot.len as int)),
        spot.ids.off(spot.len as int) <= PAGE,
    ensures
        r.0.whole(),
        run_ok(r.1, final(lease).buffer@),
        r.1 is Done || r.1 is Held,
        forall|own: ([u8; FULL], [u8; 20])| r.0@ + #[trigger] held_of(r.1, final(lease).buffer@, own)
            == run_of(store, spot.at as int, spot.len as int, spot.ids),
        final(lease).room == old(lease).room,
        old(lease).buffer@.len() == BUFFER ==> {
            &&& final(lease).buffer@.len() == BUFFER
            &&& final(lease).buffer@.subrange(0, TARGETS as int) == old(lease).buffer@.subrange(0, TARGETS as int)
        },
))]
fn read_spot<'g, M: Memory>(
    store: &'g Store<M>,
    spot: Spot,
    lease: &mut Lease<'g>,
) -> (Targets<'g>, Run) {
    #[cfg(verus_keep_ghost)]
    proof! {
        spot.ids.lemma_off(spot.len as int);
    }
    let lent = store.slice(spot.at, spot.ids.span(spot.len));
    if let Some(bytes) = lent {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent(store, spot.at as int, spot.len as int, bytes@, spot.ids);
            let all = spot.ids.all(bytes@);
            assert forall|own: ([u8; FULL], [u8; 20])| all + #[trigger] held_of(Run::Done, lease.buffer@, own) == all by {
                assert(all + held_of(Run::Done, lease.buffer@, own) =~= all);
            }
        }
        return (Targets::new(bytes, spot.ids), Run::Done);
    }
    lease.ready();
    let run = ((spot.at, 0), spot.ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run.0.0 == spot.at && run.0.1 == 0 && run.1 == spot.ids);
    }
    read_run(store, run, spot.len, Values::Skip, &mut lease.buffer);
    let end = TARGETS + spot.ids.span(spot.len);
    #[cfg(verus_keep_ghost)]
    proof! {
        let read = lease.buffer@.subrange(TARGETS as int, end as int);
        assert(read =~= window(lease.buffer@, TARGETS as int, spot.ids.off(spot.len as int)));
        lemma_read_words(store, lease.buffer@, spot.at as int, spot.len as int, read, spot.ids);
        let run = Run::Held(TARGETS, end, spot.ids);
        assert forall|own: ([u8; FULL], [u8; 20])| Seq::<u32>::empty() + #[trigger] held_of(run, lease.buffer@, own) == run_of(store, spot.at as int, spot.len as int, spot.ids) by {
            assert(Seq::<u32>::empty() + held_of(run, lease.buffer@, own) =~= run_of(store, spot.at as int, spot.len as int, spot.ids));
        }
    }
    (Targets::none(), Run::Held(TARGETS, end, spot.ids))
}

/// The target at `at` of those from `at` to `end` in `bytes`, and the offset of the next; none
/// once `at` is `end`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bounds(at, end, bytes@.len() as int, ids),
    ensures
        r is None ==> held_in(bytes@, at, end, ids) == Seq::<u32>::empty(),
        r matches Some((t, next)) ==> {
            &&& next == at + ids.size()
            &&& bounds(next, end, bytes@.len() as int, ids)
            &&& held_in(bytes@, at, end, ids) == seq![t] + held_in(bytes@, next, end, ids)
        },
))]
#[inline]
fn popped(bytes: &[u8], at: usize, end: usize, ids: Ids) -> Option<(u32, usize)> {
    if at >= end {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_spent(bytes@, at, ids);
        }
        return None;
    }
    let t = ids.at(bytes, at);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_popped(bytes@, at, end, t, ids);
    }
    Some((t, at + ids.len()))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'g, M: Memory> Adjacent<'g, M> {
    /// The targets `lent` and `run` hold, the run read into `lease`'s buffer or held in `own`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            part.0.whole(),
            run_ok(part.1, lease.buffer@),
        ensures
            r.left() == part.0@ + held_of(part.1, lease.buffer@, own),
    ))]
    fn plain(
        store: &'g Store<M>,
        part: (Targets<'g>, Run),
        lease: Lease<'g>,
        own: ([u8; FULL], [u8; 20]),
    ) -> Self {
        let (lent, run) = part;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost buffer = lease.buffer@;
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {node: Ghost(0), width: Ghost(arbitrary()), unread: Ghost(Seq::empty())}
        let r = Self {
            store,
            lent,
            run,
            head: own.0,
            few: own.1,
            cursor: None,
            lease,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            node: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            width: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            unread: erased!(Ghost),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r.left() =~= lent@ + held_of(run, buffer, own));
        }
        r
    }

    /// No targets, of a graph whose read buffer is `room`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.left() == Seq::<u32>::empty(),
    ))]
    pub(crate) fn none(store: &'g Store<M>, room: &'g Buffer) -> Self {
        let r = Self::plain(
            store,
            (Targets::none(), Run::Done),
            Lease::of(room),
            ([0; FULL], [0; 20]),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r.left() =~= Seq::<u32>::empty());
        }
        r
    }

    /// The `count.0` targets of `count.1` each in a head read whole, `bytes`, from byte 3 on.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            3 + count.1.off(count.0 as int) <= FULL,
        ensures
            r.left() == count.1.all(bytes@.subrange(3, 3 + count.1.off(count.0 as int))),
    ))]
    pub(crate) fn head(
        at_room: (&'g Store<M>, &'g Buffer),
        bytes: [u8; FULL],
        count: (usize, Ids),
    ) -> Self {
        let (store, room) = at_room;
        let r = Self::plain(
            store,
            (
                Targets::none(),
                Run::Head(3, 3 + count.1.span(count.0), count.1),
            ),
            Lease::of(room),
            (bytes, [0; 20]),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r.left() =~= count.1.all(bytes@.subrange(3, 3 + count.1.off(count.0 as int))));
        }
        r
    }

    /// The `len` targets of the run at `at`, lent by the memory or read into the buffer.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            at_room.0.wf(),
            at_room.0.owns(at.0 as int, at.1.off(len as int)),
            at.1.off(len as int) <= PAGE,
        ensures
            r.left() == run_of(at_room.0, at.0 as int, len as int, at.1),
    ))]
    fn run(at_room: (&'g Store<M>, &'g Buffer), at: (u64, Ids), len: usize) -> Self {
        let (store, room) = at_room;
        let mut lease = Lease::of(room);
        let (lent, run) = read_spot(
            store,
            Spot {
                at: at.0,
                len,
                ids: at.1,
            },
            &mut lease,
        );
        Self::plain(store, (lent, run), lease, ([0; FULL], [0; 20]))
    }

    /// The targets of the array whose head said where its `count` targets begin, at `at`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>, Ghost(bucket): Ghost<Bucket>
        requires
            at_room.0.wf(),
            bucket.ok(at_room.0, node, width),
            bucket.head_of().arrays(at, count),
        ensures
            r.left() == targets(bucket.edges_in(at_room.0, width)),
    ))]
    pub(crate) fn array(at_room: (&'g Store<M>, &'g Buffer), at: (u64, Ids), count: u16) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            bucket.head_of().lemma_arrays(at, count);
            lemma_array_spot(at_room.0, node, bucket, width);
        }
        Self::run(at_room, at, usize::from(count))
    }

    /// The targets of `bucket`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            at_room.0.wf(),
            bucket.ok(at_room.0, node, width),
        ensures
            r.left() == targets(bucket.edges_in(at_room.0, width)),
    ))]
    pub(crate) fn bucket(at_room: (&'g Store<M>, &'g Buffer), bucket: Bucket) -> Self {
        let (store, room) = at_room;
        #[cfg(verus_keep_ghost)]
        proof! {
            bucket.lemma_ok(store, node, width);
            bucket.lemma_model(store, node, width);
        }
        if let Tier::Inline { count, ids, data } = bucket.head.tier {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost slot = bucket.place_of().slot_of();
                let ghost edges = bucket.edges_of(width);
                crate::bucket::head::lemma_fitted(bucket.head, slot);
                bucket.head.lemma_inline(slot, width);
                bucket.lemma_inline_edges(store, width);
                assert(edges.len() == count);
                bucket.place_of().slot_of().lemma_room(count as int, width.size() as int, ids);
                ids.lemma_off(count as int);
                ids.lemma_part(data@, 0, count as int);
            }
            let end = ids.span(usize::from(count));
            let r = Self::plain(
                store,
                (Targets::none(), Run::Few(0, end, ids)),
                Lease::of(room),
                ([0; FULL], data),
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ids.all(data@.subrange(0, end as int)) =~= targets(edges));
                assert(r.left() =~= targets(edges));
            }
            return r;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let array = array_spot(&bucket, store);
        if let Some(spot) = array {
            return Self::run(at_room, (spot.at, spot.ids), spot.len);
        }
        let mut lease = Lease::of(room);
        lease.buffer = room.take();
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let cursor = Cursor::new(bucket, store, &mut lease.buffer);
        #[cfg(verus_keep_ghost_body)]
        proof_with! {node: Ghost(node), width: Ghost(width), unread: Ghost(targets(bucket.edges_in(store, width)))}
        let r = Self {
            store,
            lent: Targets::none(),
            run: Run::Done,
            head: [0; FULL],
            few: [0; 20],
            cursor: Some(cursor),
            lease,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            node: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            width: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            unread: erased!(Ghost),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(targets(Seq::<(u32, Seq<u8>)>::empty()) =~= Seq::<u32>::empty());
            assert(r.left() =~= targets(bucket.edges_in(store, width)));
        }
        r
    }

    /// The lent targets not yet handed out, given up to the caller.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.whole(),
            old(self).left() == r@ + final(self).left(),
    ))]
    #[inline]
    fn take_lent(&mut self) -> Targets<'g> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&*self);
        }
        let lent = self.lent;
        self.lent = Targets::none();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(old(self).left() =~= lent@ + self.left());
        }
        lent
    }

    /// The next of the lent bytes' targets, if there are any.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(n) ==> old(self).left().len() > 0
                && n == old(self).left()[0]
                && final(self).left() == old(self).left().drop_first(),
            r is None ==> *final(self) == *old(self) && old(self).lent@.len() == 0,
    ))]
    #[inline]
    fn next_lent(&mut self) -> Option<u32> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&*self);
        }
        let (n, rest) = self.lent.split_first()?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost whole = self.lent@;
            self.lent.width_spec().lemma_off(whole.len() as int);
        }
        self.lent = rest;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(whole =~= seq![n] + rest@);
            assert(old(self).left() =~= seq![n] + self.left());
        }
        Some(n)
    }

    /// The next target of the run held, if it has any.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).lent@.len() == 0,
        ensures
            r matches Some(n) ==> old(self).left().len() > 0
                && n == old(self).left()[0]
                && final(self).left() == old(self).left().drop_first()
                && final(self).lent@.len() == 0,
            r is None ==> *final(self) == *old(self) && old(self).held() == Seq::<u32>::empty(),
    ))]
    #[inline]
    fn pop_run(&mut self) -> Option<u32> {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&*self);
            assert(self.lent@ =~= Seq::<u32>::empty());
        }
        let run = self.run;
        let (t, next) = match run {
            Run::Done => return None,
            Run::Held(at, end, ids) => {
                let (t, at) = popped(&self.lease.buffer, at, end, ids)?;
                (t, Run::Held(at, end, ids))
            }
            Run::Head(at, end, ids) => {
                let (t, at) = popped(&self.head, at, end, ids)?;
                (t, Run::Head(at, end, ids))
            }
            Run::Few(at, end, ids) => {
                let (t, at) = popped(&self.few, at, end, ids)?;
                (t, Run::Few(at, end, ids))
            }
        };
        self.run = next;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(old(self).left() =~= seq![t] + self.left());
        }
        Some(t)
    }

    /// `self` with its cursor moved on to the next run that has targets, if any is left: what
    /// is left to hand out is the same.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.lent@.len() == 0,
            self.held() == Seq::<u32>::empty(),
            self.cursor is Some,
        ensures
            r.left() == self.left(),
            r.left().len() > 0 ==> r.lent@.len() > 0 || r.held().len() > 0,
    ))]
    #[inline(never)]
    fn refilled(self) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            use_type_invariant(&self);
            let ghost was = self.left();
            assert(self.lent@ =~= Seq::<u32>::empty());
            assert(was =~= self.unread@);
            let ghost node = self.node@;
            let ghost width = self.width@;
        }
        let store = self.store;
        let mut lease = self.lease;
        let Some(mut cursor) = self.cursor else {
            return Self::none(store, lease.room);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost bucket = cursor.bucket;
            let ghost all = targets(bucket_edges(store, bucket, width));
        }
        // Bound: fuel: each turn spends a step of the cursor, as in `visit_cursor`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cursor.wf(store, node, width, lease.buffer@),
            cursor.bucket == bucket,
            !(bucket.head_of().tier is Inline),
            all == targets(bucket_edges(store, bucket, width)),
            was == self.left(),
            targets(cursor.done(store, width)) + was == all,
        decreases cursor.left(store),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost done = cursor.done(store, width);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            let next = cursor.spot(store, &mut lease.buffer);
            let Some(spot) = next else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(targets(cursor.done(store, width)) == all);
                    assert(was.len() == 0);
                    assert(was =~= Seq::<u32>::empty());
                }
                return Self::none(store, lease.room);
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = lease.buffer@;
            }
            let (lent, run) = read_spot(store, spot, &mut lease);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                cursor.lemma_kept(store, node, width, before, lease.buffer@);
                lemma_spotted(store, spot.at as int, done, cursor.done(store, width), spot.len as int, spot.ids);
                cursor.lemma_done_bounded(store, node, width, lease.buffer@);
                let ghost edges = bucket_edges(store, bucket, width);
                let ghost after = cursor.done(store, width);
                let ghost now = run_of(store, spot.at as int, spot.len as int, spot.ids);
                let ghost rest = all.skip(after.len() as int);
                assert(targets(edges.take(after.len() as int)) =~= all.take(after.len() as int));
                assert(all =~= targets(after) + rest);
                assert(was =~= all.skip(targets(done).len() as int));
                assert(now + rest =~= all.skip(targets(done).len() as int));
            }
            if spot.len > 0 {
                #[cfg(verus_keep_ghost_body)]
                proof_with! {node: Ghost(node), width: Ghost(width), unread: Ghost(rest)}
                let r = Self {
                    store,
                    lent,
                    run,
                    head: [0; FULL],
                    few: [0; 20],
                    cursor: Some(cursor),
                    lease,
                    #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
                    node: erased!(Ghost),
                    #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
                    width: erased!(Ghost),
                    #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
                    unread: erased!(Ghost),
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(r.left() =~= now + rest);
                }
                return r;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(targets(after) + was =~= all);
            }
        }
    }

    /// The next target once the lent bytes are spent: from the run held, or the next run.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).lent@.len() == 0,
        ensures
            r matches Some(n) ==> old(self).left().len() > 0
                && n == old(self).left()[0]
                && final(self).left() == old(self).left().drop_first(),
            r is None ==> old(self).left().len() == 0 && final(self).left().len() == 0,
    ))]
    #[inline(never)]
    fn next_unlent(&mut self) -> Option<u32> {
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
            if self.cursor is None {
                assert(self.left() =~= Seq::<u32>::empty());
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
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Iterator for Adjacent<'_, M> {
    type Item = NodeId;

    #[inline]
    fn next(&mut self) -> Option<NodeId> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            use_type_invariant(&*self);
            let ghost was = self.ahead();
        }
        let mut next = self.next_lent();
        if next.is_none() {
            next = self.next_unlent();
        }
        let t = next?;
        let n = NodeId::new(t);
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_number(t);
            NodeId::lemma_numbered(n, NodeId::numbered(t));
            assert(self.ahead() =~= was.drop_first());
        }
        Some(n)
    }

    /// Walks each run the memory lends as a slice, and the rest one at a time: [`Self::next`]
    /// and the lent bytes it would hand out, as they are.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[inline]
    fn fold<B, F>(mut self, init: B, mut f: F) -> B
    where
        F: FnMut(B, NodeId) -> B,
    {
        let mut acc = init;
        // Bound: fuel: each turn hands out a target or ends, as `next` does.
        loop {
            // Bound: slice: the lent bytes.
            acc = self
                .take_lent()
                .fold(acc, |acc, number| f(acc, NodeId::new(number)));
            match self.next() {
                Some(n) => acc = f(acc, n),
                None => return acc,
            }
        }
    }
}

impl<M: Memory> FusedIterator for Adjacent<'_, M> {}

#[cfg(test)]
mod tests {
    use super::*;

    /// A lease puts the room it took back once it is dropped, so that the next read takes it
    /// again rather than making one.
    #[test]
    fn a_dropped_lease_puts_its_room_back() {
        let room = Buffer::new();
        let mut lease = Lease::of(&room);
        lease.ready();
        assert_eq!(room.take().len(), 0);
        drop(lease);
        assert_eq!(room.take().len(), BUFFER);
    }
}
