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
#[cfg(verus_keep_ghost)]
use crate::neighbors::{lemma_words_concat, words};
use crate::store::Store;
use crate::store::le;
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
    Held(usize, usize),
    /// Targets in the head read whole: the offset of the next and the end.
    Head(usize, usize),
    /// Targets the inline bucket keeps: the offset of the next and the end.
    Few(usize, usize),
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
    /// The bytes the memory lent of the run being read and not yet handed out, four for each
    /// target: read first, and on their own, so that a lent run is walked as a slice is.
    lent: &'g [u8],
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

/// The targets of the four-byte words of `bytes` from `at` to `end`.
spec fn held_in(bytes: Seq<u8>, at: usize, end: usize) -> Seq<u32> {
    words(bytes.subrange(at as int, end as int))
}

/// Offsets `at` and `end` bound whole targets within `len` bytes.
spec fn bounds(at: usize, end: usize, len: int) -> bool {
    &&& at <= end <= len
    &&& (end - at) % 4 == 0
}

/// The run's offsets bound whole targets, in the buffer for one read into it.
spec fn run_ok(run: Run, buffer: Seq<u8>) -> bool {
    match run {
        Run::Done => true,
        Run::Held(at, end) => bounds(at, end, buffer.len() as int),
        Run::Head(at, end) => bounds(at, end, FULL as int),
        Run::Few(at, end) => bounds(at, end, 20),
    }
}

/// The targets of the run not yet handed out, with `buffer` the read buffer and `own` the head
/// and the inline bucket read whole.
spec fn held_of(run: Run, buffer: Seq<u8>, own: ([u8; FULL], [u8; 20])) -> Seq<u32> {
    match run {
        Run::Done => Seq::empty(),
        Run::Held(at, end) => held_in(buffer, at, end),
        Run::Head(at, end) => held_in(own.0@, at, end),
        Run::Few(at, end) => held_in(own.1@, at, end),
    }
}

impl<'g, M: Memory> Adjacent<'g, M> {
    /// The targets of the run the memory did not lend, not yet handed out.
    spec fn held(self) -> Seq<u32> {
        held_of(self.run, self.lease.buffer@, (self.head, self.few))
    }

    /// The numbers of the nodes not yet handed out.
    pub(crate) closed spec fn left(self) -> Seq<u32> {
        words(self.lent@) + self.held() + self.unread@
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
        &&& self.lent@.len() % 4 == 0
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

/// Words of a whole number of targets split after the first are that target and the rest.
proof fn lemma_first(whole: Seq<u8>, n: u32)
    requires
        whole.len() >= 4,
        whole.len() % 4 == 0,
        n == u32_of(whole.subrange(0, 4)),
    ensures
        words(whole) == seq![n] + words(whole.subrange(4, whole.len() as int)),
{
    let (head, tail) = (whole.subrange(0, 4), whole.subrange(4, whole.len() as int));
    assert(whole =~= head + tail);
    lemma_words_concat(head, tail);
    assert(head.subrange(0, 4) =~= head);
    assert(words(head) =~= seq![n]);
}

/// The targets from `at` to `end` are the one at `at` and those after it.
proof fn lemma_popped(bytes: Seq<u8>, at: usize, end: usize, t: u32)
    requires
        bounds(at, end, bytes.len() as int),
        at < end,
        t == u32_of(window(bytes, at as int, 4)),
    ensures
        held_in(bytes, at, end) == seq![t] + held_in(bytes, (at + 4) as usize, end),
{
    let whole = bytes.subrange(at as int, end as int);
    assert(whole.subrange(0, 4) =~= window(bytes, at as int, 4));
    assert(whole.subrange(4, whole.len() as int) =~= bytes.subrange(at + 4, end as int));
    lemma_first(whole, t);
}

/// No targets lie between equal offsets.
proof fn lemma_spent(bytes: Seq<u8>, at: usize)
    requires
        at <= bytes.len(),
    ensures
        held_in(bytes, at, at) == Seq::<u32>::empty(),
{
    assert(held_in(bytes, at, at) =~= Seq::<u32>::empty());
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
        store.owns(spot.at as int, 4 * spot.len),
        4 * spot.len <= PAGE,
        spot.len <= 1024,
    ensures
        r.0@.len() % 4 == 0,
        run_ok(r.1, final(lease).buffer@),
        r.1 is Done || r.1 is Held,
        forall|own: ([u8; FULL], [u8; 20])| words(r.0@) + #[trigger] held_of(r.1, final(lease).buffer@, own)
            == run_of(store, spot.at as int, spot.len as int),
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
) -> (&'g [u8], Run) {
    let lent = store.slice(spot.at, spot.len * 4);
    if let Some(bytes) = lent {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent(store, spot.at as int, spot.len as int, bytes@);
            assert forall|own: ([u8; FULL], [u8; 20])| words(bytes@) + #[trigger] held_of(Run::Done, lease.buffer@, own) == words(bytes@) by {
                assert(words(bytes@) + held_of(Run::Done, lease.buffer@, own) =~= words(bytes@));
            }
        }
        return (bytes, Run::Done);
    }
    lease.ready();
    read_run(
        store,
        (spot.at, 0),
        spot.len,
        Values::Skip,
        &mut lease.buffer,
    );
    let end = TARGETS + spot.len * 4;
    #[cfg(verus_keep_ghost)]
    proof! {
        let read = lease.buffer@.subrange(TARGETS as int, end as int);
        assert(read =~= window(lease.buffer@, TARGETS as int, spot.len * 4));
        lemma_read_words(store, lease.buffer@, spot.at as int, spot.len as int, read);
        assert(words(Seq::<u8>::empty()) =~= Seq::<u32>::empty());
        let none: &[u8] = &[];
        assert forall|own: ([u8; FULL], [u8; 20])| words(none@) + #[trigger] held_of(Run::Held(TARGETS, end), lease.buffer@, own) == run_of(store, spot.at as int, spot.len as int) by {
            assert(words(none@) + held_of(Run::Held(TARGETS, end), lease.buffer@, own) =~= run_of(store, spot.at as int, spot.len as int));
        }
    }
    (&[], Run::Held(TARGETS, end))
}

/// The target at `at` of those from `at` to `end` in `bytes`, and the offset of the next; none
/// once `at` is `end`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bounds(at, end, bytes@.len() as int),
    ensures
        r is None ==> held_in(bytes@, at, end) == Seq::<u32>::empty(),
        r matches Some((t, next)) ==> {
            &&& next == at + 4
            &&& bounds(next, end, bytes@.len() as int)
            &&& held_in(bytes@, at, end) == seq![t] + held_in(bytes@, next, end)
        },
))]
#[inline]
fn popped(bytes: &[u8], at: usize, end: usize) -> Option<(u32, usize)> {
    if at >= end {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_spent(bytes@, at);
        }
        return None;
    }
    let t = le::u32_at(bytes, at);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_popped(bytes@, at, end, t);
    }
    Some((t, at + 4))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'g, M: Memory> Adjacent<'g, M> {
    /// The targets `lent` and `run` hold, the run read into `lease`'s buffer or held in `own`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            part.0@.len() % 4 == 0,
            run_ok(part.1, lease.buffer@),
        ensures
            r.left() == words(part.0@) + held_of(part.1, lease.buffer@, own),
    ))]
    fn plain(
        store: &'g Store<M>,
        part: (&'g [u8], Run),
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
            assert(r.left() =~= words(lent@) + held_of(run, buffer, own));
        }
        r
    }

    /// No targets, of a graph whose read buffer is `room`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.left() == Seq::<u32>::empty(),
    ))]
    pub(crate) fn none(store: &'g Store<M>, room: &'g Buffer) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words(Seq::<u8>::empty()) =~= Seq::<u32>::empty());
        }
        let r = Self::plain(
            store,
            (&[], Run::Done),
            Lease::of(room),
            ([0; FULL], [0; 20]),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r.left() =~= Seq::<u32>::empty());
        }
        r
    }

    /// The `count` targets of four bytes each in a head read whole, `bytes`, from byte 3 on.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            3 + 4 * count <= FULL,
        ensures
            r.left() == words(bytes@.subrange(3, 3 + 4 * count)),
    ))]
    pub(crate) fn head(
        at_room: (&'g Store<M>, &'g Buffer),
        bytes: [u8; FULL],
        count: usize,
    ) -> Self {
        let (store, room) = at_room;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words(Seq::<u8>::empty()) =~= Seq::<u32>::empty());
        }
        let r = Self::plain(
            store,
            (&[], Run::Head(3, 3 + 4 * count)),
            Lease::of(room),
            (bytes, [0; 20]),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r.left() =~= words(bytes@.subrange(3, 3 + 4 * count)));
        }
        r
    }

    /// The `len` targets of the run at `at`, lent by the memory or read into the buffer.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            at_room.0.wf(),
            at_room.0.owns(at as int, 4 * len),
            4 * len <= PAGE,
        ensures
            r.left() == run_of(at_room.0, at as int, len as int),
    ))]
    fn run(at_room: (&'g Store<M>, &'g Buffer), at: u64, len: usize) -> Self {
        let (store, room) = at_room;
        let mut lease = Lease::of(room);
        let (lent, run) = read_spot(store, Spot { at, len }, &mut lease);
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
    pub(crate) fn array(at_room: (&'g Store<M>, &'g Buffer), at: u64, count: u16) -> Self {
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
        if let Tier::Inline { count, data } = bucket.head.tier {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost slot = bucket.place_of().slot_of();
                let ghost edges = bucket.edges_of(width);
                crate::bucket::head::lemma_fitted(bucket.head, slot);
                bucket.head.lemma_inline(slot, width);
                bucket.lemma_inline_edges(store, width);
                assert(edges.len() == count);
                assert(4 * count <= 20);
                assert forall|i: int| 0 <= i < count implies #[trigger] edges[i].0 == u32_of(window(data@, 4 * i, 4)) by {
                    assert(window(data@, 4 * i, 4) =~= data@.subrange(0, 4 * count).subrange(4 * i, 4 * i + 4));
                }
                assert(words(Seq::<u8>::empty()) =~= Seq::<u32>::empty());
            }
            let end = 4 * usize::from(count);
            let r = Self::plain(
                store,
                (&[], Run::Few(0, end)),
                Lease::of(room),
                ([0; FULL], data),
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(words(data@.subrange(0, end as int)) =~= targets(edges)) by {
                    assert forall|i: int| 0 <= i < count implies #[trigger] words(data@.subrange(0, end as int))[i] == targets(edges)[i] by {
                        assert(window(data@, 4 * i, 4) =~= data@.subrange(0, end as int).subrange(4 * i, 4 * i + 4));
                    }
                }
                assert(r.left() =~= targets(edges));
            }
            return r;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let array = array_spot(&bucket, store);
        if let Some(spot) = array {
            return Self::run(at_room, spot.at, spot.len);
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
            lent: &[],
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
            assert(words(Seq::<u8>::empty()) =~= Seq::<u32>::empty());
            assert(targets(Seq::<(u32, Seq<u8>)>::empty()) =~= Seq::<u32>::empty());
            assert(r.left() =~= targets(bucket.edges_in(store, width)));
        }
        r
    }

    /// The lent bytes not yet handed out, given up to the caller: four for each target.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@.len() % 4 == 0,
            old(self).left() == words(r@) + final(self).left(),
    ))]
    #[inline]
    fn take_lent(&mut self) -> &'g [u8] {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&*self);
        }
        let lent = self.lent;
        self.lent = &[];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words(Seq::<u8>::empty()) =~= Seq::<u32>::empty());
            assert(old(self).left() =~= words(lent@) + self.left());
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
        let (first, rest) = self.lent.split_at_checked(4)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost whole = self.lent@;
            assert(first@ =~= whole.subrange(0, 4));
            assert(rest@ =~= whole.subrange(4, whole.len() as int));
        }
        self.lent = rest;
        let n = le::u32_at(first, 0);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(first@, 0, 4) =~= first@);
            lemma_first(whole, n);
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
            assert(words(self.lent@) =~= Seq::<u32>::empty());
        }
        let run = self.run;
        let (t, next) = match run {
            Run::Done => return None,
            Run::Held(at, end) => {
                let (t, at) = popped(&self.lease.buffer, at, end)?;
                (t, Run::Held(at, end))
            }
            Run::Head(at, end) => {
                let (t, at) = popped(&self.head, at, end)?;
                (t, Run::Head(at, end))
            }
            Run::Few(at, end) => {
                let (t, at) = popped(&self.few, at, end)?;
                (t, Run::Few(at, end))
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
            assert(words(self.lent@) =~= Seq::<u32>::empty());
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
                lemma_spotted(store, spot.at as int, done, cursor.done(store, width), spot.len as int);
                cursor.lemma_done_bounded(store, node, width, lease.buffer@);
                let ghost edges = bucket_edges(store, bucket, width);
                let ghost after = cursor.done(store, width);
                let ghost now = run_of(store, spot.at as int, spot.len as int);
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
            for word in self.take_lent().as_chunks::<4>().0 {
                acc = f(acc, NodeId::new(u32::from_le_bytes(*word)));
            }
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
