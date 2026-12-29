//! Where a node is in its life, as the mark byte of its record ([`crate::record::MARK`]) says,
//! and its labels ([`label`]).

/// The handles of an index kept on pages held aside, a root page's offset and two maps of
/// tokens, `pages` and `$rest`, the root's `$dirs` directories among the pages: making one
/// empty, naming its root, giving its tokens up and back, and lending a directory's. The root's
/// offset is kept at `$slot` of page 0, whose token is the pages' at key -2: written through
/// whenever the root changes, so the memory always names it. An index may keep a copy of parts of
/// it in the heap besides, in the field `$copy`: it starts as `$none`, which is `$right`.
macro_rules! held_aside {
    ($name:ident, $rest:ident, $dirs:literal, $slot:expr, $empty:literal, $what:literal $(, $copy:ident: $none:expr, $right:ident)?) => {
        #[cfg(verus_keep_ghost)]
        verus! {
            impl $name {
                /// Whether the pages hold, at key -2, the token of the root's slot in page 0, of
                /// authority `id`, and it holds the root.
                pub(crate) closed spec fn slot_ok(&self, id: Loc) -> bool {
                    &&& self.pages@.contains_key(-2)
                    &&& self.pages@[-2].id() == id
                    &&& self.pages@[-2].start() == $slot
                    &&& self.pages@[-2].bytes().len() == 8
                    &&& crate::store::le::u64_of(self.pages@[-2].bytes()) == self.root
                }

                /// The tokens given up hold the root's slot, which holds the root.
                pub(crate) proof fn lemma_slot(&self, id: Loc)
                    requires
                        self.slot_ok(id),
                    ensures
                        self.parts().0.contains_key(-2),
                        self.parts().0[-2].id() == id,
                        self.parts().0[-2].start() == $slot,
                        self.parts().0[-2].bytes().len() == 8,
                        crate::store::le::u64_of(self.parts().0[-2].bytes()) == self.root_of(),
                {
                }

                /// Whatever holds holds its root's slot.
                pub(crate) proof fn lemma_slot_of<M: Memory>(&self, store: &Store<M>)
                    requires
                        self.wf(store),
                    ensures
                        self.slot_ok(store.id()),
                {
                }

                /// Whatever holds holds its root's page, if it has one, at key -1.
                pub(crate) proof fn lemma_root<M: Memory>(&self, store: &Store<M>)
                    requires
                        self.wf(store),
                    ensures
                        self.root_of() != 0 ==> {
                            &&& self.parts().0.contains_key(-1)
                            &&& self.parts().0[-1].id() == store.id()
                            &&& self.parts().0[-1].start() == self.root_of()
                            &&& self.parts().0[-1].bytes().len() == crate::store::PAGE
                            &&& self.root_of() % crate::store::PAGE == 0
                        },
                {
                }

                /// The token of the page of directory `d`, which the root names.
                proof fn dir_page(tracked &self, id: Loc, d: int) -> (tracked r: &Span)
                    requires
                        self.pages_ok(id),
                        0 <= d < $dirs,
                        self.dir_id(d) != 0,
                    ensures
                        page_at(*r, id, self.dir_id(d)),
                        *r == self.pages@[d],
                {
                    assert(self.dir_ok(id, d));
                    self.pages.borrow().tracked_borrow(d)
                }
            }
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl $name {
            #[doc = $empty]
            #[doc = ""]
            #[doc = "Writes 0 to the root's slot, `slot` its token."]
            #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(slot): Tracked<Span>
                requires
                    old(store).wf(),
                    slot.id() == old(store).id(),
                    slot.start() == $slot,
                    slot.bytes().len() == 8,
                ensures
                    crate::node::aside::aside_kept(final(store), old(store)),
                    final(store).spare() == old(store).spare(),
                    final(store).tally_fields() == old(store).tally_fields(),
                    final(store).census_fields() == old(store).census_fields(),
                    r.root_of() == 0,
                    r.slot_ok(final(store).id()),
                    $(r.$right(),)?
            ))]
            pub(crate) fn new<M: Memory>(store: &mut Store<M>) -> Self {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let tracked mut slot = slot;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(&mut slot));
                store.write_aside($slot, &le::u64_to(0));
                #[cfg(verus_keep_ghost)]
                proof! {
                    le::lemma_u64();
                    assert(slot.bytes() =~= crate::store::le::u64_bytes(0));
                }
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let tracked mut pages = Map::tracked_empty();
                    pages.tracked_insert(-2, slot);
                }
                #[cfg(verus_keep_ghost_body)]
                proof_with! {pages: Tracked(pages), $rest: Tracked(Map::tracked_empty())}
                Self {
                    root: 0,
                    $($copy: $none,)?
                    #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
                    pages: erased!(Tracked),
                    #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
                    $rest: erased!(Tracked),
                }
            }

            /// Names `root` as the root page, writing it through to its slot in page 0.
            #[cfg_attr(verus_keep_ghost, verus_spec(
                requires
                    old(store).wf(),
                    old(self).slot_ok(old(store).id()),
                ensures
                    crate::node::aside::aside_kept(final(store), old(store)),
                    final(store).spare() == old(store).spare(),
                    final(store).tally_fields() == old(store).tally_fields(),
                    final(store).census_fields() == old(store).census_fields(),
                    final(self).root_of() == root,
                    final(self).slot_ok(final(store).id()),
                    final(self).pages@ == old(self).pages@.insert(-2, final(self).pages@[-2]),
                    final(self).$rest@ == old(self).$rest@,
                    $(final(self).$copy == old(self).$copy,)?
            ))]
            fn name_root<M: Memory>(&mut self, store: &mut Store<M>, root: u64) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost was = self.pages@;
                    let tracked mut slot = self.pages.borrow_mut().tracked_remove(-2);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(&mut slot));
                store.write_aside($slot, &le::u64_to(root));
                self.root = root;
                #[cfg(verus_keep_ghost)]
                proof! {
                    le::lemma_u64();
                    assert(slot.bytes() =~= crate::store::le::u64_bytes(root));
                    self.pages.borrow_mut().tracked_insert(-2, slot);
                    assert(self.pages@ =~= was.insert(-2, slot));
                }
            }

            #[doc = concat!("Gives up the ", $what, " for the graph to save, with their tokens.")]
            #[cfg_attr(verus_keep_ghost, verus_spec(with -> parts: Tracked<(Map<int, Span>, Map<int, Span>)>
                ensures
                    parts@ == self.parts(),
            ))]
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(
                    clippy::unused_unit,
                    reason = "the tokens it gives up, beside the unit, exist only in proofs"
                )
            )]
            pub(crate) fn release(self) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let tracked $name { pages: Tracked(pages), $rest: Tracked(rest), .. } = self;
                    let tracked parts = (pages, rest);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(|= Tracked(parts));
                ()
            }

            #[doc = concat!("The ", $what, " given back their tokens, of the root their slot in page 0 names.")]
            #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(parts): Tracked<(Map<int, Span>, Map<int, Span>)>
                requires
                    store.wf(),
                    parts.0.contains_key(-2),
                    parts.0[-2].id() == store.id(),
                    parts.0[-2].start() == $slot,
                    parts.0[-2].bytes().len() == 8,
                ensures
                    r.root_of() == crate::store::le::u64_of(parts.0[-2].bytes()),
                    r.parts() == parts,
                    $(r.$right(),)?
            ))]
            pub(crate) fn load<M: Memory>(store: &Store<M>) -> Self {
                let mut eight = [0; 8];
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(parts.0.tracked_borrow(-2)));
                store.read_aside($slot, &mut eight);
                let root = le::u64_from(eight);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    assert(eight@ =~= parts.0[-2].bytes());
                    let tracked (pages, rest) = parts;
                }
                #[cfg(verus_keep_ghost_body)]
                proof_with! {pages: Tracked(pages), $rest: Tracked(rest)}
                Self {
                    root,
                    $($copy: $none,)?
                    #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
                    pages: erased!(Tracked),
                    #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
                    $rest: erased!(Tracked),
                }
            }
        }
    };
}

pub(crate) mod aside;
pub(crate) mod columns;
pub(crate) mod label;
pub(crate) mod listed;
pub(crate) mod postings;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The mark of a node being deleted. A live node's is 0, as a new record's bytes are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const DELETING: u8 = 1;

/// The mark of a deleted node. No other mark is written: 3 and up are left for a later layout
/// to use.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const DELETED: u8 = 2;

/// Where a node is in its life. A deleted node's id names no node again until
/// [`Graph::reuse_node`](crate::Graph::reuse_node) is asked to take it into use.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NodeState {
    /// Takes and holds edges.
    Live,
    /// Being deleted: its edges are removed step by step and it takes no new ones.
    Deleting,
    /// Deleted: it has no edges and takes none.
    Deleted,
}

/// How far a step of deleting a node got.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Progress {
    /// The node has no edges left and is deleted.
    Done,
    /// The node has edges left: another step removes more.
    Remaining,
}

#[cfg(verus_keep_ghost)]
verus! {

impl NodeState {
    /// The state a node's mark records: any mark past the deleting one is deleted.
    pub(crate) open spec fn of_mark(mark: u8) -> Self {
        if mark == 0 {
            NodeState::Live
        } else if mark == 1 {
            NodeState::Deleting
        } else {
            NodeState::Deleted
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NodeState {
    /// The state a node's mark records.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == Self::of_mark(mark),
    ))]
    pub(crate) const fn of(mark: u8) -> Self {
        match mark {
            0 => Self::Live,
            DELETING => Self::Deleting,
            _ => Self::Deleted,
        }
    }

    /// The mark recording the state.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            Self::of_mark(r) == self,
    ))]
    pub(crate) const fn mark(self) -> u8 {
        match self {
            Self::Live => 0,
            Self::Deleting => DELETING,
            Self::Deleted => DELETED,
        }
    }
}
