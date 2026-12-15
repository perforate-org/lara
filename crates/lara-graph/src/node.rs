//! Where a node is in its life, as the mark byte of its record ([`crate::record::MARK`]) says,
//! and its labels ([`label`]).

/// The handles of an index kept on pages held aside, a root page's offset and two maps of
/// tokens, `pages` and `$rest`, the root's `$dirs` directories among the pages: making one
/// empty, naming its root, giving its tokens up and back, and lending a directory's.
macro_rules! held_aside {
    ($name:ident, $rest:ident, $dirs:literal, $empty:literal, $root:literal, $what:literal) => {
        #[cfg(verus_keep_ghost)]
        verus! {
            impl $name {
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
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures
                    r.root_of() == 0,
            ))]
            pub(crate) fn new() -> Self {
                #[cfg(verus_keep_ghost_body)]
                proof_with! {pages: Tracked(Map::tracked_empty()), $rest: Tracked(Map::tracked_empty())}
                Self {
                    root: 0,
                    #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
                    pages: erased!(Tracked),
                    #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
                    $rest: erased!(Tracked),
                }
            }

            #[doc = $root]
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                ensures
                    r == self.root_of(),
            ))]
            pub(crate) const fn root(&self) -> u64 {
                self.root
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

            #[doc = concat!("The ", $what, " of root `root`, given back their tokens.")]
            #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(parts): Tracked<(Map<int, Span>, Map<int, Span>)>
                ensures
                    r.root_of() == root,
                    r.parts() == parts,
            ))]
            pub(crate) fn load(root: u64) -> Self {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let tracked (pages, rest) = parts;
                }
                #[cfg(verus_keep_ghost_body)]
                proof_with! {pages: Tracked(pages), $rest: Tracked(rest)}
                Self {
                    root,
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

/// Where a node is in its life. Node ids are never reused.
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
