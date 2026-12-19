//! What the slabs know of each page in memory: which class's free extents it holds, how many
//! of them, and whether the page is on that class's list of pages with front bytes.
//!
//! An entry is one `u16` a page: the count, at most 256, plus 512 times the class, plus 8192
//! when the page is fronted. The entries live in memory only and say nothing by themselves:
//! [`super::Slabs`] ties them to its free lists, and proves from that tie that a page whose
//! count is the number of its extents has every one of them free.

use super::super::header::PAGE;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The pages tracked: past these a page has no entry, and its extents are never counted.
/// 2^32 pages of 4 KiB span 16 TiB.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TRACKED: u64 = 0x1_0000_0000;

/// What an entry holds its class in: its count is the entry modulo this.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const CLASS: u16 = 512;

/// Added to the entry of a page on its class's list of pages with front bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FRONTED: u16 = 8192;

/// The most a page counts: its extents of the smallest class.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOST: u16 = 256;

/// How much of a class's free list the entries count.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Seen {
    /// Not all of it: the class's extents are not counted, and its pages' entries mean nothing.
    Some,
    /// All of it: each tracked page's entry counts the class's free slots on the page.
    All,
}

/// Where marking a class's pages with front bytes has got to.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mark {
    /// Not begun: it begins at the class's first page.
    Unbegun,
    /// At the page to mark next, or past the last at 0.
    At(u64),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Mark {
    /// Whether the marking is at `page`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self == Mark::At(page)),
    ))]
    pub(crate) const fn is_at(self, page: u64) -> bool {
        match self {
            Self::At(next) => next == page,
            Self::Unbegun => false,
        }
    }
}

/// What counting a freed extent did to its page's entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Added {
    /// The page counted extents of the class already, and counts one more.
    Joined,
    /// The page counted none, of any class, and counts this one.
    Began,
    /// The page counted extents of the class given, which it forgets, and counts this one.
    Displaced(u8),
    /// The page already counts as many as an entry holds: nothing changed.
    Full,
    /// The page is past the pages tracked: nothing changed.
    Untracked,
}

/// What marking a page fronted did to its entry.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fronting {
    /// The page is marked, and counts what it did if it was of the class, else nothing.
    Marked,
    /// The page counted extents of the class given, which it forgets, and is marked.
    Displaced(u8),
    /// The page is past the pages tracked: nothing changed.
    Untracked,
}

/// Each page's entry, by page number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Default)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(crate) struct Counts {
    entries: Vec<u16>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The number of the page holding `offset`.
pub(crate) open spec fn page_of(offset: u64) -> int {
    offset as int / PAGE as int
}

/// Whether the page holding `offset` can have an entry.
pub(crate) open spec fn tracked(offset: u64) -> bool {
    offset / PAGE < 0x1_0000_0000
}

impl Counts {
    /// Page `p`'s entry: 0 for a page that has none yet.
    pub(crate) closed spec fn entry(&self, p: int) -> int {
        if 0 <= p < self.entries@.len() {
            self.entries@[p] as int
        } else {
            0
        }
    }

    /// How many free extents page `p` counts.
    pub(crate) open spec fn count(&self, p: int) -> int {
        self.entry(p) % 512
    }

    /// The class whose extents page `p` counts.
    pub(crate) open spec fn class(&self, p: int) -> int {
        (self.entry(p) / 512) % 16
    }

    /// Whether page `p` is marked as on its class's list of pages with front bytes.
    pub(crate) open spec fn fronted(&self, p: int) -> bool {
        self.entry(p) >= 8192
    }

    /// Every entry is a count, a class and a mark, and only tracked pages have one.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.entries@.len() <= 0x1_0000_0000
        &&& forall|p: int| 0 <= p < self.entries@.len() ==> #[trigger] self.entries@[p] < 16384
    }

    /// What counting the extent of `class` freed at `offset` made of `was`, by what it
    /// answered.
    pub(crate) open spec fn added(&self, was: &Counts, offset: u64, class: int, r: Added) -> bool {
        let p = page_of(offset);
        &&& self.wf()
        &&& self.same_but(was, p)
        &&& match r {
            Added::Joined => {
                &&& tracked(offset)
                &&& was.class(p) == class
                &&& was.count(p) > 0
                &&& self.class(p) == class
                &&& self.count(p) == was.count(p) + 1
                &&& self.fronted(p) == was.fronted(p)
            },
            Added::Began => {
                &&& tracked(offset)
                &&& was.count(p) == 0
                &&& self.class(p) == class
                &&& self.count(p) == 1
                &&& self.fronted(p) == (was.fronted(p) && was.class(p) == class)
            },
            Added::Displaced(other) => {
                &&& tracked(offset)
                &&& was.count(p) > 0
                &&& was.class(p) == other
                &&& other != class
                &&& self.class(p) == class
                &&& self.count(p) == 1
                &&& !self.fronted(p)
            },
            Added::Full => self.entry(p) == was.entry(p),
            Added::Untracked => !tracked(offset) && self.entry(p) == was.entry(p),
        }
    }

    /// What ceasing to count an extent taken at `offset` made of `was`.
    pub(crate) open spec fn removed(&self, was: &Counts, offset: u64) -> bool {
        let p = page_of(offset);
        &&& self.wf()
        &&& self.same_but(was, p)
        &&& if tracked(offset) && was.count(p) > 0 {
            &&& self.count(p) == was.count(p) - 1
            &&& self.class(p) == was.class(p)
            &&& self.fronted(p) == was.fronted(p)
        } else {
            self.entry(p) == was.entry(p)
        }
    }

    /// What marking the page at `offset` as on `class`'s list of pages with front bytes made
    /// of `was`, by what it answered.
    pub(crate) open spec fn marked(&self, was: &Counts, offset: u64, class: int, r: Fronting) -> bool {
        let p = page_of(offset);
        &&& self.wf()
        &&& self.same_but(was, p)
        &&& match r {
            Fronting::Marked => {
                &&& tracked(offset)
                &&& self.class(p) == class
                &&& self.fronted(p)
                &&& self.count(p) == (if was.class(p) == class { was.count(p) } else { 0 })
                &&& was.class(p) != class ==> was.count(p) == 0
            },
            Fronting::Displaced(other) => {
                &&& tracked(offset)
                &&& was.count(p) > 0
                &&& was.class(p) == other
                &&& other != class
                &&& self.class(p) == class
                &&& self.fronted(p)
                &&& self.count(p) == 0
            },
            Fronting::Untracked => !tracked(offset) && self.entry(p) == was.entry(p),
        }
    }

    /// The entries are those of `other` but for page `p`'s.
    pub(crate) open spec fn same_but(&self, other: &Counts, p: int) -> bool {
        forall|q: int| q != p ==> #[trigger] self.entry(q) == other.entry(q)
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Counts {
    /// No page with an entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.wf(),
            forall|p: int| #[trigger] r.entry(p) == 0,
    ))]
    pub(crate) const fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    /// The index of the page holding `offset`, if it is tracked.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_some() == tracked(offset),
            r.is_some() ==> r.unwrap() == page_of(offset),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no specification of `usize::try_from(u64)`; the page is below 2^32"
    )]
    fn page(offset: u64) -> Option<usize> {
        let page = offset / PAGE;
        if page < TRACKED {
            Some(page as usize)
        } else {
            None
        }
    }

    /// Gives every page up to `i` an entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
            i < 0x1_0000_0000,
        ensures
            final(self).wf(),
            final(self).entries@.len() > i,
            forall|p: int| #[trigger] final(self).entry(p) == old(self).entry(p),
    ))]
    fn grow(&mut self, i: usize) {
        // Bound: memory: `i` is a page made, which `Slabs::step` checks.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                i < 0x1_0000_0000,
                forall|p: int| #[trigger] self.entry(p) == old(self).entry(p),
            decreases i + 1 - self.entries@.len(),
        ))]
        while self.entries.len() <= i {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
            }
            self.entries.push(0);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.entries@ == before.entries@.push(0u16));
                assert forall|p: int| #[trigger] self.entry(p) == before.entry(p) by {
                    if 0 <= p < before.entries@.len() {
                        assert(self.entries@[p] == before.entries@[p]);
                    }
                }
            }
        }
    }

    /// Page `i`'s entry, for a page that has one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            i < self.entries@.len(),
        ensures
            r == self.entry(i as int),
            r < 16384,
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn get(&self, i: usize) -> u16 {
        self.entries[i]
    }

    /// Makes `entry` page `i`'s entry, for a page that has one.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
            i < old(self).entries@.len(),
            entry < 16384,
        ensures
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).entry(i as int) == entry,
            final(self).same_but(old(self), i as int),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn set(&mut self, i: usize, entry: u16) {
        self.entries[i] = entry;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.entries@ == old(self).entries@.update(i as int, entry));
            assert forall|q: int| q != i implies #[trigger] self.entry(q) == old(self).entry(q) by {
                if 0 <= q < self.entries@.len() {
                    assert(self.entries@[q] == old(self).entries@[q]);
                }
            }
        }
    }

    /// Counts the extent of `class` freed at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            class < 14,
        ensures
            final(self).added(old(self), offset, class as int, r),
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus proves every entry below 2^14 and its class below 16"
    )]
    pub(crate) fn add(&mut self, offset: u64, class: u8) -> Added {
        let Some(i) = Self::page(offset) else {
            return Added::Untracked;
        };
        self.grow(i);
        let raw = self.get(i);
        let (count, of) = (raw % CLASS, (raw / CLASS) % 16);
        let mine = CLASS * u16::from(class);
        if count == 0 {
            let mark = if of == u16::from(class) && raw >= FRONTED {
                FRONTED
            } else {
                0
            };
            self.set(i, mark + mine + 1);
            Added::Began
        } else if of != u16::from(class) {
            self.set(i, mine + 1);
            Added::Displaced(of as u8)
        } else if count >= MOST {
            Added::Full
        } else {
            self.set(i, raw + 1);
            Added::Joined
        }
    }

    /// Stops counting an extent taken at `offset`, if its page is tracked and counts any.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).removed(old(self), offset),
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::manual_is_multiple_of,
        reason = "Verus proves the count above 0, and has no specification of `is_multiple_of`"
    )]
    pub(crate) fn remove(&mut self, offset: u64) {
        let Some(i) = Self::page(offset) else {
            return;
        };
        if i >= self.entries.len() {
            return;
        }
        let raw = self.get(i);
        if raw % CLASS == 0 {
            return;
        }
        self.set(i, raw - 1);
    }

    /// Whether the page holding `offset` counts all `per` of its extents of `class`, and, for a
    /// class with `front` bytes at the front of its pages, is marked fronted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r ==> {
                let p = page_of(offset);
                &&& tracked(offset)
                &&& self.class(p) == class
                &&& self.count(p) == per
                &&& front != 0 ==> self.fronted(p)
            },
    ))]
    pub(crate) fn whole(&self, offset: u64, class: u8, per: u64, front: u64) -> bool {
        let Some(i) = Self::page(offset) else {
            return false;
        };
        if i >= self.entries.len() {
            return false;
        }
        let raw = self.get(i);
        (raw / CLASS) % 16 == u16::from(class)
            && u64::from(raw % CLASS) == per
            && (front == 0 || raw >= FRONTED)
    }

    /// Forgets what the page holding `offset` counts, and its mark.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_but(old(self), page_of(offset)),
            final(self).count(page_of(offset)) == 0,
            !final(self).fronted(page_of(offset)),
    ))]
    pub(crate) fn clear(&mut self, offset: u64) {
        let Some(i) = Self::page(offset) else {
            return;
        };
        if i < self.entries.len() {
            self.set(i, 0);
        }
    }

    /// Marks the page holding `offset` as on `class`'s list of pages with front bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            class < 14,
        ensures
            final(self).marked(old(self), offset, class as int, r),
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus proves every entry below 2^14 and its class below 16"
    )]
    pub(crate) fn front(&mut self, offset: u64, class: u8) -> Fronting {
        let Some(i) = Self::page(offset) else {
            return Fronting::Untracked;
        };
        self.grow(i);
        let raw = self.get(i);
        let (count, of) = (raw % CLASS, (raw / CLASS) % 16);
        let mine = FRONTED + CLASS * u16::from(class);
        if of == u16::from(class) {
            self.set(i, mine + count);
            Fronting::Marked
        } else {
            self.set(i, mine);
            if count == 0 {
                Fronting::Marked
            } else {
                Fronting::Displaced(of as u8)
            }
        }
    }

    /// Forgets every page that counts extents of `class` or is marked for it.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            forall|p: int| #[trigger] final(self).entry(p)
                == (if old(self).class(p) == class { 0 } else { old(self).entry(p) }),
    ))]
    pub(crate) fn wipe(&mut self, class: u8) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.entries@.len() == old(self).entries@.len(),
                i <= self.entries@.len(),
                forall|p: int| 0 <= p < i ==> #[trigger] self.entry(p)
                    == (if old(self).class(p) == class { 0 } else { old(self).entry(p) }),
                forall|p: int| i <= p ==> #[trigger] self.entry(p) == old(self).entry(p),
            decreases self.entries@.len() - i,
        ))]
        while i < self.entries.len() {
            if (self.get(i) / CLASS) % 16 == u16::from(class) {
                self.set(i, 0);
            }
            i += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Added, Counts, Fronting, PAGE};

    #[test]
    fn a_page_is_whole_once_its_last_extent_is_counted() {
        let mut counts = Counts::new();
        let page = 3 * PAGE;
        assert_eq!(counts.add(page, 9), Added::Began);
        assert_eq!(counts.add(page + 1024, 9), Added::Joined);
        assert_eq!(counts.add(page + 2048, 9), Added::Joined);
        assert!(!counts.whole(page + 3072, 9, 4, 0));
        assert_eq!(counts.add(page + 3072, 9), Added::Joined);
        assert!(counts.whole(page, 9, 4, 0));
        assert!(!counts.whole(page, 8, 4, 0));
        counts.remove(page);
        assert!(!counts.whole(page, 9, 4, 0));
    }

    #[test]
    fn a_class_with_front_bytes_needs_the_page_marked() {
        let mut counts = Counts::new();
        let page = 2 * PAGE;
        assert_eq!(counts.add(page + 1376, 12), Added::Began);
        assert!(!counts.whole(page + 16, 12, 1, 16));
        assert_eq!(counts.front(page, 12), Fronting::Marked);
        assert!(counts.whole(page + 16, 12, 1, 16));
        counts.clear(page);
        assert!(!counts.whole(page + 16, 12, 1, 16));
    }

    #[test]
    fn another_class_displaces_what_a_page_counted() {
        let mut counts = Counts::new();
        let page = 5 * PAGE;
        assert_eq!(counts.add(page, 3), Added::Began);
        assert_eq!(counts.add(page + 64, 4), Added::Displaced(3));
        assert_eq!(counts.front(page, 5), Fronting::Displaced(4));
        assert_eq!(counts.add(page, 5), Added::Began);
        counts.wipe(5);
        assert_eq!(counts.add(page, 5), Added::Began);
        assert!(!counts.whole(page, 5, 2, 16));
        assert!(counts.whole(page, 5, 1, 0));
    }

    #[test]
    fn pages_past_the_tracked_ones_are_not_counted() {
        let mut counts = Counts::new();
        let far = (1 << 32) * PAGE;
        assert_eq!(counts.add(far, 1), Added::Untracked);
        assert_eq!(counts.front(far, 1), Fronting::Untracked);
        assert!(!counts.whole(far, 1, 1, 0));
    }
}
