//! Random adds and removes on one list against a sorted map, through flat and tiered shapes.

use super::*;
use crate::bucket::descriptor::{Descriptor, Tiny};
use crate::node::layout::{Compact, Inline as InlineLayout, Layout, RecordLayout};
use crate::store::memory::VecMemory;
use alloc::collections::BTreeSet;

fn key(i: u32) -> LabelBucketKey {
    let direction = match i % 3 {
        0 => Direction::Outgoing,
        1 => Direction::Incoming,
        _ => Direction::Undirected,
    };
    LabelBucketKey {
        label: EdgeLabel::new(u16::try_from(i / 3).unwrap()),
        direction,
    }
}

/// The node whose list a test holds: inline entries name it.
fn node() -> NodeId {
    NodeId::new(0)
}

/// A descriptor that names its key, so a misplaced one shows.
fn descriptor(i: u32) -> Stored {
    let tiny = (0..i % 3).fold(Tiny::EMPTY, |t, _| {
        t.push(crate::bucket::descriptor::Slot::Live(NodeId::new(i)))
    });
    Stored::Plain(Descriptor::Tiny(tiny))
}

fn ext_key(e: Extent) -> (u32, u64, u8) {
    (e.page().get(), e.offset().get(), e.class().id())
}

fn assert_matches<L: Layout>(
    store: &PageStore<VecMemory>,
    list: Option<LabelBucketList<L>>,
    model: &BTreeSet<u32>,
) {
    let view = store.pages();
    let expected: Vec<(LabelBucketKey, Stored)> =
        model.iter().map(|&i| (key(i), descriptor(i))).collect();
    assert_eq!(entries(&view, list), expected);
    if let Some(list) = list {
        check_shape(&view, list);
    }
    let owned: BTreeSet<_> = list
        .map_or_else(Vec::new, |l| extents(&view, l))
        .into_iter()
        .map(ext_key)
        .collect();
    let allocated: BTreeSet<_> = store.allocated().into_iter().map(ext_key).collect();
    assert_eq!(owned, allocated, "extents: none leaked or shared");
    for &i in model {
        let Lookup::Present { entry, listed } = lookup(&view, node(), list, key(i)) else {
            panic!("{i} present")
        };
        let d = listed.stored();
        assert_eq!(d, descriptor(i));
        // An insert's lookup by the record's bytes agrees where it answers, and answers for
        // every listed entry but a lone tiny one.
        let held = encode_ref(list, admit_all::<L>());
        match listed_entry_in_record::<L>(node(), held, key(i)) {
            Some((at, bytes)) => assert_eq!((at, bytes.stored()), (entry, d)),
            None => assert!(
                entry.in_record().is_none()
                    || listed.listed_bytes().is_none()
                    || model.len() == 1 && matches!(d, Stored::Plain(Descriptor::Tiny(_)))
            ),
        }
        if model.iter().next() == Some(&i) {
            let list = list.unwrap();
            assert_eq!(first(&view, node(), list), (entry, key(i), d));
        }
    }
}

/// The next value of a xorshift generator.
fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

/// Which way a step changes the list.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Lean {
    /// Adds an absent key.
    Grow,
    /// Removes a present key.
    Shrink,
    /// Adds an absent key or removes a present one.
    Either,
}

/// One list in a record of `layout`, changed at random and checked against a sorted map.
struct Walk<L: Layout> {
    store: PageStore<VecMemory>,
    list: Option<LabelBucketList<L>>,
    model: BTreeSet<u32>,
}

impl<L: Layout> Walk<L> {
    fn new() -> Self {
        Self {
            store: PageStore::format(VecMemory::new()).unwrap(),
            list: None,
            model: BTreeSet::new(),
        }
    }

    /// Adds or removes key `i` as `lean` allows; a present key not removed has its descriptor
    /// set again.
    fn step(&mut self, i: u32, lean: Lean) {
        let view = self.store.pages();
        match lookup(&view, node(), self.list, key(i)) {
            Lookup::Absent { gap } if lean != Lean::Shrink && has_room(&view, self.list, 1) => {
                let added = add(&mut self.store, self.list, gap, (key(i), &descriptor(i)));
                self.list = Some(added.unwrap());
                self.model.insert(i);
            }
            Lookup::Present { entry, .. } if lean != Lean::Grow => {
                self.list = remove(&mut self.store, self.list.unwrap(), entry);
                self.model.remove(&i);
            }
            Lookup::Present { entry, .. } => match entry.in_record() {
                Some(_) => self.list = Some(set_inline(self.list, entry, &descriptor(i))),
                None => set(&mut self.store, entry, &descriptor(i)),
            },
            Lookup::Absent { .. } => {}
        }
        assert_matches(&self.store, self.list, &self.model);
        assert_eq!(
            decode_ref(encode_ref(self.list, admit_all::<L>())),
            self.list
        );
    }
}

#[test]
fn random_adds_and_removes_match_a_sorted_map_through_every_shape() {
    walk_in::<Compact>();
    walk_in::<InlineLayout>();
}

/// The random walk in a record of layout `L`.
fn walk_in<L: Layout>() {
    let layout = L::LAYOUT;
    let mut walk = Walk::<L>::new();
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let (mut tiered_seen, mut inline_seen) = (false, false);
    for step in 0..4000u32 {
        let roll = next(&mut state);
        let i = u32::try_from(roll % 64).unwrap();
        let lean = if roll.is_multiple_of(4) {
            Lean::Either
        } else if (step / 500) % 2 == 0 {
            Lean::Grow
        } else {
            Lean::Shrink
        };
        walk.step(i, lean);
        tiered_seen |= matches!(walk.list, Some(LabelBucketList(Shape::Tiered { .. })));
        inline_seen |= matches!(walk.list, Some(LabelBucketList(Shape::Inline(_))));
    }
    assert!(tiered_seen, "the list tiered");
    assert_eq!(
        inline_seen,
        layout == RecordLayout::Inline,
        "inline in {layout:?}"
    );
}

/// The shape a list of `left` keys takes in a record of `layout`.
fn inline_expected(layout: RecordLayout, left: &[u32]) -> bool {
    layout == RecordLayout::Inline
        && match left {
            [_] => true,
            [a, b] => a / 3 == b / 3,
            _ => false,
        }
}

#[test]
fn a_full_top_refuses_more_and_a_one_leaf_list_turns_flat_then_inline() {
    full_top_in::<Compact>();
    full_top_in::<InlineLayout>();
}

/// [`a_full_top_refuses_more_and_a_one_leaf_list_turns_flat_then_inline`] in layout `L`.
fn full_top_in<L: Layout>() {
    let layout = L::LAYOUT;
    let mut store = PageStore::format(VecMemory::new()).unwrap();
    let mut list: Option<LabelBucketList<L>> = None;
    let mut added = 0u32;
    // Ascending keys always land in the last leaf, which splits in half when full.
    while has_room(&store.pages(), list, 1) {
        let Lookup::Absent { gap } = lookup(&store.pages(), node(), list, key(added)) else {
            panic!("absent")
        };
        let d = descriptor(added);
        list = Some(add(&mut store, list, gap, (key(added), &d)).unwrap());
        added += 1;
    }
    assert!(
        usize::try_from(added).unwrap() > LEAF_ENTRIES * 2,
        "{added} buckets"
    );
    // Remove all but a few: the list turns flat again and owns exactly its extent; down to
    // what a record holds, its entries move into the record, owning none.
    for i in 0..added - 1 {
        let Lookup::Present { entry, .. } = lookup(&store.pages(), node(), list, key(i)) else {
            panic!("present")
        };
        list = remove(&mut store, list.unwrap(), entry);
        let left: Vec<u32> = (i + 1..added).collect();
        if left.len() <= 3 {
            let inline = matches!(list, Some(LabelBucketList(Shape::Inline(_))));
            assert_eq!(
                inline,
                inline_expected(layout, &left),
                "{layout:?} {left:?}"
            );
            assert!(inline || matches!(list, Some(LabelBucketList(Shape::Flat { .. }))));
            assert_matches(&store, list, &left.iter().copied().collect());
        }
    }
}

#[test]
fn encoded_keys_rank_in_key_order() {
    let directions = [
        Direction::Outgoing,
        Direction::Incoming,
        Direction::Undirected,
    ];
    let keys: Vec<LabelBucketKey> = [0, 1, 255, 256, 0x7FFF, u16::MAX]
        .into_iter()
        .flat_map(|l| {
            directions.map(|direction| LabelBucketKey {
                label: EdgeLabel::new(l),
                direction,
            })
        })
        .collect();
    for a in &keys {
        for b in &keys {
            assert_eq!(a.rank().cmp(&b.rank()), a.cmp(b), "{a:?} against {b:?}");
        }
    }
}

#[test]
fn a_one_leaf_list_stays_tiered_until_a_flat_list_holds_it() {
    let mut store = PageStore::format(VecMemory::new()).unwrap();
    let mut list: Option<LabelBucketList<Compact>> = None;
    let mut model = BTreeSet::new();
    // A flat list's worth and one tier it into two leaves; ascending keys then fill the last
    // exactly, so that removing the first leaf's leaves one leaf too large for a flat list.
    let tiered = FLAT_ENTRIES + 1;
    let total = u32::try_from(tiered + LEAF_ENTRIES - (tiered - tiered / 2)).unwrap();
    for i in 0..total {
        let Lookup::Absent { gap } = lookup(&store.pages(), node(), list, key(i)) else {
            panic!("absent")
        };
        list = Some(add(&mut store, list, gap, (key(i), &descriptor(i))).unwrap());
        model.insert(i);
    }
    assert_matches(&store, list, &model);
    let shape = |list: Option<LabelBucketList<Compact>>| match list.map(|l| l.0) {
        Some(Shape::Tiered { .. }) => "tiered",
        Some(Shape::Flat { .. }) => "flat",
        _ => "other",
    };
    for i in 0..total {
        let Lookup::Present { entry, .. } = lookup(&store.pages(), node(), list, key(i)) else {
            panic!("present")
        };
        list = remove(&mut store, list.unwrap(), entry);
        model.remove(&i);
        assert_matches(&store, list, &model);
        let expected = if model.len() > FLAT_ENTRIES {
            "tiered"
        } else if model.len() > 3 {
            "flat"
        } else {
            break;
        };
        assert_eq!(shape(list), expected, "{} left", model.len());
    }
}
