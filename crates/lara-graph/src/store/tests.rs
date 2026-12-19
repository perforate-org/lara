//! The store against a model: extents taken and given back at random, each filled with a pattern
//! of its own, with the store reopened along the way.

use super::Store;
use super::header::{PAGE, field};
use super::nodes::PER_PAGE;
use super::slabs::{Class, SLAB_CLASSES};
use crate::error::GrowFailed;
use crate::error::{Error, OpenError};
use crate::store::memory::{HeapMemory, Memory};
use alloc::vec::Vec;
use core::cell::Cell;

/// A memory that refuses to grow past `cap` pages.
#[derive(Clone)]
pub(crate) struct Capped {
    inner: HeapMemory,
    cap: alloc::rc::Rc<Cell<u64>>,
}

impl Capped {
    pub(crate) fn new(cap: u64) -> Self {
        Self {
            inner: HeapMemory::new(),
            cap: alloc::rc::Rc::new(Cell::new(cap)),
        }
    }

    /// Lets the memory grow to `cap` pages from now on.
    pub(crate) fn raise(&self, cap: u64) {
        self.cap.set(cap);
    }
}

impl Memory for Capped {
    fn size(&self) -> u64 {
        self.inner.size()
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        if self.inner.size() + pages > self.cap.get() {
            return Err(GrowFailed::new(self.inner.size(), pages));
        }
        self.inner.grow(pages)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        self.inner.read(offset, buf);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        self.inner.write(offset, buf);
    }
}

/// A small deterministic generator.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// An extent the test holds, and the pattern it wrote in it.
struct Held {
    class: Class,
    offset: u64,
    seed: u8,
}

fn pattern(held: &Held) -> Vec<u8> {
    let len = usize::try_from(held.class.bytes()).unwrap();
    (0..len)
        .map(|i| held.seed.wrapping_add(u8::try_from(i % 256).unwrap()))
        .collect()
}

fn check<M: Memory>(store: &Store<M>, held: &[Held]) {
    let mut spans: Vec<(u64, u64)> = held
        .iter()
        .map(|h| (h.offset, h.offset + h.class.bytes()))
        .collect();
    spans.sort_unstable();
    for pair in spans.windows(2) {
        assert!(pair[0].1 <= pair[1].0, "extents overlap: {pair:?}");
    }
    for h in held {
        assert!(h.offset >= PAGE);
        let mut bytes = alloc::vec![0; pattern(h).len()];
        store.bytes.read(h.offset, &mut bytes);
        assert_eq!(bytes, pattern(h), "extent at {} lost its bytes", h.offset);
    }
}

fn run(seed: u64, steps: u32) {
    let mut rng = Rng(seed);
    let mut store = Store::format(HeapMemory::new()).unwrap();
    let mut held: Vec<Held> = Vec::new();
    let mut nodes = 0;
    for step in 0..steps {
        match rng.below(10) {
            0..=4 => {
                let class =
                    Class::of(u8::try_from(rng.below(u64::from(SLAB_CLASSES) + 1)).unwrap())
                        .unwrap();
                store.ensure(1).unwrap();
                let offset = store.take(class);
                let h = Held {
                    class,
                    offset,
                    seed: u8::try_from(step % 256).unwrap(),
                };
                store.bytes.write(offset, &pattern(&h));
                held.push(h);
            }
            5..=7 if !held.is_empty() => {
                let i = usize::try_from(rng.below(u64::try_from(held.len()).unwrap())).unwrap();
                let h = held.swap_remove(i);
                store.give(h.class, h.offset);
            }
            8 => {
                assert_eq!(store.add_node().unwrap(), nodes);
                nodes += 1;
            }
            _ => {
                let memory = store.into_memory();
                store = if rng.below(2) == 0 {
                    Store::open(memory).unwrap()
                } else {
                    Store::open_checked(memory).unwrap().0
                };
                assert_eq!(store.node_count(), nodes);
            }
        }
        if step % 64 == 0 {
            check(&store, &held);
        }
    }
    check(&store, &held);
}

#[test]
fn extents_never_overlap_and_keep_their_bytes() {
    for seed in 1..=8 {
        run(seed, 4000);
    }
}

#[test]
fn freed_extents_are_taken_again_before_new_ones() {
    let mut store = Store::format(HeapMemory::new()).unwrap();
    store.ensure(4).unwrap();
    let class = Class::fitting(100).unwrap();
    let a = store.take(class);
    let b = store.take(class);
    store.give(class, a);
    assert_eq!(store.take(class), a);
    let page = Class::fitting(PAGE).unwrap();
    let p = store.take(page);
    store.give(page, p);
    assert_eq!(store.take(page), p);
    assert_ne!(a, b);
}

/// Takes 17 pages' worth of `size`-byte extents, or more for at least 66 of them, passing the
/// store through `reopen` once they are taken, gives back all but one, and checks that the
/// freed pages serve page takes without the memory growing, and survive a checked reopen.
fn frees_whole_pages(size: u64, reopen: fn(Store<HeapMemory>) -> Store<HeapMemory>) {
    let mut store = Store::format(HeapMemory::new()).unwrap();
    let class = Class::fitting(size).unwrap();
    let per = usize::try_from(PAGE / size).unwrap();
    let pages = 17.max(66_usize.div_ceil(per));
    let mut taken = Vec::new();
    for _ in 0..pages * per {
        store.ensure(1).unwrap();
        taken.push(store.take(class));
    }
    let mut store = reopen(store);
    let page = Class::fitting(PAGE).unwrap();
    // The pages the memory has spare already, none of them the class's.
    while store.has_spare() {
        store.take(page);
    }
    let len = store.bytes.len();
    // Kept: one extent pins its page, which stays with the class.
    let kept = taken.swap_remove(5 * per + 1);
    for offset in taken {
        store.give(class, offset);
    }
    for _ in 0..16 {
        store.ensure(1).unwrap();
        let p = store.take(page);
        assert_ne!(p / PAGE, kept / PAGE);
    }
    assert_eq!(
        store.bytes.len(),
        len,
        "the freed pages served without growing"
    );
    let mut store = Store::open_checked(store.into_memory()).unwrap().0;
    store.ensure(1).unwrap();
    assert_ne!(store.take(class), kept);
}

/// The store as it is, not opened again.
fn kept_open(store: Store<HeapMemory>) -> Store<HeapMemory> {
    store
}

/// Opens the store again the way its user does, trusting what it saved.
fn trusted(store: Store<HeapMemory>) -> Store<HeapMemory> {
    Store::open(store.into_memory()).unwrap()
}

/// Opens the store again checking all it reads.
fn checked(store: Store<HeapMemory>) -> Store<HeapMemory> {
    Store::open_checked(store.into_memory()).unwrap().0
}

#[test]
fn a_page_goes_back_the_moment_its_last_extent_is_freed() {
    for size in [16, 48, 400, 1360, 2048] {
        frees_whole_pages(size, kept_open);
    }
    let mut store = Store::format(HeapMemory::new()).unwrap();
    let class = Class::fitting(2048).unwrap();
    store.ensure(2).unwrap();
    let (a, b) = (store.take(class), store.take(class));
    assert_eq!(a / PAGE, b / PAGE);
    while store.has_spare() {
        store.take(Class::fitting(PAGE).unwrap());
    }
    store.give(class, a);
    assert!(!store.has_spare());
    store.give(class, b);
    assert!(store.has_spare());
    assert_eq!(store.take(Class::fitting(PAGE).unwrap()) / PAGE, a / PAGE);
}

/// An extent named past the pages minted, which only a memory opened on trust that is not well
/// formed hands back, is left alone: neither listed to be taken again nor counted.
#[test]
fn an_extent_past_the_pages_minted_is_left_alone() {
    let class = Class::fitting(48).unwrap();
    // Far past, and the first page past those minted.
    for past in [Some(1 << 40), None] {
        let mut store = Store::format(HeapMemory::new()).unwrap();
        let past = past.unwrap_or(u64::from(store.pages_minted()) * PAGE);
        store.give(class, past);
        let taken = store.take(class);
        assert_ne!(taken, past);
        assert!(taken < store.backed_len());
    }
}

#[test]
fn pages_a_class_frees_whole_serve_other_classes() {
    frees_whole_pages(16, trusted);
}

#[test]
fn pages_of_a_class_with_front_bytes_go_back_too() {
    for size in [48, 96, 192, 400, 816, 1360] {
        frees_whole_pages(size, trusted);
    }
}

#[test]
fn a_checked_open_finds_the_pages_of_classes_with_front_bytes() {
    for size in [16, 400, 1360] {
        frees_whole_pages(size, checked);
    }
}

/// Takes 17 pages' worth of `size`-byte extents, gives back every other one, opens the store
/// again the way its user does, gives back the rest but one, and checks that the freed pages
/// serve page takes without the memory growing: the extents freed before the store was opened
/// are counted as later ones are freed.
fn frees_whole_pages_across_a_reopen(size: u64) {
    let mut store = Store::format(HeapMemory::new()).unwrap();
    let class = Class::fitting(size).unwrap();
    let per = usize::try_from(PAGE / size).unwrap();
    let mut taken = Vec::new();
    for _ in 0..17 * per {
        store.ensure(1).unwrap();
        taken.push(store.take(class));
    }
    let (early, mut late): (Vec<_>, Vec<_>) =
        taken.iter().enumerate().partition(|(i, _)| i % 2 == 0);
    for (_, offset) in early {
        store.give(class, *offset);
    }
    let mut store = trusted(store);
    let page = Class::fitting(PAGE).unwrap();
    while store.has_spare() {
        store.take(page);
    }
    let len = store.bytes.len();
    let (_, kept) = late.swap_remove(5 * per / 2);
    for (_, offset) in late {
        store.give(class, *offset);
    }
    for _ in 0..16 {
        store.ensure(1).unwrap();
        let p = store.take(page);
        assert_ne!(p / PAGE, kept / PAGE);
    }
    assert_eq!(
        store.bytes.len(),
        len,
        "the freed pages served without growing"
    );
}

#[test]
fn extents_freed_before_a_reopen_are_counted_after_it() {
    for size in [16, 48, 400, 1360] {
        frees_whole_pages_across_a_reopen(size);
    }
}

#[test]
fn many_nodes_span_table_pages_and_survive_reopening() {
    let mut store = Store::format(HeapMemory::new()).unwrap();
    // Past one table page: 1024 node pages of PER_PAGE records.
    let count = 1024 * PER_PAGE + 5;
    for i in 0..count {
        assert_eq!(store.add_node().unwrap(), i);
    }
    let pages = store.nodes.page_ids().to_vec();
    let store = Store::open(store.into_memory()).unwrap();
    assert_eq!(store.node_count(), count);
    assert_eq!(store.nodes.page_ids(), pages);
    let store = Store::open_checked(store.into_memory()).unwrap().0;
    assert_eq!(store.node_count(), count);
    assert_eq!(store.nodes.page_ids(), pages);
}

#[test]
fn a_memory_that_cannot_grow_fails_the_write_and_changes_nothing() {
    let memory = Capped::new(1);
    let mut store = Store::format(memory.clone()).unwrap();
    // One memory page: 16 store pages, the header taken.
    assert!(store.ensure(15).is_ok());
    assert!(matches!(store.ensure(16), Err(Error::OutOfMemory(_))));
    let page = Class::fitting(PAGE).unwrap();
    for _ in 0..12 {
        store.ensure(1).unwrap();
        store.take(page);
    }
    // The first node takes a root, a table and a node page: the last three.
    assert_eq!(store.add_node().unwrap(), 0);
    assert!(matches!(store.ensure(1), Err(Error::OutOfMemory(_))));
    for i in 1..PER_PAGE {
        assert_eq!(store.add_node().unwrap(), i);
    }
    let minted = store.pages.minted();
    assert!(matches!(store.add_node(), Err(Error::OutOfMemory(_))));
    assert_eq!(store.pages.minted(), minted);
    assert_eq!(store.node_count(), PER_PAGE);
    memory.cap.set(2);
    assert_eq!(store.add_node().unwrap(), PER_PAGE);
}

#[test]
fn opening_refuses_what_is_not_a_store() {
    assert!(matches!(
        Store::open(HeapMemory::new()),
        Err(OpenError::NotAGraph)
    ));
    let mut memory = HeapMemory::new();
    memory.grow(1).unwrap();
    assert!(matches!(
        Store::open(memory.clone()),
        Err(OpenError::NotAGraph)
    ));
    let store = Store::format(memory).unwrap();
    let mut memory = store.into_memory();
    // Minted pages past the memory's size.
    memory.write(8, &u64::MAX.to_le_bytes());
    assert!(matches!(Store::open(memory), Err(OpenError::Corrupt)));
}

#[test]
fn opening_refuses_more_nodes_than_the_pages_made_can_hold() {
    let mut store = Store::format(HeapMemory::new()).unwrap();
    store.add_node().unwrap();
    let minted = u64::from(store.pages_minted());
    let mut memory = store.into_memory();
    let mut word = [0; 8];
    memory.read(field_at(field::NODE_ROOTS), &mut word);
    let root = u64::from_le_bytes(word) * PAGE;
    let mut id = [0; 4];
    memory.read(root, &mut id);
    let table = u64::from(u32::from_le_bytes(id)) * PAGE;
    memory.read(table, &mut id);
    // The table names the one node page again and again: as many node pages as pages made.
    for k in 1..minted {
        memory.write(table + 4 * k, &id);
    }
    memory.write(field_at(field::NODES), &(minted * PER_PAGE).to_le_bytes());
    assert!(matches!(
        Store::open(memory.clone()),
        Err(OpenError::Corrupt)
    ));
    // One node page fewer is a count the pages made could hold, and the header passes.
    memory.write(
        field_at(field::NODES),
        &((minted - 1) * PER_PAGE).to_le_bytes(),
    );
    assert!(Store::open(memory).is_ok());
}

#[test]
fn classes_fit_the_smallest_extent_that_holds() {
    assert_eq!(Class::fitting(0).unwrap().bytes(), 16);
    assert_eq!(Class::fitting(16).unwrap().bytes(), 16);
    assert_eq!(Class::fitting(17).unwrap().bytes(), 32);
    assert_eq!(Class::fitting(2048).unwrap().bytes(), 2048);
    assert_eq!(Class::fitting(2049).unwrap().bytes(), PAGE);
    assert_eq!(Class::fitting(PAGE).unwrap().bytes(), PAGE);
    assert!(Class::fitting(PAGE + 1).is_none());
}

/// Where header field `field` lies.
fn field_at(field: u64) -> u64 {
    8 + 8 * field
}

/// A store with a node, two free pages and a free extent of the smallest class, and the
/// offsets of the pages (the list's head first) and of the extent.
fn with_free_lists() -> (HeapMemory, [u64; 2], u64) {
    let mut store = Store::format(HeapMemory::new()).unwrap();
    store.add_node().unwrap();
    store.ensure(3).unwrap();
    let page = Class::fitting(PAGE).unwrap();
    let small = Class::fitting(16).unwrap();
    let (a, b) = (store.take(page), store.take(page));
    let extent = store.take(small);
    store.give(page, a);
    store.give(page, b);
    store.give(small, extent);
    let memory = store.into_memory();
    (memory, [b, a], extent)
}

/// Opens `memory` checked, expecting it refused as corrupt.
fn refused(memory: HeapMemory) {
    assert!(matches!(
        Store::open_checked(memory),
        Err(OpenError::Corrupt)
    ));
}

#[test]
fn a_checked_open_accepts_what_the_store_wrote() {
    let (memory, _, _) = with_free_lists();
    let store = Store::open_checked(memory).unwrap().0;
    assert_eq!(store.node_count(), 1);
}

#[test]
fn a_checked_open_leaves_the_counts_to_the_graph() {
    // The store does not read the graph's counts: the graph checks them against its buckets.
    let (mut memory, _, _) = with_free_lists();
    memory.write(field_at(field::STALE), &2_u64.to_le_bytes());
    memory.write(field_at(field::LOOPS), &1_u64.to_le_bytes());
    assert!(Store::open_checked(memory).is_ok());
}

#[test]
fn a_checked_open_refuses_a_free_list_that_names_a_page_twice() {
    let (mut memory, [head, last], _) = with_free_lists();
    // The list's last page links back to its head, and the header counts one page more.
    memory.write(last, &u32::try_from(head / PAGE).unwrap().to_le_bytes());
    memory.write(field_at(2), &3_u64.to_le_bytes());
    refused(memory);
}

#[test]
fn a_checked_open_refuses_a_free_list_longer_than_it_says() {
    let (mut memory, _, _) = with_free_lists();
    memory.write(field_at(2), &1_u64.to_le_bytes());
    refused(memory);
}

#[test]
fn a_checked_open_refuses_an_extent_in_the_header() {
    let (mut memory, _, extent) = with_free_lists();
    memory.write(extent, &64_u64.to_le_bytes());
    refused(memory);
}

#[test]
fn a_checked_open_refuses_an_extent_inside_a_free_page() {
    let (mut memory, [head, _], extent) = with_free_lists();
    memory.write(extent, &(head + 64).to_le_bytes());
    refused(memory);
}

#[test]
fn a_checked_open_refuses_a_node_table_naming_a_free_page() {
    let (mut memory, [head, _], _) = with_free_lists();
    let mut root = [0; 8];
    memory.read(field_at(4), &mut root);
    let root = u64::from_le_bytes(root) * PAGE;
    memory.write(root, &u32::try_from(head / PAGE).unwrap().to_le_bytes());
    refused(memory);
}

#[test]
fn many_nodes_span_root_pages_and_survive_reopening() {
    use super::nodes::ROOT_FANOUT;
    let mut store = Store::format(HeapMemory::new()).unwrap();
    // Past two root pages (each `ROOT_FANOUT` table pages in tests), by one run of nodes and
    // then one node at a time.
    let reach = ROOT_FANOUT * 1024 * PER_PAGE;
    assert_eq!(store.add_nodes(2 * reach - 3).unwrap(), 0);
    for i in 2 * reach - 3..2 * reach + 7 {
        assert_eq!(store.add_node().unwrap(), i);
    }
    let count = 2 * reach + 7;
    let pages = store.nodes.page_ids().to_vec();
    let store = Store::open(store.into_memory()).unwrap();
    assert_eq!(store.node_count(), count);
    assert_eq!(store.nodes.page_ids(), pages);
    let store = Store::open_checked(store.into_memory()).unwrap().0;
    assert_eq!(store.node_count(), count);
    assert_eq!(store.nodes.page_ids(), pages);
}
