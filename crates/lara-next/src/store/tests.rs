//! The store against a model: extents taken and given back at random, each filled with a pattern
//! of its own, with the store reopened along the way.

use super::Store;
use super::header::PAGE;
use super::nodes::PER_PAGE;
use super::slabs::{Class, SLAB_CLASSES};
use crate::error::{Error, OpenError};
use alloc::vec::Vec;
use core::cell::Cell;
use lara_graph::{GrowFailed, Memory, VecMemory};

/// A memory that refuses to grow past `cap` pages.
#[derive(Clone)]
struct Capped {
    inner: VecMemory,
    cap: alloc::rc::Rc<Cell<u64>>,
}

impl Capped {
    fn new(cap: u64) -> Self {
        Self {
            inner: VecMemory::new(),
            cap: alloc::rc::Rc::new(Cell::new(cap)),
        }
    }
}

impl Memory for Capped {
    fn size(&self) -> u64 {
        self.inner.size()
    }

    fn grow(&self, pages: u64) -> Result<u64, GrowFailed> {
        if self.inner.size() + pages > self.cap.get() {
            return Err(GrowFailed::new(self.inner.size(), pages));
        }
        self.inner.grow(pages)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        self.inner.read(offset, buf);
    }

    fn write(&self, offset: u64, buf: &[u8]) {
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
    let mut store = Store::format(VecMemory::new()).unwrap();
    let mut held: Vec<Held> = Vec::new();
    let mut nodes = 0;
    for step in 0..steps {
        match rng.below(10) {
            0..=4 => {
                let class = Class::fitting(16 << rng.below(u64::from(SLAB_CLASSES) + 1)).unwrap();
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
                store = Store::open(memory).unwrap();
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
    let mut store = Store::format(VecMemory::new()).unwrap();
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

#[test]
fn many_nodes_span_table_pages_and_survive_reopening() {
    let mut store = Store::format(VecMemory::new()).unwrap();
    // Past one table page: 1024 node pages of PER_PAGE records.
    let count = 1024 * PER_PAGE + 5;
    for i in 0..count {
        assert_eq!(store.add_node().unwrap(), i);
    }
    let pages = store.nodes.page_ids().to_vec();
    let store = Store::open(store.into_memory()).unwrap();
    assert_eq!(store.node_count(), count);
    assert_eq!(store.nodes.page_ids(), pages);
}

#[test]
fn a_memory_that_cannot_grow_fails_the_write_and_changes_nothing() {
    let memory = Capped::new(1);
    let mut store = Store::format(memory.clone()).unwrap();
    // One memory page: 16 store pages, the header and the node root taken.
    assert!(store.ensure(14).is_ok());
    assert!(matches!(store.ensure(15), Err(Error::OutOfMemory(_))));
    let page = Class::fitting(PAGE).unwrap();
    for _ in 0..12 {
        store.ensure(1).unwrap();
        store.take(page);
    }
    // The first node takes a table page and a node page: the last two.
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
        Store::open(VecMemory::new()),
        Err(OpenError::NotAGraph)
    ));
    let memory = VecMemory::new();
    memory.grow(1).unwrap();
    assert!(matches!(
        Store::open(memory.clone()),
        Err(OpenError::NotAGraph)
    ));
    let store = Store::format(memory).unwrap();
    let memory = store.into_memory();
    // Minted pages past the memory's size.
    memory.write(8, &u64::MAX.to_le_bytes());
    assert!(matches!(Store::open(memory), Err(OpenError::Corrupt)));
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
