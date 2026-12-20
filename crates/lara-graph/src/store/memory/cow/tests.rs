use super::*;
use crate::store::memory::HeapMemory;
use alloc::format;
use proptest::prelude::*;

/// What a test does to both memories.
#[derive(Clone, Debug)]
enum Step {
    Grow(u8),
    Write(u32, Vec<u8>),
    Read(u32, u32),
    Slice(u32, u32),
}

fn step() -> impl Strategy<Value = Step> {
    prop_oneof![
        (0u8..3).prop_map(Step::Grow),
        (any::<u32>(), proptest::collection::vec(any::<u8>(), 0..200))
            .prop_map(|(at, bytes)| Step::Write(at, bytes)),
        (any::<u32>(), 0u32..70_000).prop_map(|(at, len)| Step::Read(at, len)),
        (any::<u32>(), 0u32..70_000).prop_map(|(at, len)| Step::Slice(at, len)),
    ]
}

/// `at` and `len` moved into a memory of `size` bytes, near page edges more often than not.
fn within(size: u64, at: u32, len: u32) -> Option<(u64, usize)> {
    if size == 0 {
        return None;
    }
    let len = u64::from(len) % (size + 1);
    let room = size - len + 1;
    let at = match at % 3 {
        0 => u64::from(at) % room,
        _ => (u64::from(at / 3) % (size / PAGE_SIZE) * PAGE_SIZE + PAGE_SIZE)
            .saturating_sub(u64::from(at % 97))
            .min(room - 1),
    };
    Some((at, usize::try_from(len).unwrap()))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// The memory answers every read as a heap memory holding the same bytes does, through
    /// writes, grows and copies, and leaves the bytes it borrows as they were.
    #[test]
    fn a_cow_memory_reads_as_a_heap_memory(
        pages in 0usize..3,
        seed in any::<u8>(),
        steps in proptest::collection::vec(step(), 0..40),
    ) {
        let base: Vec<u8> = (0..pages * PAGE_BYTES)
            .map(|i| u8::try_from(i % 251).unwrap() ^ seed)
            .collect();
        let mut cow = CowMemory::new(&base[..]).unwrap();
        let mut heap = HeapMemory::from_bytes(base.clone()).unwrap();
        for step in steps {
            let size = heap.size() * PAGE_SIZE;
            match step {
                Step::Grow(n) => {
                    prop_assert_eq!(cow.grow(u64::from(n)).ok(), heap.grow(u64::from(n)).ok());
                }
                Step::Write(at, bytes) => {
                    let len = u32::try_from(bytes.len()).unwrap();
                    if let Some((at, len)) = within(size, at, len) {
                        cow.write(at, &bytes[..len]);
                        heap.write(at, &bytes[..len]);
                    }
                }
                Step::Read(at, len) => {
                    if let Some((at, len)) = within(size, at, len) {
                        let (mut a, mut b) = (vec![1; len], vec![2; len]);
                        cow.read(at, &mut a);
                        heap.read(at, &mut b);
                        prop_assert_eq!(a, b);
                    }
                }
                Step::Slice(at, len) => {
                    if let Some((at, len)) = within(size, at, len)
                        && let Some(lent) = cow.slice(at, len)
                    {
                        let mut b = vec![0; len];
                        heap.read(at, &mut b);
                        prop_assert_eq!(lent, &b[..]);
                    }
                }
            }
            prop_assert_eq!(cow.size(), heap.size());
        }
        let mut whole = vec![0; usize::try_from(heap.size() * PAGE_SIZE).unwrap()];
        cow.read(0, &mut whole);
        prop_assert_eq!(&whole, &heap.into_bytes());
        prop_assert_eq!(cow.into_base(), &base[..]);
    }
}

/// Bytes that are not whole pages are no memory.
#[test]
fn bytes_that_are_not_whole_pages_are_refused() {
    assert!(CowMemory::new(&[0u8; 3][..]).is_none());
    assert!(CowMemory::new(vec![0u8; PAGE_BYTES + 1]).is_none());
    assert_eq!(CowMemory::new(vec![0u8; 2 * PAGE_BYTES]).unwrap().size(), 2);
}

/// A memory nothing wrote to lends every range of its bytes, across pages too; a write copies
/// only the page it lands on, and a range over that page is lent from the copy, while one that
/// spans it and another is not lent.
#[test]
fn a_write_copies_only_its_page() {
    let base = vec![5u8; 3 * PAGE_BYTES];
    let mut cow = CowMemory::new(&base[..]).unwrap();
    assert_eq!(cow.slice(PAGE_SIZE - 2, 4), Some(&[5u8; 4][..]));
    cow.write(PAGE_SIZE + 1, &[9]);
    assert_eq!(cow.copied_pages(), 1);
    assert_eq!(cow.slice(PAGE_SIZE, 3), Some(&[5u8, 9, 5][..]));
    assert_eq!(cow.slice(PAGE_SIZE - 2, 4), None);
    assert_eq!(cow.slice(2 * PAGE_SIZE + 4, 4), Some(&[5u8; 4][..]));
    assert_eq!(cow.slice(0, 0), Some(&[][..]));
    cow.write(PAGE_SIZE + 2, &[7]);
    assert_eq!(cow.copied_pages(), 1);
    assert_eq!(base, vec![5u8; 3 * PAGE_BYTES]);
    assert_eq!(cow.prefetch(PAGE_SIZE), cow.prefetch(0));
    assert_eq!(format!("{cow:?}"), "CowMemory { pages: 3, copied: 1, .. }");
}

/// A grow past every page the memory can count fails and leaves it as it was.
#[test]
fn a_grow_past_what_can_be_counted_fails() {
    let mut cow = CowMemory::new(vec![0u8; PAGE_BYTES]).unwrap();
    assert!(cow.grow(u64::MAX).is_err());
    assert!(cow.grow(u64::MAX / PAGE_SIZE).is_err());
    assert_eq!(cow.size(), 1);
    assert_eq!(cow.grow(1).ok(), Some(1));
    assert_eq!(cow.size(), 2);
    assert_eq!(cow.copied_pages(), 0);
}
