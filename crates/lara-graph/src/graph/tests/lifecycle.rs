//! A graph's lifecycle: declared widths and edges surviving a reopen, `init`, `new` and `load`
//! on foreign or other-version memories, and ic-stable-structures' memories.

use super::*;

#[test]
fn label_widths_are_declared_once_and_survive_a_reopen() {
    let backing = Backing::default();
    let w = |bytes| Width::new(bytes).unwrap();
    {
        let mut g = backing.create(1);
        assert_eq!(g.width(l(3)), None);
        g.declare_width(l(3), w(8)).unwrap();
        g.declare_width(l(1), w(4096)).unwrap();
        g.declare_width(l(3), w(8)).unwrap();
        assert_eq!(
            g.declare_width(l(3), w(16)),
            Err(Error::WidthConflict {
                label: l(3),
                declared: w(8)
            })
        );
        check(&g);
    }
    let g = backing.open();
    assert_eq!(
        (g.width(l(1)), g.width(l(3)), g.width(l(2))),
        (Some(w(4096)), Some(w(8)), None)
    );
    check(&g);
    assert_eq!(Width::new(0), None);
    assert_eq!(Width::new(4097), None);
}

/// Widths on labels far apart make the table a tree with missing pages between them; a reopen
/// reads only the pages it has, and finds each width.
#[test]
fn widths_across_the_label_range_survive_a_reopen() {
    let backing = Backing::default();
    let w = |bytes| Width::new(bytes).unwrap();
    let labels = [(2, 8), (1_500, 16), (40_000, 4), (u16::MAX, 2)];
    {
        let mut g = backing.create(1);
        for (label, width) in labels {
            g.declare_width(EdgeLabel::new(label), w(width)).unwrap();
        }
        check(&g);
    }
    let g = backing.open();
    for (label, width) in labels {
        assert_eq!(
            g.width(EdgeLabel::new(label)),
            Some(w(width)),
            "label {label}"
        );
    }
    for label in [0, 3, 1_499, 1_501, 39_999, u16::MAX - 1] {
        assert_eq!(g.width(EdgeLabel::new(label)), None, "label {label}");
    }
    check(&g);
}

/// The edges of the first four nodes, under labels 0 to 2, on both sides.
fn snapshot<L: Layout>(g: &Graph<VecMemory, L>) -> Vec<Vec<Vec<(u32, u32)>>> {
    (0..4.min(g.node_count()))
        .map(|x| {
            (0..3)
                .flat_map(|y| {
                    [Direction::Outgoing, Direction::Incoming].map(|s| edges_on(g, v(x), l(y), s))
                })
                .collect()
        })
        .collect()
}

#[test]
fn reopen_reads_the_same_graph() {
    let backing = Backing::default();
    let before = {
        let mut g = backing.create(4);
        for i in 0..3_000 {
            insert(
                &mut g,
                v(i % 4),
                l(u16::try_from(i % 3).unwrap()),
                v((i * 7) % 4),
            );
        }
        remove(&mut g, v(1), l(1), p(3));
        snapshot(&g)
    };
    let mut g = backing.open();
    assert_eq!(snapshot(&g), before);
    check(&g);
    insert(&mut g, v(2), l(1), v(1));
    check(&g);
}

/// `init` formats empty or foreign memories and reopens a graph; `load` refuses what is not a
/// graph or is another version; `new` formats over a graph; `into_memories` gives them back as
/// they were left.
#[test]
fn init_new_and_load_follow_ic_stable_structures() {
    let backing = Backing::default();
    assert!(matches!(
        TestGraph::try_load(backing.memories()),
        Err(InitError::NotAGraph)
    ));
    let mut g = TestGraph::init(backing.memories());
    for _ in 0..3 {
        g.add_node(&[]).unwrap();
    }
    insert(&mut g, v(0), l(1), v(2));
    let before = snapshot(&g);
    let memories = g.into_memories();
    let reopened = TestGraph::init(memories);
    assert_eq!(snapshot(&reopened), before);
    check(&reopened);
    // Formatting over a graph leaves an empty one.
    let fresh = TestGraph::format(backing.memories());
    assert_eq!(fresh.node_count(), 0);
    check(&fresh);
    // A foreign magic in the nodes memory: init formats, as ic-stable-structures' BTreeMap does.
    let foreign = Backing::default();
    foreign.memories[0].grow(1).unwrap();
    foreign.memories[0].write(0, b"XYZ\x01");
    assert_eq!(TestGraph::init(foreign.memories()).node_count(), 0);
    // Another layout version is refused by both.
    backing.memories[0].write(3, &[2]);
    for result in [
        TestGraph::try_load(backing.memories()),
        TestGraph::try_init(backing.memories()),
    ] {
        assert!(matches!(result, Err(InitError::UnsupportedVersion(2))));
    }
    // A graph's nodes memory without its stores is not a graph.
    let partial = Backing::default();
    drop(TestGraph::format(partial.memories()));
    partial.memories[1].write(0, b"XYZ");
    assert!(matches!(
        TestGraph::try_init(partial.memories()),
        Err(InitError::NotAGraph)
    ));
}

/// ic-stable-structures' memories serve as a graph's, through a memory manager, and a graph
/// reopens from them with `init`.
#[cfg(feature = "ic-stable-structures")]
#[test]
fn ic_stable_structures_memories_hold_a_graph() {
    use crate::graph::memories::MemoryRole;
    use ic_stable_structures::DefaultMemoryImpl;
    use ic_stable_structures::memory_manager::{MemoryId, MemoryManager, VirtualMemory};
    let manager = MemoryManager::init(DefaultMemoryImpl::default());
    let memories = || Memories::from_fn(|role| manager.get(MemoryId::new(role.index())));
    let mut g: Graph<VirtualMemory<DefaultMemoryImpl>> = Graph::init(memories());
    let (a, b) = (g.add_node(&[]).unwrap(), g.add_node(&[]).unwrap());
    let halves = g
        .add_edge(Edge::directed(a, l(1), b).placement(Placement::Append))
        .unwrap();
    drop(g);
    let g: Graph<VirtualMemory<DefaultMemoryImpl>> = Graph::init(memories());
    assert_eq!(g.node_count(), 2);
    assert_eq!(g.counterpart(halves.canonical()), Ok(Some(halves.other())));
    let nodes = manager.get(MemoryId::new(MemoryRole::Nodes.index()));
    assert!(ic_stable_structures::Memory::size(&nodes) > 0);
}

/// A graph keeps the record layout it was formatted with across a reopen and `init`, and is
/// refused as a graph of the other layout or of a layout code no version knows.
#[test]
fn a_graph_keeps_its_record_layout_and_refuses_another() {
    keeps_layout::<Compact, Inline>();
    keeps_layout::<Inline, Compact>();
}

fn keeps_layout<L: Layout, Other: Layout>() {
    let backing = Backing::default();
    let before = {
        let mut g = backing.create_as::<L>(4);
        for i in 0..40 {
            insert(&mut g, v(i % 4), l(u16::try_from(i % 3).unwrap()), v(1));
        }
        snapshot(&g)
    };
    let g = backing.open_as::<L>();
    assert_eq!(snapshot(&g), before);
    check(&g);
    let g = Graph::<VecMemory, L>::init(g.into_memories());
    assert_eq!(snapshot(&g), before);
    let code = L::LAYOUT.code();
    for result in [
        Graph::<VecMemory, Other>::try_load(backing.memories()),
        Graph::<VecMemory, Other>::try_init(backing.memories()),
    ] {
        assert!(matches!(result, Err(InitError::UnsupportedLayout(c)) if c == code));
    }
    backing.memories[0].write(15, &[7]);
    for result in [
        Graph::<VecMemory, L>::try_load(backing.memories()),
        Graph::<VecMemory, L>::try_init(backing.memories()),
    ] {
        assert!(matches!(result, Err(InitError::UnsupportedLayout(7))));
    }
}

/// A graph frozen without a copy and thawed again is the same graph, byte for byte, and can be
/// written again; a frozen copy keeps its bytes while the graph goes on being written.
#[test]
fn freezing_keeps_the_graph() {
    let backing = Backing::default();
    let mut g = backing.create(40);
    g.declare_width(l(1), Width::new(4).unwrap()).unwrap();
    for i in 0..400u32 {
        let edge = Edge::directed(v(i % 7), l(u16::try_from(i % 2).unwrap()), v(i % 40));
        if i % 2 == 1 {
            g.add_edge(edge.value(&i.to_le_bytes())).unwrap();
        } else {
            g.add_edge(edge).unwrap();
        }
    }
    let copy = FrozenGraph::copy_of(&g);
    let before = edges_on(&copy, v(0), l(0), Direction::Outgoing);
    g.add_edge(Edge::directed(v(0), l(0), v(39))).unwrap();
    assert_eq!(edges_on(&copy, v(0), l(0), Direction::Outgoing), before);
    check(&copy);
    drop(copy);

    let bytes = |memories: &Memories<VecMemory>| {
        [&memories.nodes, &memories.pages, &memories.node_labels]
            .into_iter()
            .chain(memories.proxies.as_ref())
            .map(|memory| {
                let mut bytes = vec![0u8; usize::try_from(memory.size() * PAGE_SIZE).unwrap()];
                memory.read(0, &mut bytes);
                bytes
            })
            .collect::<Vec<_>>()
    };
    let memories = g.into_memories();
    let want = bytes(&memories);
    let frozen = FrozenGraph::from(TestGraph::load(memories));
    let shared = frozen.clone();
    check(&shared);
    drop(shared);
    let mut thawed = frozen.thaw();
    let memories = thawed.into_memories();
    assert_eq!(bytes(&memories), want);
    thawed = Graph::load(memories);
    thawed.add_edge(Edge::directed(v(1), l(0), v(2))).unwrap();
    check(&thawed);
}
