//! What the graph's bytes hold: labels past the header's table in pages of their own, and the
//! bits the layout leaves zero for later use, which no record a graph writes has set; and
//! opening checked through, which every graph this library writes passes and which refuses bytes
//! that are not right, never reading out of bounds or trusting them.

use super::*;
use crate::node::columns::Column;
use crate::node::label::NodeLabel;

#[test]
fn labels_past_the_header_take_pages_and_survive_reopening() {
    let mut g = Graph::new();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    let ids = [0_u16, 1983, 1984, 6079, 6080, 40_000, 65_535];
    for (i, &id) in ids.iter().enumerate() {
        let w = u8::try_from(i % 9).unwrap();
        g.declare_width(label(id), Width::new(w).unwrap()).unwrap();
        g.add_edge_with(
            a,
            label(id),
            b,
            &vec![u8::try_from(i).unwrap(); usize::from(w)],
        )
        .unwrap();
    }
    let g = Graph::open(g.into_memory()).unwrap();
    for (i, &id) in ids.iter().enumerate() {
        let w = u8::try_from(i % 9).unwrap();
        assert_eq!(g.width(label(id)), Width::new(w).unwrap());
        let mut out = vec![0; usize::from(w)];
        assert_eq!(g.edge_value_inner(a, label(id), b, &mut out), Ok(true));
        assert!(out.iter().all(|&x| usize::from(x) == i));
        assert!(!g.contains_edge_inner(b, label(id), a));
    }
    assert_eq!(g.width(label(1985)), Width::new(0).unwrap());
    assert_eq!(g.width(label(30_000)), Width::new(0).unwrap());
}

/// A graph whose records take every shape: empty, one head, two heads and a list of heads, with
/// inline buckets, arrays and a hub, node labels inline and spilled, and nodes deleted.
fn busy() -> Graph {
    let mut g = graph();
    let n = 2_000_u32;
    for _ in 0..n {
        g.add_node().unwrap();
    }
    let mut rng = Rng(0x5EED_1234_ABCD_0001);
    // The first 500 nodes take edges of many labels, node 0 a hub's worth.
    for i in 0..20_000_u32 {
        let u = if i % 3 == 0 {
            0
        } else {
            u32::try_from(rng.below(500)).unwrap()
        };
        let v = u32::try_from(rng.below(500)).unwrap();
        let l = u16::try_from(rng.below(if u % 7 == 0 { 12 } else { 3 })).unwrap();
        g.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v))
            .unwrap();
    }
    // A chain: its ends have one head, the nodes between two. The nodes after it have none.
    for v in 1_000..1_500_u32 {
        g.add_edge_with(node(v), label(0), node(v + 1), &[])
            .unwrap();
    }
    for v in 0..n {
        for k in 0..(v % 11) {
            g.add_node_label(node(v), NodeLabel::new(u16::try_from(k * 9).unwrap()))
                .unwrap();
        }
    }
    for v in (5..n).step_by(13) {
        g.remove_node(node(v)).unwrap();
    }
    g
}

#[test]
fn a_record_leaves_its_reserved_bits_zero() {
    let g = busy();
    let mut shapes = [0_u32; 4];
    let mut marks = [0_u32; 3];
    for id in 0..g.node_count_inner() {
        let at = g.store.record_at(id);
        let mut bytes = [0_u8; 32];
        g.store.read_record(at, 0, &mut bytes);
        // Byte 0 holds the shape in bits 0 and 1; bits 2 to 7 are reserved.
        assert_eq!(bytes[0] >> 2, 0, "node {id}");
        // Byte 24 holds the node's mark: 0, 1 or 2; other values are reserved.
        assert!(bytes[24] <= 2, "node {id}");
        shapes[usize::from(bytes[0])] += 1;
        marks[usize::from(bytes[24])] += 1;
    }
    assert!(shapes.iter().all(|&count| count > 0), "{shapes:?}");
    assert!(marks[0] > 0 && marks[2] > 0, "{marks:?}");
}

/// A graph of every shape [`busy`] has, and undirected edges besides, self-loops among
/// them, a column of values, and a node being deleted.
fn rich() -> Graph {
    let mut g = busy();
    let alive = |v: u32| v < 5 || !(v - 5).is_multiple_of(13);
    for v in (0..400_u32).filter(|&v| alive(v)) {
        let w = (v * 7) % 400;
        if alive(w) {
            g.add_undirected_edge_with(node(v), label(7), node(w), &[])
                .unwrap();
        }
    }
    g.add_undirected_edge_with(node(3), label(7), node(3), &[])
        .unwrap();
    let column = Column::new(2);
    g.declare_column(column, 8).unwrap();
    for v in (0..300_u32).step_by(3) {
        if g.node_state(node(v)) != Ok(NodeState::Deleted) {
            g.set_node_value(node(v), column, &u64::from(v).to_le_bytes())
                .unwrap();
        }
    }
    g.begin_delete(node(1_700)).unwrap();
    g
}

/// Where the memory holds `pattern` first.
fn find(memory: &HeapMemory, pattern: &[u8]) -> Option<u64> {
    let size = usize::try_from(memory.size() * 65_536).unwrap();
    let mut bytes = vec![0; size];
    memory.read(0, &mut bytes);
    bytes
        .windows(pattern.len())
        .position(|w| w == pattern)
        .map(|at| u64::try_from(at).unwrap())
}

/// Flips the bits of the byte at `at`.
fn flip(memory: &mut HeapMemory, at: u64) {
    let mut byte = [0];
    memory.read(at, &mut byte);
    memory.write(at, &[!byte[0]]);
}

#[test]
fn every_graph_it_writes_opens_checked() {
    let g = rich();
    let edges = g.edge_count_inner();
    let memory = g.into_memory();
    let g = Graph::open_checked(memory.clone()).unwrap();
    assert_eq!(g.edge_count_inner(), edges);
    assert_eq!(g.node_state(node(1_700)), Ok(NodeState::Deleting));
    let mut g = g;
    g.add_edge_with(node(0), label(1), node(1), &[9; 8])
        .unwrap();
    assert!(Graph::open_checked(g.into_memory()).is_ok());
    assert!(Graph::open_checked(Graph::new().into_memory()).is_ok());
}

/// Opening checked sorts the edges seen from each end alike and compares them, so edges that differ
/// in one part only (the label, the width of the value, or the value) must sort the same way
/// whichever end lists them first.
#[test]
fn edges_alike_but_for_one_part_open_checked() {
    let mut g = graph();
    g.declare_width(label(3), Width::new(8).unwrap()).unwrap();
    let ends = 6_u32;
    for _ in 0..ends {
        g.add_node().unwrap();
    }
    let values: [&[u8]; 2] = [&[2; 8], &[1; 8]];
    for l in [3_u16, 1, 2, 0] {
        for v in (0..ends).rev() {
            for u in 0..ends {
                for value in values {
                    let width = usize::from(g.width(label(l)).bytes());
                    let value = value.get(..width).unwrap_or_default();
                    g.add_edge_with(node(u), label(l), node(v), value).unwrap();
                }
            }
        }
    }
    let edges = g.edge_count_inner();
    let g = Graph::open_checked(g.into_memory()).unwrap();
    assert_eq!(g.edge_count_inner(), edges);
}

#[test]
fn a_graph_built_in_bulk_opens_checked() {
    let mut g = Graph::new();
    g.add_nodes_inner(3_000).unwrap();
    let mut rng = Rng(0x0BAD_5EED_0000_0007);
    let mut batch = Vec::new();
    for _ in 0..40_000 {
        let (u, v) = (rng.below(3_000), rng.below(3_000));
        batch.push((
            u32::try_from(u).unwrap(),
            u16::try_from(rng.below(4)).unwrap(),
            u32::try_from(v).unwrap(),
        ));
    }
    let edges: Vec<crate::edge::Edge<'_>> = batch
        .iter()
        .map(|&(u, l, v)| crate::edge::Edge::new_inner(node(u), label(l), node(v)))
        .collect();
    g.bulk_load(&edges).unwrap();
    assert!(Graph::open_checked(g.into_memory()).is_ok());
}

#[test]
fn an_edge_held_at_one_end_only_is_refused() {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    let value = [0xA5, 0x17, 0x5A, 0x71, 0x0F, 0xF0, 0x3C, 0xC3];
    g.add_edge_with(a, label(1), b, &value).unwrap();
    let mut memory = g.into_memory();
    assert!(Graph::open_checked(memory.clone()).is_ok());
    let at = find(&memory, &value).unwrap();
    flip(&mut memory, at + 7);
    assert!(Graph::open(memory.clone()).is_ok());
    assert_eq!(Graph::open_checked(memory).err(), Some(OpenError::Damaged));
}

#[test]
fn a_deleted_node_with_edges_is_refused() {
    let mut g = Graph::new();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    g.add_edge_inner(a, label(1), b).unwrap();
    let at = g.store.record_at(1);
    let mut memory = g.into_memory();
    // Byte 24 of a record is its node's mark: 2 is deleted.
    memory.write(at + 24, &[2]);
    assert_eq!(Graph::open_checked(memory).err(), Some(OpenError::Damaged));
}

#[test]
fn a_header_that_miscounts_the_edges_is_refused() {
    let mut g = Graph::new();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    g.add_edge_inner(a, label(1), b).unwrap();
    let mut memory = g.into_memory();
    let mut field = [0; 8];
    // The header's count of directed edges, field 78.
    memory.read(8 + 8 * 78, &mut field);
    assert_eq!(u64::from_le_bytes(field), 1);
    memory.write(8 + 8 * 78, &2_u64.to_le_bytes());
    assert!(Graph::open_checked(memory).is_err());
}

#[test]
fn a_header_whose_counts_cannot_hold_is_refused() {
    // Header fields 79 to 83: undirected ends and self-loops, the mark that the counts hold, and
    // the nodes deleting and deleted.
    let at = |field: u64| 8 + 8 * field;
    let opened = |changes: &[(u64, u64)]| {
        let mut g = Graph::new();
        let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
        g.add_edge_inner(a, label(1), b).unwrap();
        let mut memory = g.into_memory();
        for &(field, value) in changes {
            memory.write(at(field), &value.to_le_bytes());
        }
        Graph::open_checked(memory)
    };
    assert!(opened(&[]).is_ok());
    // More nodes deleting and deleted than there are, and more self-loops than ends.
    assert!(opened(&[(82, 1), (83, 2)]).is_err());
    assert!(opened(&[(83, u64::MAX), (82, 2)]).is_err());
    assert!(opened(&[(80, 1)]).is_err());
    // Counts marked as not holding are not read: the graph counts again.
    let g = opened(&[(81, 1), (83, 5), (80, 1)]).unwrap();
    assert_eq!(g.edge_count_inner(), 1);
}

#[test]
fn flipped_bytes_are_refused_or_open_a_right_graph() {
    let memory = rich().into_memory();
    let size = memory.size() * 65_536;
    let mut rng = Rng(0xF11B_0000_0000_0001);
    let (mut opened, mut refused) = (0_u32, 0_u32);
    for _ in 0..300 {
        let mut copy = memory.clone();
        let at = rng.below(size);
        flip(&mut copy, at);
        match Graph::open_checked(copy) {
            Ok(g) => {
                opened += 1;
                // What opens is a graph: every node's neighbours read back without fault.
                for v in 0..g.node_count_inner() {
                    let v = node(u32::try_from(v).unwrap());
                    for l in 0..12 {
                        let _ = g.degree_inner(v, label(l), Direction::Outgoing);
                    }
                }
                let _ = g.edge_count_inner();
            }
            Err(_) => refused += 1,
        }
    }
    assert!(
        refused > 50 && opened > 0,
        "{refused} refused, {opened} opened"
    );
}

/// A head that ranks past a full leaf of a node's tree goes into the next leaf when that has room,
/// not into a leaf of its own, which would take a page.
#[test]
fn heads_past_a_full_leaf_fill_the_next_one() {
    let mut g = Graph::new();
    let a = g.add_node().unwrap();
    let b = g.add_node().unwrap();
    // Even labels, in order: a full first leaf and a second with room.
    for l in (0..428).step_by(2) {
        g.add_edge_with(a, label(l), b, &[]).unwrap();
    }
    let pages = g.store.pages_minted();
    // Past the first leaf's last head and before the second's first.
    g.add_edge_with(a, label(327), b, &[]).unwrap();
    assert_eq!(g.store.pages_minted(), pages);
}

/// Buckets whose nodes have ids on both sides of 65,536: held in two bytes each below it, and
/// rewritten in four once one reaches it.
mod widths {
    use super::*;
    use crate::edge::Edge;
    use crate::node::Progress;

    /// The first id that two bytes do not hold.
    const EDGE: u32 = 65_536;
    const NODES: u32 = 70_000;
    /// The nodes whose edges the tests lay: one id on each side.
    const HUBS: [u32; 2] = [3, EDGE + 9];

    fn wide_graph() -> Graph {
        let mut g = graph();
        g.add_nodes_inner(NODES).unwrap();
        g
    }

    fn add(g: &mut Graph, model: &mut Model, (u, l, v): (u32, u16, u32)) {
        g.add_edge_with(node(u), label(l), node(v), &value_of(l, u, v))
            .unwrap();
        *model.entry((u, l, v)).or_default() += 1;
    }

    fn remove(g: &mut Graph, model: &mut Model, (u, l, v): (u32, u16, u32)) {
        assert!(g.remove_edge_inner(node(u), label(l), node(v)));
        let left = model.get_mut(&(u, l, v)).unwrap();
        *left -= 1;
        if *left == 0 {
            model.remove(&(u, l, v));
        }
    }

    /// Every read of the buckets at `nodes` finds what the model holds.
    fn check_at(g: &Graph, model: &Model, nodes: &[u32]) {
        let (outs, ins) = ends(model);
        for (direction, m) in [(Direction::Outgoing, &outs), (Direction::Incoming, &ins)] {
            for (&u, &next) in nodes.iter().zip(nodes.iter().cycle().skip(1)) {
                for l in 0..3 {
                    let mut want = m.get(&(u, l)).cloned().unwrap_or_default();
                    want.sort_unstable();
                    adjacency::check_bucket(g, (u, l, direction), &want);
                }
                adjacency::check_labels(g, m, u, direction);
                adjacency::check_common(g, m, (u, next), direction);
            }
        }
    }

    /// The graph's memory passes the full check, and opened again it holds the same.
    fn reopened(g: Graph, model: &Model, nodes: &[u32]) -> Graph {
        let g = Graph::open_checked(g.into_memory()).unwrap();
        check_at(&g, model, nodes);
        g
    }

    /// Counts of edges about where a bucket changes shape: in its head, in an array and in leaves,
    /// with targets of two bytes and of four.
    const COUNTS: [u32; 24] = [
        0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 16, 17, 100, 255, 257, 511, 512, 513, 1023, 1024, 1025,
        2016, 2017, 4500,
    ];

    /// The first target past two bytes, added to a bucket of each count, is found with the rest;
    /// taken away again, and then the rest of them, it leaves what the model holds.
    #[test]
    fn one_target_past_two_bytes_widens_a_bucket() {
        for l in 0..3 {
            for count in COUNTS {
                let mut g = wide_graph();
                let mut model = Model::new();
                for (hub, step) in HUBS.into_iter().zip([1, 40_503]) {
                    for i in 0..count {
                        let v = EDGE - 1 - (i * step) % count * (EDGE / count.max(1)).min(13);
                        add(&mut g, &mut model, (hub, l, v));
                    }
                }
                check_at(&g, &model, &HUBS);
                for v in [EDGE, EDGE - 1, NODES - 1] {
                    for hub in HUBS {
                        add(&mut g, &mut model, (hub, l, v));
                    }
                    check_at(&g, &model, &HUBS);
                }
                g = reopened(g, &model, &HUBS);
                for v in [NODES - 1, EDGE] {
                    for hub in HUBS {
                        remove(&mut g, &mut model, (hub, l, v));
                    }
                }
                check_at(&g, &model, &HUBS);
                while let Some((&edge, _)) = model.iter().nth(model.len() / 2) {
                    remove(&mut g, &mut model, edge);
                    if model.len() % 997 == 5 {
                        check_at(&g, &model, &HUBS);
                    }
                }
                check_at(&g, &model, &HUBS);
                assert_eq!(g.walked_count(), 0);
            }
        }
    }

    /// A batch and a load lay edges on both sides of 65,536 as adding them one by one does, whatever
    /// the bucket held before.
    #[test]
    fn loads_and_batches_cross_two_bytes() {
        let mut rng = Rng(17);
        for l in 0..3 {
            for count in COUNTS {
                for low in [0, count / 2, count.saturating_sub(1), count] {
                    let mut model = Model::new();
                    let mut picked = Vec::new();
                    for i in 0..count {
                        let v = if i < low {
                            EDGE - 1 - u32::try_from(rng.below(3000)).unwrap()
                        } else {
                            EDGE + u32::try_from(rng.below(3000)).unwrap()
                        };
                        let hub = HUBS[usize::try_from(i % 2).unwrap()];
                        picked.push((hub, v, value_of(l, hub, v)));
                        *model.entry((hub, l, v)).or_default() += 1;
                    }
                    let edges: Vec<Edge<'_>> = picked
                        .iter()
                        .map(|(u, v, value)| Edge::with_inner(node(*u), label(l), node(*v), value))
                        .collect();
                    let mut loaded = wide_graph();
                    loaded.bulk_load(&edges).unwrap();
                    reopened(loaded, &model, &HUBS);
                    let mut batched = wide_graph();
                    let (first, rest) = edges.split_at(edges.len() / 3);
                    batched.add_edges(first).unwrap();
                    batched.add_edges(rest).unwrap();
                    reopened(batched, &model, &HUBS);
                }
            }
        }
    }

    /// Edges added and removed at random, their targets about 65,536 and few enough that many are
    /// parallel, in buckets that grow and shrink through every shape.
    #[test]
    fn buckets_grow_and_shrink_across_two_bytes() {
        for (seed, spread) in [(5, 40), (6, 700), (7, 6000)] {
            let mut g = wide_graph();
            let mut model = Model::new();
            let mut rng = Rng(seed);
            for step in 0..60_000_u32 {
                let grows = step / 12_000 % 2 == 0;
                let mostly = rng.below(4) > 0;
                if grows == mostly || model.is_empty() {
                    let u = HUBS[usize::try_from(rng.below(2)).unwrap()];
                    let l = u16::try_from(rng.below(3)).unwrap();
                    let v = EDGE - spread * 2 / 3
                        + u32::try_from(rng.below(u64::from(spread))).unwrap();
                    add(&mut g, &mut model, (u, l, v));
                } else {
                    let at = u32::try_from(rng.below(u64::from(spread))).unwrap();
                    let from = (
                        HUBS[usize::try_from(rng.below(2)).unwrap()],
                        u16::try_from(rng.below(3)).unwrap(),
                        EDGE - spread * 2 / 3 + at,
                    );
                    let edge = model
                        .range(from..)
                        .next()
                        .or_else(|| model.iter().next())
                        .map(|(&e, _)| e)
                        .unwrap();
                    remove(&mut g, &mut model, edge);
                }
                if step % 4000 == 3999 {
                    check_at(&g, &model, &[HUBS[0], HUBS[1], EDGE - 1, EDGE, EDGE + 1]);
                }
            }
            reopened(g, &model, &HUBS);
        }
    }

    /// Deleting a node takes its edges from buckets of either width.
    #[test]
    fn deleting_a_node_reaches_buckets_of_both_widths() {
        let mut g = wide_graph();
        let mut model = Model::new();
        for l in 0..3 {
            for i in 0..2500 {
                add(&mut g, &mut model, (HUBS[0], l, EDGE - 1250 + i));
                add(&mut g, &mut model, (EDGE - 1250 + i, l, HUBS[1]));
            }
        }
        check_at(&g, &model, &[HUBS[0], HUBS[1], EDGE - 1, EDGE]);
        for hub in HUBS {
            g.begin_delete(node(hub)).unwrap();
            while !matches!(g.delete_step(node(hub), 700).unwrap(), Progress::Done) {}
            model.retain(|&(u, _, v), _| u != hub && v != hub);
            check_at(&g, &model, &[EDGE - 1, EDGE, EDGE + 7]);
        }
        assert_eq!(g.walked_count(), 0);
        reopened(g, &model, &[EDGE - 1, EDGE]);
    }
}
