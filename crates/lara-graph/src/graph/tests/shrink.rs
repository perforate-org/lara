//! Removals give memory back: a bucket they leave far from full moves to a smaller place, and
//! the extent it leaves is taken again.

use super::*;
use crate::node::Progress;
use crate::store::memory::Memory;

/// A graph as [`graph`] makes, to watch its memory's size.
fn watched() -> Graph {
    let mut g = Graph::new();
    g.declare_width(label(1), Width::new(8).unwrap()).unwrap();
    g
}

/// Fills one node's bucket after another with `fan` edges and removes them again with `remove`,
/// returning the memory's size, in pages, after the first round and after the last.
fn rounds(fan: u32, remove: impl Fn(&mut Graph, NodeId, NodeId)) -> (u64, u64) {
    const ROUNDS: u32 = 256;
    let mut g = watched();
    for _ in 0..ROUNDS + fan {
        g.add_node().unwrap();
    }
    let mut first = 0;
    for r in 0..ROUNDS {
        for t in 0..fan {
            g.add_edge_inner(node(r), label(1), node(ROUNDS + t))
                .unwrap();
        }
        for t in 0..fan {
            remove(&mut g, node(r), node(ROUNDS + t));
        }
        assert_eq!(g.degree_inner(node(r), label(1), Direction::Outgoing), 0);
        if r == 0 {
            first = g.memory().size();
        }
    }
    (first, g.memory().size())
}

#[test]
fn removed_edges_give_their_arrays_back() {
    let (first, last) = rounds(100, |g, u, v| assert!(g.remove_edge_inner(u, label(1), v)));
    assert_eq!(first, last);
}

#[test]
fn removing_all_between_gives_arrays_back() {
    let (first, last) = rounds(100, |g, u, v| {
        assert_eq!(g.remove_edges_between_inner(u, label(1), v), 1);
    });
    assert_eq!(first, last);
}

#[test]
fn deleting_a_node_gives_arrays_back_at_both_ends() {
    const ROUNDS: u32 = 256;
    let mut g = watched();
    // Every node up front: the records' pages are not what the test watches.
    let base = g.add_nodes_inner(2 * ROUNDS).unwrap().id();
    let mut first = 0;
    for r in 0..ROUNDS {
        let (doomed, kept) = (NodeId::new(base + 2 * r), NodeId::new(base + 2 * r + 1));
        for _ in 0..100 {
            g.add_edge_inner(doomed, label(1), kept).unwrap();
        }
        g.begin_delete(doomed).unwrap();
        while g.delete_step(doomed, 16).unwrap() != Progress::Done {}
        assert_eq!(g.degree_inner(kept, label(1), Direction::Incoming), 0);
        if r == 0 {
            first = g.memory().size();
        }
    }
    assert_eq!(first, g.memory().size());
}

/// Fills a hub at one node and empties it with `remove`, then does the same at another,
/// returning the memory's size, in pages, after each fill.
fn hub_turns(remove: impl Fn(&mut Graph, NodeId, NodeId)) -> (u64, u64) {
    const FAN: u32 = 4000;
    let mut g = watched();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    let targets: Vec<NodeId> = (0..FAN).map(|_| g.add_node().unwrap()).collect();
    let mut sizes = [0; 2];
    for (turn, source) in [a, b].into_iter().enumerate() {
        for &t in &targets {
            g.add_edge_inner(source, label(1), t).unwrap();
        }
        if let Some(size) = sizes.get_mut(turn) {
            *size = g.memory().size();
        }
        for &t in &targets {
            remove(&mut g, source, t);
        }
        assert_eq!(g.degree_inner(source, label(1), Direction::Outgoing), 0);
    }
    (sizes[0], sizes[1])
}

#[test]
fn emptied_hub_leaves_are_taken_again() {
    let (first, second) = hub_turns(|g, u, v| assert!(g.remove_edge_inner(u, label(1), v)));
    // The second hub takes the leaves the first gave back: memory does not grow.
    assert!(second <= first, "{first} then {second}");
}

#[test]
fn emptied_hub_leaves_are_taken_again_in_reverse() {
    let (first, second) = hub_turns(|g, u, v| {
        assert_eq!(g.remove_edges_between_inner(u, label(1), v), 1);
    });
    assert!(second <= first, "{first} then {second}");
}

#[test]
fn emptied_hubs_move_back_and_give_their_pages() {
    let (first, last) = rounds(300, |g, u, v| assert!(g.remove_edge_inner(u, label(1), v)));
    assert_eq!(first, last);
}

#[test]
fn hubs_emptied_between_move_back_and_give_their_pages() {
    let (first, last) = rounds(300, |g, u, v| {
        assert_eq!(g.remove_edges_between_inner(u, label(1), v), 1);
    });
    assert_eq!(first, last);
}

/// Fills one node's bucket after another with `fan` edges, enough for a hub over directories,
/// and removes them again with `remove`, returning the memory's size, in pages, after the
/// second round and after the last.
fn tall_rounds(fan: u32, remove: impl Fn(&mut Graph, NodeId, NodeId)) -> (u64, u64) {
    const ROUNDS: u32 = 64;
    let mut g = watched();
    let targets: Vec<NodeId> = (0..fan).map(|_| g.add_node().unwrap()).collect();
    let sources: Vec<NodeId> = (0..ROUNDS).map(|_| g.add_node().unwrap()).collect();
    let mut second = 0;
    for (r, &source) in sources.iter().enumerate() {
        for &t in &targets {
            g.add_edge_inner(source, label(1), t).unwrap();
        }
        for &t in &targets {
            remove(&mut g, source, t);
        }
        assert_eq!(g.degree_inner(source, label(1), Direction::Outgoing), 0);
        if r == 1 {
            second = g.memory().size();
        }
    }
    (second, g.memory().size())
}

#[test]
fn emptied_hubs_over_directories_give_their_pages() {
    // With directories of 16 leaves in tests, 8000 edges make a hub over directories.
    let (second, last) = tall_rounds(8000, |g, u, v| assert!(g.remove_edge_inner(u, label(1), v)));
    assert_eq!(second, last);
}

#[test]
fn hubs_over_directories_emptied_in_reverse_give_their_pages() {
    let (second, last) = tall_rounds(8000, |g, u, v| {
        assert_eq!(g.remove_edges_between_inner(u, label(1), v), 1);
    });
    assert_eq!(second, last);
}

/// A node whose edges of one label after another come and go keeps no bucket for the labels
/// it no longer has: its record never grows a list.
#[test]
fn emptied_buckets_leave_the_record() {
    let mut g = watched();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    let (c, d) = (g.add_node().unwrap(), g.add_node().unwrap());
    g.add_edge_inner(a, label(5000), b).unwrap();
    let cycle = |g: &mut Graph, (a, b): (NodeId, NodeId)| {
        for l in 2..2000 {
            g.add_edge_inner(a, label(l), b).unwrap();
            assert!(g.remove_edge_inner(a, label(l), b));
        }
    };
    // The label table grows with the labels the first round uses.
    cycle(&mut g, (c, d));
    let before = g.memory().size();
    cycle(&mut g, (a, b));
    g.add_undirected_edge_inner(a, label(2), b).unwrap();
    assert!(g.remove_undirected_edge_inner(a, label(2), b));
    assert_eq!(g.memory().size(), before);
    assert!(g.contains_edge_inner(a, label(5000), b));
    assert!(g.remove_edge_inner(a, label(5000), b));
    g.add_edge_inner(b, label(3), a).unwrap();
    assert!(g.contains_edge_inner(b, label(3), a));
    assert!(!g.contains_edge_inner(a, label(5000), b));
}

/// A node whose list of heads holds a valued bucket keeps no head for the labels whose edges
/// came and went: its list never grows.
#[test]
fn emptied_buckets_leave_the_list() {
    let mut g = watched();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    let (c, d) = (g.add_node().unwrap(), g.add_node().unwrap());
    for (s, t) in [(a, b), (c, d)] {
        g.add_edge_with(s, label(1), t, &[1; 8]).unwrap();
        g.add_edge_inner(s, label(5000), t).unwrap();
    }
    let cycle = |g: &mut Graph, (a, b): (NodeId, NodeId)| {
        for l in 2..2000 {
            g.add_edge_inner(a, label(l), b).unwrap();
            assert!(g.remove_edge_inner(a, label(l), b));
        }
    };
    // The label table grows with the labels the first round uses.
    cycle(&mut g, (c, d));
    let before = g.memory().size();
    cycle(&mut g, (a, b));
    assert_eq!(g.memory().size(), before);
    assert!(g.contains_edge_inner(a, label(1), b));
    assert!(g.contains_edge_inner(a, label(5000), b));
    assert_eq!(g.degree_inner(a, label(1999), Direction::Outgoing), 0);
}

/// Nodes with one valued bucket, whose edge a second bucket moves out of the record and a third
/// puts in a list, go back to their records and give their lists back once both empty: the
/// extents are taken again.
#[test]
fn lists_of_one_go_back_to_the_record() {
    const PAIRS: u32 = 2000;
    let mut g = watched();
    for _ in 0..2 * PAIRS {
        g.add_node().unwrap();
    }
    for i in 0..PAIRS {
        g.add_edge_with(
            node(2 * i),
            label(1),
            node(2 * i + 1),
            &i.to_le_bytes().repeat(2),
        )
        .unwrap();
    }
    let cycle = |g: &mut Graph, labels: core::ops::Range<u16>| {
        for i in 0..PAIRS {
            let (a, b) = (node(2 * i), node(2 * i + 1));
            for l in labels.clone() {
                g.add_edge_inner(a, label(l), b).unwrap();
            }
            for l in labels.clone() {
                assert!(g.remove_edge_inner(a, label(l), b));
            }
        }
    };
    cycle(&mut g, 2..3);
    let before = g.memory().size();
    cycle(&mut g, 2..4);
    assert_eq!(g.memory().size(), before);
    for i in 0..PAIRS {
        let mut value = [0; 8];
        assert!(
            g.edge_value_inner(node(2 * i), label(1), node(2 * i + 1), &mut value)
                .unwrap()
        );
        assert_eq!(value.get(..4), Some(&i.to_le_bytes()[..]));
    }
}

/// A node whose heads are in a tree keeps no head for the labels whose edges came and went: once
/// its full leaves split, they never split again, whether the head left a leaf's front or its
/// middle.
#[test]
fn emptied_buckets_leave_the_tree() {
    let mut g = watched();
    let (a, b) = (g.add_node().unwrap(), g.add_node().unwrap());
    let (c, d) = (g.add_node().unwrap(), g.add_node().unwrap());
    // The label table grows with the labels the rounds use.
    for l in 2..3800 {
        g.add_edge_inner(c, label(l), d).unwrap();
        assert!(g.remove_edge_inner(c, label(l), d));
    }
    for l in (3000..3800).step_by(2) {
        g.add_edge_inner(a, label(l), b).unwrap();
    }
    // The full leaves split.
    for l in (3001..3800).step_by(2) {
        g.add_edge_inner(a, label(l), b).unwrap();
        assert!(g.remove_edge_inner(a, label(l), b));
    }
    let before = g.memory().size();
    for round in 0..4 {
        for l in 2 + 700 * round..2 + 700 * (round + 1) {
            g.add_edge_inner(a, label(l), b).unwrap();
            assert!(g.remove_edge_inner(a, label(l), b));
        }
        for l in (3000..3800).step_by(6) {
            assert!(g.remove_edge_inner(a, label(l), b));
            g.add_edge_inner(a, label(l), b).unwrap();
        }
    }
    assert_eq!(g.memory().size(), before);
    for l in 2..3800 {
        assert_eq!(
            g.contains_edge_inner(a, label(l), b),
            l >= 3000 && l % 2 == 0
        );
    }
}

/// Nodes whose trees gain a leaf for one head, past their full last leaves, give the leaves'
/// pages back once the heads leave: each is taken again by the next.
#[test]
fn leaves_of_one_give_their_pages_back() {
    const PAIRS: u32 = 100;
    let mut g = watched();
    for _ in 0..2 * (PAIRS + 1) {
        g.add_node().unwrap();
    }
    // Two full leaves each.
    for i in 0..=PAIRS {
        for l in 2..330 {
            g.add_edge_inner(node(2 * i), label(l), node(2 * i + 1))
                .unwrap();
        }
    }
    // The label table grows, and a page is set free, before the rounds.
    let (c, d) = (node(2 * PAIRS), node(2 * PAIRS + 1));
    g.add_edge_inner(c, label(400), d).unwrap();
    assert!(g.remove_edge_inner(c, label(400), d));
    let before = g.memory().size();
    for i in 0..PAIRS {
        let (a, b) = (node(2 * i), node(2 * i + 1));
        g.add_edge_inner(a, label(400), b).unwrap();
        assert!(g.remove_edge_inner(a, label(400), b));
        assert!(g.contains_edge_inner(a, label(329), b));
        assert!(!g.contains_edge_inner(a, label(400), b));
    }
    assert_eq!(g.memory().size(), before);
}

/// Nodes whose trees shrink to one leaf of half a list name it as a list again and give the
/// directory back: other nodes' lists grow into trees on the pages they gave.
#[test]
fn small_trees_go_back_to_lists() {
    const PAIRS: u32 = 100;
    let mut g = watched();
    for _ in 0..4 * PAIRS {
        g.add_node().unwrap();
    }
    let pair = |i: u32| (node(2 * i), node(2 * i + 1));
    // Trees of two leaves, and full lists.
    for i in 0..PAIRS {
        let ((a, b), (c, d)) = (pair(i), pair(PAIRS + i));
        for l in 2..168 {
            g.add_edge_inner(a, label(l), b).unwrap();
            if l < 166 {
                g.add_edge_inner(c, label(l), d).unwrap();
            }
        }
    }
    for i in 0..PAIRS {
        let (a, b) = pair(i);
        for l in (84..168).rev() {
            assert!(g.remove_edge_inner(a, label(l), b));
        }
    }
    let before = g.memory().size();
    // The lists the trees became took some of the pages, from the classes below a page.
    let grown = PAIRS - PAIRS / 10;
    for i in 0..grown {
        let (c, d) = pair(PAIRS + i);
        g.add_edge_inner(c, label(167), d).unwrap();
        g.add_edge_inner(c, label(166), d).unwrap();
    }
    assert_eq!(g.memory().size(), before);
    for i in 0..PAIRS {
        let ((a, b), (c, d)) = (pair(i), pair(PAIRS + i));
        for l in 2..168 {
            assert_eq!(g.contains_edge_inner(a, label(l), b), l < 84);
            assert_eq!(g.contains_edge_inner(c, label(l), d), l < 166 || i < grown);
        }
    }
}

/// Nodes whose lists empty down to a quarter move them to smaller extents: what they give is taken
/// again by other nodes' lists as they grow.
#[test]
fn shrinking_lists_move_to_smaller_extents() {
    const PAIRS: u32 = 200;
    let mut g = watched();
    for _ in 0..4 * PAIRS {
        g.add_node().unwrap();
    }
    let pair = |i: u32| (node(2 * i), node(2 * i + 1));
    for i in 0..PAIRS {
        let ((a, b), (c, d)) = (pair(i), pair(PAIRS + i));
        for l in 2..166 {
            g.add_edge_inner(a, label(l), b).unwrap();
        }
        for l in 2..12 {
            g.add_edge_inner(c, label(l), d).unwrap();
        }
    }
    for i in 0..PAIRS {
        let (a, b) = pair(i);
        for l in 12..166 {
            assert!(g.remove_edge_inner(a, label(l), b));
        }
    }
    let before = g.memory().size();
    // Lists of as many heads as the shrunk ones had take their extents again. The extents freed
    // leave no page free, so the store may grow by the pages it keeps spare, a unit of memory;
    // without the extents taken again, the lists would take five.
    for i in 0..PAIRS {
        let (c, d) = pair(PAIRS + i);
        for l in 12..166 {
            g.add_edge_inner(c, label(l), d).unwrap();
        }
    }
    assert!(g.memory().size() <= before + 1);
    for i in 0..PAIRS {
        let ((a, b), (c, d)) = (pair(i), pair(PAIRS + i));
        for l in 2..166 {
            assert_eq!(g.contains_edge_inner(a, label(l), b), l < 12);
            assert!(g.contains_edge_inner(c, label(l), d));
        }
    }
}

/// The bytes that the head of `node`'s edges out of `kind` takes in the node's packed list.
fn entry_size(g: &Graph, node: NodeId, kind: u16) -> u8 {
    let bucket = g
        .bucket(node, Key::new(label(kind), Direction::Outgoing))
        .unwrap();
    let (_, size, _) = bucket.place_of_packed().unwrap();
    size
}

/// A bucket in a list leaves its head once it needs more bytes there than an array's head takes, and
/// an edge added and removed again leaves its entry as it was, so that the list stays where it is.
#[test]
fn heads_in_a_list_stay_as_small_as_an_arrays() {
    const ARRAYS: u8 = 11;
    const FAR: u32 = 70_000;
    let mut g = Graph::new();
    g.add_nodes_inner(FAR + 100).unwrap();
    // Targets of two bytes each, then of four.
    for (at, first) in [(0, 10), (1, FAR)] {
        for kind in 0..3 {
            g.add_edge_inner(node(at), label(kind), node(first))
                .unwrap();
        }
        for more in 1..12 {
            let other = node(first + more);
            g.add_edge_inner(node(at), label(1), other).unwrap();
            let size = entry_size(&g, node(at), 1);
            assert!(size <= ARRAYS, "{size} bytes for {more} edges and one");
            assert!(g.remove_edge_inner(node(at), label(1), other));
            assert_eq!(entry_size(&g, node(at), 1), size, "{more} edges and one");
            g.add_edge_inner(node(at), label(1), other).unwrap();
            assert_eq!(
                g.degree_inner(node(at), label(1), Direction::Outgoing),
                more + 1
            );
        }
    }
}

/// Nodes whose trees' leaves empty to a quarter merge them with their neighbours and give the
/// pages back, until a tree folds into a list: other nodes' trees grow on the pages.
#[test]
fn sparse_leaves_merge() {
    const PAIRS: u32 = 100;
    let mut g = watched();
    for _ in 0..4 * PAIRS {
        g.add_node().unwrap();
    }
    let pair = |i: u32| (node(2 * i), node(2 * i + 1));
    // Four full leaves each, and full lists.
    for i in 0..PAIRS {
        let ((a, b), (c, d)) = (pair(i), pair(PAIRS + i));
        for l in 2..658 {
            g.add_edge_inner(a, label(l), b).unwrap();
        }
        for l in 2..166 {
            g.add_edge_inner(c, label(l), d).unwrap();
        }
    }
    // Every leaf keeps a sixth.
    for i in 0..PAIRS {
        let (a, b) = pair(i);
        for l in 2..658 {
            if l % 6 != 0 {
                assert!(g.remove_edge_inner(a, label(l), b));
            }
        }
    }
    let before = g.memory().size();
    // The lists the trees became took some of the pages, from the classes below a page.
    let grown = PAIRS / 2;
    for i in 0..grown {
        let (c, d) = pair(PAIRS + i);
        for l in 166..300 {
            g.add_edge_inner(c, label(l), d).unwrap();
        }
    }
    assert_eq!(g.memory().size(), before);
    for i in 0..PAIRS {
        let ((a, b), (c, d)) = (pair(i), pair(PAIRS + i));
        for l in 2..658 {
            assert_eq!(g.contains_edge_inner(a, label(l), b), l % 6 == 0);
            assert_eq!(
                g.contains_edge_inner(c, label(l), d),
                l < 166 || (l < 300 && i < grown)
            );
        }
    }
}

/// A hub grows past the four leaves its nook lists, moves its directory to a page of its own,
/// and shrinks back to one leaf, reading back right at every step, for each value width.
#[test]
fn a_small_hub_moves_its_directory_out_and_back() {
    for width in [0_u8, 8, 16] {
        let mut g = Graph::new();
        g.declare_width(label(2), Width::new(width).unwrap())
            .unwrap();
        let hub = g.add_node().unwrap();
        // A leaf holds at most 4032 / (2 + width) edges: 6000 make three leaves or more.
        let fan = 6000_u32;
        let targets: Vec<NodeId> = (0..fan).map(|_| g.add_node().unwrap()).collect();
        let value = vec![7; usize::from(width)];
        let mut want = Vec::new();
        let mut out = Vec::new();
        for (i, &t) in targets.iter().enumerate() {
            g.add_edge_with(hub, label(2), t, &value).unwrap();
            want.push(t);
            if i % 97 == 0 {
                g.sorted_neighbors_inner(hub, label(2), Direction::Outgoing, &mut out);
                assert_eq!(out, want);
            }
        }
        for (i, &t) in targets.iter().enumerate().rev() {
            assert!(g.remove_edge_inner(hub, label(2), t));
            want.pop();
            if i % 89 == 0 {
                g.sorted_neighbors_inner(hub, label(2), Direction::Outgoing, &mut out);
                assert_eq!(out, want);
            }
        }
        assert_eq!(g.degree_inner(hub, label(2), Direction::Outgoing), 0);
    }
}

/// Deletes one node after another of `kinds` labels, returning the memory's size, in pages, after
/// the first and after the last.
fn deleted_of_labels(kinds: u16) -> (u64, u64) {
    const ROUNDS: u32 = 200;
    let mut g = watched();
    let base = g.add_nodes_inner(ROUNDS + 1).unwrap().id();
    let far = node(base + ROUNDS);
    let mut first = 0;
    for r in 0..ROUNDS {
        let doomed = node(base + r);
        for id in 1..=kinds {
            g.add_edge_inner(doomed, label(id), far).unwrap();
        }
        g.begin_delete(doomed).unwrap();
        while g.delete_step(doomed, 16).unwrap() != Progress::Done {}
        if r == 0 {
            first = g.memory().size();
        }
    }
    (first, g.memory().size())
}

#[test]
fn deleted_nodes_give_their_lists_of_heads_back() {
    for kinds in [3, 20, 56, 300] {
        let (first, last) = deleted_of_labels(kinds);
        assert_eq!(first, last, "{kinds}");
    }
}

/// Fills a hub with parallel edges and removes them at once with `remove`, for one node after
/// another, returning the memory's size, in pages, after the first round and after the last.
fn parallel_rounds(
    add: impl Fn(&mut Graph, NodeId),
    remove: impl Fn(&mut Graph, NodeId) -> u32,
) -> (u64, u64) {
    const ROUNDS: u32 = 24;
    const FAN: u32 = 3_000;
    let mut g = watched();
    let base = g.add_nodes_inner(ROUNDS + 1).unwrap().id();
    let mut first = 0;
    for r in 0..ROUNDS {
        for _ in 0..FAN {
            add(&mut g, node(base + r));
        }
        assert_eq!(remove(&mut g, node(base + r)), FAN);
        assert_eq!(g.edge_degrees::<Label>(node(base + r)).len(), 0);
        if r == 0 {
            first = g.memory().size();
        }
    }
    (first, g.memory().size())
}

#[test]
fn hubs_of_parallel_edges_removed_at_once_give_their_pages() {
    let next = |u: NodeId| node(u.id() + 1);
    let directed = parallel_rounds(
        |g, u| g.add_edge_inner(u, label(1), next(u)).unwrap(),
        |g, u| g.remove_edges_between_inner(u, label(1), next(u)),
    );
    let undirected = parallel_rounds(
        |g, u| g.add_undirected_edge_inner(u, label(1), next(u)).unwrap(),
        |g, u| g.remove_undirected_edges_between_inner(u, label(1), next(u)),
    );
    let looped = parallel_rounds(
        |g, u| g.add_edge_inner(u, label(1), u).unwrap(),
        |g, u| g.remove_edges_between_inner(u, label(1), u),
    );
    let looped_beside = parallel_rounds(
        |g, u| g.add_undirected_edge_inner(u, label(1), u).unwrap(),
        |g, u| g.remove_undirected_edges_between_inner(u, label(1), u),
    );
    for (first, last) in [directed, undirected, looped, looped_beside] {
        assert_eq!(first, last);
    }
}
