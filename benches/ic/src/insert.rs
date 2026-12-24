//! Growing a graph: nodes one at a time or in a batch, a hub's edges one at a time, batched or
//! bulk loaded, and small buckets changing form.

use crate::{LABEL, Rng, directed, graph, node, nodes};
use canbench_rs::{BenchResult, bench, bench_fn};
use core::hint::black_box;
use lara_graph::low_level::Edge;
use lara_graph::low_level::LowLevelMut;
use lara_graph::memory::Memory;
use lara_graph::{EdgeLabel, Graph, NodeId};

/// 1024 nodes added one at a time.
#[bench(raw)]
fn add_nodes_1024_loop() -> BenchResult {
    let mut g = graph();
    bench_fn(|| {
        for _ in 0..1024 {
            black_box(node(&mut g));
        }
    })
}

/// The same 1024 nodes through one `add_nodes`.
#[bench(raw)]
fn add_nodes_1024_batched() -> BenchResult {
    let mut g = graph();
    bench_fn(|| black_box(g.add_nodes(1024).unwrap_or_else(|e| panic!("nodes: {e}"))))
}

fn grow_hub<M: Memory>(mut g: Graph<M>, degree: u32) -> BenchResult {
    let hub = node(&mut g);
    let leaves = nodes(&mut g, degree);
    bench_fn(|| {
        for &leaf in &leaves {
            directed(&mut g, hub, black_box(leaf));
        }
    })
}

/// A hub's edges, one per leaf.
fn hub_edges<M: Memory>(g: &mut Graph<M>, degree: u32) -> Vec<Edge<'static>> {
    let hub = node(g);
    nodes(g, degree)
        .into_iter()
        .map(|leaf| Edge::new(hub, leaf, LABEL))
        .collect()
}

fn bulk_hub<M: Memory>(mut g: Graph<M>, degree: u32) -> BenchResult {
    let edges = hub_edges(&mut g, degree);
    bench_fn(|| {
        LowLevelMut::new(&mut g)
            .bulk_load(&edges)
            .unwrap_or_else(|e| panic!("bulk: {e:?}"));
    })
}

#[bench(raw)]
fn bulk_hub_4096() -> BenchResult {
    bulk_hub(graph(), 4096)
}

#[bench(raw)]
fn bulk_hub_65536() -> BenchResult {
    bulk_hub(graph(), 65536)
}

/// 1024 nodes in a ring, each with edges of `labels` labels to the two after it, bulk loaded:
/// every node has a bucket for each label out and one for each in.
fn bulk_labelled(labels: u16) -> BenchResult {
    let mut g = graph();
    let ring = nodes(&mut g, 1024);
    let mut edges = Vec::new();
    for (i, &from) in ring.iter().enumerate() {
        for step in 1..=2 {
            let Some(&to) = ring.get((i + step) % ring.len()) else {
                continue;
            };
            for l in 0..labels {
                let label: EdgeLabel = EdgeLabel::new(l);
                edges.push(Edge::new(from, to, label));
            }
        }
    }
    bench_fn(|| {
        LowLevelMut::new(&mut g)
            .bulk_load(&edges)
            .unwrap_or_else(|e| panic!("bulk: {e:?}"));
    })
}

#[bench(raw)]
fn bulk_labelled_2_of_1024() -> BenchResult {
    bulk_labelled(2)
}

#[bench(raw)]
fn bulk_labelled_8_of_1024() -> BenchResult {
    bulk_labelled(8)
}

#[bench(raw)]
fn hub_insert_1024() -> BenchResult {
    grow_hub(graph(), 1024)
}

#[bench(raw)]
fn hub_insert_4096() -> BenchResult {
    grow_hub(graph(), 4096)
}

#[bench(raw)]
fn hub_insert_65536() -> BenchResult {
    grow_hub(graph(), 65536)
}

/// A hub gaining edges to its leaves in a scattered order, as a popular node does: each edge
/// lands inside the hub's sorted bucket, not at its end.
#[bench(raw)]
fn hub_insert_scattered_65536() -> BenchResult {
    let mut g = graph();
    let hub = node(&mut g);
    let leaves = nodes(&mut g, 65536);
    // An odd multiplier permutes the indices modulo a power of two.
    let scattered: Vec<_> = (0..leaves.len())
        .filter_map(|i| leaves.get(i.wrapping_mul(40_503) % leaves.len()).copied())
        .collect();
    bench_fn(|| {
        for &leaf in &scattered {
            directed(&mut g, hub, black_box(leaf));
        }
    })
}

/// Adds `edges` through one `add_edges`.
fn batched<M: Memory>(mut g: Graph<M>, edges: &[Edge<'_>]) -> BenchResult {
    bench_fn(|| {
        LowLevelMut::new(&mut g)
            .add_edges(edges)
            .unwrap_or_else(|e| panic!("batch: {e:?}"));
    })
}

/// How an edge of a hub is added one at a time.
#[derive(Clone, Copy)]
enum Kind {
    Directed,
    Undirected,
}

/// Adds an edge from `hub` to each of `targets` one call each, of the kind `kind` gives its
/// index.
fn looped<M: Memory>(
    mut g: Graph<M>,
    hub: NodeId,
    targets: &[NodeId],
    kind: impl Fn(usize) -> Kind,
) -> BenchResult {
    bench_fn(|| {
        for (i, &target) in targets.iter().enumerate() {
            match kind(i) {
                Kind::Directed => g.add_edge(hub, black_box(target), LABEL),
                Kind::Undirected => g.add_undirected_edge(hub, black_box(target), LABEL),
            }
            .unwrap_or_else(|e| panic!("insert: {e}"));
        }
    })
}

/// The kind of every other edge of a mixed hub.
const fn mixed(i: usize) -> Kind {
    if i.is_multiple_of(2) {
        Kind::Directed
    } else {
        Kind::Undirected
    }
}

#[bench(raw)]
fn hub_insert_4096_batched() -> BenchResult {
    let mut g = graph();
    let edges = hub_edges(&mut g, 4096);
    batched(g, &edges)
}

/// A hub's undirected edges, one per leaf.
fn undirected_edges<M: Memory>(g: &mut Graph<M>, degree: u32) -> Vec<Edge<'static>> {
    let hub = node(g);
    nodes(g, degree)
        .into_iter()
        .map(|leaf| Edge::undirected(hub, leaf, LABEL))
        .collect()
}

#[bench(raw)]
fn hub_insert_undirected_4096() -> BenchResult {
    let mut g = graph();
    let hub = node(&mut g);
    let leaves = nodes(&mut g, 4096);
    looped(g, hub, &leaves, |_| Kind::Undirected)
}

#[bench(raw)]
fn hub_insert_undirected_4096_batched() -> BenchResult {
    let mut g = graph();
    let edges = undirected_edges(&mut g, 4096);
    batched(g, &edges)
}

/// 4096 parallel edges to 8 targets in turn: every insert also lands in a target's growing in
/// bucket.
fn parallel_edges<M: Memory>(g: &mut Graph<M>) -> Vec<Edge<'static>> {
    let hub = node(g);
    let targets = nodes(g, 8);
    targets
        .iter()
        .cycle()
        .take(4096)
        .map(|&target| Edge::new(hub, target, LABEL))
        .collect()
}

#[bench(raw)]
fn hub_insert_parallel_4096() -> BenchResult {
    let mut g = graph();
    let hub = node(&mut g);
    let targets: Vec<NodeId> = nodes(&mut g, 8).into_iter().cycle().take(4096).collect();
    looped(g, hub, &targets, |_| Kind::Directed)
}

#[bench(raw)]
fn hub_insert_parallel_4096_batched() -> BenchResult {
    let mut g = graph();
    let edges = parallel_edges(&mut g);
    batched(g, &edges)
}

/// A hub's edges, directed and undirected in turn.
fn mixed_edges<M: Memory>(g: &mut Graph<M>, degree: u32) -> Vec<Edge<'static>> {
    let hub = node(g);
    nodes(g, degree)
        .into_iter()
        .enumerate()
        .map(|(i, leaf)| match mixed(i) {
            Kind::Directed => Edge::new(hub, leaf, LABEL),
            Kind::Undirected => Edge::undirected(hub, leaf, LABEL),
        })
        .collect()
}

#[bench(raw)]
fn hub_insert_mixed_4096() -> BenchResult {
    let mut g = graph();
    let hub = node(&mut g);
    let leaves = nodes(&mut g, 4096);
    looped(g, hub, &leaves, mixed)
}

#[bench(raw)]
fn hub_insert_mixed_4096_batched() -> BenchResult {
    let mut g = graph();
    let edges = mixed_edges(&mut g, 4096);
    batched(g, &edges)
}

/// Inserts the `nth` (1-based) out-edge of each of 512 nodes, whose earlier edges are in
/// place, to a fresh target each: the cost of a small bucket's growth, as it moves from the
/// node's record to a bucket of its own and on to an array.
fn grow_small(nth: u32) -> BenchResult {
    let mut g = graph();
    let sources = nodes(&mut g, 512);
    for _ in 1..nth {
        for &v in &sources {
            let target = node(&mut g);
            directed(&mut g, v, target);
        }
    }
    let targets = nodes(&mut g, 512);
    bench_fn(|| {
        for (&v, &target) in sources.iter().zip(&targets) {
            directed(&mut g, v, target);
        }
    })
}

#[bench(raw)]
fn small_insert_3rd_512() -> BenchResult {
    grow_small(3)
}

#[bench(raw)]
fn small_insert_4th_512() -> BenchResult {
    grow_small(4)
}

#[bench(raw)]
fn small_insert_5th_512() -> BenchResult {
    grow_small(5)
}

/// `per` edges for each of 2 to the `bits` nodes, between nodes drawn at random, bulk loaded:
/// the halves come in no order, so sorting them is most of the work.
fn bulk_scattered(bits: u32, per: u32) -> BenchResult {
    let mut g = graph();
    let ids = nodes(&mut g, 1 << bits);
    let mut rng = Rng(7);
    let edges: Vec<Edge<'_>> = (0..per << bits)
        .map(|_| Edge::new(ids[rng.below(ids.len())], ids[rng.below(ids.len())], LABEL))
        .collect();
    bench_fn(|| {
        LowLevelMut::new(&mut g)
            .bulk_load(&edges)
            .unwrap_or_else(|e| panic!("bulk: {e:?}"));
    })
}

/// 16,384 edges among 1024 nodes.
#[bench(raw)]
fn bulk_scattered_1024x16() -> BenchResult {
    bulk_scattered(10, 16)
}

/// 65,536 edges among 16,384 nodes.
#[bench(raw)]
fn bulk_scattered_16384x4() -> BenchResult {
    bulk_scattered(14, 4)
}

/// 512 edges among 256 nodes: a small load.
#[bench(raw)]
fn bulk_scattered_256x2() -> BenchResult {
    bulk_scattered(8, 2)
}
