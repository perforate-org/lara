//! Adding a batch of edges to a graph that has edges already: 1024 nodes with 16,384 edges, and
//! batches from a quarter of the nodes to four times as many. Between nodes drawn at random each
//! edge of a small batch goes to buckets of its own; between drawn popular ones many share one.

use crate::{LABEL, Rng, graph, nodes};
use canbench_rs::{BenchResult, bench, bench_fn};
use lara_graph::NodeId;
use lara_graph::low_level::{Edge, LowLevelMut};

/// Which nodes the edges join.
#[derive(Clone, Copy)]
enum Draw {
    /// Any, as likely as another.
    Even,
    /// The lower numbered the likelier: a sixteenth of the nodes has two fifths of the ends.
    Popular,
}

impl Draw {
    fn pick(self, rng: &mut Rng, ids: &[NodeId]) -> NodeId {
        match self {
            Self::Even => rng.pick(ids),
            Self::Popular => {
                let mut among = ids;
                for _ in 0..2 {
                    if rng.below(2) == 0 {
                        among = among.get(..among.len() / 4).unwrap_or(among);
                    }
                }
                rng.pick(among)
            }
        }
    }

    fn edges(self, rng: &mut Rng, ids: &[NodeId], count: usize) -> Vec<Edge<'static>> {
        (0..count)
            .map(|_| Edge::new(self.pick(rng, ids), self.pick(rng, ids), LABEL))
            .collect()
    }
}

/// `count` more edges, drawn as the graph's own.
fn batch(draw: Draw, count: usize) -> BenchResult {
    let mut g = graph();
    let ids = nodes(&mut g, 1024);
    let mut rng = Rng(7);
    let held = draw.edges(&mut rng, &ids, 16_384);
    LowLevelMut::new(&mut g)
        .bulk_load(&held)
        .unwrap_or_else(|e| panic!("bulk: {e:?}"));
    let more = draw.edges(&mut rng, &ids, count);
    bench_fn(|| {
        LowLevelMut::new(&mut g)
            .add_edges(&more)
            .unwrap_or_else(|e| panic!("batch: {e:?}"));
    })
}

#[bench(raw)]
fn batch_even_256_into_1024x16() -> BenchResult {
    batch(Draw::Even, 256)
}

#[bench(raw)]
fn batch_even_1024_into_1024x16() -> BenchResult {
    batch(Draw::Even, 1024)
}

#[bench(raw)]
fn batch_even_4096_into_1024x16() -> BenchResult {
    batch(Draw::Even, 4096)
}

#[bench(raw)]
fn batch_popular_256_into_1024x16() -> BenchResult {
    batch(Draw::Popular, 256)
}

#[bench(raw)]
fn batch_popular_1024_into_1024x16() -> BenchResult {
    batch(Draw::Popular, 1024)
}

#[bench(raw)]
fn batch_popular_4096_into_1024x16() -> BenchResult {
    batch(Draw::Popular, 4096)
}
