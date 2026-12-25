//! This repository's lara-graph.

use crate::graphs::{Edge, Workload};
use crate::measure::{Latencies, memory, mib, rss_mib, timed};
use crate::reads::{self, Adjacency, Batch};
use lara_graph::low_level::{Edge as Batched, LowLevel, LowLevelMut};
use lara_graph::memory::{GrowFailed, Memory, PAGE_SIZE};
use lara_graph::{Direction, EdgeLabel, Graph, Neighbors, NodeId};

/// Nodes per call of a batched read.
const BATCH: usize = 1024;

/// The label every read is of.
const READ: EdgeLabel = EdgeLabel::new(0);

fn label(edge: &Edge) -> EdgeLabel {
    EdgeLabel::new(edge.label)
}

/// A node's number. Ids are `u32`s, so the conversion is exact.
#[expect(
    clippy::cast_possible_truncation,
    reason = "a node's index is a u32 widened"
)]
fn number(node: NodeId) -> u32 {
    node.index() as u32
}

struct Read<'g, M: Memory>(&'g Graph<M>);

impl<M: Memory> Adjacency for Read<'_, M> {
    const BATCH: Batch = Batch::Read;

    fn visit(&self, node: u32, mut f: impl FnMut(u32)) {
        LowLevel::new(self.0).visit(NodeId::new(node), READ, Direction::Outgoing, |x| {
            f(number(x));
        });
    }

    fn visit_each(&self, nodes: &[u32], mut f: impl FnMut(u32)) {
        let read = LowLevel::new(self.0);
        let mut ids = Vec::with_capacity(BATCH);
        let mut out = Neighbors::new();
        let mut ends = Vec::new();
        for chunk in nodes.chunks(BATCH) {
            ids.clear();
            ids.extend(chunk.iter().map(|&v| NodeId::new(v)));
            read.neighbors_each(&ids, READ, Direction::Outgoing, &mut out, &mut ends);
            out.iter().for_each(|x| f(number(x)));
        }
    }
}

fn pages_mib(graph: &Graph<impl Memory>) -> f64 {
    let pages = usize::try_from(LowLevel::new(graph).memory().size()).unwrap_or(usize::MAX);
    mib(pages.saturating_mul(usize::try_from(PAGE_SIZE).unwrap_or(usize::MAX)))
}

pub fn ops(workload: &Workload) {
    let before = rss_mib();
    let mut graph = Graph::new();
    timed("add nodes", workload.nodes as usize, || {
        graph.add_nodes(workload.nodes).expect("nodes")
    });
    timed("add edge (one by one)", workload.edges.len(), || {
        for e in &workload.edges {
            let (a, b) = (NodeId::new(e.source), NodeId::new(e.target));
            graph.add_edge(a, b, label(e)).expect("edge");
        }
    });
    memory(before, 0);
    println!("{:<28} {:>10.1} MiB", "memory pages", pages_mib(&graph));
    reads::run(&Read(&graph), workload);
    timed("remove edge", workload.removals.len(), || {
        for &i in &workload.removals {
            let e = &workload.edges[i];
            let (a, b) = (NodeId::new(e.source), NodeId::new(e.target));
            assert!(graph.remove_edge(a, b, label(e)), "the edge is there");
        }
    });
}

pub fn bulk(workload: &Workload) {
    let mut graph = Graph::new();
    graph.add_nodes(workload.nodes).expect("nodes");
    let edges: Vec<Batched<'_>> = workload
        .edges
        .iter()
        .map(|e| Batched::new(NodeId::new(e.source), NodeId::new(e.target), label(e)))
        .collect();
    timed("bulk load", edges.len(), || {
        LowLevelMut::new(&mut graph)
            .bulk_load(&edges)
            .expect("bulk load");
    });
}

/// A heap memory with its address space reserved up front, so that growing never moves it: an
/// insert's latency is then the graph's own work, not a copy of the whole heap.
struct Reserved(Vec<u8>);

impl Reserved {
    fn new() -> Self {
        Self(Vec::with_capacity(4 << 30))
    }

    fn range(&self, offset: u64, len: usize) -> std::ops::Range<usize> {
        let start = usize::try_from(offset).unwrap_or(usize::MAX);
        start..start.saturating_add(len).min(self.0.len())
    }
}

impl Memory for Reserved {
    fn size(&self) -> u64 {
        u64::try_from(self.0.len()).unwrap_or(u64::MAX) / PAGE_SIZE
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        let previous = self.size();
        let len = usize::try_from((previous + pages) * PAGE_SIZE).unwrap_or(usize::MAX);
        if len > self.0.capacity() {
            return Err(GrowFailed::new(previous, pages));
        }
        self.0.resize(len, 0);
        Ok(previous)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        let range = self.range(offset, buf.len());
        buf.copy_from_slice(&self.0[range]);
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        let range = self.range(offset, buf.len());
        self.0[range].copy_from_slice(buf);
    }

    fn slice(&self, offset: u64, len: usize) -> Option<&[u8]> {
        self.0.get(self.range(offset, len))
    }

    fn copy_within(&mut self, from: u64, to: u64, len: usize) -> bool {
        let (from, to) = (self.range(from, len), self.range(to, len));
        self.0.copy_within(from, to.start);
        true
    }
}

pub fn latency(workload: &Workload) {
    let mut latencies = Latencies::new(workload.edges.len());
    for _ in 0..Latencies::REPLAYS {
        let mut graph = Graph::new_in(Reserved::new()).expect("graph");
        graph.add_nodes(workload.nodes).expect("nodes");
        for (i, e) in workload.edges.iter().enumerate() {
            let (a, b) = (NodeId::new(e.source), NodeId::new(e.target));
            latencies.time(i, || graph.add_edge(a, b, label(e)).expect("edge"));
        }
    }
    latencies.print("lara");
}
