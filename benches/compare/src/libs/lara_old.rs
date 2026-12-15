//! The lara-graph that the present one replaced (lara #141), at rev b071903, with its 24-byte
//! `Inline` node records. Its `add_edge` returns a handle that names the edge for removal.

use crate::graphs::{Edge as Plain, Workload};
use crate::measure::{Latencies, memory, rss_mib, timed};
use crate::reads::{self, Adjacency, Batch};
use core::cell::RefCell;
use core::ops::ControlFlow;
use lara_graph_old::{
    Edge, EdgeLabel, Graph, GrowFailed, Inline, Memories, Memory, NodeId, NodeLabel, Order,
    PAGE_SIZE, VecMemory,
};
use std::rc::Rc;

const NODES: NodeLabel = NodeLabel::new(0);

fn edge(ids: &[NodeId], e: &Plain) -> Edge<'static> {
    Edge::directed(
        ids[e.source as usize],
        EdgeLabel::new(e.label),
        ids[e.target as usize],
    )
}

fn number(node: NodeId) -> u32 {
    node.index()
}

struct Read<'g, M: Memory> {
    graph: &'g Graph<M, Inline>,
    ids: &'g [NodeId],
}

impl<M: Memory> Adjacency for Read<'_, M> {
    const BATCH: Batch = Batch::Read;

    fn visit(&self, node: u32, mut f: impl FnMut(u32)) {
        let out = EdgeLabel::new(0).outgoing();
        let id = self.ids[node as usize];
        self.graph
            .visit_neighbors(id, out, Order::Ascending, |x| {
                f(number(x.node()));
                ControlFlow::<()>::Continue(())
            })
            .expect("node");
    }

    fn visit_each(&self, nodes: &[u32], mut f: impl FnMut(u32)) {
        let out = EdgeLabel::new(0).outgoing();
        let ids: Vec<NodeId> = nodes.iter().map(|&v| self.ids[v as usize]).collect();
        self.graph
            .read_batch()
            .visit_neighbors_each(&ids, out, Order::Ascending, |_, x| {
                f(number(x.node()));
                ControlFlow::<()>::Continue(())
            })
            .expect("nodes");
    }
}

fn fresh<M: Memory + Default>() -> (Graph<M, Inline>, Vec<NodeId>) {
    (
        Graph::format(Memories::from_fn(|_| M::default())),
        Vec::new(),
    )
}

pub fn ops(workload: &Workload) {
    let before = rss_mib();
    let (mut graph, mut ids) = fresh::<VecMemory>();
    timed("add nodes", workload.nodes as usize, || {
        ids.extend((0..workload.nodes).map(|_| graph.add_node(&[NODES]).expect("node")));
    });
    let handles: Vec<_> = timed("add edge (one by one)", workload.edges.len(), || {
        let add = |e| graph.add_edge(edge(&ids, e)).expect("edge");
        workload.edges.iter().map(add).collect()
    });
    memory(
        before,
        handles.capacity() * size_of_val(&handles[0]) + ids.capacity() * size_of::<NodeId>(),
    );
    reads::run(
        &Read {
            graph: &graph,
            ids: &ids,
        },
        workload,
    );
    timed("remove edge", workload.removals.len(), || {
        for &i in &workload.removals {
            graph.remove_edge(handles[i].canonical()).expect("edge");
        }
    });
}

pub fn bulk(workload: &Workload) {
    let (mut graph, mut ids) = fresh::<VecMemory>();
    ids.extend((0..workload.nodes).map(|_| graph.add_node(&[NODES]).expect("node")));
    let edges: Vec<_> = workload.edges.iter().map(|e| edge(&ids, e)).collect();
    timed("bulk load", edges.len(), || {
        graph.bulk_load(&edges).expect("bulk load");
    });
}

/// [`super::lara`]'s reserved heap for the old memory trait, which writes through `&self`.
struct Reserved(Rc<RefCell<Vec<u8>>>);

impl Reserved {
    fn new() -> Self {
        Self(Rc::new(RefCell::new(Vec::with_capacity(4 << 30))))
    }
}

impl Memory for Reserved {
    fn size(&self) -> u64 {
        self.0.borrow().len() as u64 / PAGE_SIZE
    }

    fn grow(&self, pages: u64) -> Result<u64, GrowFailed> {
        let previous = self.size();
        let len = usize::try_from((previous + pages) * PAGE_SIZE).unwrap_or(usize::MAX);
        let mut bytes = self.0.borrow_mut();
        if len > bytes.capacity() {
            return Err(GrowFailed::new(previous, pages));
        }
        bytes.resize(len, 0);
        Ok(previous)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        let at = usize::try_from(offset).unwrap_or(usize::MAX);
        buf.copy_from_slice(&self.0.borrow()[at..at + buf.len()]);
    }

    fn write(&self, offset: u64, buf: &[u8]) {
        let at = usize::try_from(offset).unwrap_or(usize::MAX);
        self.0.borrow_mut()[at..at + buf.len()].copy_from_slice(buf);
    }
}

pub fn latency(workload: &Workload) {
    let mut latencies = Latencies::new(workload.edges.len());
    for _ in 0..Latencies::REPLAYS {
        let mut graph = Graph::<Reserved, Inline>::format(Memories::from_fn(|_| Reserved::new()));
        let ids: Vec<NodeId> = (0..workload.nodes)
            .map(|_| graph.add_node(&[NODES]).expect("node"))
            .collect();
        for (i, e) in workload.edges.iter().enumerate() {
            let e = edge(&ids, e);
            latencies.time(i, || {
                graph.add_edge(e).expect("edge");
            });
        }
    }
    latencies.print("lara-old");
}
