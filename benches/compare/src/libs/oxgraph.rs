//! oxgraph 0.4.4: append to a builder, freeze into a CSR, read through its zero-copy view. It
//! has no edge labels, so each label gets a CSR of its own, all of them counted in its memory,
//! and reads are of label 0's. A frozen graph takes no inserts or removals: changing it means
//! building and freezing again.

use crate::graphs::Workload;
use crate::measure::{memory, rss_mib, timed};
use crate::reads::{self, Adjacency};
use oxgraph::csr::{CsrNativeGraph, CsrNodeId};
use oxgraph::graph_build::GraphBuilder;

struct Read<'g>(CsrNativeGraph<'g, u32, u32>);

impl Adjacency for Read<'_> {
    fn visit(&self, node: u32, mut f: impl FnMut(u32)) {
        self.0.for_each_out_target(CsrNodeId::new(node), |x| {
            f(x.get());
            false
        });
    }
}

pub fn ops(workload: &Workload) {
    let before = rss_mib();
    let labels = workload
        .edges
        .iter()
        .map(|e| usize::from(e.label) + 1)
        .max()
        .unwrap_or(1);
    let mut builders: Vec<GraphBuilder<u32, u32>> =
        (0..labels).map(|_| GraphBuilder::new()).collect();
    let ids: Vec<Vec<_>> = timed("add nodes", workload.nodes as usize, || {
        let add = |b: &mut GraphBuilder<u32, u32>| {
            (0..workload.nodes)
                .map(|_| b.add_node().expect("node"))
                .collect()
        };
        builders.iter_mut().map(add).collect()
    });
    timed("add edge (append)", workload.edges.len(), || {
        for e in &workload.edges {
            let l = usize::from(e.label);
            let at = |v: u32| ids[l][v as usize];
            builders[l]
                .add_edge(at(e.source), at(e.target))
                .expect("edge");
        }
    });
    let frozen: Vec<_> = timed("freeze", workload.edges.len(), || {
        builders
            .iter()
            .map(|b| b.freeze().expect("freeze"))
            .collect()
    });
    drop(builders);
    drop(ids);
    memory(before, 0);
    let view = frozen[0].as_view().expect("view");
    reads::run(&Read(view), workload);
}
