//! The libraries compared. Each module builds its graph its own way and reads it through
//! [`crate::reads::Adjacency`].

mod graph_builder;
mod lara;
mod oxgraph;
mod petgraph;

use crate::graphs::Workload;

/// A library under comparison.
#[derive(Clone, Copy)]
pub enum Library {
    /// This repository's lara-graph, on the heap.
    Lara,
    /// petgraph 0.8's `StableDiGraph`, the label as the edge weight.
    Petgraph,
    /// `graph_builder` 0.4's `DirectedALGraph`: a locked `Vec` of targets per node, the label as the
    /// edge value. It removes no edges.
    GraphBuilder,
    /// oxgraph 0.4.4's frozen CSR, one per label: appended to a builder, then frozen. A frozen
    /// graph takes no inserts or removals.
    Oxgraph,
}

impl Library {
    pub const NAMES: [&str; 4] = ["lara", "petgraph", "graph-builder", "oxgraph"];

    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "lara" => Some(Self::Lara),
            "petgraph" => Some(Self::Petgraph),
            "graph-builder" => Some(Self::GraphBuilder),
            "oxgraph" => Some(Self::Oxgraph),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Lara => "lara",
            Self::Petgraph => "petgraph",
            Self::GraphBuilder => "graph-builder",
            Self::Oxgraph => "oxgraph",
        }
    }

    /// Builds the graph one edge at a time (oxgraph: appends and freezes), prints the memory it
    /// takes, reads it, and removes a tenth of its edges where the library removes edges.
    pub fn ops(self, workload: &Workload) {
        match self {
            Self::Lara => lara::ops(workload),
            Self::Petgraph => petgraph::ops(workload),
            Self::GraphBuilder => graph_builder::ops(workload),
            Self::Oxgraph => oxgraph::ops(workload),
        }
    }

    /// Builds the graph from the whole edge list at once, by the library's own bulk build.
    pub fn bulk(self, workload: &Workload) {
        match self {
            Self::Lara => lara::bulk(workload),
            Self::Petgraph => petgraph::bulk(workload),
            Self::GraphBuilder => graph_builder::bulk(workload),
            Self::Oxgraph => println!("(oxgraph's build is its ops run: append and freeze)"),
        }
    }

    /// Times every insert of the edges, one at a time.
    pub fn latency(self, workload: &Workload) {
        match self {
            Self::Lara => lara::latency(workload),
            Self::Petgraph => petgraph::latency(workload),
            Self::GraphBuilder => graph_builder::latency(workload),
            Self::Oxgraph => println!("(oxgraph takes no inserts once frozen)"),
        }
    }
}
