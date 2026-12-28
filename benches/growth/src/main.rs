//! What each operation declares to cost by `d`, the number of edges of the node it is called on, and
//! how [landaulet](https://github.com/perforate-org/landaulet) is to call it. `just growth` counts the
//! instructions on both sides of each size where the storage changes, and fails when an operation
//! grows faster than it declares, or costs over 5% more than `costs.json` says.
//!
//! The edges have no value and go to nodes numbered below 2^16, so a bucket is inline up to 10 edges,
//! an array up to 1024, and a hub above.

use std::process::ExitCode;

use landaulet::{Bench, Declared, Points, Sizes, Suite, cost, of};
use lara_graph::{Direction, EdgeLabel, Graph, NodeId};

const LABEL: EdgeLabel<()> = EdgeLabel::new(0);

/// How many nodes have `d` edges, so that no call of a round finds a node that another changed.
const HUBS: usize = 32;

/// How many edges to add in a row to a node that has none.
const CALLS: u32 = 8192;

/// Some fill an array to its last place (24, 48, 96 and 200), where one more edge moves it. None is
/// 1024 and a multiple of 64: the hubs, all alike, would merge their leaves' tails on the same call.
/// The edges added in a row meet the merges as often as they come.
const DEGREES: [f64; 13] = [
    1., 3., 6., 12., 24., 48., 96., 200., 400., 800., 1500., 3000., 6000.,
];

/// Numbers that look random and are the same in every run.
struct Random(u64);

impl Random {
    fn below(&mut self, end: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(end).unwrap()).unwrap()
    }

    /// The numbers below `end`, shuffled.
    fn order(&mut self, end: usize) -> Vec<usize> {
        let mut order: Vec<_> = (0..end).collect();
        for at in (1..end).rev() {
            order.swap(at, self.below(at + 1));
        }
        order
    }
}

/// The next edge to add, remove or look for.
enum Next {
    /// Any: each hub has edges to the peers at even places, and none to those at odd ones.
    Any,
    /// To these peers, each once.
    Of(Vec<usize>),
}

struct State {
    graph: Graph,
    hubs: Vec<NodeId>,
    peers: Vec<NodeId>,
    next: Next,
    random: Random,
    hub: usize,
    peer: usize,
}

impl State {
    fn new(hubs: usize, peers: usize) -> Self {
        let mut graph = Graph::new();
        let mut nodes = |count| (0..count).map(|_| graph.add_node().unwrap()).collect();
        let (hubs, peers) = (nodes(hubs), nodes(peers));
        Self {
            graph,
            hubs,
            peers,
            next: Next::Any,
            random: Random(7),
            hub: 0,
            peer: 0,
        }
    }

    /// Hubs of the degree `d`, whose edges came in no order.
    fn of_degree(sizes: &Sizes) -> Self {
        let degree = usize::try_from(sizes.count("d")).unwrap();
        let mut state = Self::new(HUBS, 2 * degree);
        for at in state.random.order(degree) {
            for hub in &state.hubs {
                let peer = state.peers[2 * at];
                state.graph.add_edge(*hub, peer, LABEL).unwrap();
            }
        }
        state
    }

    /// One node without edges, and peers to join it to in no order.
    fn empty() -> Self {
        let calls = usize::try_from(CALLS).unwrap();
        let mut state = Self::new(1, calls + 1);
        state.next = Next::Of(state.random.order(calls));
        state
    }

    fn step(&mut self) {
        self.hub = (self.hub + 1) % self.hubs.len();
        self.peer = match &mut self.next {
            Next::Any => 2 * self.random.below(self.peers.len() / 2),
            Next::Of(order) => order.pop().unwrap(),
        };
    }

    fn hub(&self) -> NodeId {
        self.hubs[self.hub]
    }

    /// A peer that the hub has an edge to.
    fn joined(&self) -> NodeId {
        self.peers[self.peer]
    }

    /// A peer that the hub has no edge to.
    fn apart(&self) -> NodeId {
        self.peers[self.peer + 1]
    }
}

fn bench(declared: Declared) -> Bench<State> {
    Bench::new(
        declared,
        Points::at("d", DEGREES.to_vec()),
        State::of_degree,
    )
    .fresh(State::step)
    .rounds(16)
}

fn on(name: &'static str, cost: &'static str) -> Bench<State> {
    bench(Declared::new(name, cost))
}

/// How many edges two nodes have to the same peers, which only calls LARA.
#[cost(neighbors(d) + d * contains_edge(d), worst: ?)]
#[inline(never)]
fn in_common(graph: &Graph, a: NodeId, b: NodeId) -> usize {
    let peers = graph.neighbors(a, LABEL).into_iter();
    peers
        .filter(|peer| graph.contains_edge(b, *peer, LABEL))
        .count()
}

fn main() -> ExitCode {
    // An array moves the edges after the one that comes or goes. A hub's leaf holds a bounded
    // number of them.
    let change = "if d <= 1024 { d } else { log(d) }, worst: ?, max: 2500";
    // The leaf that an edge goes to is put in order once its tail of 64 edges is full.
    let add = "if d <= 1024 { d } else { log(d) }, every(64): 1, worst: ?, max: 2500";
    // The peer has only the hubs' edges, and the shorter of the two lists is searched.
    let look = "if d <= 32 { d } else { 1 }, worst: ?";
    let count = "if d <= 10 { 1 } else if d <= 1024 { 1 } else { 1 }, worst: ?";
    Suite::default()
        .with(
            on("add_edge", add)
                .in_a_row("d", CALLS, State::empty)
                .run(|s| s.graph.add_edge(s.hub(), s.apart(), LABEL).unwrap()),
        )
        .with(on("remove_edge", change).run(|s| s.graph.remove_edge(s.hub(), s.joined(), LABEL)))
        .with(on("contains_edge", look).run(|s| s.graph.contains_edge(s.hub(), s.joined(), LABEL)))
        .with(on("degree", count).run(|s| s.graph.degree(s.hub(), LABEL, Direction::Outgoing)))
        .with(on("neighbors", "d, worst: ?").run(|s| {
            let peers = s.graph.neighbors(s.hub(), LABEL).into_iter();
            peers.map(NodeId::index).sum::<usize>()
        }))
        .with(
            bench(of!(in_common))
                .run(|s| in_common(&s.graph, s.hub(), s.hubs[(s.hub + 1) % s.hubs.len()])),
        )
        .main()
}
