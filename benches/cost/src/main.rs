//! Counts what one operation costs at each degree of a node, in Wasm instructions and memory
//! accesses. The counts are exact: two runs of one build print the same.
//!
//! - `degrees <module.wasm>`: every operation at chosen degrees, edges added in random order;
//! - `worst <module.wasm>`: the mean and the worst insertion and removal in each band of degrees;
//! - `search <module.wasm> <sequences> <seed>`: the sequences of steps that make each step dearest,
//!   of as many as it is told to try;
//! - `compare <before> <after>`: the lines of two outputs that differ, and by how much.

mod module;
mod rng;
mod search;
mod table;

use lara_graph_cost::Op;
use module::{Cost, Failure, Module};
use rng::Rng;

/// The degrees `degrees` stops at, none above [`PEERS`]: around each change of a bucket's form, and far from them.
const DEGREES: [usize; 24] = [
    1, 2, 3, 4, 8, 16, 32, 60, 64, 100, 200, 300, 336, 340, 400, 500, 512, 520, 800, 1_500, 3_000,
    6_000, 20_000, 60_000,
];

/// How many edges, spread over the bucket, each operation is measured on.
const SAMPLES: usize = 12;

/// The hub's peers.
const PEERS: u32 = 60_000;

/// The operations on edges with a value or without.
struct Family {
    add: Op,
    remove: Op,
    /// Those that leave the edges as they are.
    others: &'static [Op],
}

impl Family {
    /// What `op` takes on the edge to `peer`, which is there before and after.
    fn measure(&self, module: &mut Module, op: Op, peer: u32) -> Result<Cost, Failure> {
        if op == self.add {
            module.run(self.remove, peer)?;
        }
        let cost = module.run(op, peer)?;
        if op == self.remove {
            module.run(self.add, peer)?;
        }
        Ok(cost)
    }

    /// Prints what each operation takes on the average edge of the hub, whose peers are `peers`.
    fn print_at(&self, module: &mut Module, peers: &[u32]) -> Result<(), Failure> {
        let degree = peers.len();
        for &op in [self.remove, self.add].iter().chain(self.others) {
            let mut total = Cost::default();
            for i in 0..SAMPLES {
                total += self.measure(module, op, peers[i * degree / SAMPLES])?;
            }
            println!("{op:?}\t{degree}\t{}", total / SAMPLES as u64);
        }
        Ok(())
    }
}

const FAMILIES: [Family; 2] = [
    Family {
        add: Op::Add,
        remove: Op::Remove,
        others: &[Op::Contains, Op::Degree, Op::Neighbors, Op::Visit],
    },
    Family {
        add: Op::AddValued,
        remove: Op::RemoveValued,
        others: &[Op::Value, Op::SetValue],
    },
];

/// The order edges are added in, by peer.
#[derive(Clone, Copy, Debug)]
enum Order {
    Ascending,
    Descending,
    Random,
}

impl Order {
    /// The peers 1 to `n`, node 0 being the hub.
    fn peers(self, n: u32) -> Vec<u32> {
        let mut peers: Vec<u32> = (1..=n).collect();
        match self {
            Self::Ascending => {}
            Self::Descending => peers.reverse(),
            Self::Random => {
                let mut rng = Rng::new(88_172_645_463_325_252);
                for i in (1..peers.len()).rev() {
                    peers.swap(i, rng.below(i + 1));
                }
            }
        }
        peers
    }
}

fn main() -> Result<(), Failure> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["degrees", wasm] => degrees(wasm),
        ["worst", wasm] => worst(wasm),
        ["search", wasm, count, seed] => search::search(wasm, count.parse()?, seed.parse()?),
        ["compare", before, after] => table::compare(before, after),
        _ => Err(
            "usage: degrees <wasm> | worst <wasm> | search <wasm> <sequences> <seed> | \
              compare <before> <after>"
                .into(),
        ),
    }
}

/// Every operation at each of [`DEGREES`].
fn degrees(wasm: &str) -> Result<(), Failure> {
    let peers = Order::Random.peers(PEERS);
    println!("operation\tdegree\t{}", Cost::COLUMNS);
    for family in &FAMILIES {
        let mut module = Module::load(wasm, PEERS + 1)?;
        let mut added = 0;
        for degree in DEGREES {
            for &peer in &peers[added..degree] {
                module.run(family.add, peer)?;
            }
            added = degree;
            family.print_at(&mut module, &peers[..degree])?;
        }
    }
    Ok(())
}

/// Adds [`PEERS`] edges one at a time and removes them again, last first, in each order.
fn worst(wasm: &str) -> Result<(), Failure> {
    println!("operation\torder\tdegrees\tmean\tworst\tworst at");
    for family in &FAMILIES {
        for order in [Order::Ascending, Order::Descending, Order::Random] {
            let mut module = Module::load(wasm, PEERS + 1)?;
            let peers = order.peers(PEERS);
            let mut costs = Vec::with_capacity(peers.len());
            for &peer in &peers {
                costs.push(module.run(family.add, peer)?.instructions);
            }
            table::bands(family.add, order, &costs);
            costs.clear();
            for &peer in peers.iter().rev() {
                costs.push(module.run(family.remove, peer)?.instructions);
            }
            costs.reverse();
            table::bands(family.remove, order, &costs);
        }
    }
    Ok(())
}
