//! The graph's Wasm module, run with its instructions counted.

use std::error::Error;
use std::fmt;
use std::ops::{AddAssign, Div};

use lara_graph_cost::{Count, Op};
use wasmtime::{Config, Engine, Instance, Store, TypedFunc};

/// More fuel than any one call burns. wasmtime burns one for almost every instruction, and by the
/// byte for a bulk copy.
const TANK: u64 = 1 << 62;

/// What an operation took.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Cost {
    pub(crate) instructions: u64,
    /// The memory's counts, in the order of [`Count::ALL`].
    memory: [u64; Count::ALL.len()],
}

impl Cost {
    /// The names of what `Display` prints.
    pub(crate) const COLUMNS: &str = "instructions\treads\tbytes read\twrites\tbytes written";
}

impl AddAssign for Cost {
    fn add_assign(&mut self, other: Self) {
        self.instructions += other.instructions;
        for (sum, count) in self.memory.iter_mut().zip(other.memory) {
            *sum += count;
        }
    }
}

impl Div<u64> for Cost {
    type Output = Self;

    fn div(self, by: u64) -> Self {
        Self {
            instructions: self.instructions / by,
            memory: self.memory.map(|count| count / by),
        }
    }
}

impl fmt::Display for Cost {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.instructions)?;
        self.memory
            .iter()
            .try_for_each(|count| write!(f, "\t{count}"))
    }
}

pub(crate) struct Module {
    store: Store<()>,
    run: TypedFunc<(u32, u32), u32>,
    count: TypedFunc<u32, u64>,
}

impl Module {
    /// The module at `path`, with a graph of `nodes` nodes.
    pub(crate) fn load(path: &str, nodes: u32) -> Result<Self, Box<dyn Error>> {
        let mut config = Config::new();
        config.consume_fuel(true);
        let engine = Engine::new(&config)?;
        let module = wasmtime::Module::from_file(&engine, path)?;
        let mut store = Store::new(&engine, ());
        store.set_fuel(TANK)?;
        let instance = Instance::new(&mut store, &module, &[])?;
        let run = instance.get_typed_func(&mut store, "run")?;
        let count = instance.get_typed_func(&mut store, "count")?;
        let start: TypedFunc<u32, ()> = instance.get_typed_func(&mut store, "start")?;
        start.call(&mut store, nodes)?;
        Ok(Self { store, run, count })
    }

    fn counts(&mut self) -> Result<[u64; Count::ALL.len()], Box<dyn Error>> {
        let mut counts = [0; Count::ALL.len()];
        for (slot, of) in counts.iter_mut().zip(Count::ALL) {
            *slot = self.count.call(&mut self.store, of.code())?;
        }
        Ok(counts)
    }

    /// What `op` takes on the edge from the hub to `peer`.
    pub(crate) fn run(&mut self, op: Op, peer: u32) -> Result<Cost, Box<dyn Error>> {
        let before = self.counts()?;
        self.store.set_fuel(TANK)?;
        let met = self.run.call(&mut self.store, (op.code(), peer))?;
        let instructions = TANK - self.store.get_fuel()?;
        if met == 0 {
            return Err(format!("{op:?} met no edge to peer {peer}").into());
        }
        let after = self.counts()?;
        Ok(Cost {
            instructions,
            memory: std::array::from_fn(|i| after[i] - before[i]),
        })
    }
}
