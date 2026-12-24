//! Sequences run in the module, and what each kind of step took in them.

use std::collections::BTreeMap;
use std::fmt;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use lara_graph_cost::{Step, Width};
use wasmtime::{Store, TypedFunc};

use super::sequence::{Sequence, Taken};
use crate::module::{Failure, Program, TANK};

/// The most steps of a sequence that are taken.
const STEPS: usize = 40_000;

/// How many steps of a kind a phase takes for their mean to count: fewer show what comes once in a
/// while, such as a hub's leaf splitting, as if it always did.
const ENOUGH: u64 = 32;

/// Whether a step found an edge to act on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Outcome {
    Met,
    Missed,
}

/// A band of degrees, each four times as wide as the one before: 0, 1 to 3, 4 to 15 and so on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Band(u32);

impl Band {
    fn of(degree: u32) -> Self {
        Self(degree.checked_ilog2().map_or(0, |log| log / 2 + 1))
    }
}

impl fmt::Display for Band {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            0 => write!(f, "0"),
            band => write!(
                f,
                "{}-{}",
                1_u64 << (2 * band - 2),
                (1_u64 << (2 * band)) - 1
            ),
        }
    }
}

/// Steps alike enough that they should cost alike: of one step, outcome and width, on nodes whose
/// degrees are in one band at each end.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Kind {
    pub(crate) step: Step,
    outcome: Outcome,
    width: Width,
    near: Band,
    far: Band,
}

impl Kind {
    /// How unlike two kinds are, or none when they do not compare.
    pub(crate) fn apart(self, other: Self) -> Option<u32> {
        (self.step == other.step && self.width == other.width).then(|| {
            let missed = if self.outcome == other.outcome { 0 } else { 8 };
            missed + 2 * self.near.0.abs_diff(other.near.0) + self.far.0.abs_diff(other.far.0)
        })
    }
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            step,
            outcome,
            width,
            near,
            far,
        } = self;
        write!(f, "{step:?}\t{outcome:?}\t{width:?}\t{near}\t{far}")
    }
}

/// The instructions each kind of step took on average in the phase that made it dearest. A step
/// that goes over many edges counts for each of them.
pub(crate) type Costs = BTreeMap<Kind, u64>;

/// What the steps of one kind took in all.
#[derive(Clone, Copy, Debug, Default)]
struct Sum {
    instructions: u64,
    steps: u64,
}

/// A field with nothing on it but its nodes.
struct Trial {
    store: Store<()>,
    step: TypedFunc<(u32, u32, u32, u32), u32>,
    degrees: TypedFunc<(u32, u32, u32, u32), u64>,
    replace: TypedFunc<u32, ()>,
}

impl Trial {
    fn new(program: &Program) -> Result<Self, Failure> {
        let (mut store, instance) = program.instance()?;
        let field: TypedFunc<(), ()> = instance.get_typed_func(&mut store, "field")?;
        field.call(&mut store, ())?;
        Ok(Self {
            step: instance.get_typed_func(&mut store, "step")?,
            degrees: instance.get_typed_func(&mut store, "degrees")?,
            replace: instance.get_typed_func(&mut store, "replace")?,
            store,
        })
    }

    /// Takes one step, giving its kind and the instructions it took for each edge it went over.
    fn take(&mut self, taken: Taken) -> Result<(Kind, u64), Failure> {
        let Taken {
            step,
            label,
            from,
            to,
        } = taken;
        let args = (step.code(), label, from, to);
        let degrees = self.degrees.call(&mut self.store, args)?;
        let near = u32::try_from(degrees >> 32)?;
        let far = u32::try_from(degrees & u64::from(u32::MAX))?;
        self.store.set_fuel(TANK)?;
        let met = self.step.call(&mut self.store, args)?;
        let instructions = TANK - self.store.get_fuel()?;
        let over = match step {
            Step::RemoveNode => {
                self.replace.call(&mut self.store, from)?;
                near
            }
            Step::Neighbors | Step::SortedNeighbors => near,
            Step::CommonNeighbors => near.min(far),
            Step::RemoveBetween | Step::Labels => met,
            _ => 0,
        };
        let kind = Kind {
            step,
            outcome: if met == 0 {
                Outcome::Missed
            } else {
                Outcome::Met
            },
            width: Width::of(label),
            near: Band::of(near),
            far: Band::of(far),
        };
        Ok((kind, instructions / (1 + u64::from(over))))
    }
}

/// What `sequence` takes, from an empty graph on.
fn measure(program: &Program, sequence: &Sequence) -> Result<Costs, Failure> {
    let mut trial = Trial::new(program)?;
    let mut left = STEPS;
    let mut costs = Costs::new();
    for phase in sequence.phases() {
        let mut sums: BTreeMap<Kind, Sum> = BTreeMap::new();
        for taken in phase.taken().take(left) {
            let (kind, instructions) = trial.take(taken)?;
            let sum = sums.entry(kind).or_default();
            sum.instructions += instructions;
            sum.steps += 1;
            left -= 1;
        }
        for (kind, sum) in sums {
            if sum.steps >= ENOUGH {
                let cost = costs.entry(kind).or_default();
                *cost = (sum.instructions / sum.steps).max(*cost);
            }
        }
    }
    Ok(costs)
}

/// What each of `sequences` takes, in their order, however many threads there are.
pub(crate) fn measure_all(
    program: &Program,
    sequences: &[Sequence],
) -> Result<Vec<Costs>, Failure> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut done = Vec::new();
        loop {
            let at = next.fetch_add(1, Ordering::Relaxed);
            let Some(sequence) = sequences.get(at) else {
                return Ok(done);
            };
            done.push((at, measure(program, sequence)?));
        }
    };
    let threads = thread::available_parallelism().map_or(1, usize::from);
    let parts: Vec<Result<Vec<(usize, Costs)>, Failure>> = thread::scope(|scope| {
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        workers
            .into_iter()
            .map(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|_| Err("a worker panicked".into()))
            })
            .collect()
    });
    let mut all = Vec::with_capacity(sequences.len());
    for part in parts {
        all.append(&mut part?);
    }
    all.sort_unstable_by_key(|&(at, _)| at);
    Ok(all.into_iter().map(|(_, costs)| costs).collect())
}
