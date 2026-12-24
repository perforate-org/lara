//! Sequences of steps, and how one is made from others.

use std::fmt;
use std::iter;

use lara_graph_cost::{LABELS, NODES, Step};

use crate::rng::Rng;

/// The most phases a sequence has.
const PHASES: usize = 10;

/// The most turns a phase takes.
const TURNS: u32 = 16_384;

/// The most labels one phase goes through.
const KINDS: u32 = LABELS / 3;

/// The order a run of nodes is gone through in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Order {
    Up,
    Down,
    Random,
}

impl Order {
    const ALL: [Self; 3] = [Self::Up, Self::Down, Self::Random];
}

/// The nodes a phase goes through at one end of its edges: `span` of them from `first` on, moving
/// to the next every `every` turns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Nodes {
    first: u32,
    span: u32,
    order: Order,
    every: u32,
}

impl Nodes {
    fn random(rng: &mut Rng) -> Self {
        Self {
            first: u32::try_from(rng.below(NODES as usize)).unwrap_or(0),
            span: rng.sized(NODES),
            order: rng.pick(&Order::ALL),
            every: if rng.once_in(3) { rng.sized(512) } else { 1 },
        }
    }

    /// The node of turn `turn`.
    fn at(&self, turn: u32, seed: u32) -> u32 {
        let k = turn / self.every;
        let along = match self.order {
            Order::Up => k % self.span,
            Order::Down => self.span - 1 - k % self.span,
            Order::Random => scattered(k, seed) % self.span,
        };
        (self.first + along) % NODES
    }

    fn change(&mut self, rng: &mut Rng) {
        match rng.below(4) {
            0 => *self = Self::random(rng),
            1 => self.span = rng.sized(NODES),
            2 => self.order = rng.pick(&Order::ALL),
            _ => self.every = rng.sized(512),
        }
    }
}

impl fmt::Display for Nodes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let last = (self.first + self.span - 1) % NODES;
        match self.span {
            1 => return write!(f, "{}", self.first),
            _ => write!(f, "{}..={last} {:?}", self.first, self.order)?,
        }
        match self.every {
            1 => Ok(()),
            every => write!(f, " every {every}"),
        }
    }
}

/// The same scattered number for the same `k` and `seed` (the end of `SplitMix64`).
fn scattered(k: u32, seed: u32) -> u32 {
    let mut x = (u64::from(k) << 32 | u64::from(seed)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x = (x ^ x >> 30).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ x >> 27).wrapping_mul(0x94D0_49BB_1331_11EB);
    u32::try_from((x ^ x >> 31) >> 32).unwrap_or(0)
}

/// One step on one edge.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Taken {
    pub(crate) step: Step,
    pub(crate) label: u32,
    pub(crate) from: u32,
    pub(crate) to: u32,
}

/// The same steps taken on one edge after another.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Phase {
    /// The steps of each turn. The first is taken on the turn's edge, the others on that of `lag`
    /// turns before.
    steps: Vec<Step>,
    lag: u32,
    /// The labels gone through: every third from `label` on, so that all are of one width.
    label: u32,
    labels: u32,
    from: Nodes,
    to: Nodes,
    turns: u32,
    seed: u32,
}

impl Phase {
    fn random(rng: &mut Rng) -> Self {
        Self {
            steps: some_steps(rng),
            lag: if rng.once_in(3) { rng.sized(4096) } else { 0 },
            label: some_label(rng),
            labels: if rng.once_in(4) { rng.sized(KINDS) } else { 1 },
            from: Nodes::random(rng),
            to: Nodes::random(rng),
            turns: rng.sized(TURNS),
            seed: u32::try_from(rng.next() >> 32).unwrap_or(0),
        }
    }

    /// `turns` edges of `label`, each from one of the first `spans.0` nodes to one of `spans.1`
    /// others, both at random.
    pub(crate) fn scattered(step: Step, label: u32, spans: (u32, u32), turns: u32) -> Self {
        let nodes = |first, span| Nodes {
            first,
            span,
            order: Order::Random,
            every: 1,
        };
        Self {
            steps: vec![step],
            lag: 0,
            label,
            labels: 1,
            from: nodes(0, spans.0),
            to: nodes(NODES / 2, spans.1),
            turns,
            seed: 7,
        }
    }

    /// The same edges, the first `turns` of them, with another step.
    pub(crate) fn then(&self, step: Step, turns: u32) -> Self {
        Self {
            steps: vec![step],
            turns: turns.min(self.turns),
            ..self.clone()
        }
    }

    /// The same edges, both ends of each among the first.
    pub(crate) fn within(mut self) -> Self {
        self.to = self.from;
        self.seed += 1;
        self
    }

    pub(crate) fn taken(&self) -> impl Iterator<Item = Taken> {
        (0..self.turns).flat_map(move |turn| {
            let back = turn.saturating_sub(self.lag);
            let turns = iter::once(turn).chain(iter::repeat(back));
            self.steps.iter().zip(turns).map(move |(&step, at)| Taken {
                step,
                label: (self.label + 3 * (turn % self.labels)) % LABELS,
                from: self.from.at(at, self.seed),
                to: self.to.at(at, !self.seed),
            })
        })
    }

    fn change(&mut self, rng: &mut Rng) {
        match rng.below(7) {
            0 => self.steps = some_steps(rng),
            1 => self.lag = rng.sized(4096),
            2 => self.label = some_label(rng),
            3 => self.labels = rng.sized(KINDS),
            4 => self.from.change(rng),
            5 => self.to.change(rng),
            _ => self.turns = rng.sized(TURNS),
        }
    }

    /// The phase with one thing about it plainer, each way there is.
    fn plainer(&self) -> Vec<Self> {
        let mut out: Vec<Self> = (0..self.steps.len())
            .filter(|_| self.steps.len() > 1)
            .map(|gone| {
                let mut phase = self.clone();
                phase.steps.remove(gone);
                phase
            })
            .collect();
        let changes: [fn(&mut Self); 10] = [
            |phase| phase.lag = 0,
            |phase| phase.labels = 1,
            |phase| phase.turns = (phase.turns / 2).max(1),
            |phase| phase.from.span = 1,
            |phase| phase.to.span = 1,
            |phase| phase.from.every = 1,
            |phase| phase.to.every = 1,
            |phase| phase.from.order = Order::Up,
            |phase| phase.to.order = Order::Up,
            |phase| phase.turns = (phase.turns / 8 * 7).max(1),
        ];
        for change in changes {
            let mut phase = self.clone();
            change(&mut phase);
            if phase != *self {
                out.push(phase);
            }
        }
        out
    }
}

impl fmt::Display for Phase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { turns, label, .. } = self;
        write!(f, "{turns} x {:?}", self.steps)?;
        if self.lag > 0 && self.steps.len() > 1 {
            write!(f, " ({} behind)", self.lag)?;
        }
        write!(f, ", label {label}")?;
        if self.labels > 1 {
            write!(f, " and {} more", self.labels - 1)?;
        }
        write!(f, ", from {} to {}", self.from, self.to)
    }
}

fn some_label(rng: &mut Rng) -> u32 {
    rng.pick(&[0, 1, 2])
}

/// One to three steps, half the time an addition first.
fn some_steps(rng: &mut Rng) -> Vec<Step> {
    let mut steps: Vec<Step> = (0..=rng.below(3)).map(|_| rng.pick(&Step::ALL)).collect();
    if rng.once_in(2) {
        steps[0] = Step::Add;
    }
    steps
}

/// The phases a graph goes through, one after another, from no edges on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Sequence(Vec<Phase>);

impl Sequence {
    pub(crate) fn new(phases: Vec<Phase>) -> Self {
        Self(phases)
    }

    pub(crate) fn random(rng: &mut Rng) -> Self {
        Self((0..=rng.below(5)).map(|_| Phase::random(rng)).collect())
    }

    pub(crate) fn phases(&self) -> &[Phase] {
        &self.0
    }

    /// The sequence changed in one to three places, now and then by a phase of `other`'s.
    pub(crate) fn changed(&self, other: &Self, rng: &mut Rng) -> Self {
        let mut phases = self.0.clone();
        for _ in 0..=rng.below(3) {
            let at = rng.below(phases.len());
            match rng.below(10) {
                0 => phases.insert(at, Phase::random(rng)),
                1 if phases.len() > 1 => {
                    phases.remove(at);
                }
                2 => phases.push(other.0[rng.below(other.0.len())].clone()),
                // Other steps on the edges of one phase, right after it or at the end.
                3 => {
                    let steps = some_steps(rng);
                    phases.insert(
                        at + 1,
                        Phase {
                            steps,
                            ..phases[at].clone()
                        },
                    );
                }
                4 => {
                    let step = rng.pick(&[Step::Remove, Step::Remove, Step::RemoveUndirected]);
                    let turns = rng.sized(phases[at].turns);
                    phases.push(phases[at].then(step, turns));
                }
                // One phase on the edges of another.
                5 => {
                    let edges = phases[rng.below(phases.len())].clone();
                    phases[at] = Phase {
                        steps: phases[at].steps.clone(),
                        lag: phases[at].lag,
                        turns: phases[at].turns,
                        ..edges
                    };
                }
                _ => phases[at].change(rng),
            }
            phases.truncate(PHASES);
        }
        Self(phases)
    }

    /// The sequence without one of its phases or with one plainer, each way there is.
    pub(crate) fn plainer(&self) -> Vec<Self> {
        let mut out = Vec::new();
        for (at, phase) in self.0.iter().enumerate() {
            if self.0.len() > 1 {
                let mut phases = self.0.clone();
                phases.remove(at);
                out.push(Self(phases));
            }
            for plain in phase.plainer() {
                let mut phases = self.0.clone();
                phases[at] = plain;
                out.push(Self(phases));
            }
        }
        out
    }
}

impl fmt::Display for Sequence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0
            .iter()
            .try_for_each(|phase| writeln!(f, "    {phase}"))
    }
}
