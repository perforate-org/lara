//! A search for sequences of steps that make one step dear. As `PerfFuzz` does, it keeps the
//! sequence that made each kind of step dearest so far and changes those, so a sequence that is bad
//! for one kind alone is not lost among those bad for others.

mod sequence;
mod trial;

use std::cmp::Reverse;
use std::collections::BTreeMap;

use lara_graph_cost::Step;

use crate::module::{Failure, Program};
use crate::rng::Rng;
use sequence::{Phase, Sequence};
use trial::{Costs, Kind, measure_all};

/// How many sequences are made from the ones kept before any of them is kept.
const ROUND: usize = 64;

/// How many sequences are measured at once where the first that will do is wanted.
const FEW: usize = 4;

/// How many kinds of each step are printed.
const SHOWN: usize = 3;

/// The dearest a kind has been, and in what.
struct Dearest {
    cost: u64,
    sequence: Sequence,
}

/// Runs `count` sequences and prints, for each step, the kinds furthest above what they take in
/// graphs of random edges, each with a sequence that makes it so, cut down.
pub(crate) fn search(wasm: &str, count: usize, seed: u64) -> Result<(), Failure> {
    let program = Program::load(wasm)?;
    let usual = usual(&program)?;
    let kept = dearest(&program, count, &mut Rng::new(seed.max(1)))?;
    let mut ranked: Vec<(u64, Kind, Dearest)> = kept
        .into_iter()
        .filter_map(|(kind, dearest)| {
            let percent = dearest.cost * 100 / usual_of(&usual, kind)?;
            Some((percent, kind, dearest))
        })
        .collect();
    ranked.sort_by_key(|&(percent, ..)| Reverse(percent));
    println!("step\toutcome\tvalues\tdegree\tdegree of other\tinstructions\tusual");
    let mut shown: BTreeMap<Step, usize> = BTreeMap::new();
    for (_, kind, dearest) in ranked {
        let shown = shown.entry(kind.step).or_default();
        if *shown < SHOWN {
            *shown += 1;
            let usual = usual_of(&usual, kind).unwrap_or_default();
            let Dearest { cost, sequence } = cut_down(&program, kind, dearest)?;
            print!("{kind}\t{cost}\t{usual}\n{sequence}");
        }
    }
    Ok(())
}

/// The dearest sequence of each kind among `count`.
fn dearest(
    program: &Program,
    count: usize,
    rng: &mut Rng,
) -> Result<BTreeMap<Kind, Dearest>, Failure> {
    let mut kept: BTreeMap<Kind, Dearest> = BTreeMap::new();
    let mut made = 0;
    while made < count {
        let parents: Vec<&Sequence> = kept.values().map(|dearest| &dearest.sequence).collect();
        let sequences: Vec<Sequence> = (made..count.min(made + ROUND))
            .map(|_| offspring(&parents, rng))
            .collect();
        made += sequences.len();
        let costs = measure_all(program, &sequences)?;
        for (sequence, costs) in sequences.iter().zip(costs) {
            keep(&mut kept, sequence, costs);
        }
    }
    Ok(kept)
}

/// A sequence made from two of `parents`, or now and then from none.
fn offspring(parents: &[&Sequence], rng: &mut Rng) -> Sequence {
    if parents.is_empty() || rng.once_in(10) {
        Sequence::random(rng)
    } else {
        rng.pick(parents).changed(rng.pick(parents), rng)
    }
}

/// Puts `sequence` in the place of each kind's dearest that it beats. Barely dearer is no news,
/// and would put one sequence in the place of all.
fn keep(kept: &mut BTreeMap<Kind, Dearest>, sequence: &Sequence, costs: Costs) {
    for (kind, cost) in costs {
        let beaten = kept.get(&kind);
        if beaten.is_none_or(|old| cost > old.cost + old.cost / 100) {
            let sequence = sequence.clone();
            kept.insert(kind, Dearest { cost, sequence });
        }
    }
}

/// What each kind of step takes in graphs of random edges: the median of its costs in graphs of
/// many shapes.
fn usual(program: &Program) -> Result<Costs, Failure> {
    let mut sequences = Vec::new();
    for label in 0..3 {
        for spans in (0..49).map(|k| (1 << (2 * (k / 7)), 1 << (2 * (k % 7)))) {
            for edges in [12_000, spans.0.max(spans.1).max(64)] {
                sequences.push(usual_directed(label, spans, edges));
                sequences.push(usual_undirected(label, spans, edges));
            }
        }
    }
    let mut all: BTreeMap<Kind, Vec<u64>> = BTreeMap::new();
    for costs in measure_all(program, &sequences)? {
        for (kind, cost) in costs {
            all.entry(kind).or_default().push(cost);
        }
    }
    Ok(all
        .into_iter()
        .map(|(kind, mut costs)| {
            costs.sort_unstable();
            (kind, costs[costs.len() / 2])
        })
        .collect())
}

/// Adds `edges` random edges, removes them, adds them again, reads them and removes them by the
/// lot.
fn usual_directed(label: u32, spans: (u32, u32), edges: u32) -> Sequence {
    let add = Phase::scattered(Step::Add, label, spans, edges);
    let then = |step| add.then(step, 200);
    Sequence::new(vec![
        add.clone(),
        add.then(Step::Remove, edges),
        add.clone(),
        then(Step::Contains),
        then(Step::Value),
        then(Step::SetValue),
        then(Step::Neighbors),
        then(Step::SortedNeighbors),
        then(Step::CommonNeighbors).within(),
        then(Step::Labels),
        then(Step::RemoveBetween),
        then(Step::Remove),
        then(Step::RemoveNode),
    ])
}

fn usual_undirected(label: u32, spans: (u32, u32), edges: u32) -> Sequence {
    let add = Phase::scattered(Step::AddUndirected, label, spans, edges);
    let remove = add.then(Step::RemoveUndirected, edges);
    Sequence::new(vec![add, remove])
}

/// What `kind` usually takes, or else the kind most like it.
fn usual_of(usual: &Costs, kind: Kind) -> Option<u64> {
    let like = |(&other, &cost): (&Kind, &u64)| Some((kind.apart(other)?, cost));
    let (_, cost) = usual.iter().filter_map(like).min()?;
    Some(cost.max(1))
}

/// The sequence made plainer for as long as `kind` stays nearly as dear.
fn cut_down(program: &Program, kind: Kind, found: Dearest) -> Result<Dearest, Failure> {
    let enough = found.cost - found.cost / 20;
    let mut dearest = found;
    loop {
        let next = first(program, dearest.sequence.plainer(), |costs| {
            costs.get(&kind).copied().filter(|&cost| cost >= enough)
        })?;
        match next {
            Some((sequence, cost)) => dearest = Dearest { cost, sequence },
            None => return Ok(dearest),
        }
    }
}

/// The first of `sequences` whose costs `accept` takes, with what it makes of them.
fn first<T>(
    program: &Program,
    mut sequences: Vec<Sequence>,
    accept: impl Fn(&Costs) -> Option<T>,
) -> Result<Option<(Sequence, T)>, Failure> {
    while !sequences.is_empty() {
        let rest = sequences.split_off(sequences.len().min(FEW));
        let costs = measure_all(program, &sequences)?;
        for (sequence, costs) in sequences.into_iter().zip(costs) {
            if let Some(accepted) = accept(&costs) {
                return Ok(Some((sequence, accepted)));
            }
        }
        sequences = rest;
    }
    Ok(None)
}
