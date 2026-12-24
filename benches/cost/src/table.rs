//! What the commands print, and the comparison of two outputs.

use std::error::Error;
use std::fmt::Debug;
use std::fs;

use lara_graph_cost::Op;

/// One line for each band of degrees, each four times as wide as the one before; `costs[d]` is
/// what the operation took between the degrees `d` and `d + 1`.
pub(crate) fn bands(op: Op, order: impl Debug, costs: &[u64]) {
    let mut low = 1;
    while low <= costs.len() {
        let high = (low * 4 - 1).min(costs.len());
        let band = &costs[low - 1..high];
        let mean = band.iter().sum::<u64>() / band.len() as u64;
        let worst = band.iter().enumerate().max_by_key(|&(_, cost)| cost);
        if let Some((at, cost)) = worst {
            println!(
                "{op:?}\t{order:?}\t{low}-{high}\t{mean}\t{cost}\t{}",
                low + at
            );
        }
        low = high + 1;
    }
}

/// Prints the lines of two outputs of one command whose first count differs, by how much.
pub(crate) fn compare(before: &str, after: &str) -> Result<(), Box<dyn Error>> {
    let (before, after) = (fs::read_to_string(before)?, fs::read_to_string(after)?);
    for (was, now) in before.lines().zip(after.lines()) {
        let (Some((name, was)), Some((other, now))) = (first_count(was), first_count(now)) else {
            continue;
        };
        if name != other {
            return Err(format!("`{name}` against `{other}`: not one command's outputs").into());
        }
        if was != now {
            let change = (now.parse::<f64>()? / was.parse::<f64>()? - 1.0) * 100.0;
            println!("{name}\t{was} -> {now}\t{change:+.1}%");
        }
    }
    Ok(())
}

/// A line's name and its first count: the instructions of `degrees`, the mean of `worst`.
/// `None` for the header.
fn first_count(line: &str) -> Option<(String, &str)> {
    let fields: Vec<&str> = line.split('\t').collect();
    // `worst` names a line by three fields, `degrees` by two.
    let names = if fields.len() == 6 { 3 } else { 2 };
    let count = fields
        .get(names)
        .filter(|count| count.parse::<u64>().is_ok())?;
    Some((fields.get(..names)?.join(" "), count))
}
