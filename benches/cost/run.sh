#!/bin/sh
# What lara-graph's operations cost at each degree: `degrees.txt` and `worst.txt` in the directory
# given (default `target/cost`). With a second directory, an earlier run's, what changed since.
set -eu
out=${1:-target/cost}
before=${2:-}
mkdir -p "$out"
out=$(cd "$out" && pwd)
[ -z "$before" ] || before=$(cd "$before" && pwd)
cd "$(dirname "$0")"

cargo build --quiet --release --locked --lib --target wasm32-unknown-unknown
cargo build --quiet --profile runner --locked --bin lara-graph-cost
cost=target/runner/lara-graph-cost
wasm=target/wasm32-unknown-unknown/release/lara_graph_cost.wasm

for table in degrees worst; do
    "$cost" "$table" "$wasm" >"$out/$table.txt"
    if [ -n "$before" ]; then
        "$cost" compare "$before/$table.txt" "$out/$table.txt"
    fi
done
echo "wrote $out/degrees.txt and $out/worst.txt"
