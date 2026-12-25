#!/bin/sh
# Checks that this package and the Rust crate read and change each other's files: graphs are handed
# back and forth, both make the same changes to each, and what they print of it must be the same.
#
#   interop/run.sh [ROUNDS] [STEPS]
set -eu
cd "$(dirname "$0")/.."
rounds=${1:-6} steps=${2:-20000}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cargo build --quiet --release --manifest-path interop/Cargo.toml
rust=interop/target/release/lara-interop
blood build --release lara.tool.main -o "$work/lara" > /dev/null
blood_tool="$work/lara"

same() { # FILE...: both tools say the same of every file
    "$rust" dump "$1" > "$work/want"
    for file in "$@"; do
        for tool in "$rust" "$blood_tool"; do
            "$tool" dump "$file" > "$work/have"
            cmp "$work/want" "$work/have" || { echo "$tool says otherwise of $file"; exit 1; }
        done
    done
}

same ../crates/lara-graph/tests/fixtures/format_v1.lara
for seed in $(seq 1 "$rounds"); do
    from=-
    # Each writes a file from what the other wrote before.
    for turn in 1 2 3; do
        "$blood_tool" churn "$from" "$work/blood.lara" "$seed$turn" "$steps"
        "$rust" churn "$from" "$work/rust.lara" "$seed$turn" "$steps"
        same "$work/rust.lara" "$work/blood.lara"
        if [ $(((seed + turn) % 2)) = 0 ]; then from=$work/a.lara; cp "$work/blood.lara" "$from"
        else from=$work/a.lara; cp "$work/rust.lara" "$from"; fi
    done
    echo "round $seed: $(wc -l < "$work/want") facts agree"
done
