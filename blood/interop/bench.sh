#!/bin/sh
# Times this package beside the Rust crate: the same work on the same graphs, one process each, the
# two in turn. Prints each work's least time over the rounds, and fails where their answers differ.
#
#   interop/bench.sh [NODES] [EDGES] [ROUNDS]
#
# "checked" is the Rust crate built with overflow checks, which a Blood release build always has.
set -eu
cd "$(dirname "$0")/.."
nodes=${1:-100000} edges=${2:-1000000} rounds=${3:-5}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cargo build --quiet --release --manifest-path interop/Cargo.toml
cargo build --quiet --profile checked --manifest-path interop/Cargo.toml
blood build --release lara.bench.main -o "$work/blood" > /dev/null

for shape in skew ring labels; do
    for _ in $(seq "$rounds"); do
        for build in release checked; do
            "interop/target/$build/lara-bench" "$shape" "$nodes" "$edges" "$work/graph" | sed "s/^/$build /"
        done
        "$work/blood" "$shape" "$nodes" "$edges" "$work/graph" | sed 's/^/blood /'
    done > "$work/$shape"
    echo
    echo "$shape: $nodes nodes, $edges edges, least of $rounds"
    echo
    echo "| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |"
    echo "|---|---|---|---|---|"
    awk '
        $2 == "memory" { bytes[$1] = $3; next }
        !($2 in ops) { ops[$2] = $3; answer[$2] = $5; order[++n] = $2 }
        ops[$2] != $3 || answer[$2] != $5 { print $1 " answers otherwise in " $2; bad = 1 }
        !(($1, $2) in least) || $4 < least[$1, $2] { least[$1, $2] = $4 }
        END {
            for (i = 1; i <= n; i++) {
                w = order[i]
                r = least["release", w] / ops[w]; c = least["checked", w] / ops[w]; b = least["blood", w] / ops[w]
                printf "| %s | %.1f | %.1f | %.1f | %.2f |\n", w, r, c, b, b / r
            }
            r = bytes["release"] / 1048576; b = bytes["blood"] / 1048576
            printf "| memory, MiB | %.1f | %.1f | %.1f | %.2f |\n", r, bytes["checked"] / 1048576, b, b / r
            exit bad
        }' "$work/$shape"
done
