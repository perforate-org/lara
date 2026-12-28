# Gates for `lara-graph`.

crate := "lara-graph"
examples := "lara-graph-examples"
# The bench crate is a workspace of its own (see its Cargo.toml).
bench := "--manifest-path benches/ic/Cargo.toml"
# The comparison with other libraries is a workspace of its own too (benches/compare).
compare := "--manifest-path benches/compare/Cargo.toml"
# So is the count of what each operation costs (benches/cost).
cost := "--manifest-path benches/cost/Cargo.toml"
# And how that cost grows, checked by landaulet (benches/growth), of which this commit is used.
growth := "--manifest-path benches/growth/Cargo.toml"
growth_rev := "69c4e36596e7de27a4925d9299de0185984135f5"

# Every gate; CI and pre-commit run this.
gate: fmt clippy test doc deslop smells unproved loops

fmt:
    cargo fmt -p {{crate}} -p {{examples}} --check
    cargo fmt {{bench}} --check
    cargo fmt {{compare}} --check
    cargo fmt {{cost}} --check
    cargo fmt {{growth}} --check

clippy:
    cargo clippy -p {{crate}} --all-targets --all-features -- -D warnings
    cargo clippy -p {{crate}} --all-targets -- -D warnings
    cargo clippy -p {{examples}} --all-targets -- -D warnings
    cargo clippy {{bench}} --all-targets --locked -- -D warnings

# The comparison with other libraries (benches/compare) builds and is lint-clean. Not part of the
# gate, whose run it would lengthen by building every library compared; CI runs it as a job of
# its own.
compare-check:
    cargo clippy {{compare}} --all-targets --locked -- -D warnings

# What each operation costs at each degree (benches/cost) builds and is lint-clean; a CI job of its
# own as well.
cost-check:
    cargo clippy {{cost}} --all-targets --locked -- -D warnings

# No operation grows faster with a node's edges than it declares, or costs over 5% more than when
# `benches/growth/costs.json` was recorded. Needs Linux with Valgrind, and the command
# (`just growth-install`); a CI job of its own, whose C library the record is of.
growth: growth-build
    landaulet measure --against benches/growth/costs.json -- benches/growth/target/release/lara-graph-growth

# Records what the operations cost now, for a change that is meant to cost more. Look at the diff.
growth-record: growth-build
    landaulet measure --record benches/growth/costs.json -- benches/growth/target/release/lara-graph-growth

# From its directory, for the compiler that is pinned there.
growth-build:
    cd benches/growth && cargo clippy --release --locked -- -D warnings
    cd benches/growth && cargo build --release --locked

growth-install:
    cargo install --locked --git https://github.com/perforate-org/landaulet --rev {{growth_rev}} landaulet-cli

# The modules' documentation is the specification: every link in it must resolve.
doc:
    RUSTDOCFLAGS="-D warnings" cargo doc -p {{crate}} --all-features --document-private-items --no-deps

# Architecture: modules depend one way, stay deep, and keep their fields to themselves
# (deslop-please: `cargo install deslop-please`).
deslop:
    deslop-please {{crate}} --all-features

# What Verus does not prove is listed in `scripts/unproved.txt`: code that leaves the proofs shows
# in that list's diff, to be argued for in the README's "Not proved" or proved instead.
unproved:
    python3 -B scripts/unproved.py check

# Every loop shows what bounds it on any bytes, a graph opened on trust's included: a constant, a
# slice in memory, the node count, fuel or a cap from the memory's size (`scripts/loops.py`).
loops:
    python3 -B scripts/loops.py check

# Proofs over every input of the persistent codecs (`#[cfg(kani)] mod proofs`). Needs Kani
# (`cargo install --locked kani-verifier && cargo kani setup`); not part of the gate.
kani:
    cargo kani -p {{crate}}

# Verus proofs of the store: linear span tokens keep every extent disjoint, the page and
# slab free lists and the node table match the memory's bytes, and every write is checked for
# room before it starts, and a checked open that reads them all back proves the store well formed
# with nothing taken on trust; a hub leaf's merge keeps it sorted and keeps its edges, and searches of a
# sorted run find the first target not below the one sought; a search by target and value finds an
# edge carrying that value wherever the bucket holds one, so that both halves of one edge change
# together; inserting into or removing from a
# sorted run keeps it ascending and changes its multiset by that edge alone; and the graph: every
# node's buckets stay right and apart, the out-buckets hold the same multiset of edges as the
# in-buckets, and adding, removing and changing an edge, adding a node and declaring a width change
# that multiset as they say; and the reads hand out exactly a node's edges of a label, in storage
# order, or ascending when sorted.
# Needs the pinned Verus stack (`sh scripts/setup-verus-stack.sh`); not part of the gate.
verus:
    sh scripts/verus-0.2026.10.18 cargo verus verify -p {{crate}} --features verus -- --triggers-mode silent

test:
    cargo test -p {{crate}} --all-features

# Duplication and complexity (thresholds in `.qlty/qlty.toml`). `qlty smells` exits 0 even with
# findings, so the gate counts the SARIF results and prints them before failing. qlty's own
# `[[ignore]]` does not reach smells, so the one exception is named here:
# `LowLevel::visit_range(node, label, direction, range, order, f)` takes six parameters, as a
# host's planner hands in the key, the range and the order apart.
smells:
    #!/usr/bin/env bash
    set -euo pipefail
    count=$(qlty smells --all --sarif --no-upgrade-check | jq '[.runs[].results[]
        | select((.ruleId == "qlty:function-parameters"
            and .locations[0].physicalLocation.artifactLocation.uri == "crates/lara-graph/src/graph/valued/low_level.rs"
            and (.message.text | endswith(": visit_range"))) | not)] | length')
    if [ "$count" -ne 0 ]; then
        qlty smells --all --no-snippets --no-upgrade-check
        echo "qlty: $count smell(s)" >&2
        exit 1
    fi

# Dependencies: known vulnerabilities, licenses that fit MIT OR Apache-2.0, and crates.io as the
# only source (`deny.toml`; `cargo install --locked cargo-deny`).
deny:
    cargo deny check

# The public API breaks nothing since the last release tag (`v*`) unless the version says so
# (`cargo install --locked cargo-semver-checks`). Every feature a user can enable; `verus` is for
# the proofs only. Before the first tag there is nothing to compare with.
semver:
    #!/usr/bin/env bash
    set -euo pipefail
    tag=$(git describe --tags --abbrev=0 --match 'v*' 2>/dev/null || true)
    if [ -z "$tag" ]; then
        echo "semver: no release tag (v*) yet, nothing to compare with"
        exit 0
    fi
    cargo semver-checks -p {{crate}} --baseline-rev "$tag" \
        --only-explicit-features --features std,mmap,petgraph,ic-stable-structures

# Undefined behaviour under Miri: the prefetch hint and every read and write of the heap memory,
# through tests that cover values of each kind, clones and failed writes. The whole suite would
# take hours under Miri. Needs a nightly with the miri component.
miri:
    cargo +nightly miri test -p {{crate}} --test clone --test failed_writes --test value_kinds

# Mutation testing: does a test fail, or a proof, when the code changes? `scripts/mutants.py`
# splits the crate's mutants: those in a function Verus verifies against a specification are the
# proofs' (about 8000), the others the tests' (about 700). `.cargo/mutants.toml` sets how the tests
# run (`cargo install --locked cargo-mutants cargo-nextest`), at about half a minute a mutant;
# `just mutants 0/4` runs one of CI's four shards here, and `just mutants` all of them. A mutant
# can allocate without end, so each process may hold no more than 3 GiB of address space: such a
# mutant fails its tests, instead of taking the machine down (which stopped CI's runners). The
# limit is per process and nextest runs a test per thread, so four hung tests on CI's four threads
# stay under its 16 GiB; at 8 GiB they did not (an iterator that never moves on, collected). The
# suite and the build need under 2 GiB. The run's outcomes are judged after it
# (`scripts/mutants.py judge`).
mutants shard="0/1":
    python3 -B scripts/mutants.py split
    -ulimit -v 3145728 && cargo mutants -p {{crate}} --config target/mutants/tests.toml --shard {{shard}}
    python3 -B scripts/mutants.py judge

# Fuzzing (`fuzz/`, needs nightly and `cargo install cargo-fuzz`): `target` (open_checked, open
# or models) for `seconds`. Without sanitizers: the library's only unsafe code is the memory seam,
# which Miri checks, and they slow each run about threefold. A failing input lands in
# fuzz/artifacts; `cargo +nightly fuzz run <target> <file>` runs it again. The target is the
# toolchain's own host: a cargo-fuzz built for another (such as CI's prebuilt musl one) would
# otherwise build for its own, whose standard library the toolchain does not have. Each run
# starts with the inputs once found failing, kept in fuzz/regressions, and adds new finds to
# fuzz/corpus only.
fuzz target="open_checked" seconds="60":
    mkdir -p fuzz/corpus/{{target}} fuzz/regressions/{{target}}
    cd fuzz && cargo +nightly fuzz run {{target}} -O -s none --target "$(rustc +nightly -vV | sed -n 's/^host: //p')" corpus/{{target}} regressions/{{target}} -- -max_total_time={{seconds}} -rss_limit_mb=2048 -malloc_limit_mb=1024 -len_control=0 -max_len=4096 -timeout=10

# The proofs' share, checked a window at a time: part `part` of the `count` mutants night `night`
# takes (the next `count` after night `night - 1`'s), each applied and its module verified, at
# about a minute each (needs the Verus stack, as `just verus`).
mutants-proved count="30" night="0" part="0/1":
    python3 -B scripts/mutants.py proved {{count}} {{night}} {{part}}

# Paper parts (`paper/`): numbers, tables and listings are read from the repository, so the root
# is the repository. `just paper watch` recompiles on every change, including a new canbench run.
paper mode="compile":
    typst {{mode}} --root . paper/main.typ paper/main.pdf

# Use the repository's git hooks (`.githooks`): format and lints before a commit, the gate before a
# push. Once per clone.
hooks:
    git config core.hooksPath .githooks
