# Gates for `lara-graph` and its rewrite, `lara-next`.

crate := "lara-graph"
next := "lara-next"
crates := "-p lara-graph -p lara-next"
# The bench crate is a workspace of its own (see its Cargo.toml).
bench := "--manifest-path crates/lara-graph-bench/Cargo.toml"

# Every gate; CI and pre-commit run this.
gate: fmt clippy test doc deslop smells

fmt:
    cargo fmt {{crates}} --check
    cargo fmt {{bench}} --check

clippy:
    cargo clippy {{crates}} --all-targets --all-features -- -D warnings
    cargo clippy -p {{next}} --all-targets -- -D warnings
    cargo clippy {{bench}} --all-targets --locked -- -D warnings

# The modules' documentation is the specification: every link in it must resolve.
doc:
    RUSTDOCFLAGS="-D warnings" cargo doc {{crates}} --all-features --document-private-items --no-deps

# Architecture: modules depend one way, stay deep, and keep their fields to themselves
# (deslop-please: `cargo install deslop-please`).
deslop:
    deslop-please {{crate}} --all-features
    deslop-please {{next}} --all-features

# Proofs over every input of the persistent codecs (`#[cfg(kani)] mod proofs`). Needs Kani
# (`cargo install --locked kani-verifier && cargo kani setup`); not part of the gate.
kani:
    cargo kani {{crates}}

# Verus proofs of the proved core: `bucket::rank` (how an edge's halves pair, and the counts that
# pair them), `bucket::compact::pick` (a compaction step), `bucket::target_index::bits` (the
# index's Rice and fixed-width codes round-trip), `bucket::target_index::tree` (the index tree's
# counts, selections and per-target queries, against the postings its leaves hold),
# `node::label_bucket_list::filter::rank` (where an exact key map places an entry),
# `bucket::paged::holes` (the index's hole counts), `store::page_store::layout` (where pages
# lie), `store::page_store::allocator` (allocation and release keep the directory well formed)
# and `store::page_store::directory` (the directory in the memory's bytes). Needs the pinned
# Verus stack (`sh scripts/setup-verus-stack.sh`); not part of the gate.
verus:
    sh scripts/verus-0.2026.10.18 cargo verus verify -p {{crate}} --features verus -- --triggers-mode silent
    just verus-next

# Verus proofs of `lara-next`'s store: linear span tokens keep every extent disjoint, the page and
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
# order, or ascending when sorted. Verifies `lara-graph` first (a dependency of the feature).
verus-next:
    sh scripts/verus-0.2026.10.18 cargo verus verify -p {{next}} --features verus -- --triggers-mode silent

# Includes the public API snapshot (`tests/public_api.rs`). The graph tests run again with
# `--cfg lara_compact`, on graphs whose node records list every bucket in the page store
# (`Compact`), in a target directory of their own so the flag does not rebuild the
# first run's.
test:
    cargo test -p {{crate}} --all-features
    cargo test -p {{next}} --all-features
    RUSTFLAGS="--cfg lara_compact" CARGO_TARGET_DIR=target/lara-compact cargo test -p {{crate}} --all-features --lib

# Duplication and complexity (thresholds in `.qlty/qlty.toml`). `qlty smells` exits 0 even with
# findings, so the gate counts the SARIF results and prints them before failing.
smells:
    #!/usr/bin/env bash
    set -euo pipefail
    count=$(qlty smells --all --sarif --no-upgrade-check | jq '[.runs[].results[]] | length')
    if [ "$count" -ne 0 ]; then
        qlty smells --all --no-snippets --no-upgrade-check
        echo "qlty: $count smell(s)" >&2
        exit 1
    fi

# Paper parts (`paper/`): numbers, tables and listings are read from the repository, so the root
# is the repository. `just paper watch` recompiles on every change, including a new canbench run.
paper mode="compile":
    typst {{mode}} --root . paper/main.typ paper/main.pdf

# Use the repository's git hooks (`.githooks`): format and lints before a commit, the gate before a
# push. Once per clone.
hooks:
    git config core.hooksPath .githooks

# Regenerate `tests/public-api.txt` after a deliberate API change; review the diff.
bless-api:
    UPDATE_EXPECT=1 cargo test -p {{crate}} --test public_api
