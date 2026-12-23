// RadixGraph (ForwardStar/RadixGraph, SIGMOD'26): a radix tree over node ids and, per node, one
// array of weighted edges whose first half is a snapshot and whose second half is a log. An
// insert appends to the log without looking for the edge; a full log is merged into a new array.
//
// `radixgraph <edges>` reads right after the inserts through `GetNeighbours`, which drops
// superseded log entries as it goes. `radixgraph <edges> compacted` first merges every log with
// `CreateSnapshots`, as its README advises before a read-heavy phase, then walks each snapshot in
// place, which spares it the copy its own analytics make.
//
// `threads` after these times the reads over several threads instead.
//
// Its optional multi-versioning (`is_mixed_workloads`) stays off, the default. The nodes are made
// first, in order, so that a node's place in its table is its id and reads skip the radix tree.
#include "radixgraph.h"
#include "threads.hpp"

static int bits(uint32_t n) {
  int b = 1;
  while ((1ull << b) < n) b++;
  return b;
}

struct G {
  RadixGraph g;
  bool compact;
  G(uint32_t n, bool compact, int threads) : g(n, bits(n), threads), compact(compact) {
    for (uint32_t i = 0; i < n; i++) {
      if (g.vertex_index->RetrieveVertex(i, true)->idx != (int)i) {
        fprintf(stderr, "radixgraph: node %u is not at its own place\n", i);
        exit(1);
      }
    }
  }
  void insert(uint32_t u, uint32_t v) {
    g.InsertEdge(u, v, 1);
    g.InsertEdge(v, u, 1);
  }
  void remove(uint32_t u, uint32_t v) {
    g.DeleteEdge(u, v);
    g.DeleteEdge(v, u);
  }
  void finish() {
    if (compact) g.CreateSnapshots();
  }
  template <class F>
  void neigh(uint32_t u, F&& f) {
    if (compact) {
      WeightedEdgeArray* a = g.vertex_index->vertex_table[u].next.load(std::memory_order_relaxed);
      int count = a->snapshot_deg.load(std::memory_order_relaxed);
      for (int i = 0; i < count; i++) f((uint32_t)a->edge[i].idx);
      return;
    }
    static thread_local std::vector<WeightedEdge> out;
    out.clear();
    g.GetNeighboursByOffset(u, out);
    for (auto& e : out) f((uint32_t)e.idx);
  }
};

int main(int argc, char** argv) {
  Edges E = load(argv[1]);
  bool compact = asked(argc, argv, "compacted"), threads = asked(argc, argv, "threads");
  const char* name = compact ? "radixgraph (compacted)" : "radixgraph";
  long r0 = rss_kb();
  G g(E.n, compact, threads ? omp_get_num_procs() : 1);
  threads ? run_threads(name, g, E) : run(name, g, E, r0);
}
