// LiveGraph (thu-pacman/LiveGraph, VLDB'20): a transactional edge log. One transaction per edge,
// committed with its default `commit()`, which waits for the group-commit epoch. No WAL file.
#include "bench.hpp"
#include "core/livegraph.hpp"

struct G {
  livegraph::Graph g;
  livegraph::Transaction* rtx = nullptr;
  explicit G(uint32_t n) {
    auto tx = g.begin_batch_loader();
    for (uint32_t i = 0; i < n; i++) tx.new_vertex();
    tx.commit();
  }
  void insert(uint32_t u, uint32_t v) {
    auto tx = g.begin_transaction();
    std::string_view none;
    tx.put_edge(u, 0, v, none);
    tx.put_edge(v, 0, u, none);
    tx.commit();
  }
  void remove(uint32_t u, uint32_t v) {
    auto tx = g.begin_transaction();
    tx.del_edge(u, 0, v);
    tx.del_edge(v, 0, u);
    tx.commit();
  }
  void finish() {
    g.begin_transaction().commit(true);
    rtx = new livegraph::Transaction(g.begin_read_only_transaction());
  }
  template <class F>
  void neigh(uint32_t u, F&& f) {
    for (auto it = rtx->get_edges(u, 0); it.valid(); it.next()) f((uint32_t)it.dst_id());
  }
};

int main(int, char** argv) {
  Edges E = load(argv[1]);
  long r0 = rss_kb();
  G g(E.n);
  run("livegraph", g, E, r0);
}
