// Teseo (cwida/teseo, VLDB'21): a transactional sparse packed-memory array. One transaction per
// edge; an edge already there (a reverse pair of the input) is rolled back and counted. Its node
// ids start from 1.
#include "bench.hpp"
#include "teseo.hpp"

struct G {
  teseo::Teseo db;
  uint64_t dup = 0;
  teseo::Transaction* rtx = nullptr;
  teseo::Iterator* it = nullptr;
  explicit G(uint32_t n) {
    auto tx = db.start_transaction();
    for (uint32_t i = 0; i < n; i++) tx.insert_vertex(i + 1);
    tx.commit();
  }
  void insert(uint32_t u, uint32_t v) {
    auto tx = db.start_transaction();
    try {
      tx.insert_edge(u + 1, v + 1, 1.0);
      tx.commit();
    } catch (teseo::Exception&) {
      dup++;
      tx.rollback();
    }
  }
  // The reads' iterator is closed first: a writer waits for as long as it is open.
  void remove(uint32_t u, uint32_t v) {
    delete std::exchange(it, nullptr);
    delete std::exchange(rtx, nullptr);
    auto tx = db.start_transaction();
    try {
      tx.remove_edge(u + 1, v + 1);
      tx.commit();
    } catch (teseo::Exception&) {
      tx.rollback();
    }
  }
  void finish() {
    fprintf(stderr, "teseo: %lu edges already there\n", dup);
    rtx = new teseo::Transaction(db.start_transaction(true));
    it = new teseo::Iterator(rtx->iterator());
  }
  template <class F>
  void neigh(uint32_t u, F&& f) {
    it->edges(u + 1, false, [&](uint64_t d, double) {
      f((uint32_t)(d - 1));
      return true;
    });
  }
};

int main(int, char** argv) {
  Edges E = load(argv[1]);
  long r0 = rss_kb();
  G g(E.n);
  run("teseo", g, E, r0);
}
