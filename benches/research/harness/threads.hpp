// The reads over several threads that share the structure, no write running. Its `neigh` must
// bear being called from OpenMP threads at once. Each figure is the least of three rounds, the
// thread counts taking turns within a round. lara's side is
// `benches/compare/src/research/threads.rs`.
#pragma once
#include "bench.hpp"
#include <array>
#include <atomic>
#include <omp.h>

constexpr int CHUNK = 1024;

// The neighbours of every node of `q`, summed.
template <class G>
uint64_t hop_threads(G& g, int threads, const std::vector<uint32_t>& q) {
  uint64_t sum = 0;
#pragma omp parallel for num_threads(threads) schedule(dynamic, CHUNK) reduction(+ : sum)
  for (size_t i = 0; i < q.size(); i++) {
    uint64_t s = 0;
    g.neigh(q[i], [&](uint32_t v) { s += v; });
    sum += s;
  }
  return sum;
}

// Breadth-first search from `src`, level by level; how many nodes it reaches.
template <class G>
uint64_t bfs_threads(G& g, int threads, uint32_t n, uint32_t src) {
  constexpr uint32_t UNSEEN = ~0u;
  std::vector<std::atomic<uint32_t>> level(n);
  for (auto& l : level) l.store(UNSEEN, std::memory_order_relaxed);
  level[src].store(0, std::memory_order_relaxed);
  std::vector<uint32_t> frontier{src};
  uint64_t reached = 1;
  for (uint32_t depth = 1; !frontier.empty(); depth++) {
    std::vector<uint32_t> next;
#pragma omp parallel num_threads(threads)
    {
      std::vector<uint32_t> found;
#pragma omp for schedule(dynamic, CHUNK) nowait
      for (size_t i = 0; i < frontier.size(); i++) {
        g.neigh(frontier[i], [&](uint32_t v) {
          uint32_t seen = level[v].load(std::memory_order_relaxed);
          if (seen == UNSEEN &&
              level[v].compare_exchange_strong(seen, depth, std::memory_order_relaxed))
            found.push_back(v);
        });
      }
#pragma omp critical
      next.insert(next.end(), found.begin(), found.end());
    }
    frontier.swap(next);
    reached += frontier.size();
  }
  return reached;
}

// Ten pull iterations of PageRank; the ranks' sum.
template <class G>
double pagerank_threads(G& g, int threads, const std::vector<uint32_t>& deg) {
  size_t n = deg.size();
  std::vector<double> rank(n, 1.0 / n), share(n);
  for (int it = 0; it < 10; it++) {
    for (size_t u = 0; u < n; u++) share[u] = 0.85 * rank[u] / std::max(deg[u], 1u);
#pragma omp parallel for num_threads(threads) schedule(dynamic, CHUNK)
    for (size_t u = 0; u < n; u++) {
      double sum = 0.15 / n;
      g.neigh(u, [&](uint32_t v) { sum += share[v]; });
      rank[u] = sum;
    }
  }
  double total = 0;
  for (double r : rank) total += r;
  return total;
}

// Inserts every edge on one thread, then times the reads over 1, 2, 4... threads, as many as
// the machine runs at once.
template <class G>
void run_threads(const char* name, G& g, const Edges& E) {
  std::vector<double> lat;
  insert_all(g, E, lat);
  g.finish();
  std::vector<uint32_t> deg = degrees(g, E.n);
  uint32_t src = std::max_element(deg.begin(), deg.end()) - deg.begin();
  std::mt19937 r(7);
  std::vector<uint32_t> q(1000000);
  for (auto& x : q) x = r() % E.n;
  std::vector<int> counts;
  for (int t = 1; t <= omp_get_num_procs(); t *= 2) counts.push_back(t);
  std::vector<std::array<double, 3>> least(counts.size(), {1e30, 1e30, 1e30});
  for (int round = 0; round < 3; round++) {
    for (size_t i = 0; i < counts.size(); i++) {
      double a = now();
      uint64_t sum = hop_threads(g, counts[i], q);
      double b = now();
      uint64_t reached = bfs_threads(g, counts[i], E.n, src);
      double c = now();
      double total = pagerank_threads(g, counts[i], deg);
      double d = now();
      double took[3] = {b - a, c - b, d - c};
      for (int k = 0; k < 3; k++) least[i][k] = std::min(least[i][k], took[k]);
      fprintf(stderr, "%s: %d threads, %lu %lu %.6f\n", name, counts[i], sum, reached, total);
    }
  }
  for (size_t i = 0; i < counts.size(); i++)
    printf(
        "{\"lib\":\"%s\",\"m\":%lu,\"threads\":%d,\"hop1_ns\":%.1f,\"bfs_ms\":%.1f,"
        "\"pr10_ms\":%.1f}\n",
        name, E.m(), counts[i], least[i][0] / q.size() * 1e9, least[i][1] * 1e3,
        least[i][2] * 1e3);
}
