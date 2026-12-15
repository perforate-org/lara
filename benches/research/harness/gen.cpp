// Writes a graph's edges for the driver: gen (kron|uniform) <scale> <edge factor> <out>.
// kron is Graph500's Kronecker generator (A=0.57, B=C=0.19) with node ids shuffled; uniform
// draws both ends uniformly. Self-loops and repeated (u,v) pairs are dropped and the edges
// shuffled; reverse pairs (v,u) stay.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>

int main(int argc, char** argv) {
  if (argc != 5) {
    fprintf(stderr, "usage: gen (kron|uniform) <scale> <edge factor> <out>\n");
    return 2;
  }
  bool kron = !strcmp(argv[1], "kron");
  int scale = atoi(argv[2]);
  uint64_t n = 1ull << scale, m = n * atoi(argv[3]);
  std::mt19937_64 r(42);
  std::uniform_real_distribution<double> U(0, 1);
  std::vector<uint32_t> perm(n);
  for (uint64_t i = 0; i < n; i++) perm[i] = i;
  std::shuffle(perm.begin(), perm.end(), r);
  std::vector<uint64_t> es;
  es.reserve(m);
  for (uint64_t k = 0; k < m; k++) {
    uint64_t u = 0, v = 0;
    if (kron) {
      for (int b = 0; b < scale; b++) {
        double x = U(r);
        int ub = x >= 0.76, vb = (x >= 0.57 && x < 0.76) || x >= 0.95;
        u |= (uint64_t)ub << b;
        v |= (uint64_t)vb << b;
      }
      u = perm[u];
      v = perm[v];
    } else {
      u = r() % n;
      v = r() % n;
    }
    if (u != v) es.push_back(u << 32 | v);
  }
  std::sort(es.begin(), es.end());
  es.erase(std::unique(es.begin(), es.end()), es.end());
  std::shuffle(es.begin(), es.end(), r);
  FILE* f = fopen(argv[4], "wb");
  uint64_t count = es.size();
  uint32_t nodes = n;
  fwrite(&nodes, 4, 1, f);
  fwrite(&count, 8, 1, f);
  for (uint64_t x : es) {
    uint32_t pair[2] = {(uint32_t)(x >> 32), (uint32_t)x};
    fwrite(pair, 4, 2, f);
  }
  fclose(f);
  printf("n=%u m=%lu\n", nodes, count);
}
