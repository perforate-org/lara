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

// One Kronecker edge: each of `scale` bits picks a quadrant, then ids are shuffled by `perm`.
static uint64_t kronecker(int scale, const std::vector<uint32_t>& perm, std::mt19937_64& r) {
  std::uniform_real_distribution<double> U(0, 1);
  uint64_t u = 0, v = 0;
  for (int b = 0; b < scale; b++) {
    double x = U(r);
    int ub = x >= 0.76, vb = (x >= 0.57 && x < 0.76) || x >= 0.95;
    u |= (uint64_t)ub << b;
    v |= (uint64_t)vb << b;
  }
  return (uint64_t)perm[u] << 32 | perm[v];
}

static void write(const char* path, uint32_t nodes, const std::vector<uint64_t>& es) {
  FILE* f = fopen(path, "wb");
  uint64_t count = es.size();
  fwrite(&nodes, 4, 1, f);
  fwrite(&count, 8, 1, f);
  for (uint64_t x : es) {
    uint32_t pair[2] = {(uint32_t)(x >> 32), (uint32_t)x};
    fwrite(pair, 4, 2, f);
  }
  fclose(f);
}

int main(int argc, char** argv) {
  if (argc != 5) {
    fprintf(stderr, "usage: gen (kron|uniform) <scale> <edge factor> <out>\n");
    return 2;
  }
  bool kron = !strcmp(argv[1], "kron");
  int scale = atoi(argv[2]);
  uint64_t n = 1ull << scale, m = n * atoi(argv[3]);
  std::mt19937_64 r(42);
  std::vector<uint32_t> perm(n);
  for (uint64_t i = 0; i < n; i++) perm[i] = i;
  std::shuffle(perm.begin(), perm.end(), r);
  std::vector<uint64_t> es;
  es.reserve(m);
  for (uint64_t k = 0; k < m; k++) {
    uint64_t e = kron ? kronecker(scale, perm, r) : (r() % n) << 32;
    if (!kron) e |= r() % n;
    if (e >> 32 != (e & 0xffffffff)) es.push_back(e);
  }
  std::sort(es.begin(), es.end());
  es.erase(std::unique(es.begin(), es.end()), es.end());
  std::shuffle(es.begin(), es.end(), r);
  write(argv[4], n, es);
  printf("n=%u m=%lu\n", (uint32_t)n, (uint64_t)es.size());
}
