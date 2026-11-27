/* Search for `rows` sign vectors in {0,1}^n whose radius-r balls, together with the
   antipodal balls, cover Q_n.  Equivalent: an n x n +-1 matrix with disc >= n - 2r.
   Simulated annealing on the number of uncovered antipodal classes.
   Each row has one zero coordinate z_i (free to move): covered iff the distance on the
   other n-1 coordinates is <= r or >= n-1-r.  Usage: sa_cyl n r rows seed iters      */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static uint64_t s[2];
static inline uint64_t rnd(void) {
    uint64_t a = s[0], b = s[1]; s[0] = b; a ^= a << 23;
    s[1] = a ^ b ^ (a >> 17) ^ (b >> 26); return s[1] + b;
}
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

int main(int argc, char **argv) {
    int n = atoi(argv[1]), r = atoi(argv[2]), rows = atoi(argv[3]);
    uint64_t seed = strtoull(argv[4], 0, 10); long iters = atol(argv[5]);
    uint32_t U = 1u << (n - 1);
    double T0 = argc > 6 ? atof(argv[6]) : U / 2000.0, T1 = argc > 7 ? atof(argv[7]) : 0.3;
    s[0] = seed * 0x9E3779B97F4A7C15ull + 1; s[1] = seed ^ 0xD1B54A32D192ED03ull;
    for (int i = 0; i < 20; i++) rnd();
    uint8_t *cnt = calloc(U, 1);
    uint32_t *C = malloc(rows * sizeof *C), *best = malloc(rows * sizeof *best);
    uint32_t *Z = malloc(rows * sizeof *Z), *bestZ = malloc(rows * sizeof *bestZ);
    uint32_t mask = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
    for (int i = 0; i < rows; i++) {
        C[i] = (uint32_t)rnd() & mask; Z[i] = mask ^ (1u << (rnd() % n));
        for (uint32_t x = 0; x < U; x++) { int d = __builtin_popcount((x ^ C[i]) & Z[i]); cnt[x] += (d <= r) | (d >= n - 1 - r); }
    }
    long unc = 0; for (uint32_t x = 0; x < U; x++) unc += cnt[x] == 0;
    long bestu = unc; memcpy(best, C, rows * sizeof *C); memcpy(bestZ, Z, rows * sizeof *Z);
    for (long it = 0; it < iters && bestu > 0; it++) {
        double T = T0 * pow(T1 / T0, (double)it / iters);
        int i = rnd() % rows; uint32_t c = C[i], c2 = c ^ (1u << (rnd() % n));
        uint32_t z = Z[i], z2 = z;
        if (rnd() % 4 == 0) { z2 = mask ^ (1u << (rnd() % n)); }
        if (c2 == c && z2 == z) continue;
        long delta = 0;
        for (uint32_t x = 0; x < U; x++) {
            int d = __builtin_popcount((x ^ c) & z), e = __builtin_popcount((x ^ c2) & z2);
            int a = (d <= r) | (d >= n - 1 - r), b = (e <= r) | (e >= n - 1 - r);
            delta += (a & !b & (cnt[x] == 1)) - (b & !a & (cnt[x] == 0));
        }
        if (delta <= 0 || urand() < exp(-delta / T)) {
            for (uint32_t x = 0; x < U; x++) {
                int d = __builtin_popcount((x ^ c) & z), e = __builtin_popcount((x ^ c2) & z2);
                cnt[x] += ((e <= r) | (e >= n - 1 - r)) - ((d <= r) | (d >= n - 1 - r));
            }
            C[i] = c2; Z[i] = z2; unc += delta;
            if (unc < bestu) { bestu = unc; memcpy(best, C, rows * sizeof *C); memcpy(bestZ, Z, rows * sizeof *Z); }
        }
        if (it % (iters / 20 + 1) == 0) { printf("it %ld T %.2f unc %ld best %ld\n", it, T, unc, bestu); fflush(stdout); }
    }
    printf("n %d r %d rows %d seed %llu BEST uncovered %ld of %u\ncentres:", n, r, rows, (unsigned long long)seed, bestu, U);
    for (int i = 0; i < rows; i++) printf(" %u/%d", best[i], __builtin_ctz(~bestZ[i]));
    printf("\n");
    return 0;
}
