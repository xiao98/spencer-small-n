/* Sampled version of the annealer, for cubes too large to scan (n up to 32).
   The objective is the number of uncovered points in a fixed random sample of S points
   of Q_n, so a result of 0 here is only a candidate that must then be checked exactly.
   Rows: sign vectors of length n; if cyl=1 each row has one zero coordinate (movable).
   A point is covered by a row iff its distance on the active coordinates is <= r or
   >= (number of active coordinates) - r.
   Usage: sa_samp n r rows cyl log2S seed iters [T0 T1]                                */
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
    int n = atoi(argv[1]), r = atoi(argv[2]), rows = atoi(argv[3]), cyl = atoi(argv[4]);
    uint32_t S = 1u << atoi(argv[5]);
    uint64_t seed = strtoull(argv[6], 0, 10); long iters = atol(argv[7]);
    double T0 = argc > 8 ? atof(argv[8]) : S / 4000.0, T1 = argc > 9 ? atof(argv[9]) : 0.3;
    int act = n - cyl, hi = act - r;
    s[0] = seed * 0x9E3779B97F4A7C15ull + 1; s[1] = seed ^ 0xD1B54A32D192ED03ull;
    for (int i = 0; i < 20; i++) rnd();
    uint32_t mask = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
    uint32_t *X = malloc((size_t)S * sizeof *X);
    for (uint32_t i = 0; i < S; i++) X[i] = (uint32_t)rnd() & mask;
    uint8_t *cnt = calloc(S, 1);
    uint32_t *C = malloc(rows * 4), *Z = malloc(rows * 4), *bC = malloc(rows * 4), *bZ = malloc(rows * 4);
    for (int i = 0; i < rows; i++) {
        C[i] = (uint32_t)rnd() & mask; Z[i] = cyl ? mask ^ (1u << (rnd() % n)) : mask;
        for (uint32_t k = 0; k < S; k++) { int d = __builtin_popcount((X[k] ^ C[i]) & Z[i]); cnt[k] += (d <= r) | (d >= hi); }
    }
    long unc = 0; for (uint32_t k = 0; k < S; k++) unc += cnt[k] == 0;
    long bestu = unc; memcpy(bC, C, rows * 4); memcpy(bZ, Z, rows * 4);
    for (long it = 0; it < iters && bestu > 0; it++) {
        double T = T0 * pow(T1 / T0, (double)it / iters);
        int i = rnd() % rows; uint32_t c = C[i], z = Z[i], c2 = c ^ (1u << (rnd() % n)), z2 = z;
        if (cyl && rnd() % 4 == 0) z2 = mask ^ (1u << (rnd() % n));
        long delta = 0;
        for (uint32_t k = 0; k < S; k++) {
            int d = __builtin_popcount((X[k] ^ c) & z), e = __builtin_popcount((X[k] ^ c2) & z2);
            int a = (d <= r) | (d >= hi), b = (e <= r) | (e >= hi);
            delta += (a & !b & (cnt[k] == 1)) - (b & !a & (cnt[k] == 0));
        }
        if (delta <= 0 || urand() < exp(-delta / T)) {
            for (uint32_t k = 0; k < S; k++) {
                int d = __builtin_popcount((X[k] ^ c) & z), e = __builtin_popcount((X[k] ^ c2) & z2);
                cnt[k] += ((e <= r) | (e >= hi)) - ((d <= r) | (d >= hi));
            }
            C[i] = c2; Z[i] = z2; unc += delta;
            if (unc < bestu) { bestu = unc; memcpy(bC, C, rows * 4); memcpy(bZ, Z, rows * 4); }
        }
        if (it % (iters / 10 + 1) == 0) { printf("it %ld T %.2f unc %ld best %ld\n", it, T, unc, bestu); fflush(stdout); }
    }
    printf("n %d r %d rows %d cyl %d seed %llu BEST uncovered %ld of sample %u = %.4f%%\ncentres:", n, r, rows, cyl,
           (unsigned long long)seed, bestu, S, 100.0 * bestu / S);
    for (int i = 0; i < rows; i++) printf(" %u/%d", bC[i], cyl ? __builtin_ctz(~bZ[i]) : -1);
    printf("\n");
    return 0;
}
