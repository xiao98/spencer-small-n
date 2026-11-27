/* Circulant search: is there g in {0,1}^L whose L cyclic shifts (and their complements)
   cover Q_L with radius R?  That is an L x L circulant +-1 matrix with disc >= L - 2R.
   Optional twist: negacyclic shifts (wrap-around bit is complemented).
   For every g, points x are tested in a scrambled order and g is dropped at the first
   uncovered x; the g that survive longest are reported.
   Usage: circ L R [nega=0]            (compile with -fopenmp)                      */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

int main(int argc, char **argv) {
    int L = atoi(argv[1]), R = atoi(argv[2]), nega = argc > 3 ? atoi(argv[3]) : 0;
    uint32_t U = 1u << (L - 1), mask = (1u << L) - 1;
    long found = 0; uint32_t bestg = 0, bestsurv = 0;
    #pragma omp parallel for schedule(dynamic, 1024)
    for (uint32_t g = 0; g < U; g++) {
        uint32_t rows[32]; uint32_t cur = g;
        for (int s = 0; s < L; s++) {
            rows[s] = cur;
            uint32_t top = (cur >> (L - 1)) & 1;
            cur = ((cur << 1) & mask) | (nega ? top ^ 1 : top);
        }
        uint32_t surv = 0; int ok = 1;
        for (uint32_t i = 0; i < U; i++) {
            uint32_t x = (i * 2654435761u + 12345u) & (U - 1);
            int cov = 0;
            for (int s = 0; s < L; s++) {
                int d = __builtin_popcount(x ^ rows[s]);
                if (d <= R || d >= L - R) { cov = 1; break; }
            }
            if (!cov) { ok = 0; break; }
            surv++;
        }
        #pragma omp critical
        {
            if (ok) { found++; if (found <= 5) printf("COVER g=%u\n", g); }
            if (surv > bestsurv) { bestsurv = surv; bestg = g; }
        }
    }
    printf("L %d R %d nega %d: covers found %ld; longest survival %u of %u (g=%u)\n", L, R, nega, found, bestsurv, U, bestg);
    return 0;
}
