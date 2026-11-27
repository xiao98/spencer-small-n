// Independent cover search for PROOF_n11.md (written without reading n11_exhaust.py / n11_bnb.py).
//
// Question: can the 1024 antipodal classes of {0,1}^11 be covered by j cylinders (112 classes
// each) plus 11-j arbitrary sets of <= T2 classes, for some j?
//
// Soundness of the enumeration (see final report for the full argument):
//  (R1) Greedy order: list the cylinders of a hypothetical cover so that each next one has the
//       largest marginal gain among the cover's not-yet-listed cylinders. By submodularity a
//       cylinder listed after step i has gain(c | U_{i-1}) <= g_i.
//  (R2) Tie-break from step 3 on: among max-gain cylinders pick the smallest index, so a later
//       cylinder c has gain(c|U_{i-1}) < g_i, or == g_i and index(c) > index(c_i)   (i >= 3).
//       Steps 1,2 use arbitrary tie-breaking (needed for the symmetry argument), i.e. only <=.
//  (R3) WLOG every listed cylinder has gain >= T2+1: the last (smallest-gain) cylinder with
//       gain <= T2 can be replaced by an arbitrary set; repeat.
//  (R4) Symmetry only at steps 1 and 2: the hyperoctahedral group is transitive on cylinders
//       -> first = Cyl(0,0). Its stabiliser contains Sym(coords 1..10) and the flip of coord 0;
//       second cylinder is mapped to one of 10 orbit representatives. NO symmetry afterwards.
//  (R5) Bound at a node with k cylinders: U_k + sum of the (11-k) largest values of
//       max(T2, gain(c|U_k)) over still-eligible c (padding with T2). Prune if < 1024.
//  A cover exists  <=>  some visited node has U_k + T2*(11-k) >= 1024.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>

#define N 11
#define NCLS 1024
#define W 16
#define NCYL 5632
#define ROWS 11
static int T2 = 72;

typedef struct { uint64_t b[W]; } bs_t;
static bs_t S[NCYL];
static int CZ[NCYL], CC[NCYL];

static inline int cls(int x) { return (x & 1024) ? (x ^ 2047) : x; }
static inline int gain(const bs_t *s, const bs_t *u) {
    int g = 0;
    for (int i = 0; i < W; i++) g += __builtin_popcountll(s->b[i] & ~u->b[i]);
    return g;
}

typedef struct {
    long long nodes[ROWS + 2];     // visited nodes per depth (depth = number of cylinders)
    long long expanded[ROWS + 2];  // nodes surviving the bound (R5)
    int maxu[ROWS + 2];
    long long covers;
} stat_t;

static int cmp_desc(const void *a, const void *b) { return *(const int *)b - *(const int *)a; }

// node: k cylinders chosen, union u (size usz), eligible list el[0..ne)
static void dfs(int k, const bs_t *u, int usz, const int *el, int ne, stat_t *st, int lastidx_unused) {
    st->nodes[k]++;
    if (usz > st->maxu[k]) st->maxu[k] = usz;
    if (usz + T2 * (ROWS - k) >= NCLS) { st->covers++; return; }
    if (k == ROWS) return;
    int *cand = malloc(sizeof(int) * (ne + 1));
    int *g = malloc(sizeof(int) * (ne + 1));
    int *tmp = malloc(sizeof(int) * (ne + 1));
    int *cel = malloc(sizeof(int) * (ne + 1));
    int nc = 0;
    for (int i = 0; i < ne; i++) {
        int gg = gain(&S[el[i]], u);
        if (gg > T2) { cand[nc] = el[i]; g[nc] = gg; nc++; }   // (R3): gains only shrink
    }
    // bound (R5)
    int rem = ROWS - k;
    memcpy(tmp, g, sizeof(int) * nc);
    qsort(tmp, nc, sizeof(int), cmp_desc);
    int bound = usz;
    for (int i = 0; i < rem; i++) bound += (i < nc) ? tmp[i] : T2;
    if (bound >= NCLS) {
        st->expanded[k]++;
        for (int i = 0; i < nc; i++) {
            int c = cand[i], gc = g[i];
            // cheap pre-check, implied by (R1): all later gains <= gc
            if (usz + gc + (rem - 1) * gc < NCLS) continue;
            int m = 0;
            for (int j = 0; j < nc; j++) {
                if (j == i) continue;
                if (k + 1 >= 3) { if (g[j] < gc || (g[j] == gc && cand[j] > c)) cel[m++] = cand[j]; }
                else            { if (g[j] <= gc) cel[m++] = cand[j]; }
            }
            bs_t nu;
            for (int w = 0; w < W; w++) nu.b[w] = u->b[w] | S[c].b[w];
            dfs(k + 1, &nu, usz + gc, cel, m, st, c);
        }
    }
    free(cand); free(g); free(tmp); free(cel);
}

static int find(int z, int c) {
    int mask = 2047 & ~(1 << z);
    c &= mask;
    for (int i = 0; i < NCYL; i++)
        if (CZ[i] == z && (CC[i] == c || CC[i] == (c ^ mask))) return i;
    return -1;
}

int main(int argc, char **argv) {
    if (argc > 1) T2 = atoi(argv[1]);
    int nt = 0;
    // build cylinders: index 0 = (z=0, c=0)
    for (int z = 0; z < N; z++) {
        int mask = 2047 & ~(1 << z);
        for (int c = 0; c < 2048; c++) {
            if (c & (1 << z)) continue;
            if (c > (c ^ mask)) continue;          // one of each complementary pair
            CZ[nt] = z; CC[nt] = c;
            memset(&S[nt], 0, sizeof(bs_t));
            for (int x = 0; x < 2048; x++) {
                int d = __builtin_popcount((x ^ c) & mask);
                if (d <= 2 || d >= 8) { int q = cls(x); S[nt].b[q >> 6] |= 1ULL << (q & 63); }
            }
            nt++;
        }
    }
    bs_t zero; memset(&zero, 0, sizeof zero);
    printf("cylinders: %d, size of cyl 0: %d, T2=%d\n", nt, gain(&S[0], &zero), T2);
    if (nt != NCYL) return 1;
    for (int i = 0; i < NCYL; i++) if (gain(&S[i], &zero) != 112) { printf("bad size\n"); return 1; }
    for (int i = 1; i < NCYL; i++) if (!memcmp(&S[i], &S[0], sizeof(bs_t))) { printf("dup of cyl0: %d\n", i); }

    // depth-2 orbit representatives (R4) and a consistency check of the orbit map
    int reps[10], nr = 0;
    for (int k = 1; k <= 5; k++) { int c = 0; for (int i = 1; i <= k; i++) c |= 1 << i; reps[nr++] = find(0, c); }
    for (int m = 0; m <= 4; m++) { int c = 0; for (int i = 2; i < 2 + m; i++) c |= 1 << i; reps[nr++] = find(1, c); }
    int orbsize[10] = {0};
    for (int i = 1; i < NCYL; i++) {
        int r;
        if (CZ[i] == 0) { int k = __builtin_popcount(CC[i]); if (k > 5) k = 10 - k; r = k - 1; }
        else { int m = __builtin_popcount(CC[i] & ~1 & ~(1 << CZ[i])); if (m > 4) m = 9 - m; r = 5 + m; }
        orbsize[r]++;
        if (gain(&S[i], &S[0]) != gain(&S[reps[r]], &S[0])) { printf("orbit invariant mismatch at %d\n", i); return 1; }
    }
    for (int r = 0; r < 10; r++)
        printf("rep %d: idx %d (z=%d,c=%d) orbit size %d, gain over cyl0 = %d\n", r, reps[r], CZ[reps[r]], CC[reps[r]], orbsize[r], gain(&S[reps[r]], &S[0]));

    double t0 = omp_get_wtime();
    stat_t tot; memset(&tot, 0, sizeof tot);
    tot.nodes[1] = 1; tot.expanded[1] = 1; tot.maxu[1] = 112;
    // tasks: depth-3 nodes
    typedef struct { int c2, c3, g2, g3; } task_t;
    task_t *tasks = malloc(sizeof(task_t) * 10 * NCYL);
    int ntask = 0;
    int nthreads = omp_get_max_threads();
    for (int r = 0; r < 10; r++) {
        int c2 = reps[r], g2 = gain(&S[c2], &S[0]);
        if (g2 <= T2) continue;
        if (112 + g2 + (ROWS - 2) * (g2 > T2 ? g2 : T2) < NCLS) continue;   // (R1) pre-check
        tot.nodes[2]++;
        if (112 + g2 > tot.maxu[2]) tot.maxu[2] = 112 + g2;
        bs_t u2; for (int w = 0; w < W; w++) u2.b[w] = S[0].b[w] | S[c2].b[w];
        if (112 + g2 + T2 * (ROWS - 2) >= NCLS) { tot.covers++; continue; }
        // eligible for later steps: gain over cyl0 <= g2 (R1, non-strict), c != 0, c != c2
        int gg[NCYL], srt[NCYL], nc = 0, cnd[NCYL];
        for (int c = 1; c < NCYL; c++) {
            if (c == c2 || gain(&S[c], &S[0]) > g2) continue;
            int x = gain(&S[c], &u2);
            if (x > T2) { cnd[nc] = c; gg[nc] = x; nc++; }
        }
        memcpy(srt, gg, sizeof(int) * nc); qsort(srt, nc, sizeof(int), cmp_desc);
        int bound = 112 + g2; for (int i = 0; i < ROWS - 2; i++) bound += (i < nc) ? srt[i] : T2;
        if (bound < NCLS) continue;
        tot.expanded[2]++;
        for (int i = 0; i < nc; i++) {
            if (112 + g2 + gg[i] + (ROWS - 3) * gg[i] < NCLS) continue;
            tasks[ntask++] = (task_t){c2, cnd[i], g2, gg[i]};
        }
    }
    printf("depth-2 nodes %lld, depth-3 tasks %d, threads %d\n", tot.nodes[2], ntask, nthreads);
    fflush(stdout);
    stat_t *sts = calloc(nthreads, sizeof(stat_t));
    long long done = 0;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int t = 0; t < ntask; t++) {
        stat_t *st = &sts[omp_get_thread_num()];
        int c2 = tasks[t].c2, c3 = tasks[t].c3, g3 = tasks[t].g3;
        bs_t u2, u3;
        for (int w = 0; w < W; w++) { u2.b[w] = S[0].b[w] | S[c2].b[w]; u3.b[w] = u2.b[w] | S[c3].b[w]; }
        int *el = malloc(sizeof(int) * NCYL); int ne = 0;
        for (int c = 1; c < NCYL; c++) {
            if (c == c2 || c == c3) continue;
            if (gain(&S[c], &S[0]) > tasks[t].g2) continue;              // step-2 constraint (<=)
            int x = gain(&S[c], &u2);
            if (x < g3 || (x == g3 && c > c3)) el[ne++] = c;               // step-3 constraint (R2)
        }
        dfs(3, &u3, 112 + tasks[t].g2 + g3, el, ne, st, c3);
        free(el);
        #pragma omp critical
        { done++; if (done % 2000 == 0) { fprintf(stderr, "tasks %lld/%d  %.0fs\n", done, ntask, omp_get_wtime() - t0); } }
    }
    for (int i = 0; i < nthreads; i++) {
        for (int d = 0; d <= ROWS; d++) {
            tot.nodes[d] += sts[i].nodes[d]; tot.expanded[d] += sts[i].expanded[d];
            if (sts[i].maxu[d] > tot.maxu[d]) tot.maxu[d] = sts[i].maxu[d];
        }
        tot.covers += sts[i].covers;
    }
    printf("depth : visited nodes : surviving bound : max union\n");
    for (int d = 1; d <= ROWS; d++) printf("%5d : %13lld : %15lld : %d\n", d, tot.nodes[d], tot.expanded[d], tot.maxu[d]);
    printf("COVERS FOUND: %lld\nruntime %.1f s\n", tot.covers, omp_get_wtime() - t0);
    return 0;
}
