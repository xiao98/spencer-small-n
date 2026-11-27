"""Path 1 probe. n=11, rows in {-1,0,1}^11 with exactly one zero: <a,x> is even, so
|<a,x>| > 5 means >= 6.  If 11 such rows certify every sign vector, disc >= 6 and
6/sqrt(11) = 1.809 > 5/sqrt(8).  Row (z, c) certifies x iff the Hamming distance between
x and c on the 10 coordinates != z is <= 2 or >= 8.  Simulated annealing on #uncovered."""
import sys, numpy as np
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
n = 11; N = 1 << n
xs = np.arange(N, dtype=np.int64)
pc = np.array([bin(v).count("1") for v in range(N)], dtype=np.int8)

def cov(z, c):
    d = pc[(xs ^ c) & ~(1 << z) & (N - 1)]
    return (d <= 2) | (d >= 8)

def run(steps=120000):
    rows = [(int(rng.integers(n)), int(rng.integers(N))) for _ in range(n)]
    C = np.array([cov(z, c) for z, c in rows])
    cnt = C.sum(0); unc = int((cnt == 0).sum()); best = unc
    for s in range(steps):
        T = 2.0 * (1 - s / steps) + 0.05
        i = int(rng.integers(n)); z, c = rows[i]
        if rng.random() < 0.2: z2, c2 = int(rng.integers(n)), c
        else: z2, c2 = z, c ^ (1 << int(rng.integers(n)))
        new = cov(z2, c2)
        cnt2 = cnt - C[i] + new; unc2 = int((cnt2 == 0).sum())
        if unc2 <= unc or rng.random() < np.exp((unc - unc2) / T):
            rows[i] = (z2, c2); C[i] = new; cnt = cnt2; unc = unc2
            if unc < best:
                best = unc
                if unc == 0: return 0, rows
    return best, rows

res = []
for r in range(12):
    b, rows = run(); res.append(b); print("restart", r, "min uncovered =", b, flush=True)
    if b == 0: print("FOUND", rows); break
print("best over restarts:", min(res), "of", N)
