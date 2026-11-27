"""Path 1, n = 15: look for 15 sign vectors c_1..c_15 in {+-1}^15 such that every x has
some |<c_i, x>| >= 7, i.e. the 30 balls of radius 4 around +-c_i cover Q_15.
That would give a 15x15 +-1 matrix with disc >= 7 and 7/sqrt(15) = 1.8074 > 5/sqrt(8).

Simulated annealing on the number of uncovered points.
Usage: python search_code15.py [seed=0] [iters=400000] [n=15] [r=4] [rows=n]
"""
import sys
import numpy as np
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
iters = int(sys.argv[2]) if len(sys.argv) > 2 else 400000
n = int(sys.argv[3]) if len(sys.argv) > 3 else 15
r = int(sys.argv[4]) if len(sys.argv) > 4 else 4
rows = int(sys.argv[5]) if len(sys.argv) > 5 else n
rng = np.random.default_rng(seed)
xs = np.arange(1 << (n - 1), dtype=np.uint32)  # one representative per antipodal pair
def ball(c):
    d = np.bitwise_count(xs ^ np.uint32(c))
    return ((d <= r) | (d >= n - r)).astype(np.int16)
C = [int(rng.integers(1 << n)) for _ in range(rows)]
B = [ball(c) for c in C]
cnt = np.sum(B, axis=0).astype(np.int16)
unc = int((cnt == 0).sum()); best = unc; bestC = list(C)
T0, T1 = len(xs) / 1000.0, len(xs) / 60000.0
for it in range(iters):
    T = T0 * (T1 / T0) ** (it / iters)
    i = int(rng.integers(rows))
    k = 1 if rng.random() < 0.8 else 2
    c2 = C[i]
    for b in rng.choice(n, k, replace=False):
        c2 ^= 1 << int(b)
    b2 = ball(c2)
    cnt2 = cnt - B[i] + b2
    u2 = int((cnt2 == 0).sum())
    if u2 <= unc or rng.random() < np.exp((unc - u2) / T):
        C[i] = c2; B[i] = b2; cnt = cnt2; unc = u2
        if unc < best:
            best = unc; bestC = list(C)
            if best == 0:
                break
    if it % 50000 == 0:
        print(it, "uncovered", unc, "best", best, flush=True)
print("seed", seed, "BEST uncovered:", best, "of", len(xs), "antipodal classes")
print("centres:", bestC)
if best == 0:
    np.save(f"code{n}_s{seed}.npy", np.array(bestC))
