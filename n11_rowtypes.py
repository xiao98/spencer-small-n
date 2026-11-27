"""n=11: which certified families can a single row have at threshold t?

Row weights w in [0,1]^11; F = {N : w(N^c) - w(N) > t}.
Type I  = F inside {N : |N \ {z}| <= 2} for some z (cylinder, 112 sets).
Type II = everything else.  Random + structured sampling of the size of type II.
Usage: python n11_rowtypes.py [t=5.0001] [samples=200000]
"""
import sys, itertools
import numpy as np

n = 11
t = float(sys.argv[1]) if len(sys.argv) > 1 else 5.0001
samples = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
rng = np.random.default_rng(0)
bits = ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(np.float64)  # 2048 x 11
pcs = bits.sum(1).astype(int)

def family(w):
    return (w.sum() - 2 * bits @ w) > t

def typ(F):
    idx = np.nonzero(F)[0]
    for z in range(n):
        if all(bin(int(N) & ~(1 << z)).count("1") <= 2 for N in idx):
            return 1
    return 2

best = {}
def consider(w):
    F = family(w)
    s = int(F.sum())
    if s <= 60:
        return
    ty = typ(F)
    if s > best.get(ty, (0,))[0]:
        best[ty] = (s, np.round(w, 3).tolist())

# structured: weights from a small grid, sorted (families are permutation-equivalent)
grid = [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]
cnt = 0
for combo in itertools.combinations_with_replacement(grid, n):
    consider(np.array(combo))
    cnt += 1
print("grid points:", cnt, "best by type:", best)
for _ in range(samples):
    kind = rng.integers(3)
    if kind == 0:
        w = rng.random(n)
    elif kind == 1:
        w = np.clip(rng.choice([0, 0.5, 1], n) + rng.normal(0, 0.15, n), 0, 1)
    else:
        w = np.clip(1 - rng.exponential(0.2, n), 0, 1)
    consider(w)
print("after random:", best)
