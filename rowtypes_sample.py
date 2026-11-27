"""Sample rows a in [0,1]^n; the set certified by the row is S_a = {x : <a,x> > T}.
Print the spectrum of |S_a| to see which set types can occur (heuristic, not a proof)."""
import sys, itertools, numpy as np
from collections import Counter
n = int(sys.argv[1]); T = float(sys.argv[2]); trials = int(sys.argv[3])
rng = np.random.default_rng(1)
X = np.array(list(itertools.product((1, -1), repeat=n)), dtype=float)
grid = np.array([0, .1, .2, .25, .3, 1/3, .4, .5, .6, 2/3, .7, .75, .8, .9, 1.0])
sizes = Counter(); ex = {}
for t in range(trials):
    m = t % 4
    if m == 0: a = rng.choice(grid, n)
    elif m == 1: a = rng.uniform(0, 1, n)
    elif m == 2: a = np.where(rng.random(n) < .7, 1.0, rng.choice(grid, n))
    else: a = np.where(rng.random(n) < .5, 1.0, rng.uniform(0, 1, n))
    S = (X @ a > T + 1e-9)
    k = int(S.sum())
    if k:
        sizes[k] += 1
        if k not in ex: ex[k] = np.sort(a)[::-1]
for k in sorted(sizes, reverse=True)[:12]:
    print(k, sizes[k], np.round(ex[k], 3))
