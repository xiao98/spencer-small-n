"""Do fractional weights let one row certify more sign vectors than a 0/1 row?
For n = 13..16 at the record threshold t_n = 5*sqrt(n/8): hill-climb |F(w)| over
w in [0,1]^n and compare with the Kleitman bound and with the best 0/1 row."""
import numpy as np
from math import comb, sqrt, floor
rng = np.random.default_rng(0)
for n in (13, 14, 15, 16):
    t = 5 * sqrt(n / 8)
    D = floor(n - t - 1e-12)                       # max size of a union of two members
    r = D // 2
    kle = sum(comb(n, i) for i in range(r + 1)) if D % 2 == 0 else 2 * sum(comb(n - 1, i) for i in range(r + 1))
    bits = ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(np.float32)
    size = lambda w: int(((w.sum() - 2 * bits @ w) > t).sum())
    best01 = max(size(np.r_[np.zeros(k), np.ones(n - k)].astype(np.float32)) for k in range(0, 6))
    best = 0; bestfrac = 0
    for restart in range(40):
        k = rng.integers(0, 5)
        w = np.ones(n, dtype=np.float32); w[:k] = rng.random(k); w = np.clip(w - rng.exponential(0.1, n), 0, 1).astype(np.float32)
        cur = size(w)
        for it in range(250):
            w2 = w.copy(); j = rng.integers(n); w2[j] = np.clip(w2[j] + rng.normal(0, rng.choice([0.03, 0.2, 0.6])), 0, 1)
            s2 = size(w2)
            if s2 >= cur: w, cur = w2, s2
        best = max(best, cur)
        if np.any((w > 0.02) & (w < 0.98)): bestfrac = max(bestfrac, cur)
    print(f"n={n} t={t:.3f} Kleitman bound={kle} best 0/1 row={best01} best found (any w)={best} best with a genuinely fractional entry={bestfrac}", flush=True)
