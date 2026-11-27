"""Adversarial check of Lemma T2 (n=11, threshold t0 = 5*sqrt(11/8)):
a row whose family is not inside a cylinder {N : |N minus z| <= 2} has |F| <= 72."""
import numpy as np
n = 11; t0 = 5 * (11 / 8) ** 0.5
rng = np.random.default_rng(7)
bits = ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(np.float64)
pcz = np.array([[bin(N & ~(1 << z)).count("1") for z in range(n)] for N in range(1 << n)])
def score(w):
    F = (w.sum() - 2 * bits @ w) > t0
    typeI = (pcz[F] <= 2).all(0).any()
    return int(F.sum()), typeI
best = 0
for restart in range(400):
    k = rng.integers(0, 6)
    w = np.ones(n); w[rng.choice(n, k, replace=False)] = rng.random(k) * rng.choice([0.2, 1.0])
    w = np.clip(w + rng.normal(0, 0.05, n), 0, 1)
    s, tI = score(w); cur = -1 if tI else s
    for it in range(400):
        w2 = w.copy(); j = rng.integers(n)
        w2[j] = np.clip(w2[j] + rng.normal(0, rng.choice([0.02, 0.1, 0.5])), 0, 1)
        s2, tI2 = score(w2); v = -1 if tI2 else s2
        if v >= cur: w, cur = w2, v
    if cur > best: best = cur; print(best, np.round(w, 3), flush=True)
print("max type-II size found:", best)
