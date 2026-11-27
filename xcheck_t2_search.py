"""Independent stress test of Lemma T2 (written without reading the existing code).
F(w) = {N subset [11] : w(N^c) - w(N) > t0}.  Type I  <=> exists z: |N \ {z}| <= 2 for all N in F.
Search for type II w with |F| > 72."""
import itertools, math, sys
import numpy as np

n = 11
t0 = 5 * math.sqrt(11 / 8)
M = np.arange(1 << n)
BITS = ((M[:, None] >> np.arange(n)) & 1).astype(np.float64)      # 2048 x 11
PC = BITS.sum(1).astype(int)
PC_MINUS = np.stack([PC - BITS[:, z].astype(int) for z in range(n)])  # |N \ {z}|


def fam(w):
    s = BITS @ w
    return (w.sum() - 2 * s) > t0


def score(w):
    """(|F|, typeII?)"""
    f = fam(w)
    k = int(f.sum())
    if k == 0:
        return 0, False
    t1 = any((PC_MINUS[z][f] <= 2).all() for z in range(n))
    return k, not t1


best = (0, None)


def consider(w, tag):
    global best
    k, t2 = score(w)
    if t2 and k > best[0]:
        best = (k, w.copy())
        print(f"[{tag}] type II |F|={k} w={np.round(w, 4).tolist()}", flush=True)
    return k, t2


rng = np.random.default_rng(12345)

# 1. grid multisets (weights are symmetric under permutation, so multisets suffice)
grid = [0.0, 0.03, 0.068, 0.136, 0.2, 0.3, 0.43, 0.5, 0.7, 0.864, 0.93, 0.97, 1.0]
cnt = 0
for combo in itertools.combinations_with_replacement(grid, n):
    consider(np.array(combo), "grid")
    cnt += 1
print("grid multisets tried:", cnt, "best", best[0], flush=True)

# 2. structured: k small weights a, m mid weights b, rest c
vals_small = np.linspace(0, 0.6, 25)
vals_big = np.linspace(0.6, 1, 21)
for k in range(0, 7):
    for a in vals_small:
        for c in vals_big:
            for m in range(0, n - k + 1):
                for b in np.linspace(0, 1, 21):
                    w = np.array([a] * k + [b] * m + [c] * (n - k - m))
                    consider(w, "struct")
print("structured done, best", best[0], flush=True)

# 3. annealing on a smoothed objective: maximise |F| with penalty for type I
def anneal(w, iters, T0):
    k, t2 = score(w)
    cur = k if t2 else k - 1000
    for it in range(iters):
        T = T0 * (1 - it / iters) + 1e-3
        w2 = w.copy()
        r = rng.random()
        if r < 0.5:
            i = rng.integers(n)
            w2[i] = np.clip(w2[i] + rng.normal(0, 0.08), 0, 1)
        elif r < 0.8:
            i = rng.integers(n)
            w2[i] = rng.choice([0.0, 1.0, rng.random()])
        else:
            idx = rng.choice(n, 2, replace=False)
            w2[idx] = np.clip(w2[idx] + rng.normal(0, 0.05, 2), 0, 1)
        k2, t22 = consider(w2, "anneal")
        new = k2 if t22 else k2 - 1000
        if new >= cur or rng.random() < math.exp((new - cur) / T):
            w, cur = w2, new
    return w


for rep in range(300):
    kind = rep % 4
    if kind == 0:
        w = rng.random(n)
    elif kind == 1:
        w = np.where(rng.random(n) < 0.35, rng.random(n) * 0.3, 1 - rng.random(n) * 0.2)
    elif kind == 2:
        w = np.array([0.0] * 3 + [1.0] * 8) + rng.normal(0, 0.05, n)
        w = np.clip(w, 0, 1)
    else:
        w = np.array([0.1] * 4 + [0.95] * 7) + rng.normal(0, 0.1, n)
        w = np.clip(w, 0, 1)
    anneal(w, 3000, 3.0)
print("FINAL best type II |F| =", best[0], "w =", None if best[1] is None else np.round(best[1], 5).tolist())
print("violation of T2 found" if best[0] > 72 else "no violation of T2 found")
