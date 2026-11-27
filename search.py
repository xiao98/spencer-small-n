"""Maximise disc(A) = min_{x in {+-1}^n} max_i |<a_i,x>| over A in [-1,1]^{n x n}.
Smoothed soft-min/soft-max gradient ascent with projection, random restarts."""
import sys, itertools, numpy as np
n = int(sys.argv[1]); restarts = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
rng = np.random.default_rng(seed)
X = np.array([(1,) + p for p in itertools.product((1, -1), repeat=n - 1)], dtype=float)  # x and -x equivalent

def disc(A):
    return np.abs(X @ A.T).max(axis=1).min()

def ascend(A, iters=1500):
    best, bestA = disc(A), A.copy()
    for k in range(iters):
        beta = 2.0 + 28.0 * k / iters            # sharpen over time
        M = X @ A.T                              # (N, n)
        absM = np.abs(M)
        mx = absM.max(axis=1, keepdims=True)
        W = np.exp(beta * (absM - mx)); row = mx[:, 0] + np.log(W.sum(1)) / beta   # soft-max over rows
        W /= W.sum(1, keepdims=True)
        v = np.exp(-beta * (row - row.min())); v /= v.sum()                         # soft-min over x
        G = ((v[:, None] * W * np.sign(M)).T) @ X                                   # d/dA
        A = np.clip(A + (0.5 / (1 + 4 * k / iters)) * G / (np.abs(G).max() + 1e-12) * 0.2, -1, 1)
        if k % 25 == 0 or k == iters - 1:
            d = disc(A)
            if d > best: best, bestA = d, A.copy()
    return best, bestA

gbest, gA = -1, None
for r in range(restarts):
    mode = r % 3
    if mode == 0: A0 = rng.uniform(-1, 1, (n, n))
    elif mode == 1: A0 = rng.choice([-1.0, 1.0], (n, n))
    else: A0 = rng.choice([-1.0, 0.0, 1.0], (n, n), p=[.45, .1, .45])
    b, A = ascend(A0)
    if b > gbest:
        gbest, gA = b, A
        print(f"n={n} restart {r}: disc={b:.5f} ratio={b/np.sqrt(n):.5f}", flush=True)
np.save(f"best_n{n}_s{seed}.npy", gA)
print(f"FINAL n={n} disc={gbest:.6f} ratio={gbest/np.sqrt(n):.6f} need>{5/np.sqrt(8)*np.sqrt(n):.4f}")
