"""Row-replacement search with exact best-row oracle.
For a code C (rows of a +-1 matrix), remove one row, and compute for EVERY c in Q_n how
many currently uncovered points the pair of balls B(c,r), B(-c,r) would cover, with one
Walsh-Hadamard convolution.  Replace the row by a (near-)best c.  Repeat.
Usage: python polish.py n r logfile_with_centres [rounds=200] [seed=0] [temp=0]
"""
import sys, re
import numpy as np
n, r = int(sys.argv[1]), int(sys.argv[2])
rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 200
rng = np.random.default_rng(int(sys.argv[5]) if len(sys.argv) > 5 else 0)
temp = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
txt = open(sys.argv[3]).read()
C = [int(v) for v in re.findall(r"centres:([ \d]+)", txt)[-1].split()]
N = 1 << n
xs = np.arange(N, dtype=np.uint32)
w = np.bitwise_count(xs)
def fwht(a):
    a = a.copy(); h = 1
    while h < N:
        a = a.reshape(-1, 2, h)
        a = np.stack((a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]), axis=1)
        h *= 2
    return a.reshape(N)
Khat = fwht(((w <= r) | (w >= n - r)).astype(np.float64))
def ball(c):
    d = np.bitwise_count(xs ^ np.uint32(c))
    return ((d <= r) | (d >= n - r)).astype(np.int16)
B = [ball(c) for c in C]
cnt = np.sum(B, axis=0).astype(np.int16)
best = int((cnt == 0).sum()); print("start uncovered points:", best, flush=True)
bestC = list(C)
for it in range(rounds):
    i = int(rng.integers(len(C)))
    base = cnt - B[i]
    u = (base == 0).astype(np.float64)
    gain = np.rint(fwht(fwht(u) * Khat) / N)          # gain[c] = uncovered points newly covered
    if temp > 0:
        g = gain + rng.gumbel(size=N) * temp
        c = int(g.argmax())
    else:
        top = np.flatnonzero(gain == gain.max()); c = int(rng.choice(top))
    C[i] = c; B[i] = ball(c); cnt = base + B[i]
    unc = int((cnt == 0).sum())
    if unc < best:
        best = unc; bestC = list(C)
    if it % 10 == 0 or unc == 0:
        print(it, "uncovered", unc, "best", best, flush=True)
    if unc == 0:
        break
print("BEST uncovered points:", best, "of", N)
print("centres:", " ".join(map(str, bestC)))
