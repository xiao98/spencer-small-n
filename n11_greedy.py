"""n=11: heuristic max coverage g(j) by j type-I cylinders (local search), j = 2..11.
Counts points of Q_11 (2 x antipodal classes)."""
import numpy as np
rng = np.random.default_rng(1)
N = 11; FULL = (1 << N) - 1
pc = np.array([bin(i).count("1") for i in range(1 << N)])
xs = np.arange(1 << N)
def cyl(z, c):
    d = pc[(xs ^ c) & (FULL ^ (1 << z))]
    return (d <= 2) | (d >= 8)
ALL = [(z, c) for z in range(N) for c in range(1 << N) if not (c >> z) & 1 and not (c >> ((z + 1) % N)) & 1]
M = np.array([cyl(z, c) for z, c in ALL])  # 5632 x 2048 bool
Mi = M.astype(np.int32)
def local(j, iters=4000):
    cur = list(rng.choice(len(ALL), j, replace=False))
    cnt = Mi[cur].sum(0)
    best = int((cnt > 0).sum())
    for _ in range(iters):
        p = rng.integers(j)
        base = cnt - Mi[cur[p]]
        gain = ((base == 0)[None, :] & M).sum(1)   # best replacement for slot p
        q = int(gain.argmax())
        val = int((base > 0).sum() + gain[q])
        if val > best or (val == best and rng.random() < 0.3):
            ties = np.nonzero(gain == gain[q])[0]
            q = int(rng.choice(ties))
            cur[p] = q; cnt = base + Mi[q]; best = val
    return best, [ALL[i] for i in cur]
for j in range(2, 12):
    res = max((local(j, 300) for _ in range(6)), key=lambda r: r[0])
    print(j, res[0], 224 * j, "budget", 2047 - 144 * (11 - j), flush=True)
