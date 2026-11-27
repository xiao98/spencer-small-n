"""n=11 branch and bound: can j type-I cylinders + (11-j) other rows (<= T2 classes each)
cover the 1024 antipodal classes of Q_11?

Rows of the solution are taken in greedy order (each next row has the largest marginal
gain among the remaining type-I rows), so marginals are non-increasing and every
remaining type-I row has marginal <= the last one.  First row fixed to (z=0,c=0) by
symmetry.  Prints node counts per depth.  Usage: python n11_bnb.py [T2=72] [maxdepth=11]
"""
import sys, time
import numpy as np
T2 = int(sys.argv[1]) if len(sys.argv) > 1 else 72
MAXD = int(sys.argv[2]) if len(sys.argv) > 2 else 11
N = 11; FULL = (1 << N) - 1; R = 11; TARGET = 1024
pc = np.array([bin(i).count("1") for i in range(1 << N)])
xs = np.arange(1 << N)
seen = {}
for z in range(N):
    for c in range(1 << N):
        if (c >> z) & 1:
            continue
        d = pc[(xs ^ c) & (FULL ^ (1 << z))]
        cov = ((d <= 2) | (d >= 8))[:1024]          # reps: bit 10 clear
        seen.setdefault(cov.tobytes(), ((z, c), cov))
ALL = [v[0] for v in seen.values()]
M = np.array([v[1] for v in seen.values()])           # S x 1024 bool
S = len(ALL)
Mb = np.packbits(M, axis=1).view(np.uint64)           # S x 16
print("sets", S, flush=True)
i0 = ALL.index((0, 0))

def marg(ub):
    return np.bitwise_count(Mb & ~ub).sum(1).astype(np.int64)

nodes = [0] * (R + 2)
found = []
def rec(d, ub, u, cand, last, chosen):
    """d rows chosen, union bitset ub of size u, cand = indices still allowed, last = m_d."""
    nodes[d] += 1
    if u >= TARGET:
        found.append(list(chosen)); return
    if d == R or d >= MAXD:
        return
    g = marg(ub)[cand]
    keep = g <= last
    cand = cand[keep]; g = g[keep]
    rem = R - d
    top = np.sort(g)[::-1][:rem]
    bound = u + int(np.maximum(top, T2).sum()) + T2 * (rem - len(top))
    if bound < TARGET:
        return
    order = np.argsort(-g, kind="stable")
    for t, k in enumerate(order):
        gk = int(g[k])
        # with marginal gk now and all later ones <= gk
        if u + gk + (rem - 1) * max(gk, T2) < TARGET:
            break
        i = cand[k]
        rec(d + 1, ub | Mb[i], u + gk, cand, gk, chosen + [ALL[i]])

# second row: one representative per orbit of the stabiliser of row (0,0)
REPS = [(0, ((1 << d) - 1) << 1) for d in range(1, 6)] + [(1, ((1 << d) - 1) << 2) for d in range(0, 5)]
idx = {zc: i for i, zc in enumerate(ALL)}
def find(z, c):
    for cc in (c, c ^ (FULL ^ (1 << z))):
        cc &= FULL ^ (1 << z)
        if (z, cc) in idx: return idx[(z, cc)]
    cov = None
    d = pc[(xs ^ c) & (FULL ^ (1 << z))]
    cov = ((d <= 2) | (d >= 8))[:1024]
    return next(i for i in range(S) if (M[i] == cov).all())
REP_IDX = [find(z, c) for z, c in REPS]

ZS = np.array([z for z, c in ALL]); CS = np.array([c for z, c in ALL])
def canon_mask(chosen, cand):
    """keep one candidate per orbit of the coordinate permutations that fix every chosen row.
    Coordinates k,l are interchangeable iff no chosen row has its zero there and every
    chosen centre has equal bits at k and l (after normalising each centre so that the
    lowest non-zero coordinate has bit 0)."""
    sig = {}
    for k in range(N):
        t = []
        for z, c in chosen:
            if z == k: t = ("z", k); break
            lo = min(j for j in range(N) if j != z)
            t.append(((c >> k) & 1) ^ ((c >> lo) & 1))
        sig.setdefault(tuple(t), []).append(k)
    classes = list(sig.values())
    cls_of = np.zeros(N, dtype=np.int64)
    for a, ks in enumerate(classes):
        for k in ks: cls_of[k] = a
    z = ZS[cand]; c = CS[cand]
    key1 = cls_of[z].copy(); key2 = cls_of[z].copy()
    for ks in classes:
        m = sum(1 << k for k in ks)
        size = len(ks) - np.isin(z, ks)
        cnt = pc[c & m & ~(1 << z)]
        key1 = key1 * 12 + cnt; key2 = key2 * 12 + (size - cnt)
    key = np.minimum(key1, key2)
    _, first = np.unique(key, return_index=True)
    mask = np.zeros(len(cand), dtype=bool); mask[first] = True
    return mask

def children(d, ub, u, cand, last, chosen=None):
    """list of (index, gain, cand) children surviving the bound"""
    g = marg(ub)[cand]
    keep = g <= last
    cand = cand[keep]; g = g[keep]
    rem = R - d
    top = np.sort(g)[::-1][:rem]
    if u + int(np.maximum(top, T2).sum()) + T2 * (rem - len(top)) < TARGET:
        return [], cand
    ok = (u + g + (rem - 1) * np.maximum(g, T2)) >= TARGET
    ok &= canon_mask(chosen, cand)
    return [(int(cand[k]), int(g[k])) for k in np.nonzero(ok)[0]], cand

if len(sys.argv) > 3 and sys.argv[3] == "est":
    rng = np.random.default_rng(0)
    K = int(sys.argv[4])
    tot = np.zeros(R + 2); mx = 0
    for _ in range(K):
        ub = Mb[i0].copy(); u = 112; cand = np.arange(S); last = 112; w = 1.0; d = 1; chosen = [ALL[i0]]
        while True:
            tot[d] += w; mx = max(mx, d)
            if u >= TARGET: print("COVER FOUND"); break
            if d == R: break
            ch, cand = children(d, ub, u, cand, last, chosen)
            if not ch: break
            w *= len(ch)
            i, gk = ch[rng.integers(len(ch))]
            ub = ub | Mb[i]; u += gk; last = gk; d += 1; chosen.append(ALL[i])
    print("estimated nodes per depth:", [float("%.3g" % (x / K)) for x in tot[1:]], "max depth", mx)
    sys.exit()
