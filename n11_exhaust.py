"""n=11 exhaustive search: is there a cover of the 1024 antipodal classes of Q_11 by
j type-I cylinders (112 classes each) and 11-j further rows covering <= T2 classes each?

Method (see n11_bnb.py for the sampling estimate):
- the type-I rows of a hypothetical cover are listed in greedy order (next row = largest
  marginal gain), so gains are non-increasing and every later type-I row has gain <= the
  current one with respect to every earlier prefix;
- first row = (z=0, c=0) by transitivity of the symmetry group;
- children are taken up to the coordinate permutations fixing every chosen row;
- a node is cut when  union + sum of the best remaining gains (each >= T2)  < 1024.
Usage: python n11_exhaust.py [T2=72] [workers=6]
"""
import sys, time
import numpy as np
from multiprocessing import Pool

N = 11; FULL = (1 << N) - 1; R = 11; TARGET = 1024
T2 = int(sys.argv[1]) if len(sys.argv) > 1 else 72
pc = np.array([bin(i).count("1") for i in range(1 << N)])
xs = np.arange(1 << N)
seen = {}
for z in range(N):
    for c in range(1 << N):
        if (c >> z) & 1:
            continue
        d = pc[(xs ^ c) & (FULL ^ (1 << z))]
        cov = ((d <= 2) | (d >= 8))[:1024]
        seen.setdefault(cov.tobytes(), ((z, c), cov))
ALL = [v[0] for v in seen.values()]
M = np.array([v[1] for v in seen.values()])
S = len(ALL)
Mb = np.packbits(M, axis=1).view(np.uint64)
ZS = np.array([z for z, c in ALL]); CS = np.array([c for z, c in ALL])
I0 = ALL.index((0, 0))

def canon_mask(chosen, cand):
    sig = {}
    for k in range(N):
        t = []
        for z, c in chosen:
            if z == k:
                t = ("z", k); break
            lo = min(j for j in range(N) if j != z)
            t.append(((c >> k) & 1) ^ ((c >> lo) & 1))
        sig.setdefault(tuple(t), []).append(k)
    classes = list(sig.values())
    cls_of = np.zeros(N, dtype=np.int64)
    for a, ks in enumerate(classes):
        for k in ks:
            cls_of[k] = a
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

def children(d, ub, u, cand, last, chosen):
    g = np.bitwise_count(Mb[cand] & ~ub).sum(1).astype(np.int64)
    keep = g <= last
    cand = cand[keep]; g = g[keep]
    rem = R - d
    top = np.sort(g)[::-1][:rem]
    slack = u + int(np.maximum(top, T2).sum()) + T2 * (rem - len(top)) - TARGET
    if slack < 0:
        return [], cand, slack
    ok = (u + g + (rem - 1) * np.maximum(g, T2)) >= TARGET
    if ok.any():
        ok &= canon_mask(chosen, cand)
    return [(int(cand[k]), int(g[k])) for k in np.nonzero(ok)[0]], cand, slack

def dfs(d, ub, u, cand, last, chosen, stat):
    stat["nodes"][d] += 1
    stat["maxu"][d] = max(stat["maxu"][d], u)
    if u >= TARGET:
        stat["covers"].append(list(chosen)); return
    if d == R:
        return
    ch, cand, slack = children(d, ub, u, cand, last, chosen)
    for i, gk in ch:
        dfs(d + 1, ub | Mb[i], u + gk, cand, gk, chosen + [ALL[i]], stat)

def new_stat():
    return {"nodes": [0] * (R + 2), "maxu": [0] * (R + 2), "covers": []}

def work(prefix):
    """prefix = list of set indices (in order) with their gains replayed"""
    stat = new_stat()
    ub = np.zeros(16, dtype=np.uint64); u = 0; cand = np.arange(S); last = 112; chosen = []
    for d, i in enumerate(prefix):
        if d > 0:
            g = np.bitwise_count(Mb[cand] & ~ub).sum(1)
            cand = cand[g <= last]
        gk = int(np.bitwise_count(Mb[i] & ~ub).sum())
        ub = ub | Mb[i]; u += gk; last = gk; chosen.append(ALL[i])
    dfs(len(prefix), ub, u, cand, last, chosen, stat)
    return stat

if __name__ == "__main__":
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    t0 = time.time()
    # expand to depth 3 in the parent, then farm out
    top = new_stat(); jobs = []
    ub = Mb[I0].copy(); cand0 = np.arange(S)
    top["nodes"][1] += 1
    ch1, cand1, _ = children(1, ub, 112, cand0, 112, [ALL[I0]])
    for i, gi in ch1:
        top["nodes"][2] += 1
        ub2 = ub | Mb[i]
        ch2, cand2, _ = children(2, ub2, 112 + gi, cand1, gi, [ALL[I0], ALL[i]])
        for k, gk in ch2:
            jobs.append([I0, i, k])
    print("sets", S, "T2", T2, "depth-3 jobs", len(jobs), flush=True)
    tot = top
    with Pool(workers) as p:
        for n, st in enumerate(p.imap_unordered(work, jobs)):
            for d in range(R + 2):
                tot["nodes"][d] += st["nodes"][d]
                tot["maxu"][d] = max(tot["maxu"][d], st["maxu"][d])
            tot["covers"] += st["covers"]
            if (n + 1) % 10 == 0 or n + 1 == len(jobs):
                print(f"{n+1}/{len(jobs)} jobs, nodes {sum(tot['nodes'])}, {time.time()-t0:.0f}s", flush=True)
    print("nodes per depth:", tot["nodes"][1:])
    print("max union (classes) per depth:", tot["maxu"][1:])
    print("COVERS FOUND:", len(tot["covers"]), tot["covers"][:1])
    print("RESULT:", "NO COVER" if not tot["covers"] else "COVER EXISTS", "T2 =", T2)
