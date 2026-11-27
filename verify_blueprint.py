"""Checks the finite lemmas of the Lean blueprint (LEAN_BLUEPRINT.md) by brute force."""
N = 1024
pc = [bin(v).count("1") for v in range(N)]
def U(c):                       # B(c,2) ∪ B(-c,2) as a bitmask
    m = 0
    for x in range(N):
        d = pc[x ^ c]
        if d <= 2 or d >= 8: m |= 1 << x
    return m
Um = [U(c) for c in range(N)]
cnt = lambda m: bin(m).count("1")

# L1  |U(0)| = 112
assert cnt(Um[0]) == 112
# L2  d != 5  ->  |U(d) \ U(0)| <= 100
assert all(cnt(Um[d] & ~Um[0]) <= 100 for d in range(N) if pc[d] != 5)
# L3  no u, v with pc u = pc v = pc (u^v) = 5
assert not any(pc[u] == 5 and pc[v] == 5 and pc[u ^ v] == 5 for u in range(N) for v in range(N))
# L4  (Lemma C) centre 0 linked to a and to b  ->  one of the three has <= 99 private points
worst = 0
for a in range(N):
    if pc[a] == 5: continue
    for b in range(N):
        if pc[b] == 5: continue
        g = min(cnt(Um[0] & ~(Um[a] | Um[b])), cnt(Um[a] & ~(Um[0] | Um[b])), cnt(Um[b] & ~(Um[0] | Um[a])))
        worst = max(worst, g)
print("Lemma C: worst min private count =", worst); assert worst <= 99
# L5  (type II) N0 of size >= 3; families with pairwise |N ∪ N'| <= 4
comp = lambda p, q: pc[p | q] <= 4
m1 = m2 = 0
for N0 in range(N):
    if not (pc[N0] >= 3 and comp(N0, N0)): continue
    G = [x for x in range(N) if comp(x, N0)]
    m1 = max(m1, sum(1 for x in G if x == N0 or pc[x] <= 2))
    for s in G:
        if pc[s] >= 3 and s != N0:
            m2 = max(m2, sum(1 for x in G if comp(x, s)))
print("type II bounds:", m1, m2); assert max(m1, m2) <= 49
# final arithmetic
for j in range(10): assert 100 * j + 24 + 98 * (10 - j) < 1024
assert 100 * 10 + 23 < 1024 and 100 * 4 + 24 < 1024
print("all blueprint facts OK")
