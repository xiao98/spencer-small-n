"""Machine checks of the finite facts used in the proof that
   max_{A in [-1,1]^{10x10}} disc(A) = 5.   (see PROOF_n10.md)"""
import itertools
n = 10
pts = list(range(1 << n))
pc = [bin(v).count("1") for v in pts]
ball = lambda c: {c ^ v for v in pts if pc[v] <= 2}

# Fact 1: |B(c,2)| = 56 and |B(c,2) ∩ B(c',2)| >= 6 whenever 0 <= d(c,c') <= 4, = 0 for d >= 5.
B0 = ball(0); assert len(B0) == 56
ov = {d: len(B0 & ball((1 << d) - 1)) for d in range(n + 1)}
print("overlap by centre distance:", ov)
assert all(ov[d] >= 6 for d in range(5)) and all(ov[d] == 0 for d in range(5, n + 1))

# Fact 2: no three pairwise orthogonal vectors in {+-1}^10 (distance exactly 5 pairwise).
five = [v for v in pts if pc[v] == 5]
assert not any(pc[v ^ w] == 5 for v in five for w in five)      # WLOG first vector = 0
print("no 3 pairwise orthogonal sign vectors in dim 10: OK")

# Fact 3 (Lemma A): a family of subsets of [10] with pairwise |N ∪ N'| <= 4 that contains a
# set of size >= 3 has at most 36 members.  WLOG it contains {0,1,2}; exact max clique.
base = 0b111
V = [v for v in pts if pc[v] <= 4 and pc[v | base] <= 4]
adj = {v: {w for w in V if w != v and pc[v | w] <= 4} for v in V}
best = 0
def bk(R, P, X):
    global best
    if not P and not X: best = max(best, len(R)); return
    if len(R) + len(P) <= best: return
    u = max(P | X, key=lambda z: len(adj[z] & P))
    for v in list(P - adj[u]):
        bk(R | {v}, P & adj[v], X & adj[v]); P = P - {v}; X = X | {v}
bk({base}, set(adj[base]), set())
print("max family containing a 3-set:", best); assert best == 36

# Fact 4: three centres pairwise at distance 4 never satisfy B(c2) ∩ B(c3) ⊂ B(c1).
c2 = 0; ok = True
for c3 in [v for v in pts if pc[v] == 4][:1]:                     # WLOG by symmetry
    for c1 in pts:
        if pc[c1 ^ c2] == 4 and pc[c1 ^ c3] == 4 and (ball(c2) & ball(c3)) <= ball(c1): ok = False
assert ok; print("star-tightness impossible for pairwise distance 4: OK")

# Arithmetic of the case split (j = number of rows whose set lies in a radius-2 ball).
for j in range(11):
    cap = 112 * j + 72 * (10 - j)
    if cap < 1024: verdict = "counting"
    else:
        comp = 4; union_balls = 112 * j - 6 * (2 * j - comp)
        tot = union_balls + 72 * (10 - j)
        verdict = f"forest bound total<= {tot}" + ("  (tight -> Fact 4)" if tot == 1024 else "")
        assert tot <= 1024
    print(f"j={j:2d} cap={cap:4d}  {verdict}")
