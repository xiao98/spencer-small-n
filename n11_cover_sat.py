"""n=11 probe: can 11 type-I rows (one zero coordinate, 224 points each) cover Q_11?

Universe: 1024 antipodal classes of Q_11 (rep = word with bit 10 clear).
Set (z, c): all x with d(x, c) on the 10 coordinates != z in {0,1,2,8,9,10}.
Usage: python n11_cover_sat.py [k=11] [time_limit_s=600]
"""
import sys
from ortools.sat.python import cp_model

N = 11
FULL = (1 << N) - 1
k = int(sys.argv[1]) if len(sys.argv) > 1 else 11
tl = float(sys.argv[2]) if len(sys.argv) > 2 else 600

def rep(x):
    return x if not (x >> 10) & 1 else x ^ FULL

pc = [bin(i).count("1") for i in range(1 << N)]
sets = {}
for z in range(N):
    mask = FULL ^ (1 << z)
    for c in range(1 << N):
        if (c >> z) & 1:
            continue
        cov = frozenset(rep(x) for x in range(1 << N) if pc[(x ^ c) & mask] <= 2)
        sets.setdefault(cov, (z, c))
S = list(sets.items())
print("distinct sets:", len(S), "size:", len(S[0][0]))

by_pt = [[] for _ in range(1024)]
for i, (cov, _) in enumerate(S):
    for x in cov:
        by_pt[x].append(i)

m = cp_model.CpModel()
v = [m.NewBoolVar(f"s{i}") for i in range(len(S))]
u = [m.NewBoolVar(f"u{x}") for x in range(1024)]  # covered
for x in range(1024):
    m.AddBoolOr([v[i] for i in by_pt[x]] + [u[x].Not()])
m.Add(sum(v) <= k)
# symmetry: the group is transitive on sets, so the set (z=0, c=0) is used
i0 = next(i for i, (_, zc) in enumerate(S) if zc == (0, 0))
m.Add(v[i0] == 1)
m.Maximize(sum(u))
s = cp_model.CpSolver()
s.parameters.max_time_in_seconds = tl
s.parameters.num_workers = 8
s.parameters.log_search_progress = False
r = s.Solve(m)
print("status:", s.StatusName(r), "covered classes:", s.ObjectiveValue(), "upper bound:", s.BestObjectiveBound())
print("chosen:", [S[i][1] for i in range(len(S)) if s.Value(v[i])])
