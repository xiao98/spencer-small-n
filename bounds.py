"""Kleitman counting bound: for which n could disc(A)/sqrt(n) beat the record 5/sqrt(8)?
A row a in [-1,1]^n with <a,x> >= t certifies a set of sign vectors of diameter <= floor(n-t).
Kleitman: max size of a diameter-D subset of the n-cube."""
from math import comb, sqrt, floor
REC = 5 / sqrt(8)

def kleitman(n, D):
    if D >= n: return 2 ** n
    if D % 2 == 0: return sum(comb(n, i) for i in range(D // 2 + 1))
    return 2 * sum(comb(n - 1, i) for i in range((D - 1) // 2 + 1))

def feasible(n, D):  # n rows, each certifies <= 2*K sign vectors
    return 2 * n * kleitman(n, D) >= 2 ** n

print(f"record = {REC:.6f}")
print(" n  need t>   minD  ub_t  ub_ratio  live")
for n in range(2, 41):
    need = REC * sqrt(n)
    Dmin = next(D for D in range(n + 1) if feasible(n, D))   # smallest feasible diameter
    ub_t = n - Dmin                                           # disc(A) <= ub_t for all A
    live = ub_t > need + 1e-12
    print(f"{n:2d}  {need:6.3f}   {Dmin:3d}   {ub_t:3d}   {ub_t/sqrt(n):.4f}   {'LIVE' if live else '-'}")
