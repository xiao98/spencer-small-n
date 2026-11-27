# n = 11 cannot beat the record

**Claim.** For every A ∈ [-1,1]^{11×11} there is x ∈ {±1}^11 with ‖Ax‖_∞ ≤ t0, where
t0 = 5·√(11/8) ≈ 5.8630. Hence disc(A)/√11 ≤ 5/√8: size 11 cannot improve the record
lower bound on C_10c.

Status: computer-assisted. Lemma T2 is a hand proof (numerically stress-tested by
`n11_t2_check.py`); the cover search is `n11_exhaust.py`, cross-checked by an independently
written C program `xcheck_cover.c` (different symmetry reduction, 264M nodes, 827 s: no
cover, same maximal unions 324/424/514/604/686). Not formalised, not read by a human.
This does **not** determine the exact value f(11) ∈ [5, 5.863].

## Set-up

Suppose every x has a row with |⟨a,x⟩| > t0. For a row a = c ∘ w (sign pattern c, weights
w ∈ [0,1]^11) let F = {N ⊆ [11] : w(N^c) − w(N) > t0}; the row certifies the points
c⊕N (N ∈ F) and their antipodes. Put s = 6 − t0 ≈ 0.137.

- Pairs: N, N' ∈ F ⇒ |N ∪ N'| ≤ 5.
- **Type I**: for some coordinate z, every N ∈ F has |N ∖ {z}| ≤ 2. The certified points
  lie in the cylinder Cyl(z,c) = {x : d(x,c) off z is ≤ 2 or ≥ 8}: 224 points =
  112 antipodal classes.
- **Type II**: everything else.

## Lemma T2: a type II row has |F| ≤ 72 (≤ 72 antipodal classes)

Write δ_j = 1 − w_j.

(a) *F has a 5-set N0.* Then w(N0) + Σ_{j∉N0} δ_j < s, so θ = (W − t0)/2 < s and every
member is a subset of N0: |F| ≤ 32.

(b) *Core lemma.* Let C be a 4-set, Δ = Σ_{j∉C} δ_j, and assume w(C) + Δ < 1.411. Then
no member has two elements outside C (it would need 1.4315 < (w(C)+Δ)/2), and
A ∪ {j} ∈ F ⟺ h(A) := w(A) − w(C∖A) < 2δ_j − Δ − 0.863. If some j has a complementary
pair A, C∖A then 2δ_j − Δ > 0.863, so Δ > 0.863, w(C) < 0.548, and every other j' needs
h(A) < −0.863 ≤ −w(C): impossible, total ≤ 16 + 16. Otherwise each j has ≤ 8 sets:
total ≤ 16 + 7·8 = 72.

(c) *F has a 4-set N0* (and no 5-set): w(N0) + Δ < 7 − t0 = 1.137, apply (b).

(d) *All members have size ≤ 3, 3-sets have no common element.* 3-sets pairwise meet.
- If all pairwise intersections have size 2, the 3-sets are the four 3-subsets of a
  4-set: |F| ≤ 67 + 4.
- Otherwise there are three 3-sets with empty common intersection. Adding their three
  inequalities, with n_m = number of coordinates in exactly m of them:
  3n_0 + n_1 ≥ 18, so (n_2,n_1,n_0) = (3,3,5) or (4,1,6).
  - (3,3,5): the three core coordinates have total weight < 0.411 and all others have
    total deficit < 0.411; θ < 1.274, so a member has ≤ 1 non-core element: ≤ 8·9 = 72.
  - (4,1,6): the four core coordinates C satisfy w(C) + Δ < 1.411: apply (b).

## Cover search

All 2048 points = 1024 antipodal classes must be covered by j cylinders and 11 − j sets
of ≤ 72 classes. j ≥ 1 since 11·72 < 1024.

`n11_exhaust.py` lists the cylinders of a hypothetical cover in greedy order (largest
marginal gain next). Then gains are non-increasing, and every later cylinder has gain at
most the gain chosen at each earlier step. The first cylinder is (z=0, c=0) by symmetry;
children are taken up to coordinate permutations fixing all chosen rows; a node dies when
union + (best remaining gains, each counted as at least 72) < 1024.

Result (T2 = 72, 776 s on 6 processes):

    nodes per depth: 1, 7, 176, 16396, 822328, 2811696, 441024, 0, ...
    max union (classes) at depth 2..7: 224→(324), 424, 514, 604, 686
    COVERS FOUND: 0

No branch survives past 7 rows. ∎

## Side observations

- Best coverage found by 11 cylinders: 947 of 1024 classes (local search), 922 by CP-SAT
  in 9 minutes; CP-SAT's upper bound never moved from 1024.
- At threshold just above 5 type II rows can be larger (92 sets found), so proving
  f(11) = 5 needs more than this argument.
