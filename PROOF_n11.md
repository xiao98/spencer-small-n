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

Write δ_j = 1 − w_j, W = Σ w_j and θ = (W − t0)/2, so that N ∈ F ⟺ w(N) < θ
⟺ w(N) + Σ_{j∉N} δ_j < 11 − |N| − t0. In particular members have size ≤ 5
(size 6 would need a non-negative sum < 5 − t0 < 0).

Constants: 6 − t0 ≈ 0.13698, 7 − t0 ≈ 1.13698, t0 − 5 ≈ 0.86302, 18 − 3t0 ≈ 0.41094,
19 − 3t0 ≈ 1.41094.

(a) *F has a 5-set N0.* Then w(N0) + Σ_{j∉N0} δ_j < s, so θ < s, while every j ∉ N0 has
w_j > 1 − s > θ. Every member is a subset of N0: |F| ≤ 32.

(b) *Core lemma.* Let C be a 4-set, Δ = Σ_{j∉C} δ_j, and assume w(C) + Δ < 1.411.
Here W = w(C) + 7 − Δ.
- No member has two elements outside C: its weight is ≥ 2 − Δ, and 2 − Δ < θ means
  w(C) + Δ > t0 − 3 ≈ 2.863.
- For A ⊆ C and j ∉ C: A ∪ {j} ∈ F ⟺ h(A) := w(A) − w(C∖A) < 2δ_j − Δ − (t0 − 5).
- Suppose some j has a complementary pair A, C∖A. Since h(A) + h(C∖A) = 0,
  2δ_j − Δ > 0.863. As δ_j ≤ Δ this gives Δ > 0.863, hence w(C) < 0.548. For j' ≠ j,
  δ_j' ≤ Δ − δ_j, so 2δ_j' − Δ − 0.863 < −1.726, while h(A) ≥ −w(C) > −0.548: j' has no
  sets. Total ≤ 16 (subsets of C) + 16.
- Otherwise each j has at most one set from each of the 8 complementary pairs:
  total ≤ 16 + 7·8 = 72.

(c) *F has a 4-set N0:* w(N0) + Δ < 7 − t0 ≈ 1.137 < 1.411, apply (b) with C = N0.

(d) *All members have size ≤ 3.* Then type II means: the 3-sets have no common element
(in particular there are at least two). They pairwise meet, since unions have size ≤ 5.
- *All pairwise intersections have size 2.* Take N1 = {a,b,c}, N2 = {a,b,d}. Some 3-set
  N3 does not contain both a and b (else a is common); meeting N1 and N2 in two elements
  forces N3 ∈ {acd, bcd}. Every 3-set containing {a,b} must then be abc or abd. So the
  3-sets lie in the 4-set {a,b,c,d}: |F| ≤ (1 + 11 + 55) + 4 = 71.
- *Otherwise* some N1 ∩ N2 = {x}, and some 3-set N3 avoids x, so N1 ∩ N2 ∩ N3 = ∅.
  Let m_j ∈ {0,1,2} be the number of N_i containing j and n_m the number of coordinates
  with m_j = m. Adding the three inequalities: Σ_j (3 − 2m_j) w_j > 3t0 ≈ 17.589, and the
  left side is ≤ 3n_0 + n_1, so 3n_0 + n_1 ≥ 18. With n_1 + 2n_2 = 9, n_0 + n_1 + n_2 = 11
  this is n_2 ≥ 3, and n_1 ≥ 0 gives n_2 ≤ 4: (n_2,n_1,n_0) = (3,3,5) or (4,1,6).
  - (3,3,5): with K the three core coordinates (m = 2),
    w(K) + Σ_{m=1} δ_j + 3 Σ_{m=0} δ_j < 18 − 3t0 ≈ 0.411. Then W ≤ 8 + w(K) gives
    θ < 1.274, and two non-core elements weigh ≥ 2 − 0.411 > θ. Members are a subset of K
    plus at most one of the 8 other coordinates: |F| ≤ 8·9 = 72.
  - (4,1,6): with C the four core coordinates, w(C) + Σ_{m=1} δ_j + 3 Σ_{m=0} δ_j
    < 19 − 3t0 ≈ 1.411, so w(C) + Δ < 1.411: apply (b).

Cases (a), (c), (d) are exhaustive. The bound is attained by w = (0,0,0,1,…,1). All
integer conclusions come from strict inequalities between non-integers, so ties play no
role. This lemma was checked line by line by an independent reviewer (an AI agent that saw
only this section), and stress-tested numerically by three separate programs.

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
