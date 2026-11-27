# Spencer's discrepancy constant: no improvement at n ≤ 12

For a real matrix A let disc(A) = min over x ∈ {±1}^n of ‖Ax‖_∞, and
f(n) = max of disc(A) over A ∈ [-1,1]^{n×n}. The best known lower bound on Spencer's
constant sup_n f(n)/√n is 5/√8 ≈ 1.7678 (an 8×8 matrix with entries in {-1,0,1}); see
[constant 10c](https://teorth.github.io/optimizationproblems/constants/10c.html).

This repository shows that **no matrix of size n ≤ 12 beats 5/√8**.

| n | statement | status |
|---|---|---|
| ≤ 9, 12 | f(n) ≤ 5√(n/8) | Kleitman counting bound (`bounds.py`); argument already on the 10c page |
| 10 | f(10) = 5 | upper bound formalised in Lean 4 (`Spencer10.lean`); proof in `PROOF_n10.md`, `LEAN_BLUEPRINT.md` |
| 11 | f(11) ≤ 5√(11/8) ≈ 5.863 | computer-assisted (`PROOF_n11.md`): hand lemma + exhaustive search, two independent programs |

Nothing here has been refereed.

## n = 10

```lean
theorem spencer_ten (A : Matrix (Fin 10) (Fin 10) ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ x : Fin 10 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 5
```

- `Spencer10.lean`: single file, `import Mathlib`. Lean `v4.37.0-rc1`, Mathlib tag
  `v4.37.0-rc1`. Compiles in about a minute. No `sorry`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`, plus seven `native_decide` instances
  (the finite lemmas of Part B of the blueprint: ball sizes, overlap counts, clique bounds).
  So the finite computations are trusted to the Lean compiler, not checked by the kernel.
- `verify_n10.py`, `verify_blueprint.py`: brute-force checks of the same finite facts in Python.
- The matching lower bound f(10) ≥ 5 is the 8×8 certificate of the 10c page padded with zeros.

## n = 11

`PROOF_n11.md`. A row either certifies a subset of a "cylinder" (224 sign vectors; attained
by a row with one zero entry), or at most 144 sign vectors (Lemma T2, by hand). An
exhaustive search then shows that cylinders plus small sets never cover the 11-cube.

- `n11_exhaust.py` (Python/numpy): 4,091,628 nodes, log in `n11_exhaust_T72.log`.
- `xcheck_cover.c` (C/OpenMP, written independently, different symmetry reduction):
  264,281,464 nodes, output in `xcheck_cover_out.txt`. Same answer, same per-depth maxima.
- `n11_t2_check.py`, `xcheck_t2_search.py`: numerical stress tests of Lemma T2.

This does not determine f(11), only f(11) ∈ [5, 5.863].

## Negative search results for n ≥ 13 (not proofs)

A ±1 matrix with disc ≥ L − 2R is a self-complementary covering code of length L and
radius R (this reduction is on the 10c page). Direct searches for the candidates the
covering-code tables leave open found no cover:

| (L, R, rows) | ratio if it existed | best found (uncovered antipodal classes) |
|---|---|---|
| (15, 4, 15) | 1.807 | 233 of 16,384 |
| (20, 6, 20) | 1.789 | 2,800 of 524,288 |
| (25, 8, 25) | 1.800 | 84,520 of 16,777,216 |

`sa_code.c` (simulated annealing; it does rediscover the known 17×17 certificate),
`polish.py` (exact best-row replacement via a Walsh–Hadamard convolution), `circ.c`
(exhaustive over circulant and negacyclic matrices for L = 15, 18, 20, 21: none).

Larger sizes, on a fixed random sample of 2^20 points only (`sa_samp.c`; three seeds each,
2·10^6 moves; "cyl" = every row has one zero entry, in a movable column):

| n | rows | ratio if it existed | uncovered fraction of the sample |
|---|---|---|---|
| 29 | cyl, r = 9 | 1.857 | 0.80–0.83% |
| 30 | ±1, r = 10 | 1.826 | 0.31–0.33% |
| 31 | cyl, r = 10 | 1.796 | 0.22–0.23% |
| 31 | 28 ±1 columns + 3 zero columns, r = 9 | 1.796 | 0.55–0.59% |

The sampled annealer is conservative: on the feasible n = 17 instance one run stopped at
0.34%. `sa_cyl.c` is the exact version with one movable zero per row (n = 19, r = 5: about
2.3% uncovered).

`frac_rows.py`: rows with fractional weights never certify more than 0/1-weight rows. The
largest family {N : w(N) < θ} with the required union bound has the Kleitman size, which
all-±1 rows (even diameter) or one-zero rows (odd diameter) already attain; checked
numerically for n = 13–16.

## Reproduce

```
python bounds.py
python verify_n10.py && python verify_blueprint.py
python n11_exhaust.py 72 6            # ~15 min on 6 cores, needs numpy >= 2.0
gcc -O3 -march=native -fopenmp -o xcheck_cover xcheck_cover.c && ./xcheck_cover
gcc -O3 -march=native -o sa_code sa_code.c -lm && ./sa_code 17 5 17 1 3000000
```

For the Lean file: create a Mathlib project at tag `v4.37.0-rc1`, add `Spencer10.lean`,
run `lake env lean Spencer10.lean`.

## AI disclosure

The proofs, the Lean formalisation and the search programs were produced with AI
assistance (Claude), and checked by recompilation and by independent re-implementation.

Hao XIAO, 2026
