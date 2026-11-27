# Lean blueprint: the Spencer function at n = 10

Goal theorem (exact statement to prove, Lean 4 + Mathlib):

```lean
theorem spencer_ten (A : Matrix (Fin 10) (Fin 10) ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ x : Fin 10 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 5
```

All finite lemmas below are brute-force checked in `verify_blueprint.py`.
This proof is deliberately more elementary than `PROOF_n10.md` (no graph components, no
Hunter–Worsley).

## Encoding

- `Pt` = 10-bit words (`BitVec 10` or `Fin 1024`, whichever is easier). `pc` = popcount,
  `d x y = pc (x ^^^ y)`, `neg x = x ^^^ 1023`.
- `e : Pt → Fin 10 → ℝ`, `e x j = if bit j of x then -1 else 1`. Note `e (neg x) = - e x`.
- `U c = {x | d x c ≤ 2 ∨ d x c ≥ 8}` (ball of radius 2 around c, and around `neg c`).

## Part A: from the real matrix to combinatorics

Assume for contradiction `∀ x : Pt, ∃ i, |∑ j, A i j * e x j| > 5`.
For row i let `c i` = the word whose bit j is set iff `A i j < 0`, and
`S i = {x | ∑ j, A i j * e x j > 5}`.

- **A1 (union property).** `x ∈ S i → y ∈ S i → pc ((x ^^^ c i) ||| (y ^^^ c i)) ≤ 4`.
  Proof: `∑ j, A i j * (e x j + e y j) > 10`. The j-th term is ≤ 2 when bit j of x, of y
  and of `c i` all agree, and ≤ 0 otherwise. So at least 6 coordinates agree in all three.
- **A2 (cover).** Every x is in `S i` or `neg x ∈ S i` for some i.

So it suffices to prove the combinatorial core:

> **Core.** There are no `c : Fin 10 → Pt`, `S : Fin 10 → Finset Pt` with
> (union) `∀ i, ∀ x ∈ S i, ∀ y ∈ S i, pc ((x ^^^ c i) ||| (y ^^^ c i)) ≤ 4` and
> (cover) `∀ x, ∃ i, x ∈ S i ∨ neg x ∈ S i`.

## Part B: finite lemmas (by `decide` / `native_decide` / `bv_decide`)

Translation by xor is a bijection that preserves `d`, so each lemma is stated with one
centre moved to 0.

- **L1.** `(U 0).card = 112`.
- **L2.** `pc t ≠ 5 → (U t \ U 0).card ≤ 100`.
- **L3.** `¬ (pc u = 5 ∧ pc v = 5 ∧ pc (u ^^^ v) = 5)`. (Also true by parity.)
- **L4.** `pc a ≠ 5 → pc b ≠ 5 →`
  `(U 0 \ (U a ∪ U b)).card ≤ 99 ∨ (U a \ (U 0 ∪ U b)).card ≤ 99 ∨ (U b \ (U 0 ∪ U a)).card ≤ 99`.
  (Brute force gives 90.)
- **L5 (type II).** Write `comp p q := pc (p ||| q) ≤ 4`. For every `N0` with `pc N0 ≥ 3`:
  - `{x | comp x N0 ∧ (x = N0 ∨ pc x ≤ 2)}.card ≤ 49` (actual max 36);
  - for every `s` with `comp s N0`, `pc s ≥ 3`, `s ≠ N0`:
    `{x | comp x N0 ∧ comp x s}.card ≤ 49` (actual max 40).

## Part C: the argument

Call two centres *linked* if `d c c' ≠ 5`.

- **C1 (type I).** If every `x ∈ S i` has `d x (c i) ≤ 2`, then `S i ∪ neg (S i) ⊆ U (c i)`.
- **C2 (type II).** Otherwise some `x0 ∈ S i` has `pc (x0 ^^^ c i) ≥ 3`. Translating by
  `c i` and applying L5 (case: some other member of size ≥ 3 exists, or not) gives
  `(S i).card ≤ 49`, so `S i ∪ neg (S i)` has at most 98 points.
- **C3.** Among any three centres, two are linked (L3, after translation).
- **C4 (weak union bound).** For every finite set `T` of centres,
  `(⋃ c ∈ T, U c).card ≤ 100 * T.card + 24`.
  Induction on `T.card`. For card ≤ 2 use L1 (112 each). For card ≥ 3 pick three centres,
  two of them k, i are linked (C3), so `(U k \ U i).card ≤ 100` (L2 translated), hence
  removing k loses at most 100 points.
- **C5 (a centre with two links).** If `T.card ≥ 5` there are distinct `p, a, b ∈ T` with
  p linked to a and to b. Proof: take five distinct centres v1..v5. Two of v1, v2, v3 are
  linked, call them x, y. If x or y is linked to a third centre we are done. Otherwise x is
  orthogonal to the other three centres; by C3 those three are pairwise linked, and any of
  them has two links.
- **C6 (strict union bound).** If `T.card ≥ 5` then
  `(⋃ c ∈ T, U c).card ≤ 100 * T.card + 23`.
  By C5 and L4 (translated so that p = 0) one of p, a, b, call it k, has at most 99 points
  outside the other two, so removing k loses at most 99 points; apply C4 to `T \ {k}`.
- **C7 (count).** Let J = rows of type I, `T` = the set of their centres (so
  `T.card ≤ J.card`). All 1024 points are covered, hence
  `1024 ≤ (⋃ c ∈ T, U c).card + 98 * (10 - J.card)`.
  - `J.card ≤ 9`: right side ≤ `100 * J.card + 24 + 98 * (10 - J.card) ≤ 1022`.
  - `J.card = 10`, `T.card ≤ 4`: right side ≤ 424.
  - `J.card = 10`, `T.card ≥ 5`: right side ≤ `100 * 10 + 23 = 1023`.
  Contradiction in every case.
