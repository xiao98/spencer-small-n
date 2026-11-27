# The Spencer function at n = 10

**Theorem.** For every A ∈ [-1,1]^{10×10} there is x ∈ {±1}^10 with ‖Ax‖_∞ ≤ 5.
Padding the 8×8 Hamming-code matrix of the record page with zeros gives disc = 5, so

    max_{A ∈ [-1,1]^{10×10}} disc(A) = 5,   5/√10 ≈ 1.581 < 5/√8.

So n = 10 cannot improve the record lower bound on C_10c. (The Kleitman counting
bound alone only gives disc ≤ 6 at n = 10.)

Status: human-readable proof below; the four finite facts are machine-checked by
`verify_n10.py`. A more elementary version of the argument (`LEAN_BLUEPRINT.md`) is
formalised in Lean 4 in `Spencer10.lean`. Not refereed.

## Set-up

Suppose disc(A) > 5. Fix a row a. Flipping coordinates, write a = c ∘ |a| with a sign
pattern c (its *centre*) and weights w = |a| ∈ [0,1]^10. For N ⊆ [10] let x_N be c with the
coordinates in N flipped; then ⟨a, x_N⟩ = w(N^c) − w(N). Let

    F = { N : ⟨a, x_N⟩ > 5 }.

The row certifies exactly the points x_N (N ∈ F) and their antipodes.

**Union property.** If N, N' ∈ F then adding the two inequalities gives
2·w((N∪N')^c) − 2·w(N∩N') > 10, hence w((N∪N')^c) > 5, hence |N ∪ N'| ≤ 4.

Two kinds of rows:

- **Type I**: every N ∈ F has |N| ≤ 2. The row certifies a subset of B(c,2) ∪ B(−c,2):
  at most 2·56 = 112 points.
- **Type II**: F contains a set of size ≥ 3. By Lemma A, |F| ≤ 36: at most 72 points.

**Lemma A.** A family of subsets of [10] with pairwise unions of size ≤ 4 that contains a
set of size ≥ 3 has at most 36 members. (Fact 3: exact max-clique computation. By hand:
if {1,2,3} ∈ F, every member is A ∪ J with A ⊆ {1,2,3}, |J| ≤ 1; the families
𝒜_j = {A : A∪{j} ∈ F} must satisfy |A ∪ A'| ≤ 2 across different j, which caps the total
at 8 + 7·4.)

## Proof

Let j be the number of Type I rows. All 1024 sign vectors must be certified.

1. **j ≤ 7.** At most 112j + 72(10−j) ≤ 1000 < 1024 points.

2. **Structure of the centres for j ≥ 8.** Take the 2j centres ±c_i of the Type I rows and
   join two of them when their Hamming distance is ≤ 4. Two rows i, k whose centres lie in
   components not related by the antipodal map have d(c_i,c_k) ≥ 5 and d(c_i,−c_k) ≥ 5, so
   d(c_i,c_k) = 5, i.e. c_i ⊥ c_k. There are no three pairwise orthogonal sign vectors in
   dimension 10 (Fact 2), so there are at most 2 antipodal classes of components, hence
   **at most 4 components**.

3. **Forest bound.** Balls of radius 2 with centres at distance ≤ 4 share ≥ 6 points
   (Fact 1). By the Hunter–Worsley inequality, for a spanning forest of the graph,

       |⋃ balls| ≤ 112j − 6·(2j − #components) ≤ 112j − 6·(2j − 4).

   - j = 8: balls ≤ 824, plus 2·72 → 968 < 1024.
   - j = 9: balls ≤ 924, plus 72 → 996 < 1024.
   - j = 10 with ≤ 3 components: ≤ 1018 < 1024.

4. **j = 10 with exactly 4 components.** The bound gives exactly 1024, so equality must
   hold for *every* spanning forest. Components are K₁, −K₁, K₂, −K₂, and every centre of
   K₁ is orthogonal to every centre of K₂. One of them, say K₁, has ≥ 5 centres.
   - Equality forces every joined pair to share exactly 6 points: distance 3 or 4.
   - Two vectors orthogonal to a common sign vector are at even distance: so distance 4.
   - Two centres of K₁ that are not joined would be at even distance ≥ 6, so one is within
     4 of the antipode of the other, merging K₁ with −K₁. So K₁ is pairwise at distance 4.
   - Then a star centred at c₁ ∈ K₁ is a spanning tree of K₁, and equality in
     Hunter–Worsley requires B(c₂,2) ∩ B(c₃,2) ⊆ B(c₁,2). This never happens for three
     centres pairwise at distance 4 (Fact 4). Contradiction. ∎

## Remarks

- The reformulation is general: at size n with threshold t, a row certifies a translate
  of a family with pairwise unions of size < n − t. This is a wider class than the
  covering codes with a common support used on the record page.
- n = 11 is not settled by this argument: there a row with one zero certifies
  B_{10}(2) × Q_1 (224 points with antipodes; 11 rows give 2464 ≥ 2048), and
  disc = 6 would give 6/√11 ≈ 1.809. `search_n11.py` (annealing, 12 restarts) plateaus at
  154 uncovered points out of 2048 every time. That is evidence, not a proof.
