/-
The Spencer function at n = 10: every real 10 x 10 matrix with entries in [-1, 1]
has a +-1 colouring with all row discrepancies at most 5.
Formalisation of LEAN_BLUEPRINT.md (Part B finite lemmas by `native_decide`,
Parts A and C axiom-free beyond the standard three).
-/
import Mathlib

namespace Spencer

abbrev Pt := BitVec 10

def bitN (n j : Nat) : Nat := if n.testBit j then 1 else 0

def pcN (n : Nat) : Nat :=
  bitN n 0 + bitN n 1 + bitN n 2 + bitN n 3 + bitN n 4 + bitN n 5 + bitN n 6 + bitN n 7
    + bitN n 8 + bitN n 9

def pc (x : Pt) : Nat := pcN x.toNat
def dist (x y : Pt) : Nat := pc (x ^^^ y)
def inU (c x : Pt) : Prop := dist x c ≤ 2 ∨ 8 ≤ dist x c
instance (c : Pt) : DecidablePred (inU c) := fun x => by unfold inU; infer_instance
def U (c : Pt) : Finset Pt := Finset.univ.filter (inU c)
def cardP (P : Pt → Prop) [DecidablePred P] : Nat := (Finset.univ.filter P).card

theorem cardP_congr {P Q : Pt → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x) : cardP P = cardP Q := by
  unfold cardP; rw [Finset.filter_congr (fun x _ => h x)]

/-! ## Part B : finite lemmas -/

def tabPc : Array Nat := (Array.range 1024).map pcN
def pcT (n : Nat) : Nat := tabPc.getD n 0
def uN (c x : Nat) : Bool := decide (pcT (x ^^^ c) ≤ 2) || decide (8 ≤ pcT (x ^^^ c))
def cnt (p : Nat → Bool) : Nat := (List.range 1024).countP p

theorem pcT_spec : ∀ n < 1024, pcT n = pcN n := by native_decide

theorem pcT_toNat (x : Pt) : pcT x.toNat = pc x := pcT_spec _ x.isLt

theorem uN_iff (c x : Pt) : uN c.toNat x.toNat = true ↔ inU c x := by
  have h := pcT_toNat (x ^^^ c)
  rw [BitVec.toNat_xor] at h
  simp [uN, inU, dist, h]

theorem cardP_cnt {P : Pt → Prop} [DecidablePred P] (p : Nat → Bool)
    (h : ∀ x : Pt, P x ↔ p x.toNat = true) : cardP P = cnt p := by
  rw [cardP_congr h]
  have : cnt p = ((Finset.range 1024).filter (fun n => p n = true)).card := by
    simp [cnt, Finset.card, Finset.filter, Finset.range, Multiset.range, List.countP_eq_length_filter]
  rw [this]
  unfold cardP
  refine Finset.card_bij (fun x _ => x.toNat) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hx, x.isLt]
  · intro x _ y _ hxy
    exact BitVec.eq_of_toNat_eq hxy
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨BitVec.ofNat 10 n, ?_, ?_⟩
    · simp [Nat.mod_eq_of_lt hn.1, hn.2]
    · simp [Nat.mod_eq_of_lt hn.1]

theorem all_range {f : Nat → Bool} (h : (List.range 1024).all f = true) (t : Pt) :
    f t.toNat = true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr t.isLt)

theorem chk1 : cnt (uN 0) = 112 := by native_decide

theorem chk2 : (List.range 1024).all (fun t => pcT t == 5 ||
    decide (cnt (fun x => uN t x && !uN 0 x) ≤ 100)) = true := by native_decide

theorem chk3 : (List.range 1024).all (fun u => (List.range 1024).all fun v =>
    !(pcT u == 5 && pcT v == 5 && pcT (u ^^^ v) == 5)) = true := by native_decide

def priv (L : List Nat) (k i j : Nat) : Nat :=
  L.countP (fun y => !uN i (y ^^^ k) && !uN j (y ^^^ k))

def chk4fn (L : List Nat) : Bool :=
  (List.range 1024).all fun a => pcT a == 5 || (List.range 1024).all fun b => pcT b == 5 ||
    (decide (priv L 0 a b ≤ 99) || decide (priv L a 0 b ≤ 99) || decide (priv L b 0 a ≤ 99))


theorem chk4 : chk4fn ((List.range 1024).filter (uN 0)) = true := by native_decide

def compN (p q : Nat) : Bool := decide (pcT (p ||| q) ≤ 4)

theorem chk5a : (List.range 1024).all (fun n0 => decide (pcT n0 < 3) ||
    decide (cnt (fun x => compN x n0 && (x == n0 || decide (pcT x ≤ 2))) ≤ 49)) = true := by
  native_decide

theorem chk5b : (List.range 1024).all (fun n0 => decide (pcT n0 < 3) ||
    (List.range 1024).all fun s => !compN s n0 || decide (pcT s < 3) || s == n0 ||
      decide (cnt (fun x => compN x n0 && compN x s) ≤ 49)) = true := by
  native_decide

/-! ### Bridges to `BitVec 10` statements -/

theorem xor_tr (x c t : Pt) : (x ^^^ t) ^^^ (c ^^^ t) = x ^^^ c := by
  rw [show (x ^^^ t) ^^^ (c ^^^ t) = (x ^^^ c) ^^^ (t ^^^ t) by ac_rfl]; simp

theorem xor_cancel (x t : Pt) : (x ^^^ t) ^^^ t = x := by
  rw [BitVec.xor_assoc]; simp

theorem inU_tr (c x t : Pt) : inU (c ^^^ t) (x ^^^ t) ↔ inU c x := by
  simp [inU, dist, xor_tr]

theorem inU_zero_tr (x t : Pt) : inU 0#10 (x ^^^ t) ↔ inU t x := by
  simp [inU, dist]

theorem cardP_tr (P : Pt → Prop) [DecidablePred P] (t : Pt) :
    cardP (fun x => P (x ^^^ t)) = cardP P := by
  unfold cardP
  refine Finset.card_bij (fun x _ => x ^^^ t) ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro x _ y _ h
    have := congrArg (· ^^^ t) h
    simpa [xor_cancel] using this
  · intro y hy
    refine ⟨y ^^^ t, ?_, xor_cancel y t⟩
    simpa [xor_cancel] using hy

theorem sdiff_card (k i j : Pt) :
    (U k \ (U i ∪ U j)).card = cardP (fun x => inU k x ∧ ¬ inU i x ∧ ¬ inU j x) := by
  have : U k \ (U i ∪ U j) = Finset.univ.filter (fun x => inU k x ∧ ¬ inU i x ∧ ¬ inU j x) := by
    ext x; simp [U, not_or]
  rw [this]; rfl

theorem sdiff_tr (k i j t : Pt) :
    (U (k ^^^ t) \ (U (i ^^^ t) ∪ U (j ^^^ t))).card = (U k \ (U i ∪ U j)).card := by
  rw [sdiff_card, sdiff_card,
    ← cardP_tr (fun x => inU (k ^^^ t) x ∧ ¬ inU (i ^^^ t) x ∧ ¬ inU (j ^^^ t) x) t]
  exact cardP_congr (fun x => by simp [inU_tr])

theorem U_card (c : Pt) : (U c).card = 112 := by
  have h1 : (U c).card = cardP (fun x => inU 0#10 (x ^^^ c)) :=
    cardP_congr (fun x => (inU_zero_tr x c).symm)
  rw [h1, cardP_tr (inU 0#10) c, cardP_cnt (uN 0) (fun x => (uN_iff 0#10 x).symm)]
  exact chk1

theorem L2_zero (t : Pt) (ht : pc t ≠ 5) : (U t \ (U 0#10 ∪ U 0#10)).card ≤ 100 := by
  have h := all_range chk2 t
  rw [sdiff_card, cardP_cnt (fun x => uN t.toNat x && !uN 0 x)
    (fun x => by rw [← uN_iff t x, ← uN_iff 0#10 x]; simp)]
  simpa [pcT_toNat, ht] using h

theorem L2 (k i : Pt) (h : dist k i ≠ 5) : (U k \ U i).card ≤ 100 := by
  have h1 := sdiff_tr k i i i
  have h2 := L2_zero (k ^^^ i) h
  simp only [BitVec.xor_self] at h1
  simp only [Finset.union_self] at h1 h2
  omega

theorem L3 (a b c : Pt) : dist a b ≠ 5 ∨ dist a c ≠ 5 ∨ dist b c ≠ 5 := by
  have h := all_range (all_range chk3 (a ^^^ b)) (a ^^^ c)
  have e : (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := by
    rw [show (a ^^^ b) ^^^ (a ^^^ c) = (b ^^^ c) ^^^ (a ^^^ a) by ac_rfl]; simp
  have h3 := pcT_toNat ((a ^^^ b) ^^^ (a ^^^ c))
  rw [BitVec.toNat_xor, e] at h3
  simp only [pcT_toNat, h3] at h
  unfold dist
  simp at h
  omega

def L0 : List Nat := (List.range 1024).filter (uN 0)

theorem priv_eq (k i j : Pt) :
    (U k \ (U i ∪ U j)).card = priv L0 k.toNat i.toNat j.toNat := by
  rw [sdiff_card]
  have h1 : cardP (fun x => inU k x ∧ ¬ inU i x ∧ ¬ inU j x)
      = cardP (fun x => (fun y => inU 0#10 y ∧ ¬ inU i (y ^^^ k) ∧ ¬ inU j (y ^^^ k)) (x ^^^ k)) :=
    cardP_congr (fun x => by simp [inU_zero_tr])
  rw [h1, cardP_tr (fun y => inU 0#10 y ∧ ¬ inU i (y ^^^ k) ∧ ¬ inU j (y ^^^ k)) k,
    cardP_cnt (fun y => (!uN i.toNat (y ^^^ k.toNat) && !uN j.toNat (y ^^^ k.toNat)) && uN 0 y)
      (fun x => by
        rw [← uN_iff, ← uN_iff, ← uN_iff]
        simp only [BitVec.toNat_xor]
        have z : (0#10).toNat = 0 := rfl
        rw [z]
        cases uN 0 x.toNat <;> cases uN i.toNat (x.toNat ^^^ k.toNat) <;>
          cases uN j.toNat (x.toNat ^^^ k.toNat) <;> simp)]
  simp [priv, cnt, L0, List.countP_filter]

theorem L4_zero (a b : Pt) (ha : pc a ≠ 5) (hb : pc b ≠ 5) :
    (U 0#10 \ (U a ∪ U b)).card ≤ 99 ∨ (U a \ (U 0#10 ∪ U b)).card ≤ 99
      ∨ (U b \ (U 0#10 ∪ U a)).card ≤ 99 := by
  have h := chk4
  unfold chk4fn at h
  have h1 := all_range h a
  rw [Bool.or_eq_true] at h1
  have h2 := h1.resolve_left (by rw [pcT_toNat]; simpa using ha)
  have h3 := all_range h2 b
  rw [Bool.or_eq_true] at h3
  have h4 := h3.resolve_left (by rw [pcT_toNat]; simpa using hb)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h4
  rw [priv_eq, priv_eq, priv_eq]
  exact or_assoc.mp h4

theorem L4 (p a b : Pt) (ha : dist p a ≠ 5) (hb : dist p b ≠ 5) :
    (U p \ (U a ∪ U b)).card ≤ 99 ∨ (U a \ (U p ∪ U b)).card ≤ 99
      ∨ (U b \ (U p ∪ U a)).card ≤ 99 := by
  have ha' : pc (a ^^^ p) ≠ 5 := by rw [BitVec.xor_comm]; exact ha
  have hb' : pc (b ^^^ p) ≠ 5 := by rw [BitVec.xor_comm]; exact hb
  have h := L4_zero (a ^^^ p) (b ^^^ p) ha' hb'
  have e1 := sdiff_tr p a b p
  have e2 := sdiff_tr a p b p
  have e3 := sdiff_tr b p a p
  simp only [BitVec.xor_self] at e1 e2 e3
  rw [e1, e2, e3] at h
  exact h

theorem comp_iff (x y : Pt) : compN x.toNat y.toNat = true ↔ pc (x ||| y) ≤ 4 := by
  have h := pcT_toNat (x ||| y)
  rw [BitVec.toNat_or] at h
  simp [compN, h]

theorem L5a (n0 : Pt) (h0 : 3 ≤ pc n0) :
    cardP (fun x => pc (x ||| n0) ≤ 4 ∧ (x = n0 ∨ pc x ≤ 2)) ≤ 49 := by
  have h := all_range chk5a n0
  rw [cardP_cnt (fun x => compN x n0.toNat && (x == n0.toNat || decide (pcT x ≤ 2)))
    (fun x => by rw [← comp_iff]; simp [pcT_toNat, BitVec.toNat_inj])]
  have h0' : ¬ pc n0 < 3 := by omega
  simpa [pcT_toNat, h0'] using h

theorem L5b (n0 s : Pt) (h0 : 3 ≤ pc n0) (hs : pc (s ||| n0) ≤ 4) (hs3 : 3 ≤ pc s)
    (hne : s ≠ n0) :
    cardP (fun x => pc (x ||| n0) ≤ 4 ∧ pc (x ||| s) ≤ 4) ≤ 49 := by
  have h0' : ¬ pc n0 < 3 := by omega
  have hs3' : ¬ pc s < 3 := by omega
  have h1 := all_range chk5b n0
  simp only [pcT_toNat, h0', decide_false, Bool.false_or] at h1
  have h := all_range h1 s
  rw [cardP_cnt (fun x => compN x n0.toNat && compN x s.toNat)
    (fun x => by rw [← comp_iff, ← comp_iff]; simp)]
  have hc := (comp_iff s n0).mpr hs
  have hne' : ¬ s.toNat = n0.toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
  simpa [pcT_toNat, hs3', hc, hne'] using h

/-! ## Part C : the argument -/

theorem pc_not (y : Pt) : pc (~~~y) + pc y = 10 := by
  have h : ∀ n < 1024, pcN (1023 - n) + pcN n = 10 := by decide +kernel
  have := h y.toNat y.isLt
  simpa [pc, BitVec.toNat_not] using this

theorem dist_not (x c : Pt) : dist (~~~x) c + dist x c = 10 := by
  unfold dist
  rw [← BitVec.not_xor_left]
  exact pc_not _

/-- Points covered by a set `S` together with its antipode. -/
def Cov (S : Finset Pt) : Finset Pt := Finset.univ.filter (fun x => x ∈ S ∨ ~~~x ∈ S)

theorem Cov_card_le (S : Finset Pt) : (Cov S).card ≤ 2 * S.card := by
  have hsub : Cov S ⊆ S ∪ S.image (fun x => ~~~x) := by
    intro x hx
    simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨~~~x, h, BitVec.not_not⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le S (S.image (fun x => ~~~x))
  have h3 : (S.image (fun x : Pt => ~~~x)).card ≤ S.card := Finset.card_image_le
  omega

/-- C1 -/
theorem typeI_sub (c : Pt) (S : Finset Pt) (hI : ∀ x ∈ S, dist x c ≤ 2) : Cov S ⊆ U c := by
  intro x hx
  simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, inU]
  rcases hx with h | h
  · exact Or.inl (hI x h)
  · have h1 := hI _ h
    have h2 := dist_not x c
    right; omega

/-- C2 -/
theorem typeII_card (c : Pt) (S : Finset Pt)
    (hU : ∀ x ∈ S, ∀ y ∈ S, pc ((x ^^^ c) ||| (y ^^^ c)) ≤ 4)
    (hII : ¬ ∀ x ∈ S, dist x c ≤ 2) : S.card ≤ 49 := by
  push Not at hII
  obtain ⟨x0, hx0, h0⟩ := hII
  have h0' : 3 ≤ pc (x0 ^^^ c) := h0
  by_cases hs : ∃ s ∈ S, 3 ≤ pc (s ^^^ c) ∧ s ^^^ c ≠ x0 ^^^ c
  · obtain ⟨s, hsS, hs3, hne⟩ := hs
    have hsub : S ⊆ Finset.univ.filter
        (fun x => pc ((x ^^^ c) ||| (x0 ^^^ c)) ≤ 4 ∧ pc ((x ^^^ c) ||| (s ^^^ c)) ≤ 4) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hU x hx x0 hx0, hU x hx s hsS⟩
    calc S.card ≤ cardP (fun x => (fun y => pc (y ||| (x0 ^^^ c)) ≤ 4 ∧ pc (y ||| (s ^^^ c)) ≤ 4)
            (x ^^^ c)) := Finset.card_le_card hsub
      _ = cardP (fun y => pc (y ||| (x0 ^^^ c)) ≤ 4 ∧ pc (y ||| (s ^^^ c)) ≤ 4) :=
          cardP_tr (fun y => pc (y ||| (x0 ^^^ c)) ≤ 4 ∧ pc (y ||| (s ^^^ c)) ≤ 4) c
      _ ≤ 49 := L5b _ _ h0' (hU s hsS x0 hx0) hs3 hne
  · push Not at hs
    have hsub : S ⊆ Finset.univ.filter
        (fun x => pc ((x ^^^ c) ||| (x0 ^^^ c)) ≤ 4 ∧ (x ^^^ c = x0 ^^^ c ∨ pc (x ^^^ c) ≤ 2)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hU x hx x0 hx0, ?_⟩
      by_cases h3 : 3 ≤ pc (x ^^^ c)
      · exact Or.inl (hs x hx h3)
      · right; omega
    calc S.card ≤ cardP (fun x => (fun y => pc (y ||| (x0 ^^^ c)) ≤ 4 ∧ (y = x0 ^^^ c ∨ pc y ≤ 2))
            (x ^^^ c)) := Finset.card_le_card hsub
      _ = cardP (fun y => pc (y ||| (x0 ^^^ c)) ≤ 4 ∧ (y = x0 ^^^ c ∨ pc y ≤ 2)) :=
          cardP_tr (fun y => pc (y ||| (x0 ^^^ c)) ≤ 4 ∧ (y = x0 ^^^ c ∨ pc y ≤ 2)) c
      _ ≤ 49 := L5a _ h0'

/-- Union of the sets `U c` over a set of centres. -/
def UU (T : Finset Pt) : Finset Pt := T.biUnion U

theorem removal {T : Finset Pt} {k i j : Pt} (_hk : k ∈ T) (hi : i ∈ T) (hj : j ∈ T)
    (hik : i ≠ k) (hjk : j ≠ k) {m : Nat} (h : (U k \ (U i ∪ U j)).card ≤ m) :
    (UU T).card ≤ (UU (T.erase k)).card + m := by
  have hsub : UU T ⊆ UU (T.erase k) ∪ (U k \ (U i ∪ U j)) := by
    intro x hx
    simp only [UU, Finset.mem_biUnion] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    simp only [UU, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_erase]
    by_cases htk : t = k
    · rw [htk] at hxt
      by_cases hxi : x ∈ U i
      · exact Or.inl ⟨i, ⟨hik, hi⟩, hxi⟩
      by_cases hxj : x ∈ U j
      · exact Or.inl ⟨j, ⟨hjk, hj⟩, hxj⟩
      · exact Or.inr ⟨hxt, fun h => h.elim hxi hxj⟩
    · exact Or.inl ⟨t, ⟨htk, ht⟩, hxt⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (UU (T.erase k)) (U k \ (U i ∪ U j))
  omega

theorem UU_small (T : Finset Pt) (h : T.card ≤ 2) : (UU T).card ≤ 100 * T.card + 24 := by
  have h1 : (UU T).card ≤ T.card * 112 :=
    Finset.card_biUnion_le_card_mul T U 112 (fun a _ => (U_card a).le)
  omega

/-- C4 (weak union bound) -/
theorem C4 : ∀ (n : Nat) (T : Finset Pt), T.card = n → (UU T).card ≤ 100 * n + 24 := by
  intro n
  induction n with
  | zero => intro T hT; have := UU_small T (by omega); omega
  | succ n ih =>
    intro T hT
    by_cases hsm : T.card ≤ 2
    · have := UU_small T hsm; omega
    · have h3 : 2 < T.card := by omega
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
      have step : ∀ k ∈ T, ∀ i ∈ T, i ≠ k → dist k i ≠ 5 → (UU T).card ≤ 100 * (n + 1) + 24 := by
        intro k hk i hi hik hl
        have h1 : (U k \ (U i ∪ U i)).card ≤ 100 := by
          rw [Finset.union_self]; exact L2 k i hl
        have h2 := removal hk hi hi hik hik h1
        have h4 := ih (T.erase k) (by rw [Finset.card_erase_of_mem hk]; omega)
        omega
      rcases L3 a b c with h | h | h
      · exact step a ha b hb (Ne.symm hab) h
      · exact step a ha c hc (Ne.symm hac) h
      · exact step b hb c hc (Ne.symm hbc) h

/-- C5 (a centre with two links) -/
theorem C5 (T : Finset Pt) (hT : 5 ≤ T.card) :
    ∃ p ∈ T, ∃ a ∈ T, ∃ b ∈ T, a ≠ p ∧ b ≠ p ∧ a ≠ b ∧ dist p a ≠ 5 ∧ dist p b ≠ 5 := by
  have hxy : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ dist x y ≠ 5 := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < T.card)
    rcases L3 a b c with h | h | h
    · exact ⟨a, ha, b, hb, hab, h⟩
    · exact ⟨a, ha, c, hc, hac, h⟩
    · exact ⟨b, hb, c, hc, hbc, h⟩
  obtain ⟨x, hx, y, hy, hxy, hl⟩ := hxy
  have hcard : 2 < ((T.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
      Finset.card_erase_of_mem hx]
    omega
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hcard
  simp only [Finset.mem_erase] at hu hv hw
  obtain ⟨huy, hux, huT⟩ := hu
  obtain ⟨hvy, hvx, hvT⟩ := hv
  obtain ⟨hwy, hwx, hwT⟩ := hw
  by_cases h1 : dist x u ≠ 5
  · exact ⟨x, hx, y, hy, u, huT, Ne.symm hxy, hux, Ne.symm huy, hl, h1⟩
  by_cases h2 : dist x v ≠ 5
  · exact ⟨x, hx, y, hy, v, hvT, Ne.symm hxy, hvx, Ne.symm hvy, hl, h2⟩
  by_cases h3 : dist x w ≠ 5
  · exact ⟨x, hx, y, hy, w, hwT, Ne.symm hxy, hwx, Ne.symm hwy, hl, h3⟩
  have huv' : dist u v ≠ 5 := by
    rcases L3 x u v with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  have huw' : dist u w ≠ 5 := by
    rcases L3 x u w with h | h | h
    · exact absurd h h1
    · exact absurd h h3
    · exact h
  exact ⟨u, huT, v, hvT, w, hwT, Ne.symm huv, Ne.symm huw, hvw, huv', huw'⟩

/-- C6 (strict union bound) -/
theorem C6 (T : Finset Pt) (hT : 5 ≤ T.card) : (UU T).card ≤ 100 * T.card + 23 := by
  obtain ⟨p, hp, a, ha, b, hb, hap, hbp, hab, hla, hlb⟩ := C5 T hT
  have fin : ∀ k ∈ T, (UU T).card ≤ (UU (T.erase k)).card + 99 →
      (UU T).card ≤ 100 * T.card + 23 := by
    intro k hk h
    have h1 := C4 _ (T.erase k) rfl
    rw [Finset.card_erase_of_mem hk] at h1
    omega
  rcases L4 p a b hla hlb with h | h | h
  · exact fin p hp (removal hp ha hb hap hbp h)
  · exact fin a ha (removal ha hp hb (Ne.symm hap) (Ne.symm hab) h)
  · exact fin b hb (removal hb hp ha (Ne.symm hbp) hab h)

theorem card_univ_Pt : (Finset.univ : Finset Pt).card = 1024 := by decide +kernel

/-- C7 (count), with the type I / type II split given abstractly. -/
theorem core_count (c : Fin 10 → Pt) (S : Fin 10 → Finset Pt)
    (hU : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, pc ((x ^^^ c i) ||| (y ^^^ c i)) ≤ 4)
    (hC : ∀ x, ∃ i, x ∈ S i ∨ ~~~x ∈ S i)
    (J Jc : Finset (Fin 10)) (hJ : J.card + Jc.card = 10)
    (hI : ∀ i ∈ J, ∀ x ∈ S i, dist x (c i) ≤ 2)
    (hII : ∀ i ∈ Jc, ¬ ∀ x ∈ S i, dist x (c i) ≤ 2)
    (hall : ∀ i, i ∈ J ∨ i ∈ Jc) : False := by
  have hT : (J.image c).card ≤ J.card := Finset.card_image_le
  have hB : (Jc.biUnion (fun i => Cov (S i))).card ≤ Jc.card * 98 := by
    refine Finset.card_biUnion_le_card_mul Jc (fun i => Cov (S i)) 98 ?_
    intro i hi
    have h1 := typeII_card (c i) (S i) (hU i) (hII i hi)
    have h2 := Cov_card_le (S i)
    omega
  have hcov : (Finset.univ : Finset Pt) ⊆ UU (J.image c) ∪ Jc.biUnion (fun i => Cov (S i)) := by
    intro x _
    obtain ⟨i, hi⟩ := hC x
    have hxC : x ∈ Cov (S i) := by
      simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi
    rcases hall i with hiJ | hiJ
    · refine Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨c i, ?_, typeI_sub (c i) (S i) (hI i hiJ) hxC⟩)
      exact Finset.mem_image.mpr ⟨i, hiJ, rfl⟩
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiJ, hxC⟩)
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le (UU (J.image c)) (Jc.biUnion (fun i => Cov (S i)))
  rw [card_univ_Pt] at h1
  have h4 := C4 _ (J.image c) rfl
  by_cases h5 : 5 ≤ (J.image c).card
  · have h6 := C6 (J.image c) h5
    omega
  · omega

/-- The combinatorial core. -/
theorem core (c : Fin 10 → Pt) (S : Fin 10 → Finset Pt)
    (hU : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, pc ((x ^^^ c i) ||| (y ^^^ c i)) ≤ 4)
    (hC : ∀ x, ∃ i, x ∈ S i ∨ ~~~x ∈ S i) : False := by
  classical
  refine core_count c S hU hC
    (Finset.univ.filter (fun i => ∀ x ∈ S i, dist x (c i) ≤ 2))
    (Finset.univ.filter (fun i => ¬ ∀ x ∈ S i, dist x (c i) ≤ 2)) ?_ ?_ ?_ ?_
  · rw [Finset.card_filter_add_card_filter_not]; simp
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i
    by_cases h : ∀ x ∈ S i, dist x (c i) ≤ 2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-! ## Part A : from the real matrix to combinatorics -/

/-- The bit-vector with prescribed bits. -/
def mkBV : (n : Nat) → (Nat → Bool) → BitVec n
  | 0, _ => BitVec.nil
  | n + 1, f => BitVec.cons (f n) (mkBV n f)

theorem getLsbD_mkBV (n : Nat) (f : Nat → Bool) (i : Nat) :
    (mkBV n f).getLsbD i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [mkBV]
  | succ n ih =>
    rw [mkBV, BitVec.getLsbD_cons, ih]
    by_cases h : i = n
    · simp [h]
    · have h' : (i < n + 1) ↔ (i < n) := by omega
      simp [h, h']

/-- The sign vector of a point. -/
noncomputable def e (x : Pt) (j : Fin 10) : ℝ := if x.getLsbD j then -1 else 1

theorem e_pm (x : Pt) (j : Fin 10) : e x j = 1 ∨ e x j = -1 := by
  unfold e; split <;> simp

theorem e_not (x : Pt) (j : Fin 10) : e (~~~x) j = - e x j := by
  unfold e
  rw [BitVec.getLsbD_not]
  cases x.getLsbD j <;> simp [j.isLt]

theorem pc_eq_card (w : Pt) :
    pc w = (Finset.univ.filter (fun j : Fin 10 => w.getLsbD j = true)).card := by
  rw [Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun j => if w.getLsbD j = true then 1 else 0) 10]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

/-- A1 (union property) -/
theorem A1 (a : Fin 10 → ℝ) (ha : ∀ j, |a j| ≤ 1) (c x y : Pt)
    (hc : ∀ j : Fin 10, c.getLsbD j = decide (a j < 0))
    (hx : 5 < ∑ j, a j * e x j) (hy : 5 < ∑ j, a j * e y j) :
    pc ((x ^^^ c) ||| (y ^^^ c)) ≤ 4 := by
  rw [pc_eq_card]
  have key : ∀ j : Fin 10, a j * e x j + a j * e y j ≤
      2 - 2 * (if ((x ^^^ c) ||| (y ^^^ c)).getLsbD j = true then (1 : ℝ) else 0) := by
    intro j
    have h1 := abs_le.mp (ha j)
    obtain ⟨h1a, h1b⟩ := h1
    simp only [e, BitVec.getLsbD_or, BitVec.getLsbD_xor]
    rw [hc j]
    by_cases hneg : a j < 0 <;> cases x.getLsbD j <;> cases y.getLsbD j <;> simp [hneg] <;>
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 10))) (fun j _ => key j)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have h5 : ((Finset.univ.filter
      (fun j : Fin 10 => ((x ^^^ c) ||| (y ^^^ c)).getLsbD j = true)).card : ℝ) < 5 := by
    linarith
  have h6 : (Finset.univ.filter
      (fun j : Fin 10 => ((x ^^^ c) ||| (y ^^^ c)).getLsbD j = true)).card < 5 := by
    exact_mod_cast h5
  omega

end Spencer

open Spencer in
theorem spencer_ten (A : Matrix (Fin 10) (Fin 10) ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ x : Fin 10 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 5 := by
  classical
  by_contra hcon
  push Not at hcon
  let c : Fin 10 → Pt := fun i =>
    mkBV 10 (fun j => if h : j < 10 then decide (A i ⟨j, h⟩ < 0) else false)
  let S : Fin 10 → Finset Pt := fun i => Finset.univ.filter (fun x => 5 < ∑ j, A i j * e x j)
  refine core c S ?_ ?_
  · intro i x hx y hy
    refine A1 (A i) (hA i) (c i) x y ?_ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    intro j
    show (mkBV 10 _).getLsbD j = _
    rw [getLsbD_mkBV]
    simp [j.isLt]
  · intro x
    obtain ⟨i, hi⟩ := hcon (e x) (e_pm x)
    have hneg : ∑ j, A i j * e (~~~x) j = - ∑ j, A i j * e x j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [e_not]; ring
    rcases lt_abs.mp hi with h | h
    · exact ⟨i, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
    · exact ⟨i, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hneg]; exact h⟩)⟩

#print axioms spencer_ten
