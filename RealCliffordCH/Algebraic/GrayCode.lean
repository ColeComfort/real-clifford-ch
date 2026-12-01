module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Gray Code (Definition 8.1)

This module formalizes the `n`-bit reflected binary Gray code `G_n : Fin (2^n) → (Fin n → Bool)`
from Definition 8.1 of Clément's paper:
- `G_0(0) = ε`
- `G_{n+1}(k) = 0 :: G_n(k)` if `k < 2^n`
- `G_{n+1}(k) = 1 :: G_n(2^{n+1} - 1 - k)` if `k ≥ 2^n`

We prove:
1. `grayEquiv n : Fin (2^n) ≃ (Fin n → Bool)` (explicit bijection with inverse `grayInv`),
2. `grayBits_succ_diff`: consecutive integers `a` and `a + 1` (with `a + 1 < 2^n`) have Gray codes
   differing in a unique bit position (Footnote 7, used in Definition 8.3).
-/

namespace RealCliffordCH

/-- `n`-bit reflected binary Gray code `G_n` (Definition 8.1). -/
def grayBits : (n : ℕ) → Fin (2 ^ n) → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, k =>
    if h : k.val < 2 ^ n then
      Fin.cons false (grayBits n ⟨k.val, h⟩)
    else
      Fin.cons true (grayBits n ⟨2 ^ (n + 1) - 1 - k.val, by
        have hk := k.isLt
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega⟩)

/-- Inverse of the `n`-bit Gray code `G_n⁻¹`. -/
def grayInv : (n : ℕ) → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, b =>
    let r := grayInv n (Fin.tail b)
    if b 0 = false then
      ⟨r.val, by
        have hr : r.val < 2 ^ n := r.isLt
        rw [Nat.pow_succ]
        omega⟩
    else
      ⟨2 ^ (n + 1) - 1 - r.val, by
        have hr : r.val < 2 ^ n := r.isLt
        rw [Nat.pow_succ]
        omega⟩

lemma grayInv_grayBits (n : ℕ) (k : Fin (2 ^ n)) : grayInv n (grayBits n k) = k := by
  induction n with
  | zero =>
    ext
    have hk : k.val < 1 := by simp
    change 0 = k.val
    omega
  | succ n ih =>
    unfold grayBits
    split_ifs with h
    · unfold grayInv
      simp only [Fin.cons_zero, Fin.tail_cons, ↓reduceIte]
      have hih := ih ⟨k.val, h⟩
      ext
      simpa using congrArg Fin.val hih
    · unfold grayInv
      simp only [Fin.cons_zero, Fin.tail_cons, Bool.true_eq_false, ↓reduceIte]
      have hk := k.isLt
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have hsub : 2 ^ (n + 1) - 1 - k.val < 2 ^ n := by omega
      have hih := ih ⟨2 ^ (n + 1) - 1 - k.val, hsub⟩
      ext
      have hval : (grayInv n (grayBits n ⟨2 ^ (n + 1) - 1 - k.val, hsub⟩)).val =
          2 ^ (n + 1) - 1 - k.val := congrArg Fin.val hih
      dsimp only
      rw [hval]
      omega

lemma grayBits_grayInv (n : ℕ) (b : Fin n → Bool) : grayBits n (grayInv n b) = b := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    unfold grayInv
    cases hb0 : b 0
    · simp only [↓reduceIte]
      unfold grayBits
      have hr := (grayInv n (Fin.tail b)).isLt
      simp only [hr, ↓reduceDIte]
      rw [ih (Fin.tail b)]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hb0]
      · intro j; simp [Fin.tail]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      unfold grayBits
      have hr := (grayInv n (Fin.tail b)).isLt
      have hnot : ¬ (2 ^ (n + 1) - 1 - (grayInv n (Fin.tail b)).val < 2 ^ n) := by
        rw [Nat.pow_succ]; omega
      simp only [hnot, ↓reduceDIte]
      have hback : (⟨2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1 - (grayInv n (Fin.tail b)).val),
          by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ n)) = grayInv n (Fin.tail b) := by
        ext
        dsimp only
        rw [Nat.pow_succ]
        omega
      rw [hback, ih (Fin.tail b)]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hb0]
      · intro j; simp [Fin.tail]

/-- The `n`-bit Gray code bijection `G_n : Fin (2^n) ≃ (Fin n → Bool)`. -/
def grayEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) where
  toFun := grayBits n
  invFun := grayInv n
  left_inv := grayInv_grayBits n
  right_inv := grayBits_grayInv n

/-- Adjacency property of the Gray code (Footnote 7):
for every `a` with `a + 1 < 2^n`, `G_n(a)` and `G_n(a + 1)` differ at a unique bit index `j`. -/
theorem grayBits_succ_diff (n : ℕ) (a : ℕ) (ha : a + 1 < 2 ^ n) :
    ∃! j : Fin n,
      grayBits n ⟨a + 1, ha⟩ j = !(grayBits n ⟨a, by omega⟩ j) ∧
      ∀ i : Fin n, i ≠ j → grayBits n ⟨a + 1, ha⟩ i = grayBits n ⟨a, by omega⟩ i := by
  induction n generalizing a with
  | zero =>
    simp at ha
  | succ n ih =>
    by_cases h1 : a + 1 < 2 ^ n
    · -- Both a and a + 1 are in the lower half [0, 2^n)
      obtain ⟨j, ⟨hjdiff, hjeq⟩, hjuniq⟩ := ih a h1
      refine ⟨j.succ, ⟨?_, ?_⟩, ?_⟩
      · simp only [grayBits, h1, show a < 2 ^ n by omega, ↓reduceDIte, Fin.cons_succ]
        exact hjdiff
      · intro i hi
        simp only [grayBits, h1, show a < 2 ^ n by omega, ↓reduceDIte]
        refine Fin.cases ?_ ?_ i hi
        · intro _; simp
        · intro i' hi'
          simp only [Fin.cons_succ]
          apply hjeq
          intro heq
          exact hi' (congrArg Fin.succ heq)
      · intro j' ⟨hj'diff, _⟩
        refine Fin.cases ?_ ?_ j' hj'diff
        · intro h0
          simp [grayBits, h1, show a < 2 ^ n by omega] at h0
        · intro k hk
          simp only [grayBits, h1, show a < 2 ^ n by omega, ↓reduceDIte, Fin.cons_succ] at hk
          have hkeq : k = j := by
            by_contra hne
            have hsame := hjeq k hne
            rw [hsame] at hk
            cases grayBits n ⟨a, by omega⟩ k <;> simp at hk
          exact congrArg Fin.succ hkeq
    · by_cases h2 : a < 2 ^ n
      · -- Boundary crossing: a = 2^n - 1, a + 1 = 2^n! Differ ONLY at index 0.
        have ha_eq : a = 2 ^ n - 1 := by omega
        have hsub : 2 ^ (n + 1) - 1 - (a + 1) = a := by
          rw [Nat.pow_succ]; omega
        refine ⟨0, ⟨?_, ?_⟩, ?_⟩
        · simp [grayBits, h1, h2]
        · intro i hi
          simp only [grayBits, h1, h2, ↓reduceDIte]
          refine Fin.cases ?_ ?_ i hi
          · intro h0; exact absurd rfl h0
          · intro i' _
            simp only [Fin.cons_succ]
            congr 1
            ext
            exact hsub
        · intro j' ⟨hj'diff, _⟩
          refine Fin.cases (fun _ => rfl) ?_ j' hj'diff
          intro k hk
          exfalso
          simp only [grayBits, h1, h2, ↓reduceDIte, Fin.cons_succ] at hk
          have hfin : (⟨2 ^ (n + 1) - 1 - (a + 1), by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ n)) =
              ⟨a, h2⟩ := by ext; exact hsub
          rw [hfin] at hk
          cases grayBits n ⟨a, h2⟩ k <;> simp at hk
      · -- Both a and a + 1 are in the upper half [2^n, 2^{n+1})
        let b := 2 ^ (n + 1) - 1 - (a + 1)
        have hb : b + 1 < 2 ^ n := by
          dsimp [b]; rw [Nat.pow_succ] at ha ⊢; omega
        have hba : 2 ^ (n + 1) - 1 - a = b + 1 := by
          dsimp [b]; rw [Nat.pow_succ] at ha ⊢; omega
        obtain ⟨j, ⟨hjdiff, hjeq⟩, hjuniq⟩ := ih b hb
        refine ⟨j.succ, ⟨?_, ?_⟩, ?_⟩
        · simp only [grayBits, h1, h2, ↓reduceDIte, Fin.cons_succ]
          have hf1 : (⟨2 ^ (n + 1) - 1 - (a + 1), by rw [Nat.pow_succ] at ha ⊢; omega⟩ : Fin (2 ^ n)) =
              ⟨b, by omega⟩ := rfl
          have hf2 : (⟨2 ^ (n + 1) - 1 - a, by rw [Nat.pow_succ] at ha ⊢; omega⟩ : Fin (2 ^ n)) =
              ⟨b + 1, hb⟩ := by ext; exact hba
          rw [hf1, hf2, hjdiff, Bool.not_not]
        · intro i hi
          simp only [grayBits, h1, h2, ↓reduceDIte]
          refine Fin.cases ?_ ?_ i hi
          · intro _; simp
          · intro i' hi'
            simp only [Fin.cons_succ]
            have hf1 : (⟨2 ^ (n + 1) - 1 - (a + 1), by rw [Nat.pow_succ] at ha ⊢; omega⟩ : Fin (2 ^ n)) =
                ⟨b, by omega⟩ := rfl
            have hf2 : (⟨2 ^ (n + 1) - 1 - a, by rw [Nat.pow_succ] at ha ⊢; omega⟩ : Fin (2 ^ n)) =
                ⟨b + 1, hb⟩ := by ext; exact hba
            rw [hf1, hf2]
            exact (hjeq i' (fun heq => hi' (congrArg Fin.succ heq))).symm
        · intro j' ⟨hj'diff, _⟩
          refine Fin.cases ?_ ?_ j' hj'diff
          · intro h0
            simp [grayBits, h1, h2] at h0
          · intro k hk
            simp only [grayBits, h1, h2, ↓reduceDIte, Fin.cons_succ] at hk
            have hf1 : (⟨2 ^ (n + 1) - 1 - (a + 1), by rw [Nat.pow_succ] at ha ⊢; omega⟩ : Fin (2 ^ n)) =
                ⟨b, by omega⟩ := rfl
            have hf2 : (⟨2 ^ (n + 1) - 1 - a, by rw [Nat.pow_succ] at ha ⊢; omega⟩ : Fin (2 ^ n)) =
                ⟨b + 1, hb⟩ := by ext; exact hba
            rw [hf1, hf2] at hk
            have hkeq : k = j := by
              by_contra hne
              have hsame := hjeq k hne
              rw [hsame] at hk
              cases grayBits n ⟨b, by omega⟩ k <;> simp at hk
            exact congrArg Fin.succ hkeq

/-- Standard binary expansion `Fin (2^n) → (Fin n → Bool)` (MSB at index 0, matching qubit order). -/
def binBits (n : ℕ) (x : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => Nat.testBit x.val (n - 1 - i.val)

lemma eight_le_two_pow {n : ℕ} (hn : 3 ≤ n) : 8 ≤ 2 ^ n := by
  calc 8 = 2 ^ 3 := by norm_num
       _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

/-! ### Gray-Code Adjacency Index, Gray-Box Recognizers, and `twoSmallestOutside` -/

/-- Computable unique bit index `j < n` where `G_n(a)` and `G_n(a + 1)` differ (Footnote 7). -/
def grayDiffPos (n a : ℕ) (ha : a + 1 < 2 ^ n) : ℕ :=
  let ba := grayBits n ⟨a, by omega⟩
  let ba1 := grayBits n ⟨a + 1, ha⟩
  match (List.finRange n).find? (fun j => ba j != ba1 j) with
  | some j => j.val
  | none => 0

lemma grayDiffPos_lt {n a : ℕ} (hn : 0 < n) (ha : a + 1 < 2 ^ n) :
    grayDiffPos n a ha < n := by
  unfold grayDiffPos
  dsimp only
  cases (List.finRange n).find? (fun j => grayBits n ⟨a, by omega⟩ j != grayBits n ⟨a + 1, ha⟩ j) with
  | none => exact hn
  | some j => exact j.isLt

/-- Exact specification of `grayDiffPos`: `G_n(a)` and `G_n(a + 1)` differ at bit `grayDiffPos n a ha`
and agree on every other bit position! -/
theorem grayDiffPos_spec {n a : ℕ} (ha : a + 1 < 2 ^ n) :
    ∃ hk : grayDiffPos n a ha < n,
      grayBits n ⟨a + 1, ha⟩ ⟨grayDiffPos n a ha, hk⟩ = !(grayBits n ⟨a, by omega⟩ ⟨grayDiffPos n a ha, hk⟩) ∧
      ∀ i : Fin n, i.val ≠ grayDiffPos n a ha →
        grayBits n ⟨a + 1, ha⟩ i = grayBits n ⟨a, by omega⟩ i := by
  have hn : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this; simp at ha
  obtain ⟨j, ⟨hjdiff, hjeq⟩, _⟩ := grayBits_succ_diff n a ha
  unfold grayDiffPos
  dsimp only
  cases hfind : (List.finRange n).find? (fun i => grayBits n ⟨a, by omega⟩ i != grayBits n ⟨a + 1, ha⟩ i) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind j (List.mem_finRange j)
    rw [hjdiff] at hnone
    cases grayBits n ⟨a, by omega⟩ j <;> simp at hnone
  | some j' =>
    have hj'p := List.find?_some hfind
    have hj'eq : j' = j := by
      by_contra hne
      have hsame := hjeq j' hne
      rw [hsame] at hj'p
      simp at hj'p
    subst hj'eq
    exact ⟨j'.isLt, hjdiff, fun i hi => hjeq i (fun heq => hi (congrArg Fin.val heq))⟩

/-- Subcase 1 recognizer for `D(H_[a,b] H_[c,d])` and Figure 8 Eq (36):
finds `(j1, j2)` with `j1 < j2 < n` such that
`G_n(a) = x 0 y 0 z`, `G_n(b) = x 1 y 0 z`, `G_n(c) = x 0 y 1 z`, `G_n(d) = x 1 y 1 z`. -/
def findGrayBox1 (n : ℕ) (a b c d : Fin (2 ^ n)) : Option (ℕ × ℕ) :=
  let ga := grayBits n a
  let gb := grayBits n b
  let gc := grayBits n c
  let gd := grayBits n d
  let pairs := (List.finRange n).flatMap fun j1 =>
    (List.finRange n).filterMap fun j2 =>
      if j1.val < j2.val then some (j1, j2) else none
  match pairs.find? fun (j1, j2) =>
    (ga j1 == false) && (ga j2 == false) &&
    (gb j1 == true)  && (gb j2 == false) &&
    (gc j1 == false) && (gc j2 == true)  &&
    (gd j1 == true)  && (gd j2 == true)  &&
    (List.finRange n).all (fun i =>
      if i == j1 || i == j2 then true
      else (gb i == ga i) && (gc i == ga i) && (gd i == ga i)) with
  | some (j1, j2) => some (j1.val, j2.val)
  | none => none

/-- Subcase 2 recognizer for `D(H_[a,b] H_[c,d])` and Figure 8 Eq (37):
finds `(j1, j2)` with `j1 < j2 < n` such that
`G_n(a) = x 0 y 0 z`, `G_n(b) = x 0 y 1 z`, `G_n(c) = x 1 y 0 z`, `G_n(d) = x 1 y 1 z`. -/
def findGrayBox2 (n : ℕ) (a b c d : Fin (2 ^ n)) : Option (ℕ × ℕ) :=
  let ga := grayBits n a
  let gb := grayBits n b
  let gc := grayBits n c
  let gd := grayBits n d
  let pairs := (List.finRange n).flatMap fun j1 =>
    (List.finRange n).filterMap fun j2 =>
      if j1.val < j2.val then some (j1, j2) else none
  match pairs.find? fun (j1, j2) =>
    (ga j1 == false) && (ga j2 == false) &&
    (gb j1 == false) && (gb j2 == true)  &&
    (gc j1 == true)  && (gc j2 == false) &&
    (gd j1 == true)  && (gd j2 == true)  &&
    (List.finRange n).all (fun i =>
      if i == j1 || i == j2 then true
      else (gb i == ga i) && (gc i == ga i) && (gd i == ga i)) with
  | some (j1, j2) => some (j1.val, j2.val)
  | none => none

theorem findGrayBox1_spec {n : ℕ} {a b c d : Fin (2 ^ n)} {j1 j2 : ℕ}
    (h : findGrayBox1 n a b c d = some (j1, j2)) :
    ∃ (hj1 : j1 < n) (hj2 : j2 < n), j1 < j2 ∧
      grayBits n a ⟨j1, hj1⟩ = false ∧ grayBits n a ⟨j2, hj2⟩ = false ∧
      grayBits n b ⟨j1, hj1⟩ = true  ∧ grayBits n b ⟨j2, hj2⟩ = false ∧
      grayBits n c ⟨j1, hj1⟩ = false ∧ grayBits n c ⟨j2, hj2⟩ = true  ∧
      grayBits n d ⟨j1, hj1⟩ = true  ∧ grayBits n d ⟨j2, hj2⟩ = true  ∧
      ∀ i : Fin n, i.val ≠ j1 → i.val ≠ j2 →
        grayBits n b i = grayBits n a i ∧ grayBits n c i = grayBits n a i ∧ grayBits n d i = grayBits n a i := by
  unfold findGrayBox1 at h
  dsimp only at h
  generalize hfind : List.find? _ _ = opt at h
  cases opt with
  | none => cases h
  | some p =>
    rcases p with ⟨p1, p2⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hmem
    obtain ⟨q1, q2, hlt⟩ := hmem
    split_ifs at hlt with hq
    · simp only [Option.some.injEq, Prod.mk.injEq] at hlt
      rcases hlt with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies] at hpred
      rcases hpred with ⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hc1⟩, hc2⟩, hd1⟩, hd2⟩, hall⟩
      refine ⟨q1.isLt, q2.isLt, hq, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, fun i hi1 hi2 => ?_⟩
      have hi := hall i
      have hne1 : (i == q1) = false := beq_eq_false_iff_ne.mpr (fun heq => hi1 (congrArg Fin.val heq))
      have hne2 : (i == q2) = false := beq_eq_false_iff_ne.mpr (fun heq => hi2 (congrArg Fin.val heq))
      simp only [hne1, hne2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hi
      exact ⟨hi.1.1, hi.1.2, hi.2⟩

theorem findGrayBox2_spec {n : ℕ} {a b c d : Fin (2 ^ n)} {j1 j2 : ℕ}
    (h : findGrayBox2 n a b c d = some (j1, j2)) :
    ∃ (hj1 : j1 < n) (hj2 : j2 < n), j1 < j2 ∧
      grayBits n a ⟨j1, hj1⟩ = false ∧ grayBits n a ⟨j2, hj2⟩ = false ∧
      grayBits n b ⟨j1, hj1⟩ = false ∧ grayBits n b ⟨j2, hj2⟩ = true  ∧
      grayBits n c ⟨j1, hj1⟩ = true  ∧ grayBits n c ⟨j2, hj2⟩ = false ∧
      grayBits n d ⟨j1, hj1⟩ = true  ∧ grayBits n d ⟨j2, hj2⟩ = true  ∧
      ∀ i : Fin n, i.val ≠ j1 → i.val ≠ j2 →
        grayBits n b i = grayBits n a i ∧ grayBits n c i = grayBits n a i ∧ grayBits n d i = grayBits n a i := by
  unfold findGrayBox2 at h
  dsimp only at h
  generalize hfind : List.find? _ _ = opt at h
  cases opt with
  | none => cases h
  | some p =>
    rcases p with ⟨p1, p2⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hmem
    obtain ⟨q1, q2, hlt⟩ := hmem
    split_ifs at hlt with hq
    · simp only [Option.some.injEq, Prod.mk.injEq] at hlt
      rcases hlt with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies] at hpred
      rcases hpred with ⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hc1⟩, hc2⟩, hd1⟩, hd2⟩, hall⟩
      refine ⟨q1.isLt, q2.isLt, hq, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, fun i hi1 hi2 => ?_⟩
      have hi := hall i
      have hne1 : (i == q1) = false := beq_eq_false_iff_ne.mpr (fun heq => hi1 (congrArg Fin.val heq))
      have hne2 : (i == q2) = false := beq_eq_false_iff_ne.mpr (fun heq => hi2 (congrArg Fin.val heq))
      simp only [hne1, hne2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hi
      exact ⟨hi.1.1, hi.1.2, hi.2⟩

/-- Return the two smallest elements `e < f` of `Fin (2^n) \ {a, b, c, d}` (used in Eq (42)
and Subcase 4 of `D(H_[a,b] H_[c,d])` when `|{a, b, c, d}| < 4`; guaranteed to exist since `2^n ≥ 8`). -/
def twoSmallestOutside (n : ℕ) (hn : 3 ≤ n) (a b c d : Fin (2 ^ n)) :
    Fin (2 ^ n) × Fin (2 ^ n) :=
  let avail := (List.finRange (2 ^ n)).filter fun x =>
    x != a && x != b && x != c && x != d
  let h8 : 8 ≤ 2 ^ n := eight_le_two_pow hn
  match avail with
  | e :: f :: _ => (e, f)
  | _ => (⟨0, by omega⟩, ⟨1, by omega⟩)

/-- Exact specification of `twoSmallestOutside`: `e < f` and `e, f ∉ {a, b, c, d}`! -/
theorem twoSmallestOutside_spec {n : ℕ} (hn : 3 ≤ n) (a b c d : Fin (2 ^ n)) :
    let (e, f) := twoSmallestOutside n hn a b c d
    e ≠ f ∧ e.val < f.val ∧
    e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧
    f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d := by
  have h8 : 8 ≤ 2 ^ n := eight_le_two_pow hn
  set pred : Fin (2 ^ n) → Bool := fun x => x != a && x != b && x != c && x != d
  set avail := (List.finRange (2 ^ n)).filter pred
  -- Show avail.length ≥ 2 because at most 4 elements of finRange (2^n) fail pred
  have hlen : 2 ≤ avail.length := by
    have hcompl : ((List.finRange (2 ^ n)).filter (fun x => !pred x)).length ≤ 4 := by
      have hsub : ∀ x ∈ (List.finRange (2 ^ n)).filter (fun x => !pred x), x ∈ ([a, b, c, d] : List (Fin (2 ^ n))) := by
        intro x hx
        simp only [List.mem_filter, List.mem_finRange, true_and, pred, Bool.not_and, Bool.or_eq_true,
          Bool.not_eq_true', bne_eq_false_iff_eq] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hx with ((h | h) | h) | h <;> simp [h]
      have hnd : ((List.finRange (2 ^ n)).filter (fun x => !pred x)).Nodup :=
        (List.nodup_finRange (2 ^ n)).filter _
      calc ((List.finRange (2 ^ n)).filter (fun x => !pred x)).length
          ≤ ([a, b, c, d] : List (Fin (2 ^ n))).length :=
            List.Nodup.length_le_of_subset hnd hsub
        _ = 4 := rfl
    have hsum : ∀ (l : List (Fin (2 ^ n))),
        (l.filter pred).length + (l.filter (fun x => !pred x)).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        cases hpx : pred x <;> simp [List.filter, hpx] <;> omega
    have hsum' := hsum (List.finRange (2 ^ n))
    rw [List.length_finRange] at hsum'
    have hsum'' : avail.length + ((List.finRange (2 ^ n)).filter (fun x => !pred x)).length = 2 ^ n := hsum'
    omega
  have hnd_avail : avail.Nodup := (List.nodup_finRange (2 ^ n)).filter _
  have hpw : avail.Pairwise (· < ·) := (List.pairwise_lt_finRange (2 ^ n)).filter _
  unfold twoSmallestOutside
  dsimp only
  change let (e, f) := match avail with | e :: f :: _ => (e, f) | _ => (⟨0, by omega⟩, ⟨1, by omega⟩)
         e ≠ f ∧ e.val < f.val ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧ f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d
  cases hav : avail with
  | nil => rw [hav] at hlen; simp at hlen
  | cons e rest =>
    cases rest with
    | nil => rw [hav] at hlen; simp at hlen
    | cons f tail =>
      dsimp only
      have he_mem : e ∈ avail := by rw [hav]; simp
      have hf_mem : f ∈ avail := by rw [hav]; simp
      have hpe : pred e = true := (List.mem_filter.mp he_mem).2
      have hpf : pred f = true := (List.mem_filter.mp hf_mem).2
      simp only [pred, Bool.and_eq_true, bne_iff_ne] at hpe hpf
      rw [hav, List.pairwise_cons] at hpw
      have hlt : e < f := hpw.1 f (by simp)
      exact ⟨ne_of_lt hlt, hlt, hpe.1.1.1, hpe.1.1.2, hpe.1.2, hpe.2,
             hpf.1.1.1, hpf.1.1.2, hpf.1.2, hpf.2⟩

end RealCliffordCH

end
