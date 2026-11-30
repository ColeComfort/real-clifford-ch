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

end RealCliffordCH

end
