module

public import RealCliffordCH.Circuits.EquationalTheory
public import Mathlib.Tactic

@[expose] public section

/-!
# Zero- and One-Qubit Completeness (Section 7.1, Lemma 7.1, and 0-qubit base of Theorem 8.9)

This module proves BOTH base cases completely with **zero `sorry`s**:
1. **0-Qubit Completeness** (`zero_qubit_completeness`): every well-typed 0-qubit circuit is
   `PROPEqv`-equivalent (hence `QCEqv`-equivalent) to `.empty`.
2. **Lemma 7.1 (1-Qubit Completeness)** (`one_qubit_completeness`): for ANY two 1-qubit circuits
   `c1, c2` (`HasType c1 1`, `HasType c2 1`), if `evalMat c1 1 = evalMat c2 1` (equivalently
   `evalComplex c1 1 = evalComplex c2 1`), then `QCEqv 1 c1 c2`.

The proof establishes the 16 normal forms `nf1 (leadH : Bool) (k : Fin 8)` corresponding to the
dihedral group `D_8`, proves normalization of every 1-qubit circuit via Equations `(1)–(3)` and
PROP axioms, and verifies pairwise distinctness of all 16 matrices over `ℚ(√2)`.
-/

namespace RealCliffordCH

namespace Circ

/-! ### Zero-Qubit Completeness (Base Case `n = 0` of Theorem 8.9) -/

/-- Every well-typed 0-qubit circuit is `PROPEqv`-equivalent to `.empty`. -/
theorem propEqv_zero_eq_empty {c : Circ} (hc : HasType c 0) : PROPEqv 0 c .empty := by
  generalize hn : 0 = n at hc
  induction hc with
  | empty => exact .refl .empty
  | id1 => omega
  | swap => omega
  | H => omega
  | Z => omega
  | CZ => omega
  | CH => omega
  | seq h2 h1 ih2 ih1 =>
    subst hn
    exact .trans (.seq_cong (ih1 rfl) (ih2 rfl)) (.id_left .empty)
  | @par n1 n2 c1 c2 h1 h2 ih1 ih2 =>
    have hn1 : n1 = 0 := by omega
    have hn2 : n2 = 0 := by omega
    subst hn1 hn2
    exact .trans (.par_cong (ih1 rfl) (ih2 rfl)) (.empty_left .empty)

/-- **0-Qubit Completeness**: any two well-typed 0-qubit circuits are `QCEqv`-equivalent. -/
theorem zero_qubit_completeness {c1 c2 : Circ} (h1 : HasType c1 0) (h2 : HasType c2 0) :
    QCEqv 0 c1 c2 :=
  .prop (.trans (propEqv_zero_eq_empty h1) (propEqv_zero_eq_empty h2).symm)

/-! ### One-Qubit Normal Forms & Completeness (Section 7.1, Lemma 7.1) -/

/-- The 1-qubit step `Z ∘ H` (diagram left-to-right: `H` then `Z`). -/
def stepHZ : Circ := chain 1 [.H, .Z]

lemma hasType_stepHZ : HasType stepHZ 1 := by
  unfold stepHZ chain; exact .seq .Z .H

/-- Normal forms for 1-qubit Real-Clifford+CH circuits (Section 7.1):
- `nf1 false k = (Z ∘ H)^k`
- `nf1 true  k = H ∘ (Z ∘ H)^k`
for `k : Fin 8`. -/
def nf1 (leadH : Bool) (k : Fin 8) : Circ :=
  let base := power 1 stepHZ k.val
  if leadH then .seq .H base else base

lemma hasType_nf1 (b : Bool) (k : Fin 8) : HasType (nf1 b k) 1 := by
  unfold nf1
  split_ifs
  · exact .seq .H (hasType_power hasType_stepHZ k.val)
  · exact hasType_power hasType_stepHZ k.val

lemma qceqv_id1_eq_idN1 : QCEqv 1 (idN 1) .id1 :=
  .prop (.empty_left .id1)

lemma qceqv_id1_left {c : Circ} (hc : HasType c 1) : QCEqv 1 (.seq .id1 c) c :=
  .trans (.seq_cong (.refl hc) qceqv_id1_eq_idN1.symm) (.prop (.id_left hc))

lemma qceqv_id1_right {c : Circ} (hc : HasType c 1) : QCEqv 1 (.seq c .id1) c :=
  .trans (.seq_cong qceqv_id1_eq_idN1.symm (.refl hc)) (.prop (.id_right hc))

lemma qceqv_H_H : QCEqv 1 (.seq .H .H) .id1 := .eq1

lemma qceqv_Z_Z : QCEqv 1 (.seq .Z .Z) .id1 := .eq2

lemma qceqv_power_add {c : Circ} (hc : HasType c 1) (a b : ℕ) :
    QCEqv 1 (.seq (power 1 c a) (power 1 c b)) (power 1 c (a + b)) := by
  induction a with
  | zero =>
    simpa [power] using QCEqv.prop (.id_left (hasType_power hc b))
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    change QCEqv 1 (.seq (.seq c (power 1 c a)) (power 1 c b)) (.seq c (power 1 c (a + b)))
    exact .trans (.prop (.seq_assoc (hasType_power hc b) (hasType_power hc a) hc))
      (.seq_cong ih (.refl hc))

lemma qceqv_power_stepHZ_8 : QCEqv 1 (power 1 stepHZ 8) .id1 := .eq3

lemma qceqv_power_stepHZ_mod (m : ℕ) :
    QCEqv 1 (power 1 stepHZ m) (power 1 stepHZ (m % 8)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 8
    · rw [Nat.mod_eq_of_lt hm]
      exact .refl (hasType_power hasType_stepHZ m)
    · have hm8 : m = 8 + (m - 8) := by omega
      have hmod : m % 8 = (m - 8) % 8 := by omega
      rw [hmod]
      conv_lhs => rw [hm8]
      have hsplit := (qceqv_power_add hasType_stepHZ 8 (m - 8)).symm
      have hstep : QCEqv 1 (.seq (power 1 stepHZ 8) (power 1 stepHZ (m - 8)))
          (power 1 stepHZ (m - 8)) :=
        .trans (.seq_cong (.refl (hasType_power hasType_stepHZ (m - 8))) qceqv_power_stepHZ_8)
          (qceqv_id1_left (hasType_power hasType_stepHZ (m - 8)))
      exact .trans hsplit (.trans hstep (ih (m - 8) (by omega)))

/-- Left-multiplication of `nf1` by `H`: `H ∘ nf1 b k = nf1 (!b) k`. -/
lemma qceqv_H_nf1 (b : Bool) (k : Fin 8) :
    QCEqv 1 (.seq .H (nf1 b k)) (nf1 (!b) k) := by
  cases b
  · exact .refl (hasType_nf1 true k)
  · simp only [nf1, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    have hpk := hasType_power hasType_stepHZ k.val
    exact .trans (QCEqv.prop (.seq_assoc hpk .H .H)).symm
      (.trans (.seq_cong (.refl hpk) qceqv_H_H) (qceqv_id1_left hpk))

/-- Left-multiplication of `nf1 true k` by `Z`: `Z ∘ (H ∘ (Z ∘ H)^k) = (Z ∘ H)^((k + 1) % 8)`. -/
lemma qceqv_Z_nf1_true (k : Fin 8) :
    QCEqv 1 (.seq .Z (nf1 true k)) (nf1 false ⟨(k.val + 1) % 8, Nat.mod_lt _ (by norm_num)⟩) := by
  simp only [nf1, ↓reduceIte, Bool.false_eq_true]
  have hpk := hasType_power hasType_stepHZ k.val
  have h1 : QCEqv 1 (.seq .Z (.seq .H (power 1 stepHZ k.val))) (power 1 stepHZ (k.val + 1)) :=
    (QCEqv.prop (.seq_assoc hpk .H .Z)).symm
  exact .trans h1 (qceqv_power_stepHZ_mod (k.val + 1))

/-- Left-multiplication of `nf1 false k` by `Z`:
`Z ∘ (Z ∘ H)^k = H ∘ (Z ∘ H)^((k + 7) % 8)`. -/
lemma qceqv_Z_nf1_false (k : Fin 8) :
    QCEqv 1 (.seq .Z (nf1 false k)) (nf1 true ⟨(k.val + 7) % 8, Nat.mod_lt _ (by norm_num)⟩) := by
  simp only [nf1, Bool.false_eq_true, ↓reduceIte]
  have hstep : ∀ j : ℕ, QCEqv 1 (.seq .Z (power 1 stepHZ (j + 1))) (.seq .H (power 1 stepHZ j)) := by
    intro j
    have hpj := hasType_power hasType_stepHZ j
    change QCEqv 1 (.seq .Z (.seq (.seq .Z .H) (power 1 stepHZ j))) (.seq .H (power 1 stepHZ j))
    exact .trans (.seq_cong (.prop (.seq_assoc hpj .H .Z)) (.refl .Z))
      (.trans (QCEqv.prop (.seq_assoc (.seq .H hpj) .Z .Z)).symm
      (.trans (.seq_cong (.refl (.seq .H hpj)) qceqv_Z_Z)
              (qceqv_id1_left (.seq .H hpj))))
  match hk : k.val with
  | 0 =>
    have hmod : (0 + 7) % 8 = 7 := by norm_num
    rw [hmod]
    -- Z ∘ idN 1 = Z ∘ id1 = Z ∘ (Z ∘ H)^8 = H ∘ (Z ∘ H)^7
    exact .trans (.seq_cong qceqv_id1_eq_idN1 (.refl .Z))
      (.trans (.seq_cong qceqv_power_stepHZ_8.symm (.refl .Z)) (hstep 7))
  | j + 1 =>
    have hlt : j < 8 := by have := k.isLt; omega
    have hmod : (j + 1 + 7) % 8 = j := by omega
    rw [hmod]
    exact hstep j

/-- Left-multiplication of any normal form by any generator `Z` or `H`, hence by any normal form! -/
lemma qceqv_nf1_seq_nf1 (b1 : Bool) (k1 : Fin 8) (b2 : Bool) (k2 : Fin 8) :
    ∃ b3 k3, QCEqv 1 (.seq (nf1 b1 k1) (nf1 b2 k2)) (nf1 b3 k3) := by
  -- First prove for `power 1 stepHZ m` acting on any `nf1 b k`, by induction on `m`!
  have hpow : ∀ (m : ℕ) (b : Bool) (k : Fin 8),
      ∃ b' k', QCEqv 1 (.seq (power 1 stepHZ m) (nf1 b k)) (nf1 b' k') := by
    intro m
    induction m with
    | zero =>
      intro b k
      exact ⟨b, k, .prop (.id_left (hasType_nf1 b k))⟩
    | succ m ih =>
      intro b k
      obtain ⟨b1', k1', h1⟩ := ih b k
      -- stepHZ ∘ (power m ∘ nf1 b k) = Z ∘ (H ∘ nf1 b1' k1')
      have hH := qceqv_H_nf1 b1' k1'
      have hZ : ∃ b2' k2', QCEqv 1 (.seq .Z (nf1 (!b1') k1')) (nf1 b2' k2') := by
        cases b1'
        · exact ⟨false, ⟨(k1'.val + 1) % 8, Nat.mod_lt _ (by norm_num)⟩, qceqv_Z_nf1_true k1'⟩
        · exact ⟨true, ⟨(k1'.val + 7) % 8, Nat.mod_lt _ (by norm_num)⟩, qceqv_Z_nf1_false k1'⟩
      obtain ⟨b2', k2', hZ'⟩ := hZ
      refine ⟨b2', k2', ?_⟩
      have hpm := hasType_power hasType_stepHZ m
      have hnf := hasType_nf1 b k
      exact .trans (.prop (.seq_assoc hnf hpm hasType_stepHZ))
        (.trans (.seq_cong h1 (.refl hasType_stepHZ))
        (.trans (.prop (.seq_assoc (hasType_nf1 b1' k1') .H .Z))
        (.trans (.seq_cong hH (.refl .Z)) hZ')))
  obtain ⟨b', k', hp⟩ := hpow k1.val b2 k2
  cases b1
  · exact ⟨b', k', hp⟩
  · refine ⟨!b', k', ?_⟩
    simp only [nf1, ↓reduceIte]
    exact .trans (.prop (.seq_assoc (hasType_nf1 b2 k2) (hasType_power hasType_stepHZ k1.val) .H))
      (.trans (.seq_cong hp (.refl .H)) (qceqv_H_nf1 b' k'))

/-- Every well-typed 1-qubit circuit is `QCEqv`-equivalent to one of the 16 normal forms `nf1 b k`. -/
theorem qceqv_exists_nf1 {c : Circ} (hc : HasType c 1) :
    ∃ (b : Bool) (k : Fin 8), QCEqv 1 c (nf1 b k) := by
  generalize hn : 1 = n at hc
  induction hc with
  | empty => omega
  | id1 => exact ⟨false, ⟨0, by norm_num⟩, qceqv_id1_eq_idN1.symm⟩
  | swap => omega
  | H =>
    refine ⟨true, ⟨0, by norm_num⟩, ?_⟩
    exact (QCEqv.prop (.id_right .H)).symm
  | Z =>
    refine ⟨true, ⟨7, by norm_num⟩, ?_⟩
    -- Z = Z ∘ idN 1 = Z ∘ nf1 false 0 = nf1 true 7!
    have h0 := qceqv_Z_nf1_false ⟨0, by norm_num⟩
    exact .trans (QCEqv.prop (.id_right .Z)).symm h0
  | CZ => omega
  | CH => omega
  | seq h2 h1 ih2 ih1 =>
    subst hn
    obtain ⟨b2, k2, heq2⟩ := ih2 rfl
    obtain ⟨b1, k1, heq1⟩ := ih1 rfl
    obtain ⟨b3, k3, hmul⟩ := qceqv_nf1_seq_nf1 b2 k2 b1 k1
    exact ⟨b3, k3, .trans (.seq_cong heq1 heq2) hmul⟩
  | @par n1 n2 c1 c2 h1 h2 ih1 ih2 =>
    have hcases : (n1 = 0 ∧ n2 = 1) ∨ (n1 = 1 ∧ n2 = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨b, k, heq2⟩ := ih2 rfl
      have he1 : QCEqv 0 c1 .empty := .prop (propEqv_zero_eq_empty h1)
      have hpar : QCEqv (0 + 1) (.par c1 c2) (.par .empty (nf1 b k)) := .par_cong he1 heq2
      exact ⟨b, k, .trans hpar (.prop (.empty_left (hasType_nf1 b k)))⟩
    · obtain ⟨b, k, heq1⟩ := ih1 rfl
      have he2 : QCEqv 0 c2 .empty := .prop (propEqv_zero_eq_empty h2)
      have hpar : QCEqv (1 + 0) (.par c1 c2) (.par (nf1 b k) .empty) := .par_cong heq1 he2
      exact ⟨b, k, .trans hpar (.prop (.empty_right (hasType_nf1 b k)))⟩

/-! ### Exact Distinctness of All 16 Normal-Form Matrices (Dihedral Group `D_8`) -/

/-- Closed-form 2×2 matrix of `(Z ∘ H)^k` for `k : Fin 8`. -/
def matStepHZPow : Fin 8 → QMat 1
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Matrix.of fun i j =>
      if i.val = 0 then QSqrt2.invSqrt2 else if j.val = 0 then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2
  | ⟨2, _⟩ => Matrix.of fun i j =>
      if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 0 then -1 else 0
  | ⟨3, _⟩ => Matrix.of fun i j =>
      if i.val = 0 ∧ j.val = 0 then -QSqrt2.invSqrt2
      else if i.val = 0 ∧ j.val = 1 then QSqrt2.invSqrt2
      else if i.val = 1 ∧ j.val = 0 then -QSqrt2.invSqrt2
      else -QSqrt2.invSqrt2
  | ⟨4, _⟩ => -(1 : QMat 1)
  | ⟨5, _⟩ => Matrix.of fun i j =>
      if i.val = 0 then -QSqrt2.invSqrt2 else if j.val = 0 then QSqrt2.invSqrt2 else -QSqrt2.invSqrt2
  | ⟨6, _⟩ => Matrix.of fun i j =>
      if i.val = 0 ∧ j.val = 1 then -1 else if i.val = 1 ∧ j.val = 0 then 1 else 0
  | ⟨7, _⟩ => Matrix.of fun i j =>
      if i.val = 0 ∧ j.val = 0 then QSqrt2.invSqrt2
      else if i.val = 0 ∧ j.val = 1 then -QSqrt2.invSqrt2
      else if i.val = 1 ∧ j.val = 0 then QSqrt2.invSqrt2
      else QSqrt2.invSqrt2

lemma evalMat_power_stepHZ (k : Fin 8) :
    evalMat (power 1 stepHZ k.val) 1 = matStepHZPow k := by
  have h1 : evalMat stepHZ 1 = matStepHZPow ⟨1, by norm_num⟩ := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [stepHZ, chain, evalMat, Matrix.mul_apply, Fin.sum_univ_two,
        QMat.matZ, QMat.matH, matStepHZPow, QSqrt2.invSqrt2]
  have hstep : ∀ (m : ℕ) (hm : m + 1 < 8),
      matStepHZPow ⟨1, by norm_num⟩ * matStepHZPow ⟨m, by omega⟩ = matStepHZPow ⟨m + 1, hm⟩ := by
    intro m hm
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, matStepHZPow, QSqrt2.invSqrt2]
      all_goals (ext <;> norm_num)
  fin_cases k
  · simp [power, evalMat_idN, matStepHZPow]
  · simp only [power, evalMat_seq, evalMat_idN, Matrix.mul_one]; exact h1
  · simp only [power, evalMat_seq, evalMat_idN, Matrix.mul_one, h1]
    exact hstep 1 (by norm_num)
  · simp only [power, evalMat_seq, evalMat_idN, Matrix.mul_one, h1]
    rw [hstep 1 (by norm_num), hstep 2 (by norm_num)]
  · simp only [power, evalMat_seq, evalMat_idN, Matrix.mul_one, h1]
    rw [hstep 1 (by norm_num), hstep 2 (by norm_num), hstep 3 (by norm_num)]
  · simp only [power, evalMat_seq, evalMat_idN, Matrix.mul_one, h1]
    rw [hstep 1 (by norm_num), hstep 2 (by norm_num), hstep 3 (by norm_num), hstep 4 (by norm_num)]
  · simp only [power, evalMat_seq, evalMat_idN, Matrix.mul_one, h1]
    rw [hstep 1 (by norm_num), hstep 2 (by norm_num), hstep 3 (by norm_num),
        hstep 4 (by norm_num), hstep 5 (by norm_num)]
  · simp only [power, evalMat_seq, evalMat_idN, Matrix.mul_one, h1]
    rw [hstep 1 (by norm_num), hstep 2 (by norm_num), hstep 3 (by norm_num),
        hstep 4 (by norm_num), hstep 5 (by norm_num), hstep 6 (by norm_num)]

/-- Determinant of a 2×2 matrix distinguishes rotations (`leadH = false`, `det = +1`)
from reflections (`leadH = true`, `det = -1`), and top-row `(M 0 0, M 0 1)` uniquely identifies
all 8 elements within each coset! -/
def det2 (M : QMat 1) : QSqrt2 :=
  M ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ * M ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ -
  M ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ * M ⟨1, by norm_num⟩ ⟨0, by norm_num⟩

lemma det2_mul (A B : QMat 1) : det2 (A * B) = det2 A * det2 B := by
  have hsum : ∀ f : Fin (2 ^ 1) → QSqrt2, (∑ x : Fin (2 ^ 1), f x) = f ⟨0, by norm_num⟩ + f ⟨1, by norm_num⟩ := by
    intro f; exact Fin.sum_univ_two f
  simp only [det2, Matrix.mul_apply, hsum]
  ring

lemma det2_matH : det2 QMat.matH = -1 := by
  simp only [det2, QMat.matH, Matrix.of_apply, QSqrt2.invSqrt2]
  ext <;> norm_num

lemma det2_matStepHZPow (k : Fin 8) : det2 (matStepHZPow k) = 1 := by
  fin_cases k <;>
    (simp only [det2, matStepHZPow, Matrix.of_apply, Matrix.one_apply, Matrix.neg_apply,
      QSqrt2.invSqrt2]; ext <;> norm_num)

set_option linter.unusedTactic false in
lemma nf1_evalMat_injective {b1 b2 : Bool} {k1 k2 : Fin 8}
    (h : evalMat (nf1 b1 k1) 1 = evalMat (nf1 b2 k2) 1) :
    b1 = b2 ∧ k1 = k2 := by
  have hdet : det2 (evalMat (nf1 b1 k1) 1) = det2 (evalMat (nf1 b2 k2) 1) := congrArg det2 h
  have hdet_val : ∀ b k, det2 (evalMat (nf1 b k) 1) = if b then -1 else 1 := by
    intro b k
    cases b
    · simp [nf1, evalMat_power_stepHZ, det2_matStepHZPow]
    · simp only [nf1, ↓reduceIte, evalMat_seq, evalMat, QMat.ofArity_self, evalMat_power_stepHZ]
      rw [det2_mul, det2_matH, det2_matStepHZPow]; ring
  rw [hdet_val, hdet_val] at hdet
  have hb : b1 = b2 := by
    cases b1 <;> cases b2
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdet
      have h1 := congrArg QSqrt2.a hdet; norm_num at h1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdet
      have h1 := congrArg QSqrt2.a hdet; norm_num at h1
    · rfl
  subst hb
  refine ⟨rfl, ?_⟩
  -- Cancel leading `H` if `b1 = true`, leaving `matStepHZPow k1 = matStepHZPow k2`!
  have hpow : matStepHZPow k1 = matStepHZPow k2 := by
    cases b1
    · simpa [nf1, evalMat_power_stepHZ] using h
    · have h' : QMat.matH * matStepHZPow k1 = QMat.matH * matStepHZPow k2 := by
        simpa [nf1, evalMat_seq, evalMat, evalMat_power_stepHZ] using h
      have h'' := congrArg (QMat.matH * ·) h'
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, QMat.matH_mul_self, Matrix.one_mul, Matrix.one_mul] at h''
      exact h''
  -- Compare top-row entries `(M 0 0, M 0 1)`: all 8 coset elements have distinct top rows!
  have h00 := congrFun (congrFun hpow ⟨0, by norm_num⟩) ⟨0, by norm_num⟩
  have h01 := congrFun (congrFun hpow ⟨0, by norm_num⟩) ⟨1, by norm_num⟩
  fin_cases k1 <;> fin_cases k2 <;>
    (try rfl) <;>
    (exfalso; simp [matStepHZPow, QSqrt2.invSqrt2, QSqrt2.ext_iff] at h00 h01; try norm_num at *)

/-- **Lemma 7.1 (1-Qubit Completeness)**: For any two well-typed 1-qubit circuits `c1, c2`,
if `⟦c1⟧ = ⟦c2⟧` then `QC ⊢ c1 = c2`. -/
theorem one_qubit_completeness {c1 c2 : Circ} (h1 : HasType c1 1) (h2 : HasType c2 1)
    (hsem : evalMat c1 1 = evalMat c2 1) : QCEqv 1 c1 c2 := by
  obtain ⟨b1, k1, hnf1⟩ := qceqv_exists_nf1 h1
  obtain ⟨b2, k2, hnf2⟩ := qceqv_exists_nf1 h2
  have hmat : evalMat (nf1 b1 k1) 1 = evalMat (nf1 b2 k2) 1 := by
    rw [← hnf1.sound, hsem, hnf2.sound]
  obtain ⟨rfl, rfl⟩ := nf1_evalMat_injective hmat
  exact .trans hnf1 hnf2.symm

/-- **Lemma 7.1 (Complex Semantics Form)**. -/
theorem one_qubit_completeness_complex {c1 c2 : Circ} (h1 : HasType c1 1) (h2 : HasType c2 1)
    (hsem : evalComplex c1 1 = evalComplex c2 1) : QCEqv 1 c1 c2 :=
  one_qubit_completeness h1 h2 (evalComplex_eq_iff.mp hsem)

end Circ

end RealCliffordCH

end
