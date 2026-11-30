module

public import RealCliffordCH.Algebraic.QSqrt2
public import RealCliffordCH.Circuits.Syntax
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact Matrix Semantics of Real-Clifford+CH Circuits (Definition 2.3 & Remark 3)

This module defines:
- `QMat n := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QSqrt2`
- `QMat.kron`: Kronecker product `(A ⊗ B)` via high/low bit indexing `div` / `mod`
- `Circ.evalMat c n : QMat n`: exact matrix semantics over `ℚ(√2)` (Definition 2.3)
- `Circ.evalComplex c n : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`: complex matrix semantics via `toComplex`
- `Circ.evalComplex_eq_iff`: semantic equality in `ℂ` reduces to exact equality in `ℚ(√2)`
- `Circ.evalMat_allZInvSqrt2` & `Circ.evalMat_orthogonal`: every well-typed circuit lies in `O_{2^n}(ℤ[1/√2])`
- **Remark 3** (`Circ.PROPEqv.evalMat_eq`): all PROP axioms `(a)–(g)` preserve the semantics `evalMat`.
-/

namespace RealCliffordCH

open Matrix

/-- `2^n × 2^n` matrix over `ℚ(√2)`. -/
abbrev QMat (n : ℕ) := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QSqrt2

namespace QMat

/-- Cast a `QMat m` to `QMat n` when `m = n`, defaulting to `1` otherwise. -/
def ofArity (m n : ℕ) (M : QMat m) : QMat n :=
  if h : m = n then h ▸ M else 1

@[simp] lemma ofArity_self (n : ℕ) (M : QMat n) : ofArity n n M = M := by
  simp [ofArity]

lemma ofArity_eq_of_eq {m n : ℕ} (h : m = n) (M : QMat m) :
    ofArity m n M = h ▸ M := by
  subst h; simp [ofArity]

lemma ofArity_apply {m n : ℕ} (h : m = n) (M : QMat m) (i j : Fin (2 ^ n)) :
    ofArity m n M i j = M ⟨i.val, h.symm ▸ i.isLt⟩ ⟨j.val, h.symm ▸ j.isLt⟩ := by
  subst h; simp [ofArity]

lemma ofArity_mul {m n : ℕ} (h : m = n) (A B : QMat m) :
    ofArity m n (A * B) = ofArity m n A * ofArity m n B := by
  subst h; simp

lemma ofArity_one (m n : ℕ) : ofArity m n 1 = 1 := by
  unfold ofArity
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Kronecker product `A ⊗ B` on `QMat n1` and `QMat n2` using big-endian qubit bit order:
wire `0` is the most significant bit, wire `n - 1` is the least significant bit. -/
def kron {n1 n2 : ℕ} (A : QMat n1) (B : QMat n2) : QMat (n1 + n2) :=
  Matrix.of fun i j =>
    A ⟨i.val / 2 ^ n2, Nat.div_lt_of_lt_mul (by
        have hi := i.isLt
        have hpow : 2 ^ (n1 + n2) = 2 ^ n2 * 2 ^ n1 := by rw [Nat.pow_add, Nat.mul_comm]
        omega)⟩
      ⟨j.val / 2 ^ n2, Nat.div_lt_of_lt_mul (by
        have hj := j.isLt
        have hpow : 2 ^ (n1 + n2) = 2 ^ n2 * 2 ^ n1 := by rw [Nat.pow_add, Nat.mul_comm]
        omega)⟩ *
    B ⟨i.val % 2 ^ n2, Nat.mod_lt _ (Nat.two_pow_pos n2)⟩
      ⟨j.val % 2 ^ n2, Nat.mod_lt _ (Nat.two_pow_pos n2)⟩

/-- Bijection `Fin (2 ^ n1) × Fin (2 ^ n2) ≃ Fin (2 ^ (n1 + n2))` matching `kron`. -/
def splitEquiv (n1 n2 : ℕ) : Fin (2 ^ n1) × Fin (2 ^ n2) ≃ Fin (2 ^ (n1 + n2)) where
  toFun p := ⟨p.1.val * 2 ^ n2 + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have hpow : 2 ^ (n1 + n2) = 2 ^ n1 * 2 ^ n2 := Nat.pow_add 2 n1 n2
    have hle : (p.1.val + 1) * 2 ^ n2 ≤ 2 ^ n1 * 2 ^ n2 := Nat.mul_le_mul_right _ h1
    nlinarith⟩
  invFun i :=
    (⟨i.val / 2 ^ n2, Nat.div_lt_of_lt_mul (by
        have hi := i.isLt
        have hpow : 2 ^ (n1 + n2) = 2 ^ n2 * 2 ^ n1 := by rw [Nat.pow_add, Nat.mul_comm]
        omega)⟩,
     ⟨i.val % 2 ^ n2, Nat.mod_lt _ (Nat.two_pow_pos n2)⟩)
  left_inv p := by
    ext
    · dsimp only
      have hpos : 0 < 2 ^ n2 := Nat.two_pow_pos n2
      rw [Nat.mul_comm p.1.val (2 ^ n2), Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.val (2 ^ n2), Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by
    ext
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]

lemma kron_apply {n1 n2 : ℕ} (A : QMat n1) (B : QMat n2) (i j : Fin (2 ^ (n1 + n2))) :
    kron A B i j =
      A ((splitEquiv n1 n2).symm i).1 ((splitEquiv n1 n2).symm j).1 *
      B ((splitEquiv n1 n2).symm i).2 ((splitEquiv n1 n2).symm j).2 := rfl

lemma kron_one_one (n1 n2 : ℕ) : kron (1 : QMat n1) (1 : QMat n2) = 1 := by
  apply Matrix.ext
  intro i j
  rw [kron_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : (splitEquiv n1 n2).symm i ≠ (splitEquiv n1 n2).symm j :=
      fun h => hij ((splitEquiv n1 n2).symm.injective h)
    simp only [Matrix.one_apply, hij, ↓reduceIte]
    by_cases h1 : ((splitEquiv n1 n2).symm i).1 = ((splitEquiv n1 n2).symm j).1
    · have h2 : ((splitEquiv n1 n2).symm i).2 ≠ ((splitEquiv n1 n2).symm j).2 := by
        intro h2; exact hne (Prod.ext h1 h2)
      simp [h1, h2]
    · simp [h1]

/-- Interchange law `(A₂ * A₁) ⊗ (B₂ * B₁) = (A₂ ⊗ B₂) * (A₁ ⊗ B₁)`. -/
lemma kron_mul {n1 n2 : ℕ} (A2 A1 : QMat n1) (B2 B1 : QMat n2) :
    kron (A2 * A1) (B2 * B1) = kron A2 B2 * kron A1 B1 := by
  apply Matrix.ext
  intro i j
  rw [kron_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let g : Fin (2 ^ (n1 + n2)) → QSqrt2 := fun m => kron A2 B2 i m * kron A1 B1 m j
  let f : Fin (2 ^ n1) × Fin (2 ^ n2) → QSqrt2 := fun p =>
    (A2 ((splitEquiv n1 n2).symm i).1 p.1 * A1 p.1 ((splitEquiv n1 n2).symm j).1) *
    (B2 ((splitEquiv n1 n2).symm i).2 p.2 * B1 p.2 ((splitEquiv n1 n2).symm j).2)
  change ∑ p : Fin (2 ^ n1) × Fin (2 ^ n2), f p = ∑ m : Fin (2 ^ (n1 + n2)), g m
  refine Fintype.sum_equiv (splitEquiv n1 n2) f g ?_
  intro p
  dsimp only [f, g]
  rw [kron_apply, kron_apply]
  simp only [Equiv.symm_apply_apply]
  ring

lemma kron_empty_left {n : ℕ} (A : QMat n) :
    ofArity (0 + n) n (kron (1 : QMat 0) A) = A := by
  apply Matrix.ext
  intro i j
  rw [ofArity_apply (Nat.zero_add n), kron_apply]
  have hfst1 : ((splitEquiv 0 n).symm ⟨i.val, (Nat.zero_add n).symm ▸ i.isLt⟩).1 = ⟨0, by simp⟩ := by
    ext; simp [splitEquiv, Nat.div_eq_of_lt i.isLt]
  have hfst2 : ((splitEquiv 0 n).symm ⟨j.val, (Nat.zero_add n).symm ▸ j.isLt⟩).1 = ⟨0, by simp⟩ := by
    ext; simp [splitEquiv, Nat.div_eq_of_lt j.isLt]
  have hsnd1 : ((splitEquiv 0 n).symm ⟨i.val, (Nat.zero_add n).symm ▸ i.isLt⟩).2 = i := by
    ext; simp [splitEquiv, Nat.mod_eq_of_lt i.isLt]
  have hsnd2 : ((splitEquiv 0 n).symm ⟨j.val, (Nat.zero_add n).symm ▸ j.isLt⟩).2 = j := by
    ext; simp [splitEquiv, Nat.mod_eq_of_lt j.isLt]
  rw [hfst1, hfst2, hsnd1, hsnd2]
  simp

lemma kron_empty_right {n : ℕ} (A : QMat n) :
    kron A (1 : QMat 0) = A := by
  apply Matrix.ext
  intro i j
  rw [kron_apply]
  have hfst1 : ((splitEquiv n 0).symm i).1 = i := by
    ext; simp [splitEquiv]
  have hfst2 : ((splitEquiv n 0).symm j).1 = j := by
    ext; simp [splitEquiv]
  have hsnd1 : ((splitEquiv n 0).symm i).2 = ⟨0, by simp⟩ := by
    ext; simp [splitEquiv]
  have hsnd2 : ((splitEquiv n 0).symm j).2 = ⟨0, by simp⟩ := by
    ext; simp [splitEquiv]
  rw [hfst1, hfst2, hsnd1, hsnd2]
  simp

lemma kron_assoc {n1 n2 n3 : ℕ} (A : QMat n1) (B : QMat n2) (C : QMat n3) :
    ofArity (n1 + n2 + n3) (n1 + (n2 + n3)) (kron (kron A B) C) = kron A (kron B C) := by
  apply Matrix.ext
  intro i j
  rw [ofArity_apply (Nat.add_assoc n1 n2 n3)]
  simp only [kron, Matrix.of_apply]
  have hdiv : ∀ x : ℕ, x / 2 ^ n3 / 2 ^ n2 = x / 2 ^ (n2 + n3) := by
    intro x; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm]
  have hmoddiv : ∀ x : ℕ, x / 2 ^ n3 % 2 ^ n2 = x % 2 ^ (n2 + n3) / 2 ^ n3 := by
    intro x
    rw [Nat.pow_add, Nat.mul_comm, Nat.mod_mul_right_div_self]
  have hmodmod : ∀ x : ℕ, x % 2 ^ (n2 + n3) % 2 ^ n3 = x % 2 ^ n3 := by
    intro x
    rw [Nat.pow_add, Nat.mul_comm, Nat.mod_mul_right_mod]
  rw [mul_assoc]
  congr 1
  · congr 1 <;> exact Fin.ext (hdiv _)
  · congr 1
    · congr 1 <;> exact Fin.ext (hmoddiv _)
    · congr 1 <;> exact Fin.ext (hmodmod _).symm

lemma kron_transpose {n1 n2 : ℕ} (A : QMat n1) (B : QMat n2) :
    (kron A B)ᵀ = kron Aᵀ Bᵀ := by
  apply Matrix.ext
  intro i j
  simp [kron_apply, Matrix.transpose_apply]

/-- Elementary generator matrices (Definition 2.3). -/
def matEmpty : QMat 0 := 1

def matId1 : QMat 1 := 1

def matZ : QMat 1 := Matrix.of fun i j =>
  if i = j then (if i.val = 0 then 1 else -1) else 0

def matH : QMat 1 := Matrix.of fun i j =>
  if i.val = 1 ∧ j.val = 1 then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2

def matSwap : QMat 2 := Matrix.of fun i j =>
  let swapIdx (x : ℕ) : ℕ := (x % 2) * 2 + (x / 2)
  if i.val = swapIdx j.val then 1 else 0

def matCZ : QMat 2 := Matrix.of fun i j =>
  if i = j then (if i.val = 3 then -1 else 1) else 0

def matCH : QMat 2 := Matrix.of fun i j =>
  if i.val < 2 ∧ j.val < 2 then (if i = j then 1 else 0)
  else if i.val ≥ 2 ∧ j.val ≥ 2 then
    (if i.val = 3 ∧ j.val = 3 then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2)
  else 0

lemma matZ_mul_self : matZ * matZ = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matZ]

lemma matH_mul_self : matH * matH = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, matH, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

lemma matSwap_mul_self : matSwap * matSwap = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, matSwap]

lemma matCZ_mul_self : matCZ * matCZ = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matCZ]

lemma matCH_mul_self : matCH * matCH = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, matCH, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

lemma matZ_transpose : matZᵀ = matZ := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [matZ]

lemma matH_transpose : matHᵀ = matH := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [matH]

lemma matSwap_transpose : matSwapᵀ = matSwap := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [matSwap]

lemma matCZ_transpose : matCZᵀ = matCZ := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [matCZ]

lemma matCH_transpose : matCHᵀ = matCH := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [matCH]

/-- Matrix predicate: every entry belongs to `ℤ[1/√2]`. -/
def AllZInvSqrt2 {n : ℕ} (M : QMat n) : Prop :=
  ∀ i j, QSqrt2.IsZInvSqrt2 (M i j)

lemma allZInvSqrt2_one (n : ℕ) : AllZInvSqrt2 (1 : QMat n) := by
  intro i j
  by_cases h : i = j
  · simp only [Matrix.one_apply, h, ↓reduceIte]; exact QSqrt2.isZInvSqrt2_one
  · simp only [Matrix.one_apply, h, ↓reduceIte]; exact QSqrt2.isZInvSqrt2_zero

lemma allZInvSqrt2_mul {n : ℕ} {A B : QMat n} (hA : AllZInvSqrt2 A) (hB : AllZInvSqrt2 B) :
    AllZInvSqrt2 (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ QSqrt2.IsZInvSqrt2 (fun _ _ => QSqrt2.isZInvSqrt2_add)
    QSqrt2.isZInvSqrt2_zero ?_
  intro k _
  exact QSqrt2.isZInvSqrt2_mul (hA i k) (hB k j)

lemma allZInvSqrt2_kron {n1 n2 : ℕ} {A : QMat n1} {B : QMat n2}
    (hA : AllZInvSqrt2 A) (hB : AllZInvSqrt2 B) : AllZInvSqrt2 (kron A B) := by
  intro i j
  rw [kron_apply]
  exact QSqrt2.isZInvSqrt2_mul (hA _ _) (hB _ _)

/-- Exact permutation action of `σ_k` on basis indices `Fin (2 ^ (k + 1))`:
moves the bottom bit (LSB) to the top bit (MSB), shifting all other `k` bits right by 1. -/
def sigmaPerm (k : ℕ) (x : ℕ) : ℕ :=
  (x % 2) * 2 ^ k + (x / 2)

/-- Explicit matrix of `σ_k` on `k + 1` qubits. -/
def matSigma (k : ℕ) : QMat (k + 1) := Matrix.of fun i j =>
  if i.val = sigmaPerm k j.val then 1 else 0

end QMat

namespace Circ

/-- Exact matrix semantics `⟦c⟧` over `ℚ(√2)` (Definition 2.3).
Returns the exact `2^n × 2^n` matrix when `HasType c n`, and `1` otherwise. -/
def evalMat : Circ → (n : ℕ) → QMat n
  | .empty, n => QMat.ofArity 0 n QMat.matEmpty
  | .id1, n => QMat.ofArity 1 n QMat.matId1
  | .swap, n => QMat.ofArity 2 n QMat.matSwap
  | .H, n => QMat.ofArity 1 n QMat.matH
  | .Z, n => QMat.ofArity 1 n QMat.matZ
  | .CZ, n => QMat.ofArity 2 n QMat.matCZ
  | .CH, n => QMat.ofArity 2 n QMat.matCH
  | .seq c2 c1, n => evalMat c2 n * evalMat c1 n
  | .par c1 c2, n =>
    match c1.arity?, c2.arity? with
    | some n1, some n2 => QMat.ofArity (n1 + n2) n (QMat.kron (evalMat c1 n1) (evalMat c2 n2))
    | _, _ => 1

/-- Complex matrix semantics `⟦c⟧ : ℂ^{2^n} → ℂ^{2^n}` obtained by embedding `ℚ(√2) ↪ ℂ`. -/
noncomputable def evalComplex (c : Circ) (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (evalMat c n).map QSqrt2.toComplex

/-- Semantic equality in `ℂ` is equivalent to exact matrix equality in `ℚ(√2)`. -/
theorem evalComplex_eq_iff {n : ℕ} {c1 c2 : Circ} :
    evalComplex c1 n = evalComplex c2 n ↔ evalMat c1 n = evalMat c2 n := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    have hij := congrFun (congrFun h i) j
    exact QSqrt2.toComplex_injective hij
  · intro h
    rw [evalComplex, evalComplex, h]

@[simp] lemma evalMat_seq (c2 c1 : Circ) (n : ℕ) :
    evalMat (.seq c2 c1) n = evalMat c2 n * evalMat c1 n := rfl

lemma evalMat_par {n1 n2 : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n1) (h2 : HasType c2 n2) :
    evalMat (.par c1 c2) (n1 + n2) = QMat.kron (evalMat c1 n1) (evalMat c2 n2) := by
  simp [evalMat, arity?_eq_some_iff.mpr h1, arity?_eq_some_iff.mpr h2]

lemma evalMat_par_eq {n1 n2 n : ℕ} {c1 c2 : Circ}
    (h1 : HasType c1 n1) (h2 : HasType c2 n2) (_hn : n1 + n2 = n) :
    evalMat (.par c1 c2) n = QMat.ofArity (n1 + n2) n (QMat.kron (evalMat c1 n1) (evalMat c2 n2)) := by
  simp [evalMat, arity?_eq_some_iff.mpr h1, arity?_eq_some_iff.mpr h2]

@[simp] lemma evalMat_idN (k : ℕ) : evalMat (idN k) k = 1 := by
  induction k with
  | zero => simp [idN, evalMat, QMat.matEmpty]
  | succ k ih =>
    rw [idN, evalMat_par (hasType_idN k) .id1, ih]
    simp [evalMat, QMat.matId1, QMat.kron_one_one]

lemma evalMat_sigma (k : ℕ) : evalMat (sigma k) (k + 1) = QMat.matSigma k := by
  induction k with
  | zero =>
    apply Matrix.ext; intro i j
    have hj : j.val < 2 := j.isLt
    have hperm : QMat.sigmaPerm 0 j.val = j.val := by
      simp only [QMat.sigmaPerm, pow_zero, mul_one]; omega
    simp only [sigma, evalMat, QMat.ofArity_self, QMat.matId1, QMat.matSigma,
      Matrix.of_apply, Matrix.one_apply, hperm]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hv]
  | succ k ih =>
    rw [sigma, evalMat_seq]
    have h1 : evalMat (.par .swap (idN k)) (k + 2) =
        QMat.ofArity (2 + k) (k + 2) (QMat.kron QMat.matSwap 1) := by
      have := evalMat_par_eq .swap (hasType_idN k) (by omega : 2 + k = k + 2)
      simpa [evalMat, evalMat_idN] using this
    have h2 : evalMat (.par .id1 (sigma k)) (k + 2) =
        QMat.ofArity (1 + (k + 1)) (k + 2) (QMat.kron 1 (QMat.matSigma k)) := by
      have := evalMat_par_eq .id1 (hasType_sigma k) (by omega : 1 + (k + 1) = k + 2)
      simpa [evalMat, QMat.matId1, ih] using this
    rw [h1, h2]
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpos1 : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    have hq_lt : j.val / 2 ^ (k + 1) < 2 :=
      Nat.div_lt_of_lt_mul (by rw [← hpow2]; exact j.isLt)
    have hsig_lt : QMat.sigmaPerm k (j.val % 2 ^ (k + 1)) < 2 ^ (k + 1) := by
      dsimp only [QMat.sigmaPerm]
      have hr : j.val % 2 ^ (k + 1) < 2 * 2 ^ k := by rw [← hpow1]; exact Nat.mod_lt _ hpos1
      have hr2 : j.val % 2 ^ (k + 1) / 2 < 2 ^ k := by omega
      have hrb : j.val % 2 ^ (k + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      nlinarith
    let m0val : ℕ := (j.val / 2 ^ (k + 1)) * 2 ^ (k + 1) + QMat.sigmaPerm k (j.val % 2 ^ (k + 1))
    have hm0_lt : m0val < 2 ^ (k + 2) := by
      dsimp only [m0val]
      nlinarith
    let m0 : Fin (2 ^ (k + 2)) := ⟨m0val, hm0_lt⟩
    have hterm2 : ∀ m : Fin (2 ^ (k + 2)),
        QMat.ofArity (1 + (k + 1)) (k + 2) (QMat.kron (1 : QMat 1) (QMat.matSigma k)) m j =
        if m = m0 then 1 else 0 := by
      intro m
      rw [QMat.ofArity_apply (show 1 + (k + 1) = k + 2 by omega)]
      simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply, QMat.matSigma]
      have hiff : (m.val / 2 ^ (k + 1) = j.val / 2 ^ (k + 1) ∧
                   m.val % 2 ^ (k + 1) = QMat.sigmaPerm k (j.val % 2 ^ (k + 1))) ↔ m = m0 := by
        constructor
        · rintro ⟨hq, hr⟩
          ext
          dsimp only [m0, m0val]
          have hdm := Nat.div_add_mod m.val (2 ^ (k + 1))
          rw [hq, hr] at hdm
          nlinarith
        · rintro rfl
          dsimp only [m0, m0val]
          constructor
          · rw [Nat.mul_comm _ (2 ^ (k + 1)), Nat.mul_add_div hpos1,
                Nat.div_eq_of_lt hsig_lt, Nat.add_zero]
          · rw [Nat.mul_comm _ (2 ^ (k + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hsig_lt]
      by_cases hm : m = m0
      · have ⟨hq, hr⟩ := hiff.mpr hm
        simp only [Fin.ext_iff, hq, hr, ↓reduceIte, mul_one]
        simp [hm]
      · have hnot : ¬ (m.val / 2 ^ (k + 1) = j.val / 2 ^ (k + 1) ∧
                       m.val % 2 ^ (k + 1) = QMat.sigmaPerm k (j.val % 2 ^ (k + 1))) :=
          fun hc => hm (hiff.mp hc)
        by_cases hq : m.val / 2 ^ (k + 1) = j.val / 2 ^ (k + 1)
        · have hr : m.val % 2 ^ (k + 1) ≠ QMat.sigmaPerm k (j.val % 2 ^ (k + 1)) :=
            fun hr => hnot ⟨hq, hr⟩
          simp [hm, Fin.ext_iff, hr]
        · simp [hm, Fin.ext_iff, hq]
    simp_rw [hterm2, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [QMat.ofArity_apply (Nat.add_comm 2 k)]
    simp only [QMat.kron, Matrix.of_apply, QMat.matSwap, QMat.matSigma, Matrix.one_apply]
    have hmul2 : ∀ a b : ℕ, b < 2 → (a * 2 + b) / 2 = a ∧ (a * 2 + b) % 2 = b :=
      fun a b hb => by omega
    have hm0_swap :
        (m0.val / 2 ^ k % 2 * 2 + m0.val / 2 ^ k / 2) * 2 ^ k + m0.val % 2 ^ k =
        QMat.sigmaPerm (k + 1) j.val := by
      dsimp only [m0, m0val, QMat.sigmaPerm]
      set b0 := j.val / 2 ^ (k + 1)
      set rem := j.val % 2 ^ (k + 1)
      set blsb := rem % 2
      set mid := rem / 2
      have hjb0 : b0 < 2 := hq_lt
      have hrem : rem < 2 * 2 ^ k := by
        dsimp [rem]; rw [← hpow1]; exact Nat.mod_lt _ hpos1
      have hmid : mid < 2 ^ k := by dsimp [mid]; omega
      have hblsb : blsb < 2 := Nat.mod_lt _ (by norm_num)
      have hj_eq : j.val = (b0 * 2 ^ k + mid) * 2 + blsb := by
        have h1' : j.val = b0 * 2 ^ (k + 1) + rem := by
          dsimp [b0, rem]; rw [Nat.mul_comm]; exact (Nat.div_add_mod j.val (2 ^ (k + 1))).symm
        have h2' : rem = mid * 2 + blsb := by
          dsimp [mid, blsb]; rw [Nat.mul_comm]; exact (Nat.div_add_mod rem 2).symm
        rw [h1', h2', hpow1]; ring
      have hm0_eq : b0 * 2 ^ (k + 1) + (blsb * 2 ^ k + mid) = (b0 * 2 + blsb) * 2 ^ k + mid := by
        rw [hpow1]; ring
      rw [hm0_eq]
      have hdiv_m0 : ((b0 * 2 + blsb) * 2 ^ k + mid) / 2 ^ k = b0 * 2 + blsb := by
        rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt hmid, Nat.add_zero]
      have hmod_m0 : ((b0 * 2 + blsb) * 2 ^ k + mid) % 2 ^ k = mid := by
        rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hmid]
      rw [hdiv_m0, hmod_m0]
      have htop_mod : (b0 * 2 + blsb) % 2 = blsb := (hmul2 b0 blsb hblsb).2
      have htop_div : (b0 * 2 + blsb) / 2 = b0 := (hmul2 b0 blsb hblsb).1
      rw [htop_mod, htop_div]
      have hj_mod2 : j.val % 2 = blsb := by rw [hj_eq]; exact (hmul2 _ _ hblsb).2
      have hj_div2 : j.val / 2 = b0 * 2 ^ k + mid := by rw [hj_eq]; exact (hmul2 _ _ hblsb).1
      rw [hj_mod2, hj_div2, hpow1]
      ring
    have hiff2 : (i.val / 2 ^ k = m0.val / 2 ^ k % 2 * 2 + m0.val / 2 ^ k / 2 ∧
                  i.val % 2 ^ k = m0.val % 2 ^ k) ↔ i.val = QMat.sigmaPerm (k + 1) j.val := by
      rw [← hm0_swap]
      have hm0_mod_lt : m0.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
      constructor
      · rintro ⟨hq, hr⟩
        have hdm := Nat.div_add_mod i.val (2 ^ k)
        rw [hq, hr] at hdm
        nlinarith
      · intro heq
        rw [heq]
        constructor
        · rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt hm0_mod_lt, Nat.add_zero]
        · rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hm0_mod_lt]
    by_cases hi_eq : i.val = QMat.sigmaPerm (k + 1) j.val
    · have ⟨hq, hr⟩ := hiff2.mpr hi_eq
      simp only [hq, hr, ↓reduceIte, mul_one]
      simp [hi_eq]
    · have hnot : ¬ (i.val / 2 ^ k = m0.val / 2 ^ k % 2 * 2 + m0.val / 2 ^ k / 2 ∧
                     i.val % 2 ^ k = m0.val % 2 ^ k) :=
        fun hc => hi_eq (hiff2.mp hc)
      by_cases hq : i.val / 2 ^ k = m0.val / 2 ^ k % 2 * 2 + m0.val / 2 ^ k / 2
      · have hr : i.val % 2 ^ k ≠ m0.val % 2 ^ k := fun hr => hnot ⟨hq, hr⟩
        simp [hi_eq, Fin.ext_iff, hr]
      · simp [hi_eq, hq]

/-- Naturality of `σ_k` at the matrix level: `σ_k * (A ⊗ I₁) = (I₁ ⊗ A) * σ_k`. -/
lemma matSigma_natural {k : ℕ} (A : QMat k) :
    QMat.matSigma k * QMat.kron A (1 : QMat 1) =
    QMat.ofArity (1 + k) (k + 1) (QMat.kron (1 : QMat 1) A) * QMat.matSigma k := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hi_q : i.val / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [← hpow]; exact i.isLt)
  have hi_r : i.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  let mLval : ℕ := (i.val % 2 ^ k) * 2 + (i.val / 2 ^ k)
  have hmL_lt : mLval < 2 ^ (k + 1) := by dsimp [mLval]; omega
  let mL : Fin (2 ^ (k + 1)) := ⟨mLval, hmL_lt⟩
  have hL : ∀ m : Fin (2 ^ (k + 1)), QMat.matSigma k i m = if m = mL then 1 else 0 := by
    intro m
    simp only [QMat.matSigma, Matrix.of_apply, QMat.sigmaPerm]
    have hiff : i.val = m.val % 2 * 2 ^ k + m.val / 2 ↔ m = mL := by
      have hm := m.isLt
      have hm2 : m.val / 2 < 2 ^ k := by omega
      constructor
      · intro h
        ext
        dsimp only [mL, mLval]
        have hq : i.val / 2 ^ k = m.val % 2 := by
          rw [h, Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt hm2, Nat.add_zero]
        have hr : i.val % 2 ^ k = m.val / 2 := by
          rw [h, Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hm2]
        rw [hq, hr]
        omega
      · rintro rfl
        dsimp only [mL, mLval]
        have hmul2 : ∀ a b : ℕ, b < 2 → (a * 2 + b) / 2 = a ∧ (a * 2 + b) % 2 = b :=
          fun a b hb => by omega
        have hmod : ((i.val % 2 ^ k) * 2 + i.val / 2 ^ k) % 2 = i.val / 2 ^ k :=
          (hmul2 _ _ hi_q).2
        have hdiv : ((i.val % 2 ^ k) * 2 + i.val / 2 ^ k) / 2 = i.val % 2 ^ k :=
          (hmul2 _ _ hi_q).1
        rw [hmod, hdiv]
        have hdm := Nat.div_add_mod i.val (2 ^ k)
        nlinarith
    by_cases hm : m = mL
    · simp [hm, hiff.mpr hm]
    · have hne : i.val ≠ m.val % 2 * 2 ^ k + m.val / 2 := fun h => hm (hiff.mp h)
      simp [hm, hne]
  have hj2 : j.val / 2 < 2 ^ k := by have := j.isLt; omega
  have hmR_lt : QMat.sigmaPerm k j.val < 2 ^ (k + 1) := by
    dsimp [QMat.sigmaPerm]
    have h1 : j.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    nlinarith
  let mR : Fin (2 ^ (k + 1)) := ⟨QMat.sigmaPerm k j.val, hmR_lt⟩
  have hR : ∀ m : Fin (2 ^ (k + 1)), QMat.matSigma k m j = if m = mR then 1 else 0 := by
    intro m
    simp only [QMat.matSigma, Matrix.of_apply]
    by_cases hm : m = mR
    · subst hm; simp [mR]
    · have hne : m.val ≠ QMat.sigmaPerm k j.val := fun h => hm (Fin.ext h)
      simp [hm, hne]
  simp_rw [hL, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp_rw [hR, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [QMat.ofArity_apply (Nat.add_comm 1 k)]
  simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply]
  have hmul2 : ∀ a b : ℕ, b < 2 → (a * 2 + b) / 2 = a ∧ (a * 2 + b) % 2 = b :=
    fun a b hb => by omega
  have hmL_div : mL.val / 2 = i.val % 2 ^ k :=
    (hmul2 (i.val % 2 ^ k) (i.val / 2 ^ k) hi_q).1
  have hmL_mod : mL.val % 2 = i.val / 2 ^ k :=
    (hmul2 (i.val % 2 ^ k) (i.val / 2 ^ k) hi_q).2
  have hmR_div : mR.val / 2 ^ k = j.val % 2 := by
    change ((j.val % 2) * 2 ^ k + j.val / 2) / 2 ^ k = j.val % 2
    rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt hj2, Nat.add_zero]
  have hmR_mod : mR.val % 2 ^ k = j.val / 2 := by
    change ((j.val % 2) * 2 ^ k + j.val / 2) % 2 ^ k = j.val / 2
    rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hj2]
  simp only [pow_one, Fin.ext_iff, hmL_mod, hmR_div]
  by_cases hbit : i.val / 2 ^ k = j.val % 2
  · simp only [hbit, ↓reduceIte, mul_one, one_mul]
    congr 1
    · exact Fin.ext hmL_div
    · exact Fin.ext hmR_mod.symm
  · simp [hbit]

/-- **Remark 3**: All PROP axioms (Figure 1 `(a)–(g)`) preserve the exact matrix semantics `evalMat`. -/
theorem PROPEqv.evalMat_eq {n : ℕ} {c1 c2 : Circ} (h : PROPEqv n c1 c2) :
    evalMat c1 n = evalMat c2 n := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_cong _ _ ih1 ih2 => simp [evalMat, ih1, ih2]
  | par_cong h1 h2 ih1 ih2 =>
    rw [evalMat_par h1.hasType_left h2.hasType_left,
        evalMat_par h1.hasType_right h2.hasType_right, ih1, ih2]
  | id_left _ => simp [evalMat_seq, evalMat_idN]
  | id_right _ => simp [evalMat_seq, evalMat_idN]
  | seq_assoc _ _ _ => simp [evalMat_seq, Matrix.mul_assoc]
  | empty_left hc =>
    have h0 := evalMat_par_eq .empty hc (Nat.zero_add _)
    rw [h0]
    simpa [evalMat, QMat.matEmpty] using QMat.kron_empty_left (evalMat _ _)
  | empty_right hc =>
    have h0 := evalMat_par_eq hc .empty (Nat.add_zero _)
    rw [h0]
    simpa [evalMat, QMat.matEmpty] using QMat.kron_empty_right (evalMat _ _)
  | @par_assoc n1 n2 n3 c1 c2 c3 h1 h2 h3 =>
    have hL := evalMat_par (.par h1 h2) h3
    rw [hL, evalMat_par h1 h2]
    have hR := evalMat_par_eq h1 (.par h2 h3) (Nat.add_assoc n1 n2 n3).symm
    rw [hR, evalMat_par h2 h3]
    have hassoc := QMat.kron_assoc (evalMat c1 n1) (evalMat c2 n2) (evalMat c3 n3)
    have hcast : ∀ {a b : ℕ} (hab : a = b) (M : QMat b) (N : QMat a),
        QMat.ofArity a b N = M → N = QMat.ofArity b a M := by
      intro a b hab M N hMN
      subst hab
      simpa using hMN
    exact hcast (Nat.add_assoc n1 n2 n3) _ _ hassoc
  | interchange h1 h2 h3 h4 =>
    rw [evalMat_par (.seq h2 h1) (.seq h4 h3), evalMat_seq, evalMat_seq, evalMat_seq,
        evalMat_par h2 h4, evalMat_par h1 h3, QMat.kron_mul]
  | @swap_nat k c hc =>
    rw [evalMat_seq, evalMat_seq, evalMat_sigma, evalMat_par hc .id1,
        evalMat_par_eq .id1 hc (Nat.add_comm 1 k)]
    simpa [evalMat, QMat.matId1] using matSigma_natural (evalMat c k)
  | swap_invol =>
    rw [evalMat_seq, evalMat_par .id1 .id1]
    simp only [evalMat, QMat.ofArity_self, QMat.matId1, QMat.kron_one_one]
    exact QMat.matSwap_mul_self

/-- **Remark 3 (Complex form)**: PROP axioms preserve the complex semantics `evalComplex`. -/
theorem PROPEqv.evalComplex_eq {n : ℕ} {c1 c2 : Circ} (h : PROPEqv n c1 c2) :
    evalComplex c1 n = evalComplex c2 n :=
  evalComplex_eq_iff.mpr h.evalMat_eq

/-- Every well-typed Real-Clifford+CH circuit has all matrix entries in `ℤ[1/√2]`. -/
theorem evalMat_allZInvSqrt2 {n : ℕ} {c : Circ} (hc : HasType c n) :
    QMat.AllZInvSqrt2 (evalMat c n) := by
  induction hc with
  | empty => exact QMat.allZInvSqrt2_one 0
  | id1 => exact QMat.allZInvSqrt2_one 1
  | swap =>
    intro i j
    simp only [evalMat, QMat.ofArity_self, QMat.matSwap, Matrix.of_apply]
    split_ifs <;> [exact QSqrt2.isZInvSqrt2_one; exact QSqrt2.isZInvSqrt2_zero]
  | H =>
    intro i j
    simp only [evalMat, QMat.ofArity_self, QMat.matH, Matrix.of_apply]
    split_ifs
    · exact QSqrt2.isZInvSqrt2_neg QSqrt2.isZInvSqrt2_invSqrt2
    · exact QSqrt2.isZInvSqrt2_invSqrt2
  | Z =>
    intro i j
    simp only [evalMat, QMat.ofArity_self, QMat.matZ, Matrix.of_apply]
    split_ifs
    · exact QSqrt2.isZInvSqrt2_one
    · exact QSqrt2.isZInvSqrt2_neg_one
    · exact QSqrt2.isZInvSqrt2_zero
  | CZ =>
    intro i j
    simp only [evalMat, QMat.ofArity_self, QMat.matCZ, Matrix.of_apply]
    split_ifs
    · exact QSqrt2.isZInvSqrt2_neg_one
    · exact QSqrt2.isZInvSqrt2_one
    · exact QSqrt2.isZInvSqrt2_zero
  | CH =>
    intro i j
    simp only [evalMat, QMat.ofArity_self, QMat.matCH, Matrix.of_apply]
    split_ifs
    · exact QSqrt2.isZInvSqrt2_one
    · exact QSqrt2.isZInvSqrt2_zero
    · exact QSqrt2.isZInvSqrt2_neg QSqrt2.isZInvSqrt2_invSqrt2
    · exact QSqrt2.isZInvSqrt2_invSqrt2
    · exact QSqrt2.isZInvSqrt2_zero
  | seq _ _ ih2 ih1 => exact QMat.allZInvSqrt2_mul ih2 ih1
  | par h1 h2 ih1 ih2 =>
    rw [evalMat_par h1 h2]
    exact QMat.allZInvSqrt2_kron ih1 ih2

/-- Every well-typed Real-Clifford+CH circuit evaluates to an orthogonal (hence unitary) matrix. -/
theorem evalMat_orthogonal {n : ℕ} {c : Circ} (hc : HasType c n) :
    (evalMat c n)ᵀ * evalMat c n = 1 ∧ evalMat c n * (evalMat c n)ᵀ = 1 := by
  induction hc with
  | empty => simp [evalMat, QMat.matEmpty]
  | id1 => simp [evalMat, QMat.matId1]
  | swap =>
    simp only [evalMat, QMat.ofArity_self, QMat.matSwap_transpose, QMat.matSwap_mul_self, and_self]
  | H =>
    simp only [evalMat, QMat.ofArity_self, QMat.matH_transpose, QMat.matH_mul_self, and_self]
  | Z =>
    simp only [evalMat, QMat.ofArity_self, QMat.matZ_transpose, QMat.matZ_mul_self, and_self]
  | CZ =>
    simp only [evalMat, QMat.ofArity_self, QMat.matCZ_transpose, QMat.matCZ_mul_self, and_self]
  | CH =>
    simp only [evalMat, QMat.ofArity_self, QMat.matCH_transpose, QMat.matCH_mul_self, and_self]
  | @seq n c2 c1 _ _ ih2 ih1 =>
    constructor
    · calc
        (evalMat (.seq c2 c1) n)ᵀ * evalMat (.seq c2 c1) n
          = (evalMat c1 n)ᵀ * ((evalMat c2 n)ᵀ * evalMat c2 n) * evalMat c1 n := by
            simp [evalMat_seq, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [ih2.1, Matrix.mul_one, ih1.1]
    · calc
        evalMat (.seq c2 c1) n * (evalMat (.seq c2 c1) n)ᵀ
          = evalMat c2 n * (evalMat c1 n * (evalMat c1 n)ᵀ) * (evalMat c2 n)ᵀ := by
            simp [evalMat_seq, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [ih1.2, Matrix.mul_one, ih2.2]
  | par h1 h2 ih1 ih2 =>
    rw [evalMat_par h1 h2, QMat.kron_transpose]
    constructor
    · rw [← QMat.kron_mul, ih1.1, ih2.1, QMat.kron_one_one]
    · rw [← QMat.kron_mul, ih1.2, ih2.2, QMat.kron_one_one]

end Circ

end RealCliffordCH

end
