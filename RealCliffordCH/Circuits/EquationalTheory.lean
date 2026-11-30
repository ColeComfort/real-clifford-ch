module

public import RealCliffordCH.Circuits.Shortcuts
public import Mathlib.Tactic

@[expose] public section

/-!
# Complete Equational Theory for Real-Clifford+CH Quantum Circuits (Section 3, Figure 4)

This module defines:
- `QCEqv n c1 c2`: the smallest congruence on `n`-qubit circuits satisfying all PROP axioms
  (Figure 1) and all 19 equations of Figure 4:
  - 1-qubit axioms: `(1)`, `(2)`, `(3)`
  - 2-qubit axioms: `(4)`, `(5)`, `(6)`, `(7)`, `(8)`, `(9)`, `(10)`, `(11)`
  - 3-qubit axioms: `(12)`, `(13)`, `(14)`, `(15)`, `(16)`, `(17)`, `(18)`
  - `n`-qubit axiom schema (`n ≥ 5`): `(19)`
- **Proposition 3.1 (Soundness)**: `QCEqv n c1 c2 → evalMat c1 n = evalMat c2 n`
  (and complex form `evalComplex c1 n = evalComplex c2 n`), proved completely with zero `sorry`s!
-/

namespace RealCliffordCH

namespace Circ

/-- The equational theory `QC` of Figure 4 (`QCEqv n c1 c2` means `QC ⊢ c1 = c2` on `n` qubits). -/
inductive QCEqv : ℕ → Circ → Circ → Prop where
  | prop {n c1 c2} : PROPEqv n c1 c2 → QCEqv n c1 c2
  | symm {n c1 c2} : QCEqv n c1 c2 → QCEqv n c2 c1
  | trans {n c1 c2 c3} : QCEqv n c1 c2 → QCEqv n c2 c3 → QCEqv n c1 c3
  | seq_cong {n c1 c1' c2 c2'} :
      QCEqv n c1 c1' → QCEqv n c2 c2' → QCEqv n (.seq c2 c1) (.seq c2' c1')
  | par_cong {n1 n2 c1 c1' c2 c2'} :
      QCEqv n1 c1 c1' → QCEqv n2 c2 c2' → QCEqv (n1 + n2) (.par c1 c2) (.par c1' c2')
  -- Equation (1): H ∘ H = id1
  | eq1 : QCEqv 1 (chain 1 [.H, .H]) .id1
  -- Equation (2): Z ∘ Z = id1
  | eq2 : QCEqv 1 (chain 1 [.Z, .Z]) .id1
  -- Equation (3): (Z ∘ H)^8 = id1
  | eq3 : QCEqv 1 (power 1 (chain 1 [.H, .Z]) 8) .id1
  -- Equation (4): CZ ∘ CZ = id2
  | eq4 : QCEqv 2 (chain 2 [.CZ, .CZ]) (idN 2)
  -- Equation (5): CH ∘ CH = id2
  | eq5 : QCEqv 2 (chain 2 [.CH, .CH]) (idN 2)
  -- Equation (6): CZ_top_white ∘ CZ = id1 ⊗ Z
  | eq6 : QCEqv 2 (chain 2 [.CZ, CZ_top_white]) (.par .id1 .Z)
  -- Equation (7): CH_top_white ∘ CH = id1 ⊗ H
  | eq7 : QCEqv 2 (chain 2 [.CH, CH_top_white]) (.par .id1 .H)
  -- Equation (8): swap = [CZ, H⊗H, CZ, H⊗H, CZ, H⊗H]
  | eq8 : QCEqv 2 .swap (chain 2 [.CZ, .par .H .H, .CZ, .par .H .H, .CZ, .par .H .H])
  -- Equation (9): swap ∘ CZ = CZ ∘ swap
  | eq9 : QCEqv 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ])
  -- Equation (10): CZ_top_white ∘ CH = CH ∘ CZ_top_white
  | eq10 : QCEqv 2 (chain 2 [.CH, CZ_top_white]) (chain 2 [CZ_top_white, .CH])
  -- Equation (11): [CH, H⊗I, Z⊗I, CH, H⊗I] = [H⊗I, Z⊗I, CH, H⊗I, CH]
  | eq11 : QCEqv 2
      (chain 2 [.CH, .par .H .id1, .par .Z .id1, .CH, .par .H .id1])
      (chain 2 [.par .H .id1, .par .Z .id1, .CH, .par .H .id1, .CH])
  -- Equation (12): (I ⊗ CZ) ∘ (CZ ⊗ I) = (CZ ⊗ I) ∘ (I ⊗ CZ)
  | eq12 : QCEqv 3
      (chain 3 [.par .CZ .id1, .par .id1 .CZ])
      (chain 3 [.par .id1 .CZ, .par .CZ .id1])
  -- Equation (13): (I ⊗ CH) ∘ (CZ ⊗ I) = (CZ ⊗ I) ∘ (I ⊗ CH)
  | eq13 : QCEqv 3
      (chain 3 [.par .CZ .id1, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, .par .CZ .id1])
  -- Equation (14): C²(ZX) is symmetric in its two controls
  | eq14 : QCEqv 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ])
  -- Equation (15): (C²(ZX))² = CZ ⊗ id1
  | eq15 : QCEqv 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (.par .CZ .id1)
  -- Equation (16): CZ_W02 commutes with [I⊗CH, CZ_02, I⊗CH]
  | eq16 : QCEqv 3
      (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02])
  -- Equation (17): CZ_W02 commutes with [I⊗CH, CH⊗I, I⊗CH]
  | eq17 : QCEqv 3
      (chain 3 [CZ_W02, .par .id1 .CH, .par .CH .id1, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, .par .CH .id1, .par .id1 .CH, CZ_W02])
  -- Equation (18): (I ⊗ PP) ∘ (CZ ⊗ I) = (CH ⊗ I) ∘ (I ⊗ PP)
  | eq18 : QCEqv 3
      (chain 3 [.par .CZ .id1, .par .id1 PP])
      (chain 3 [.par .id1 PP, .par .CH .id1])
  -- Equation (19): schema for every n ≥ 5: (id_{n-1} ⊗ Z) commutes with mcZ_anc (n - 1)
  | eq19 (k : ℕ) (hk : 4 ≤ k) : QCEqv (k + 1)
      (chain (k + 1) [.par (idN k) .Z, mcZ_anc k])
      (chain (k + 1) [mcZ_anc k, .par (idN k) .Z])

lemma QCEqv.refl {n : ℕ} {c : Circ} (hc : HasType c n) : QCEqv n c c :=
  .prop (.refl hc)

lemma QCEqv.hasType_both {n c1 c2} (h : QCEqv n c1 c2) : HasType c1 n ∧ HasType c2 n := by
  induction h with
  | prop hp => exact hp.hasType_both
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | seq_cong _ _ ih1 ih2 => exact ⟨.seq ih2.1 ih1.1, .seq ih2.2 ih1.2⟩
  | par_cong _ _ ih1 ih2 => exact ⟨.par ih1.1 ih2.1, .par ih1.2 ih2.2⟩
  | eq1 => exact ⟨by unfold chain; exact .seq .H .H, .id1⟩
  | eq2 => exact ⟨by unfold chain; exact .seq .Z .Z, .id1⟩
  | eq3 => exact ⟨hasType_power (by unfold chain; exact .seq .Z .H) 8, .id1⟩
  | eq4 => exact ⟨by unfold chain; exact .seq .CZ .CZ, hasType_idN 2⟩
  | eq5 => exact ⟨by unfold chain; exact .seq .CH .CH, hasType_idN 2⟩
  | eq6 => exact ⟨by unfold chain; exact .seq hasType_CZ_top_white .CZ, .par .id1 .Z⟩
  | eq7 => exact ⟨by unfold chain; exact .seq hasType_CH_top_white .CH, .par .id1 .H⟩
  | eq8 =>
    refine ⟨.swap, ?_⟩
    unfold chain
    exact .seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))))
  | eq9 => exact ⟨by unfold chain; exact .seq .swap .CZ, by unfold chain; exact .seq .CZ .swap⟩
  | eq10 =>
    exact ⟨by unfold chain; exact .seq hasType_CZ_top_white .CH,
           by unfold chain; exact .seq .CH hasType_CZ_top_white⟩
  | eq11 =>
    refine ⟨?_, ?_⟩ <;> unfold chain
    · exact .seq (.par .H .id1) (.seq .CH (.seq (.par .Z .id1) (.seq (.par .H .id1) .CH)))
    · exact .seq .CH (.seq (.par .H .id1) (.seq .CH (.seq (.par .Z .id1) (.par .H .id1))))
  | eq12 =>
    exact ⟨by unfold chain; exact .seq (.par .id1 .CZ) (.par .CZ .id1),
           by unfold chain; exact .seq (.par .CZ .id1) (.par .id1 .CZ)⟩
  | eq13 =>
    exact ⟨by unfold chain; exact .seq (.par .id1 .CH) (.par .CZ .id1),
           by unfold chain; exact .seq (.par .CZ .id1) (.par .id1 .CH)⟩
  | eq14 =>
    exact ⟨by unfold chain; exact .seq hasType_CZ_02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH))),
           by unfold chain; exact .seq (.par .id1 .CZ) (.seq hasType_CH_02 (.seq (.par .id1 .CZ) hasType_CH_02))⟩
  | eq15 =>
    refine ⟨?_, .par .CZ .id1⟩
    unfold chain
    exact .seq hasType_CZ_02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.seq (.par .id1 .CH)
      (.seq hasType_CZ_02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH)))))))
  | eq16 =>
    exact ⟨by unfold chain; exact .seq (.par .id1 .CH) (.seq hasType_CZ_02 (.seq (.par .id1 .CH) hasType_CZ_W02)),
           by unfold chain; exact .seq hasType_CZ_W02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH)))⟩
  | eq17 =>
    exact ⟨by unfold chain; exact .seq (.par .id1 .CH) (.seq (.par .CH .id1) (.seq (.par .id1 .CH) hasType_CZ_W02)),
           by unfold chain; exact .seq hasType_CZ_W02 (.seq (.par .id1 .CH) (.seq (.par .CH .id1) (.par .id1 .CH)))⟩
  | eq18 =>
    exact ⟨by unfold chain; exact .seq (.par .id1 hasType_PP) (.par .CZ .id1),
           by unfold chain; exact .seq (.par .CH .id1) (.par .id1 hasType_PP)⟩
  | eq19 k _ =>
    exact ⟨by unfold chain; exact .seq (hasType_mcZ_anc k) (.par (hasType_idN k) .Z),
           by unfold chain; exact .seq (.par (hasType_idN k) .Z) (hasType_mcZ_anc k)⟩

/-! ### Exact Soundness Proofs for Equations (1)–(19) -/

/-- Exact matrix of `CZ_top_white`: flips sign of `|0, 1⟩` (index 1). -/
def matCZTopWhite : QMat 2 := Matrix.of fun i j =>
  if i = j then (if i.val = 1 then -1 else 1) else 0

lemma evalMat_CZ_top_white : evalMat CZ_top_white 2 = matCZTopWhite := by
  have hx : evalMat (.par X .id1) 2 = QMat.kron matX (1 : QMat 1) := by
    rw [evalMat_par hasType_X .id1, evalMat_X]; simp [evalMat, QMat.matId1]
  simp only [CZ_top_white, chain, List.foldl, evalMat_seq, hx]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.kron, Matrix.one_apply, matX,
      QMat.matCZ, matCZTopWhite]

/-- Exact matrix of `CH_top_white`: applies `H` on qubit 1 iff qubit 0 is `0`. -/
def matCHTopWhite : QMat 2 := Matrix.of fun i j =>
  if i.val < 2 ∧ j.val < 2 then
    (if i.val = 1 ∧ j.val = 1 then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2)
  else if i.val ≥ 2 ∧ j.val ≥ 2 then (if i = j then 1 else 0)
  else 0

lemma evalMat_CH_top_white : evalMat CH_top_white 2 = matCHTopWhite := by
  have hx : evalMat (.par X .id1) 2 = QMat.kron matX (1 : QMat 1) := by
    rw [evalMat_par hasType_X .id1, evalMat_X]; simp [evalMat, QMat.matId1]
  simp only [CH_top_white, chain, List.foldl, evalMat_seq, hx]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.kron, Matrix.one_apply, matX,
      QMat.matCH, matCHTopWhite, QSqrt2.invSqrt2]

/-- Exact matrix of `CH_02` on 3 qubits. -/
def matCH02 : QMat 3 := Matrix.of fun i j =>
  if i.val < 4 ∧ j.val < 4 then (if i = j then 1 else 0)
  else if i.val ≥ 4 ∧ j.val ≥ 4 ∧ (i.val / 2) % 2 = (j.val / 2) % 2 then
    (if i.val % 2 = 1 ∧ j.val % 2 = 1 then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2)
  else 0

lemma evalMat_CH_02 : evalMat CH_02 3 = matCH02 := by
  simp only [CH_02, chain, List.foldl, evalMat_seq, evalMat_id1_swap]
  have hch : evalMat (.par .CH .id1) 3 = QMat.kron QMat.matCH (1 : QMat 1) := by
    simpa [evalMat, QMat.matId1] using evalMat_par .CH .id1
  rw [hch]
  apply Matrix.ext; intro i j
  rw [QMat.perm_invol_mul_apply (n := 3) swap12Fin swap12Fin_invol,
      QMat.mul_perm_apply (n := 3) _ swap12Fin]
  fin_cases i <;> fin_cases j <;>
    simp [QMat.kron, Matrix.one_apply, QMat.matCH, swap12Fin, matCH02, QSqrt2.invSqrt2]

/-- Exact diagonal of `CZ_W02` on 3 qubits (flips sign of `|0, b, 1⟩`, i.e., `i ∈ {1, 3}`). -/
def czW02Diag (i : Fin (2 ^ 3)) : QSqrt2 := if i.val = 1 ∨ i.val = 3 then -1 else 1

def matCZW02 : QMat 3 := Matrix.of fun i j => if i = j then czW02Diag i else 0

lemma evalMat_CZ_W02 : evalMat CZ_W02 3 = matCZW02 := by
  simp only [CZ_W02, chain, List.foldl, evalMat_seq, evalMat_id1_swap]
  have h2 : evalMat (.par CZ_top_white .id1) 3 = QMat.kron matCZTopWhite (1 : QMat 1) := by
    rw [evalMat_par hasType_CZ_top_white .id1, evalMat_CZ_top_white]
    simp [evalMat, QMat.matId1]
  rw [h2]
  apply Matrix.ext; intro i j
  rw [QMat.perm_invol_mul_apply (n := 3) swap12Fin swap12Fin_invol,
      QMat.mul_perm_apply (n := 3) _ swap12Fin]
  fin_cases i <;> fin_cases j <;>
    simp [QMat.kron, Matrix.one_apply, matCZTopWhite, swap12Fin, matCZW02, czW02Diag]

/-- Exact matrix of `PP = P ⊗ P` (page 3). -/
def matPP : QMat 2 :=
  let a : QSqrt2 := ⟨1 / 2, 1 / 4⟩   -- (√2 + 1) / (2√2) = 1/2 + (1/4)√2
  let b : QSqrt2 := ⟨0, 1 / 4⟩       -- 1 / (2√2) = (1/4)√2
  let c : QSqrt2 := ⟨1 / 2, -1 / 4⟩  -- (√2 - 1) / (2√2) = 1/2 - (1/4)√2
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a | 0, 1 => b | 0, 2 => b | 0, 3 => c
    | 1, 0 => b | 1, 1 => -a | 1, 2 => c | 1, 3 => -b
    | 2, 0 => b | 2, 1 => c | 2, 2 => -a | 2, 3 => -b
    | 3, 0 => c | 3, 1 => -b | 3, 2 => -b | 3, 3 => a
    | _, _ => 0

lemma FunRepresents.kron {n1 n2 : ℕ} {A B : FunMat} {M1 : QMat n1} {M2 : QMat n2}
    (hA : FunRepresents A M1) (hB : FunRepresents B M2) :
    FunRepresents (kronF (2 ^ n2) A B) (QMat.kron M1 M2) := by
  intro i j
  have hi : i.val < 2 ^ n1 * 2 ^ n2 := by rw [← Nat.pow_add]; exact i.isLt
  have hj : j.val < 2 ^ n1 * 2 ^ n2 := by rw [← Nat.pow_add]; exact j.isLt
  rw [kronF, Dyadic2.toQSqrt2_mul, QMat.kron, Matrix.of_apply]
  have hi1 : i.val / 2 ^ n2 < 2 ^ n1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hj1 : j.val / 2 ^ n2 < 2 ^ n1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  have hi2 : i.val % 2 ^ n2 < 2 ^ n2 := Nat.mod_lt _ (Nat.two_pow_pos n2)
  have hj2 : j.val % 2 ^ n2 < 2 ^ n2 := Nat.mod_lt _ (Nat.two_pow_pos n2)
  rw [hA ⟨i.val / 2 ^ n2, hi1⟩ ⟨j.val / 2 ^ n2, hj1⟩,
      hB ⟨i.val % 2 ^ n2, hi2⟩ ⟨j.val % 2 ^ n2, hj2⟩]

lemma FunRepresents.ofArity {m n : ℕ} (h : m = n) {F : FunMat} {M : QMat m}
    (hF : FunRepresents F M) : FunRepresents F (QMat.ofArity m n M) := by
  subst h; simpa [QMat.ofArity] using hF

def matHF (i j : ℕ) : Dyadic2 :=
  if i == 1 && j == 1 then Dyadic2.negInvSqrt2 else Dyadic2.invSqrt2

def matZF (i j : ℕ) : Dyadic2 :=
  if i == 0 && j == 0 then Dyadic2.one else if i == 1 && j == 1 then Dyadic2.negOne else Dyadic2.zero

def matSwapF (i j : ℕ) : Dyadic2 :=
  if (i == 0 && j == 0) || (i == 1 && j == 2) || (i == 2 && j == 1) || (i == 3 && j == 3)
  then Dyadic2.one else Dyadic2.zero

def matCZF (i j : ℕ) : Dyadic2 :=
  if i == j then (if i == 3 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero

def matCHF (i j : ℕ) : Dyadic2 :=
  match i, j with
  | 0, 0 => Dyadic2.one | 1, 1 => Dyadic2.one
  | 2, 2 => Dyadic2.invSqrt2 | 2, 3 => Dyadic2.invSqrt2
  | 3, 2 => Dyadic2.invSqrt2 | 3, 3 => Dyadic2.negInvSqrt2
  | _, _ => Dyadic2.zero

def matPPF (i j : ℕ) : Dyadic2 :=
  let a : Dyadic2 := ⟨2, 1, 2⟩
  let b : Dyadic2 := ⟨0, 1, 2⟩
  let c : Dyadic2 := ⟨2, -1, 2⟩
  match i, j with
  | 0, 0 => a | 0, 1 => b | 0, 2 => b | 0, 3 => c
  | 1, 0 => b | 1, 1 => a.neg | 1, 2 => c | 1, 3 => b.neg
  | 2, 0 => b | 2, 1 => c | 2, 2 => a.neg | 2, 3 => b.neg
  | 3, 0 => c | 3, 1 => b.neg | 3, 2 => b.neg | 3, 3 => a
  | _, _ => Dyadic2.zero

lemma rep_matH : FunRepresents matHF QMat.matH := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matHF, QMat.matH]

lemma rep_matZ : FunRepresents matZF QMat.matZ := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matZF, QMat.matZ]

lemma rep_matSwap : FunRepresents matSwapF QMat.matSwap := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matSwapF, QMat.matSwap]

lemma rep_matCZ : FunRepresents matCZF QMat.matCZ := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matCZF, QMat.matCZ]

lemma rep_matCH : FunRepresents matCHF QMat.matCH := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matCHF, QMat.matCH]

lemma rep_matPP : FunRepresents matPPF matPP := by
  intro i j
  fin_cases i <;> fin_cases j <;> (ext <;> norm_num [matPPF, matPP, Dyadic2.toQSqrt2, Dyadic2.neg])

def matPPM1F (i j : ℕ) : Dyadic2 :=
  match i, j with
  | 0, 0 => ⟨0, 1, 1⟩  | 0, 2 => ⟨1, 0, 1⟩  | 0, 3 => ⟨1, 0, 1⟩
  | 1, 1 => ⟨0, -1, 1⟩ | 1, 2 => ⟨-1, 0, 1⟩ | 1, 3 => ⟨1, 0, 1⟩
  | 2, 0 => ⟨0, 1, 1⟩  | 2, 2 => ⟨-1, 0, 1⟩ | 2, 3 => ⟨-1, 0, 1⟩
  | 3, 1 => ⟨0, -1, 1⟩ | 3, 2 => ⟨1, 0, 1⟩  | 3, 3 => ⟨-1, 0, 1⟩
  | _, _ => Dyadic2.zero

def matPPM2F (i j : ℕ) : Dyadic2 :=
  match i, j with
  | 0, 0 => ⟨2, 1, 2⟩  | 0, 1 => ⟨0, -1, 2⟩ | 0, 2 => ⟨0, 1, 2⟩  | 0, 3 => ⟨-2, 1, 2⟩
  | 1, 0 => ⟨0, -1, 2⟩ | 1, 1 => ⟨2, -1, 2⟩ | 1, 2 => ⟨2, 1, 2⟩  | 1, 3 => ⟨0, -1, 2⟩
  | 2, 0 => ⟨2, -1, 2⟩ | 2, 1 => ⟨0, 1, 2⟩  | 2, 2 => ⟨0, 1, 2⟩  | 2, 3 => ⟨2, 1, 2⟩
  | 3, 0 => ⟨0, 1, 2⟩  | 3, 1 => ⟨2, 1, 2⟩  | 3, 2 => ⟨-2, 1, 2⟩ | 3, 3 => ⟨0, -1, 2⟩
  | _, _ => Dyadic2.zero

lemma evalMat_PP : evalMat PP 2 = matPP := by
  have hhz : evalMat (.par .H .Z) 2 = QMat.kron QMat.matH QMat.matZ := by
    simpa [evalMat] using evalMat_par .H .Z
  let M1 : QMat 2 := QMat.kron QMat.matH QMat.matZ * QMat.matCH
  have hM1Rep : FunRepresents matPPM1F M1 :=
    FunRepresents.of_funBeq ((FunRepresents.kron rep_matH rep_matZ).mul rep_matCH) (by decide)
  have hM2Rep : FunRepresents matPPM2F (M1 * M1) :=
    FunRepresents.of_funBeq (hM1Rep.mul hM1Rep) (by decide)
  have hM3 : (M1 * M1) * M1 = QMat.matSwap * matPP :=
    FunRepresents.eq_of_funBeq (hM2Rep.mul hM1Rep) (rep_matSwap.mul rep_matPP) (by decide)
  simp only [PP, chain, List.foldl, evalMat_seq]
  rw [hhz]
  simp only [evalMat, QMat.ofArity_self]
  calc
    QMat.matSwap * (QMat.kron QMat.matH QMat.matZ *
      (QMat.matCH * (QMat.kron QMat.matH QMat.matZ *
        (QMat.matCH * (QMat.kron QMat.matH QMat.matZ * QMat.matCH)))))
      = QMat.matSwap * ((M1 * M1) * M1) := by simp only [M1, Matrix.mul_assoc]
    _ = QMat.matSwap * (QMat.matSwap * matPP) := by rw [hM3]
    _ = (QMat.matSwap * QMat.matSwap) * matPP := by rw [Matrix.mul_assoc]
    _ = matPP := by rw [QMat.matSwap_mul_self, Matrix.one_mul]

/-- Exact 1-qubit step `Z * H` and its powers (used for Eq (3) and Lemma 7.1!). -/
def matZH : QMat 1 := QMat.matZ * QMat.matH

lemma matZH_pow_two : matZH * matZH = Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 0 then -1 else 0 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [matZH, Matrix.mul_apply, Fin.sum_univ_two, QMat.matZ, QMat.matH, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

lemma matZH_pow_four : (matZH * matZH) * (matZH * matZH) = -(1 : QMat 1) := by
  rw [matZH_pow_two]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma matZH_pow_eight :
    matZH * (matZH * (matZH * (matZH * (matZH * (matZH * (matZH * (matZH * 1))))))) = 1 := by
  have h4 := matZH_pow_four
  calc
    matZH * (matZH * (matZH * (matZH * (matZH * (matZH * (matZH * (matZH * 1)))))))
      = ((matZH * matZH) * (matZH * matZH)) * ((matZH * matZH) * (matZH * matZH)) := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (-(1 : QMat 1)) * (-(1 : QMat 1)) := by rw [h4]
    _ = 1 := by simp

lemma sound_eq1 : evalMat (chain 1 [.H, .H]) 1 = evalMat .id1 1 := by
  simp only [chain, List.foldl, evalMat_seq, evalMat, QMat.ofArity_self, QMat.matId1]
  exact QMat.matH_mul_self

lemma sound_eq2 : evalMat (chain 1 [.Z, .Z]) 1 = evalMat .id1 1 := by
  simp only [chain, List.foldl, evalMat_seq, evalMat, QMat.ofArity_self, QMat.matId1]
  exact QMat.matZ_mul_self

lemma sound_eq3 : evalMat (power 1 (chain 1 [.H, .Z]) 8) 1 = evalMat .id1 1 := by
  simp only [power, chain, List.foldl, evalMat_seq, evalMat_idN]
  simp only [evalMat, QMat.ofArity_self, QMat.matId1]
  exact matZH_pow_eight

lemma sound_eq4 : evalMat (chain 2 [.CZ, .CZ]) 2 = evalMat (idN 2) 2 := by
  simp only [chain, List.foldl, evalMat_seq, evalMat, evalMat_idN, QMat.ofArity_self]
  exact QMat.matCZ_mul_self

lemma sound_eq5 : evalMat (chain 2 [.CH, .CH]) 2 = evalMat (idN 2) 2 := by
  simp only [chain, List.foldl, evalMat_seq, evalMat, evalMat_idN, QMat.ofArity_self]
  exact QMat.matCH_mul_self

lemma sound_eq6 : evalMat (chain 2 [.CZ, CZ_top_white]) 2 = evalMat (.par .id1 .Z) 2 := by
  simp only [chain, List.foldl, evalMat_seq, evalMat_CZ_top_white]
  rw [evalMat_par .id1 .Z]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, QMat.kron, Matrix.one_apply, QMat.matId1,
      QMat.matZ, QMat.matCZ, matCZTopWhite]

lemma sound_eq7 : evalMat (chain 2 [.CH, CH_top_white]) 2 = evalMat (.par .id1 .H) 2 := by
  simp only [chain, List.foldl, evalMat_seq, evalMat_CH_top_white]
  rw [evalMat_par .id1 .H]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.kron, Matrix.one_apply, QMat.matId1,
      QMat.matH, QMat.matCH, matCHTopWhite, QSqrt2.invSqrt2]

def matHH_CZF (i j : ℕ) : Dyadic2 :=
  let a : Dyadic2 := ⟨1, 0, 1⟩
  let na : Dyadic2 := ⟨-1, 0, 1⟩
  match i, j with
  | 0, 0 => a | 0, 1 => a  | 0, 2 => a  | 0, 3 => na
  | 1, 0 => a | 1, 1 => na | 1, 2 => a  | 1, 3 => a
  | 2, 0 => a | 2, 1 => a  | 2, 2 => na | 2, 3 => a
  | 3, 0 => a | 3, 1 => na | 3, 2 => na | 3, 3 => na
  | _, _ => Dyadic2.zero

lemma sound_eq8 :
    evalMat .swap 2 =
    evalMat (chain 2 [.CZ, .par .H .H, .CZ, .par .H .H, .CZ, .par .H .H]) 2 := by
  have hhh : evalMat (.par .H .H) 2 = QMat.kron QMat.matH QMat.matH := by
    simpa [evalMat] using evalMat_par .H .H
  simp only [chain, List.foldl, evalMat_seq]
  rw [hhh]
  simp only [evalMat, QMat.ofArity_self]
  let A : QMat 2 := QMat.kron QMat.matH QMat.matH * QMat.matCZ
  have hARep : FunRepresents matHH_CZF A :=
    FunRepresents.of_funBeq ((FunRepresents.kron rep_matH rep_matH).mul rep_matCZ) (by decide)
  have hA3 : QMat.matSwap = (A * A) * A :=
    FunRepresents.eq_of_funBeq rep_matSwap ((hARep.mul hARep).mul hARep) (by decide)
  simpa only [A, Matrix.mul_assoc] using hA3

lemma sound_eq9 :
    evalMat (chain 2 [.CZ, .swap]) 2 = evalMat (chain 2 [.swap, .CZ]) 2 := by
  simp only [chain, List.foldl, evalMat_seq]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.matSwap, QMat.matCZ]

lemma sound_eq10 :
    evalMat (chain 2 [.CH, CZ_top_white]) 2 = evalMat (chain 2 [CZ_top_white, .CH]) 2 := by
  simp only [chain, List.foldl, evalMat_seq, evalMat_CZ_top_white]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, matCZTopWhite, QMat.matCH, QSqrt2.invSqrt2]

def matH1_CHF (i j : ℕ) : Dyadic2 :=
  match i, j with
  | 0, 0 => ⟨0, 1, 1⟩ | 0, 2 => ⟨1, 0, 1⟩  | 0, 3 => ⟨1, 0, 1⟩
  | 1, 1 => ⟨0, 1, 1⟩ | 1, 2 => ⟨1, 0, 1⟩  | 1, 3 => ⟨-1, 0, 1⟩
  | 2, 0 => ⟨0, 1, 1⟩ | 2, 2 => ⟨-1, 0, 1⟩ | 2, 3 => ⟨-1, 0, 1⟩
  | 3, 1 => ⟨0, 1, 1⟩ | 3, 2 => ⟨-1, 0, 1⟩ | 3, 3 => ⟨1, 0, 1⟩
  | _, _ => Dyadic2.zero

def matZH1F (i j : ℕ) : Dyadic2 :=
  kronF 2 (fun r c => if r == 1 && c == 0 then Dyadic2.negInvSqrt2 else Dyadic2.invSqrt2) idF i j

lemma sound_eq11 :
    evalMat (chain 2 [.CH, .par .H .id1, .par .Z .id1, .CH, .par .H .id1]) 2 =
    evalMat (chain 2 [.par .H .id1, .par .Z .id1, .CH, .par .H .id1, .CH]) 2 := by
  have hh : evalMat (.par .H .id1) 2 = QMat.kron QMat.matH (1 : QMat 1) := by
    simpa [evalMat, QMat.matId1] using evalMat_par .H .id1
  have hz : evalMat (.par .Z .id1) 2 = QMat.kron QMat.matZ (1 : QMat 1) := by
    simpa [evalMat, QMat.matId1] using evalMat_par .Z .id1
  simp only [chain, List.foldl, evalMat_seq]
  rw [hh, hz]
  simp only [evalMat, QMat.ofArity_self]
  have hhRep : FunRepresents (kronF 2 matHF idF) (QMat.kron QMat.matH (1 : QMat 1)) :=
    FunRepresents.kron rep_matH (FunRepresents.one 2)
  have hzRep : FunRepresents (kronF 2 matZF idF) (QMat.kron QMat.matZ (1 : QMat 1)) :=
    FunRepresents.kron rep_matZ (FunRepresents.one 2)
  let A : QMat 2 := QMat.kron QMat.matH (1 : QMat 1) * QMat.matCH
  let B : QMat 2 := QMat.kron QMat.matZ (1 : QMat 1) * QMat.kron QMat.matH (1 : QMat 1)
  have hARep : FunRepresents matH1_CHF A :=
    FunRepresents.of_funBeq (hhRep.mul rep_matCH) (by decide)
  have hBRep : FunRepresents matZH1F B :=
    FunRepresents.of_funBeq (hzRep.mul hhRep) (by decide)
  have hEq : A * (B * QMat.matCH) = QMat.matCH * (A * B) :=
    FunRepresents.eq_of_funBeq (hARep.mul (hBRep.mul rep_matCH)) (rep_matCH.mul (hARep.mul hBRep)) (by decide)
  simpa only [A, B, Matrix.mul_assoc] using hEq

lemma sound_eq12 :
    evalMat (chain 3 [.par .CZ .id1, .par .id1 .CZ]) 3 =
    evalMat (chain 3 [.par .id1 .CZ, .par .CZ .id1]) 3 := by
  have h1 : evalMat (.par .CZ .id1) 3 =
      Matrix.of (fun i j : Fin (2 ^ 3) => if i = j then (if i.val = 6 ∨ i.val = 7 then (-1 : QSqrt2) else 1) else 0) := by
    rw [evalMat_par .CZ .id1]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [evalMat, QMat.kron, Matrix.one_apply, QMat.matCZ, QMat.matId1]
  have h2 : evalMat (.par .id1 .CZ) 3 =
      Matrix.of (fun i j : Fin (2 ^ 3) => if i = j then (if i.val = 3 ∨ i.val = 7 then (-1 : QSqrt2) else 1) else 0) := by
    rw [evalMat_par_eq .id1 .CZ rfl]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [evalMat, QMat.ofArity, QMat.kron, Matrix.one_apply, QMat.matCZ, QMat.matId1]
  simp only [chain, List.foldl, evalMat_seq, h1, h2]
  apply Matrix.ext; intro i j
  rw [QMat.diag_mul_apply, QMat.diag_mul_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma sound_eq13 :
    evalMat (chain 3 [.par .CZ .id1, .par .id1 .CH]) 3 =
    evalMat (chain 3 [.par .id1 .CH, .par .CZ .id1]) 3 := by
  have h1 : evalMat (.par .CZ .id1) 3 =
      Matrix.of (fun i j : Fin (2 ^ 3) => if i = j then (if i.val = 6 ∨ i.val = 7 then (-1 : QSqrt2) else 1) else 0) := by
    rw [evalMat_par .CZ .id1]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [evalMat, QMat.kron, Matrix.one_apply, QMat.matCZ, QMat.matId1]
  simp only [chain, List.foldl, evalMat_seq, h1, evalMat_id1_CH]
  apply Matrix.ext; intro i j
  rw [QMat.mul_diag_apply, QMat.diag_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [matId1CH, QMat.matCH]

lemma sound_eq14 :
    evalMat (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02]) 3 =
    evalMat (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ]) 3 := by
  change evalMat mcZX2 3 = evalMat (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ]) 3
  rw [evalMat_mcZX2]
  have hcz : evalMat (.par .id1 .CZ) 3 =
      Matrix.of (fun i j : Fin (2 ^ 3) => if i = j then (if i.val = 3 ∨ i.val = 7 then (-1 : QSqrt2) else 1) else 0) := by
    rw [evalMat_par_eq .id1 .CZ rfl]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [evalMat, QMat.ofArity, QMat.kron, Matrix.one_apply, QMat.matCZ, QMat.matId1]
  simp only [chain, List.foldl, evalMat_seq, evalMat_CH_02, hcz]
  set D : QMat 3 := Matrix.of (fun i j : Fin (2 ^ 3) => if i = j then (if i.val = 3 ∨ i.val = 7 then (-1 : QSqrt2) else 1) else 0)
  have hassoc : D * (matCH02 * (D * matCH02)) = (D * matCH02) * (D * matCH02) := by
    simp [Matrix.mul_assoc]
  rw [hassoc]
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply]
  simp_rw [D, QMat.diag_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_eight, matCH02, matMcZX2, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

lemma sound_eq15 :
    evalMat (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                      .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02]) 3 =
    evalMat (.par .CZ .id1) 3 := by
  have hL : evalMat (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                              .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02]) 3 =
            evalMat mcZX2 3 * evalMat mcZX2 3 := by
    simp only [mcZX2, chain, List.foldl, evalMat_seq, Matrix.mul_assoc]
  rw [hL, evalMat_mcZX2, evalMat_par .CZ .id1]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_eight, matMcZX2, QMat.kron, Matrix.one_apply,
      QMat.matCZ, QMat.matId1]

lemma sound_eq16 :
    evalMat (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH]) 3 =
    evalMat (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02]) 3 := by
  simp only [chain, List.foldl, evalMat_seq, evalMat_CZ_W02, evalMat_CZ_02, evalMat_id1_CH]
  have hL : matId1CH * (matCZ02 * (matId1CH * matCZW02)) =
            (matId1CH * (matCZ02 * matId1CH)) * matCZW02 := by simp [Matrix.mul_assoc]
  have hR : matCZW02 * (matId1CH * (matCZ02 * matId1CH)) =
            matCZW02 * (matId1CH * (matCZ02 * matId1CH)) := rfl
  rw [hL]
  apply Matrix.ext; intro i j
  simp only [matCZW02, QMat.mul_diag_apply, QMat.diag_mul_apply]
  rw [Matrix.mul_apply]
  simp_rw [matCZ02, QMat.diag_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_eight, cz02Diag, czW02Diag, matId1CH, QMat.matCH, QSqrt2.invSqrt2]

/-- Fast O(1) left-multiplication by `CH ⊗ id1` on 3 qubits (at most 2 nonzero entries per row!). -/
lemma matCH_kron_one_mul_apply (A : QMat 3) (i j : Fin (2 ^ 3)) :
    (QMat.kron QMat.matCH (1 : QMat 1) * A) i j =
    if h4 : i.val < 4 then A i j
    else if h6 : i.val < 6 then
      QSqrt2.invSqrt2 * (A i j + A ⟨i.val + 2, by have := i.isLt; omega⟩ j)
    else
      QSqrt2.invSqrt2 * (A ⟨i.val - 2, by have := i.isLt; omega⟩ j - A i j) := by
  have hi8 : i.val < 8 := i.isLt
  rw [Matrix.mul_apply]
  have hEntry : ∀ m : Fin (2 ^ 3), QMat.kron QMat.matCH (1 : QMat 1) i m =
      if i.val < 4 then (if m = i then 1 else 0)
      else if i.val < 6 then
        (if m = i then QSqrt2.invSqrt2 else 0) +
        (if m.val = i.val + 2 then QSqrt2.invSqrt2 else 0)
      else
        (if m.val = i.val - 2 then QSqrt2.invSqrt2 else 0) +
        (if m = i then -QSqrt2.invSqrt2 else 0) := by
    intro m
    fin_cases i <;> fin_cases m <;>
      simp [QMat.kron, QMat.matCH, Matrix.one_apply]
  simp_rw [hEntry]
  by_cases hi4 : i.val < 4
  · simp only [hi4, ↓reduceDIte, ↓reduceIte, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp
  · by_cases hi6 : i.val < 6
    · simp only [hi4, hi6, ↓reduceDIte, ↓reduceIte, add_mul, ite_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      let i2 : Fin (2 ^ 3) := ⟨i.val + 2, by omega⟩
      have heq2 : ∀ m : Fin (2 ^ 3), (m.val = i.val + 2) ↔ (m = i2) :=
        fun m => by simp [i2, Fin.ext_iff]
      simp_rw [heq2]
      rw [Finset.sum_ite_eq']
      simp [i2, mul_add]
    · simp only [hi4, hi6, ↓reduceDIte, ↓reduceIte, add_mul, ite_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      let i2 : Fin (2 ^ 3) := ⟨i.val - 2, by omega⟩
      have heq2 : ∀ m : Fin (2 ^ 3), (m.val = i.val - 2) ↔ (m = i2) :=
        fun m => by simp [i2, Fin.ext_iff]
      simp_rw [heq2]
      rw [Finset.sum_ite_eq']
      simp [i2]; ring

lemma sound_eq17 :
    evalMat (chain 3 [CZ_W02, .par .id1 .CH, .par .CH .id1, .par .id1 .CH]) 3 =
    evalMat (chain 3 [.par .id1 .CH, .par .CH .id1, .par .id1 .CH, CZ_W02]) 3 := by
  have hch0 : evalMat (.par .CH .id1) 3 = QMat.kron QMat.matCH (1 : QMat 1) := by
    simpa [evalMat, QMat.matId1] using evalMat_par .CH .id1
  simp only [chain, List.foldl, evalMat_seq, evalMat_CZ_W02, evalMat_id1_CH, hch0]
  have hL : matId1CH * (QMat.kron QMat.matCH (1 : QMat 1) * (matId1CH * matCZW02)) =
            (matId1CH * (QMat.kron QMat.matCH (1 : QMat 1) * matId1CH)) * matCZW02 := by
    simp [Matrix.mul_assoc]
  rw [hL]
  let M : QMat 3 := QMat.kron QMat.matCH (1 : QMat 1) * matId1CH
  have hsq : matId1CH * matId1CH = 1 := by
    rw [← evalMat_id1_CH, evalMat_par_eq .id1 .CH rfl]
    simp only [evalMat, QMat.ofArity_self, QMat.matId1]
    rw [← QMat.kron_mul, mul_one, QMat.matCH_mul_self, QMat.kron_one_one]
  have hM_zero : ∀ i j : Fin (2 ^ 3), (i.val = 1 ∨ i.val = 3) ≠ (j.val = 1 ∨ j.val = 3) →
      (matId1CH * M) i j = 0 := by
    have htop : ∀ i : Fin (2 ^ 3), i.val < 4 →
        (matId1CH * M) i = fun j => if i = j then 1 else 0 := by
      intro i hi
      funext j
      rw [Matrix.mul_apply]
      have hterm : ∀ m : Fin (2 ^ 3), matId1CH i m * M m j = matId1CH i m * matId1CH m j := by
        intro m
        by_cases hm : m.val < 4
        · dsimp only [M]; rw [matCH_kron_one_mul_apply]; simp [hm]
        · have h0 : matId1CH i m = 0 := by
            simp only [matId1CH, Matrix.of_apply]
            have hne : i.val / 4 ≠ m.val / 4 := by omega
            simp [hne]
          simp [h0]
      simp_rw [hterm]
      change (matId1CH * matId1CH) i j = if i = j then 1 else 0
      rw [hsq, Matrix.one_apply]
    have hbot : ∀ j : Fin (2 ^ 3), j.val < 4 →
        ∀ i : Fin (2 ^ 3), i.val ≥ 4 → (matId1CH * M) i j = 0 := by
      intro j hj i hi
      have hcol : ∀ m : Fin (2 ^ 3), m.val ≥ 4 → matId1CH m j = 0 := by
        intro m hm
        simp only [matId1CH, Matrix.of_apply]
        have hne : m.val / 4 ≠ j.val / 4 := by omega
        simp [hne]
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro m _
      by_cases hm : m.val < 4
      · have h0 : matId1CH i m = 0 := by
          simp only [matId1CH, Matrix.of_apply]
          have hne : i.val / 4 ≠ m.val / 4 := by omega
          simp [hne]
        simp [h0]
      · dsimp only [M]
        rw [matCH_kron_one_mul_apply]
        simp only [hm, ↓reduceDIte]
        split_ifs with hm6
        · rw [hcol m (by omega), hcol ⟨m.val + 2, by have := m.isLt; omega⟩ (show m.val + 2 ≥ 4 by omega)]; simp
        · rw [hcol ⟨m.val - 2, by have := m.isLt; omega⟩ (show m.val - 2 ≥ 4 by omega), hcol m (by omega)]; simp
    intro i j hne
    by_cases hi : i.val < 4
    · have h := congrFun (htop i hi) j
      have hij : i ≠ j := by intro heq; subst heq; exact hne rfl
      simpa [hij] using h
    · by_cases hj : j.val < 4
      · exact hbot j hj i (by omega)
      · exfalso
        have h1 : ¬ (i.val = 1 ∨ i.val = 3) := by omega
        have h2 : ¬ (j.val = 1 ∨ j.val = 3) := by omega
        exact hne (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
  apply Matrix.ext; intro i j
  simp only [matCZW02, QMat.mul_diag_apply, QMat.diag_mul_apply]
  by_cases h : (i.val = 1 ∨ i.val = 3) = (j.val = 1 ∨ j.val = 3)
  · have hd : czW02Diag i = czW02Diag j := by simp [czW02Diag, h]
    rw [hd, mul_comm]
  · have h0 := hM_zero i j h
    change (matId1CH * M) i j * czW02Diag j = czW02Diag i * (matId1CH * M) i j
    rw [h0, zero_mul, mul_zero]

lemma sound_eq18 :
    evalMat (chain 3 [.par .CZ .id1, .par .id1 PP]) 3 =
    evalMat (chain 3 [.par .id1 PP, .par .CH .id1]) 3 := by
  have hcz : evalMat (.par .CZ .id1) 3 = QMat.kron QMat.matCZ (1 : QMat 1) := by
    simpa [evalMat, QMat.matId1] using evalMat_par .CZ .id1
  have hch : evalMat (.par .CH .id1) 3 = QMat.kron QMat.matCH (1 : QMat 1) := by
    simpa [evalMat, QMat.matId1] using evalMat_par .CH .id1
  have hpp : evalMat (.par .id1 PP) 3 = QMat.ofArity (1 + 2) 3 (QMat.kron (1 : QMat 1) matPP) := by
    rw [evalMat_par_eq .id1 hasType_PP rfl, evalMat_PP]
    simp [evalMat, QMat.matId1]
  simp only [chain, List.foldl, evalMat_seq, hcz, hch, hpp]
  have hczRep : FunRepresents (kronF 2 matCZF idF) (QMat.kron QMat.matCZ (1 : QMat 1)) :=
    FunRepresents.kron rep_matCZ (FunRepresents.one 2)
  have hchRep : FunRepresents (kronF 2 matCHF idF) (QMat.kron QMat.matCH (1 : QMat 1)) :=
    FunRepresents.kron rep_matCH (FunRepresents.one 2)
  have hppRep : FunRepresents (kronF 4 idF matPPF)
      (QMat.ofArity (1 + 2) 3 (QMat.kron (1 : QMat 1) matPP)) :=
    FunRepresents.ofArity rfl (FunRepresents.kron (FunRepresents.one 2) rep_matPP)
  exact FunRepresents.eq_of_funBeq (hppRep.mul hczRep) (hchRep.mul hppRep) (by decide)

/-- Soundness of Equation schema (19) for ALL `k : ℕ` (both diagonal matrices commute!). -/
lemma sound_eq19 (k : ℕ) :
    evalMat (chain (k + 1) [.par (idN k) .Z, mcZ_anc k]) (k + 1) =
    evalMat (chain (k + 1) [mcZ_anc k, .par (idN k) .Z]) (k + 1) := by
  simp only [chain, List.foldl, evalMat_seq, evalMat_mcZ_anc k]
  rw [evalMat_par (hasType_idN k) .Z, evalMat_idN]
  simp only [evalMat, QMat.ofArity_self]
  have hdiagZ : ∀ i j : Fin (2 ^ (k + 1)),
      QMat.kron (1 : QMat k) QMat.matZ i j =
      if i = j then (if i.val % 2 = 0 then 1 else -1) else 0 := by
    intro i j
    simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply, QMat.matZ, Fin.ext_iff, pow_one]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hnot : ¬ (i.val / 2 = j.val / 2 ∧ i.val % 2 = j.val % 2) := by omega
      by_cases h1 : i.val / 2 = j.val / 2
      · have h2 : i.val % 2 ≠ j.val % 2 := fun h2 => hnot ⟨h1, h2⟩
        simp [hne, h2]
      · simp [hne, h1]
  have hdiagM : ∀ i j : Fin (2 ^ (k + 1)),
      matMcZAnc k i j = if i = j then (if i.val / 2 = 2 ^ k - 1 then -1 else 1) else 0 :=
    fun _ _ => rfl
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [hdiagM, hdiagZ, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; split_ifs <;> ring
  · simp [hij]

/-- **Proposition 3.1 (Soundness)** (exact `ℚ(√2)` matrix form):
Every equation derivable in `QC` preserves the exact unitary matrix semantics `evalMat`. -/
theorem QCEqv.sound {n : ℕ} {c1 c2 : Circ} (h : QCEqv n c1 c2) :
    evalMat c1 n = evalMat c2 n := by
  induction h with
  | prop hp => exact hp.evalMat_eq
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_cong _ _ ih1 ih2 => simp [evalMat_seq, ih1, ih2]
  | par_cong h1 h2 ih1 ih2 =>
    rw [evalMat_par h1.hasType_both.1 h2.hasType_both.1,
        evalMat_par h1.hasType_both.2 h2.hasType_both.2, ih1, ih2]
  | eq1 => exact sound_eq1
  | eq2 => exact sound_eq2
  | eq3 => exact sound_eq3
  | eq4 => exact sound_eq4
  | eq5 => exact sound_eq5
  | eq6 => exact sound_eq6
  | eq7 => exact sound_eq7
  | eq8 => exact sound_eq8
  | eq9 => exact sound_eq9
  | eq10 => exact sound_eq10
  | eq11 => exact sound_eq11
  | eq12 => exact sound_eq12
  | eq13 => exact sound_eq13
  | eq14 => exact sound_eq14
  | eq15 => exact sound_eq15
  | eq16 => exact sound_eq16
  | eq17 => exact sound_eq17
  | eq18 => exact sound_eq18
  | eq19 k _ => exact sound_eq19 k

/-- **Proposition 3.1 (Soundness)** (complex `ℂ^{2^n} → ℂ^{2^n}` form). -/
theorem QCEqv.sound_complex {n : ℕ} {c1 c2 : Circ} (h : QCEqv n c1 c2) :
    evalComplex c1 n = evalComplex c2 n :=
  evalComplex_eq_iff.mpr h.sound

end Circ

end RealCliffordCH

end
