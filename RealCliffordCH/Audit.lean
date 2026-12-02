module

public import RealCliffordCH.Algebraic.QSqrt2
public import RealCliffordCH.Algebraic.GrayCode
public import RealCliffordCH.Algebraic.TwoLevel
public import RealCliffordCH.Algebraic.ReidemeisterSchreier
public import RealCliffordCH.Algebraic.EquationalG
public import RealCliffordCH.Algebraic.AppendixA2
public import RealCliffordCH.Algebraic.EquationalP
public import RealCliffordCH.Algebraic.AppendixE1
public import RealCliffordCH.Algebraic.AppendixA4
public import RealCliffordCH.Algebraic.AppendixA4Complete
public import RealCliffordCH.Circuits.Syntax
public import RealCliffordCH.Circuits.Semantics
public import RealCliffordCH.Circuits.Shortcuts
public import RealCliffordCH.Circuits.EquationalTheory
public import RealCliffordCH.Circuits.AppendixB
public import RealCliffordCH.Circuits.AppendixD
public import RealCliffordCH.Circuits.WireRouting
public import RealCliffordCH.Circuits.AppendixD3
public import RealCliffordCH.Circuits.AppendixD4
public import RealCliffordCH.Circuits.AppendixDGeneral
public import RealCliffordCH.Circuits.AppendixDGeneral2
public import RealCliffordCH.Circuits.AppendixDGeneral3
public import RealCliffordCH.Circuits.AppendixDGeneral4
public import RealCliffordCH.Circuits.SeqCircuits
public import RealCliffordCH.Completeness.OneQubit
public import RealCliffordCH.Completeness.TwoQubit
public import RealCliffordCH.Completeness.AppendixC2
public import RealCliffordCH.Completeness.Encoding
public import RealCliffordCH.Completeness.Decoding
public import RealCliffordCH.Completeness.GeneralCompleteness
public import RealCliffordCH.Minimality.PlainPropReduction
public import RealCliffordCH.Minimality.CancellativeS7
public import RealCliffordCH.Minimality.SeparatingModels
public import RealCliffordCH.Minimality.SpinIndependence

@[expose] public section

/-!
# Kernel Axiom Audit & Executable Semantic Verification Tests

This module verifies that:
1. Every major theorem in `RealCliffordCH` depends ONLY on Lean's standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`) — with **zero `sorryAx`**,
   **zero `Lean.ofReduceBool` / `native_decide`**, and **zero custom axioms**.
2. Concrete Gray-code, binary, and encoding/decoding sanity checks pass kernel reduction.
3. **Exact 3-qubit semantic verification of Definition 8.2 (`En 3`)**: for ALL 12 placements
   of the elementary gates (`Z`, `H`, `CZ`, `CH`, `swap`) on 3 qubits, the Lean kernel proves
   `GenP.evalWordP (Circ.En 3 c) = conjGray 3 (Circ.evalMat c 3)` with `by decide`!
-/

namespace RealCliffordCH.Audit

/-! ### 1. Kernel-Checked Concrete Sanity Tests (`by decide`) -/

/-- Gray code `G_3` sequence matches `(000, 001, 011, 010, 110, 111, 101, 100)` (Def 8.1). -/
example : (List.finRange 8).map (fun x => (grayToBin 3 x).val) = [0, 1, 3, 2, 6, 7, 5, 4] := by
  decide

/-- Gray code `G_2` sequence matches `(00, 01, 11, 10)`. -/
example : (List.finRange 4).map (fun x => (grayToBin 2 x).val) = [0, 1, 3, 2] := by
  decide

/-- `grayDiffPos` on `n = 3` finds the exact single differing bit for every adjacent pair `a, a+1`. -/
example :
    [Circ.grayDiffPos 3 0 (by decide),
     Circ.grayDiffPos 3 1 (by decide),
     Circ.grayDiffPos 3 2 (by decide),
     Circ.grayDiffPos 3 3 (by decide),
     Circ.grayDiffPos 3 4 (by decide),
     Circ.grayDiffPos 3 5 (by decide),
     Circ.grayDiffPos 3 6 (by decide)] = [2, 1, 2, 0, 2, 1, 2] := by
  decide

/-- Concrete 1-qubit completeness witness: `H ∘ H = id1` is derivable directly. -/
example : Circ.QCEqv 1 (.seq .H .H) .id1 :=
  Circ.one_qubit_completeness (.seq .H .H) .id1 (by
    rw [Circ.evalMat_seq, Circ.evalMat, Circ.evalMat, QMat.ofArity_self, QMat.ofArity_self,
      QMat.matH_mul_self]; rfl)

/-- Concrete 0-qubit completeness witness: `empty ∘ empty = empty`. -/
example : Circ.QCEqv 0 (.seq .empty .empty) .empty :=
  Circ.zero_qubit_completeness (.seq .empty .empty) .empty

/-! ### 2. Kernel-Verified Exact Semantics of `En 3` on ALL 12 Elementary 3-Qubit Gate Placements -/

private def conjGrayF (n : ℕ) (F : FunMat) : FunMat := fun a b =>
  if ha : a < 2 ^ n then
    if hb : b < 2 ^ n then
      F (grayToBin n ⟨a, ha⟩).val (grayToBin n ⟨b, hb⟩).val
    else Dyadic2.zero
  else Dyadic2.zero

private lemma rep_conjGray {n : ℕ} {F : FunMat} {M : QMat n} (h : FunRepresents F M) :
    FunRepresents (conjGrayF n F) (conjGray n M) := by
  intro i j
  simp only [conjGrayF, i.isLt, j.isLt, ↓reduceDIte, RealCliffordCH.conjGray, Matrix.of_apply]
  exact h (grayToBin n i) (grayToBin n j)

private lemma rep_kron {n1 n2 : ℕ} {F1 F2 : FunMat} {M1 : QMat n1} {M2 : QMat n2}
    (h1 : FunRepresents F1 M1) (h2 : FunRepresents F2 M2) :
    FunRepresents (kronF (2 ^ n2) F1 F2) (QMat.kron M1 M2) := by
  intro i j
  simp only [kronF, QMat.kron, Matrix.of_apply, Dyadic2.toQSqrt2_mul]
  have hi1 : i.val / 2 ^ n2 < 2 ^ n1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_add]; exact i.isLt)
  have hj1 : j.val / 2 ^ n2 < 2 ^ n1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_add]; exact j.isLt)
  have hi2 : i.val % 2 ^ n2 < 2 ^ n2 := Nat.mod_lt _ (Nat.two_pow_pos n2)
  have hj2 : j.val % 2 ^ n2 < 2 ^ n2 := Nat.mod_lt _ (Nat.two_pow_pos n2)
  rw [h1 ⟨i.val / 2 ^ n2, hi1⟩ ⟨j.val / 2 ^ n2, hj1⟩,
      h2 ⟨i.val % 2 ^ n2, hi2⟩ ⟨j.val % 2 ^ n2, hj2⟩]

private def matZF : FunMat := fun i j =>
  if i == j then if i == 1 then Dyadic2.negOne else Dyadic2.one else Dyadic2.zero

private def matHF : FunMat := fun i j =>
  if i == 0 && j == 0 then Dyadic2.invSqrt2
  else if i == 0 && j == 1 then Dyadic2.invSqrt2
  else if i == 1 && j == 0 then Dyadic2.invSqrt2
  else if i == 1 && j == 1 then Dyadic2.negInvSqrt2
  else Dyadic2.zero

private def matSwapF : FunMat := fun i j =>
  if (i == 0 && j == 0) || (i == 1 && j == 2) || (i == 2 && j == 1) || (i == 3 && j == 3)
  then Dyadic2.one else Dyadic2.zero

private def matCZF : FunMat := fun i j =>
  if i == j then if i == 3 then Dyadic2.negOne else Dyadic2.one else Dyadic2.zero

private def matCHF : FunMat := fun i j =>
  if (i == 0 && j == 0) || (i == 1 && j == 1) then Dyadic2.one
  else if (i == 2 && j == 2) || (i == 2 && j == 3) || (i == 3 && j == 2) then Dyadic2.invSqrt2
  else if i == 3 && j == 3 then Dyadic2.negInvSqrt2
  else Dyadic2.zero

private lemma rep_id1 : FunRepresents idF (Circ.evalMat .id1 1) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [idF, Circ.evalMat, QMat.matId1]

private lemma rep_Z : FunRepresents matZF (Circ.evalMat .Z 1) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matZF, Circ.evalMat, QMat.matZ]

private lemma rep_H : FunRepresents matHF (Circ.evalMat .H 1) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matHF, Circ.evalMat, QMat.matH]

private lemma rep_swap : FunRepresents matSwapF (Circ.evalMat .swap 2) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matSwapF, Circ.evalMat, QMat.matSwap]

private lemma rep_CZ : FunRepresents matCZF (Circ.evalMat .CZ 2) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matCZF, Circ.evalMat, QMat.matCZ]

private lemma rep_CH : FunRepresents matCHF (Circ.evalMat .CH 2) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matCHF, Circ.evalMat, QMat.matCH]

private lemma rep_par {n1 n2 : ℕ} {c1 c2 : Circ} {F1 F2 : FunMat}
    (hc1 : Circ.HasType c1 n1) (hc2 : Circ.HasType c2 n2)
    (h1 : FunRepresents F1 (Circ.evalMat c1 n1)) (h2 : FunRepresents F2 (Circ.evalMat c2 n2)) :
    FunRepresents (kronF (2 ^ n2) F1 F2) (Circ.evalMat (.par c1 c2) (n1 + n2)) := by
  rw [Circ.evalMat_par hc1 hc2]
  exact rep_kron h1 h2

private lemma rep_En3 (c : Circ) :
    FunRepresents (getEntry (GenG.evalWordL (GenP.embed (Circ.En 3 c))))
      (GenP.evalWordP (Circ.En 3 c)) :=
  GenG.evalWordL_represents (GenP.embed (Circ.En 3 c))

/-- ALL 12 elementary 3-qubit placements of `Z, H, CZ, CH, swap` satisfy
`⟦En 3 c⟧ = conjGray 3 ⟦c⟧` (kernel-verified via `by decide`!). -/
theorem En3_sound_Z_0 :
    GenP.evalWordP (Circ.En 3 (.par (.par .Z .id1) .id1)) =
    conjGray 3 (Circ.evalMat (.par (.par .Z .id1) .id1) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par (.par .Z .id1) .id1 (rep_par .Z .id1 rep_Z rep_id1) rep_id1)) (by decide)

theorem En3_sound_Z_1 :
    GenP.evalWordP (Circ.En 3 (.par (.par .id1 .Z) .id1)) =
    conjGray 3 (Circ.evalMat (.par (.par .id1 .Z) .id1) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par (.par .id1 .Z) .id1 (rep_par .id1 .Z rep_id1 rep_Z) rep_id1)) (by decide)

theorem En3_sound_Z_2 :
    GenP.evalWordP (Circ.En 3 (.par (.par .id1 .id1) .Z)) =
    conjGray 3 (Circ.evalMat (.par (.par .id1 .id1) .Z) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par (.par .id1 .id1) .Z (rep_par .id1 .id1 rep_id1 rep_id1) rep_Z)) (by decide)

theorem En3_sound_H_0 :
    GenP.evalWordP (Circ.En 3 (.par (.par .H .id1) .id1)) =
    conjGray 3 (Circ.evalMat (.par (.par .H .id1) .id1) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par (.par .H .id1) .id1 (rep_par .H .id1 rep_H rep_id1) rep_id1)) (by decide)

theorem En3_sound_H_1 :
    GenP.evalWordP (Circ.En 3 (.par (.par .id1 .H) .id1)) =
    conjGray 3 (Circ.evalMat (.par (.par .id1 .H) .id1) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par (.par .id1 .H) .id1 (rep_par .id1 .H rep_id1 rep_H) rep_id1)) (by decide)

theorem En3_sound_H_2 :
    GenP.evalWordP (Circ.En 3 (.par (.par .id1 .id1) .H)) =
    conjGray 3 (Circ.evalMat (.par (.par .id1 .id1) .H) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par (.par .id1 .id1) .H (rep_par .id1 .id1 rep_id1 rep_id1) rep_H)) (by decide)

theorem En3_sound_CZ_0 :
    GenP.evalWordP (Circ.En 3 (.par .CZ .id1)) =
    conjGray 3 (Circ.evalMat (.par .CZ .id1) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par .CZ .id1 rep_CZ rep_id1)) (by decide)

theorem En3_sound_CZ_1 :
    GenP.evalWordP (Circ.En 3 (.par .id1 .CZ)) =
    conjGray 3 (Circ.evalMat (.par .id1 .CZ) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par .id1 .CZ rep_id1 rep_CZ)) (by decide)

theorem En3_sound_CH_0 :
    GenP.evalWordP (Circ.En 3 (.par .CH .id1)) =
    conjGray 3 (Circ.evalMat (.par .CH .id1) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par .CH .id1 rep_CH rep_id1)) (by decide)

theorem En3_sound_CH_1 :
    GenP.evalWordP (Circ.En 3 (.par .id1 .CH)) =
    conjGray 3 (Circ.evalMat (.par .id1 .CH) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par .id1 .CH rep_id1 rep_CH)) (by decide)

theorem En3_sound_swap_0 :
    GenP.evalWordP (Circ.En 3 (.par .swap .id1)) =
    conjGray 3 (Circ.evalMat (.par .swap .id1) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par .swap .id1 rep_swap rep_id1)) (by decide)

theorem En3_sound_swap_1 :
    GenP.evalWordP (Circ.En 3 (.par .id1 .swap)) =
    conjGray 3 (Circ.evalMat (.par .id1 .swap) 3) :=
  FunRepresents.eq_of_funBeq (rep_En3 _)
    (rep_conjGray (rep_par .id1 .swap rep_id1 rep_swap)) (by decide)

/-! ### 3. Kernel Axiom Audit Across All Main Results -/

#print axioms RealCliffordCH.Circ.propEqv_iff_propEqvGen
#print axioms RealCliffordCH.Circ.PROPEqv.evalMat_eq
#print axioms RealCliffordCH.Circ.evalMat_mcZ_anc
#print axioms RealCliffordCH.Circ.QCEqv.sound
#print axioms RealCliffordCH.Circ.QCEqv.sound_complex
#print axioms RealCliffordCH.GenG.EqvFig6.hParity_eq
#print axioms RealCliffordCH.GenG.EqvFig6.zxParity_eq
#print axioms RealCliffordCH.GenG.EqvFig7.sound
#print axioms RealCliffordCH.GenG.EqvFig7.lemma_A_1
#print axioms RealCliffordCH.GenG.EqvFig7.AppendixA2.lemma_A_1
#print axioms RealCliffordCH.GenG.EqvFig7.proposition_4_8_sound
#print axioms RealCliffordCH.GenG.EqvFig7.proposition_4_8_complete
#print axioms RealCliffordCH.GenG.EqvFig6.sound
#print axioms RealCliffordCH.ReidemeisterSchreier.RSData.sound_and_complete
#print axioms RealCliffordCH.GenP.rs_complete_P
#print axioms RealCliffordCH.GenP.EqvFig8.sound
#print axioms RealCliffordCH.GenP.canonFig8Macros
#print axioms RealCliffordCH.GenP.EqvFig8.negX_symm_all
#print axioms RealCliffordCH.GenP.EqvFig8.XX_symm_snd
#print axioms RealCliffordCH.GenP.AppendixA4.zx_complete
#print axioms RealCliffordCH.GenP.AppendixA4.HH_merge_all
#print axioms RealCliffordCH.GenP.AppendixA4.HH_inv_all
#print axioms RealCliffordCH.GenP.AppendixA4.αZ
#print axioms RealCliffordCH.GenP.AppendixA4.αH
#print axioms RealCliffordCH.GenP.AppendixA4.αH_αZ_comm
#print axioms RealCliffordCH.GenP.AppendixA4.φ_eqvFig7
#print axioms RealCliffordCH.GenP.AppendixA4.theorem_4_10_completeness_fig8
#print axioms RealCliffordCH.Circ.AppendixB.qc_d3_star_2q
#print axioms RealCliffordCH.Circ.AppendixD.qc_mcXZ2_conj_id2_Z
#print axioms RealCliffordCH.Circ.AppendixD.qc_mcZ_anc_comm_last_Z
#print axioms RealCliffordCH.Circ.AppendixD.qc_mcZ_anc_swap_ctrl_lift
#print axioms RealCliffordCH.Circ.AppendixD3.eq130
#print axioms RealCliffordCH.Circ.AppendixD3.eq146
#print axioms RealCliffordCH.Circ.AppendixD3.eq147
#print axioms RealCliffordCH.Circ.AppendixD4.eq246
#print axioms RealCliffordCH.Circ.AppendixD4.eq166
#print axioms RealCliffordCH.Circ.AppendixD4.eq167
#print axioms RealCliffordCH.Circ.AppendixDGeneral3.eq307
#print axioms RealCliffordCH.Circ.AppendixDGeneral3.eq311
#print axioms RealCliffordCH.Circ.AppendixDGeneral3.eq312
#print axioms RealCliffordCH.Circ.AppendixDGeneral3.eq313
#print axioms RealCliffordCH.Circ.AppendixDGeneral4.eq301
#print axioms RealCliffordCH.Circ.AppendixDGeneral4.eq308
#print axioms RealCliffordCH.Circ.AppendixDGeneral4.eq309
#print axioms RealCliffordCH.Circ.AppendixDGeneral4.eq310
#print axioms RealCliffordCH.Circ.AppendixDGeneral4.eq314
#print axioms RealCliffordCH.Circ.lemma_5_1
#print axioms RealCliffordCH.Circ.zero_qubit_completeness
#print axioms RealCliffordCH.Circ.one_qubit_completeness
#print axioms RealCliffordCH.Circ.E2_sound
#print axioms RealCliffordCH.Circ.D2_sound
#print axioms RealCliffordCH.Circ.lemma_4_7_two_qubit
#print axioms RealCliffordCH.Circ.lemma_7_4
#print axioms RealCliffordCH.Circ.AppendixC2.lemma_7_5
#print axioms RealCliffordCH.Circ.AppendixC2.two_qubit_completeness_from_fig6
#print axioms RealCliffordCH.Circ.lemma_7_6_two_qubit_completeness
#print axioms RealCliffordCH.Circ.En_seqEqv_eq
#print axioms RealCliffordCH.Circ.Enkl_sound
#print axioms RealCliffordCH.Circ.En_sound
#print axioms RealCliffordCH.Circ.hasType_Dn
#print axioms RealCliffordCH.Circ.Dn_append
#print axioms RealCliffordCH.Circ.lemma_8_7
#print axioms RealCliffordCH.Circ.general_n_completeness
#print axioms RealCliffordCH.Circ.theorem_8_9_completeness
#print axioms RealCliffordCH.Circ.theorem_8_9_completeness_complex
#print axioms RealCliffordCH.Circ.sound_and_complete_iff
#print axioms RealCliffordCH.Audit.En3_sound_swap_1
-- Minimality, Plain-PROP Reductions, 7-Axiom Cancellative Presentation & Spin(2^n) Independence
#print axioms RealCliffordCH.Circ.Minimality.p13_derives_eq9
#print axioms RealCliffordCH.Circ.Minimality.p13_derives_eq4
#print axioms RealCliffordCH.Circ.Minimality.p13_derives_eq13
#print axioms RealCliffordCH.Circ.Minimality.p13_derives_eq12
#print axioms RealCliffordCH.Circ.Minimality.p13_derives_eq16
#print axioms RealCliffordCH.Circ.Minimality.qcEqvP13_iff_qcEqv
#print axioms RealCliffordCH.Circ.Minimality.qcEqvP13Prime_iff_qcEqv
#print axioms RealCliffordCH.Circ.Minimality.qcEqvCZanc_iff_qcEqv
#print axioms RealCliffordCH.Circ.Minimality.QCEqvS7.sound
#print axioms RealCliffordCH.Circ.Minimality.QCEqvS7.sound_complex
#print axioms RealCliffordCH.Circ.Minimality.s7_of_qcEqv_le4
#print axioms RealCliffordCH.Circ.Minimality.s7_derives_eq19
#print axioms RealCliffordCH.Circ.Minimality.s7_of_qcEqv
#print axioms RealCliffordCH.Circ.Minimality.s7_sound_and_complete_iff
#print axioms RealCliffordCH.Circ.Minimality.s7_sound_and_complete_complex_iff
#print axioms RealCliffordCH.Circ.Minimality.all_cancellative_independences_S7
#print axioms RealCliffordCH.Circ.Minimality.all_finite_independences_Fig4
#print axioms RealCliffordCH.Circ.Minimality.all_finite_independences_P13p
#print axioms RealCliffordCH.Circ.Minimality.eq19_not_derivable_from_other_arities
#print axioms RealCliffordCH.Circ.Minimality.eq19_independent_of_fig4_rest
#print axioms RealCliffordCH.Circ.Minimality.no_bounded_arity_complete_presentation
#print axioms RealCliffordCH.Circ.Minimality.mcZ_anc_invol_not_derivable_from_other_arities

end RealCliffordCH.Audit

end
