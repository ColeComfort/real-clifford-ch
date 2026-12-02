module

public import RealCliffordCH.Circuits.WireRouting
public import Mathlib.Tactic

@[expose] public section

/-!
# Appendix D.2: Complete 3-Qubit Equational Calculus (Given `CompleteAt 2`)

This module formalizes **Appendix D.2** (Equations `(117)–(147)`, pp. 66–79) of Clément (2026)
inside `QCCirc 3` assuming `h2 : CompleteAt 2`.

Working in the group `QCCirc 3` with three 2-qubit embedding homomorphisms:
- `emb01 : QCCirc 2 →* QCCirc 3` (wires `0, 1`),
- `emb12 : QCCirc 2 →* QCCirc 3` (wires `1, 2`),
- `emb02 : QCCirc 2 →* QCCirc 3` (wires `0, 2`, via `s12 * emb01 x * s12`),
every 2-qubit step (`Lemma 7.6`, `(1)–(11)`, `(81)–(116)`) reduces to a 1-line `FunRepresents`
check (`by decide` on 4×4 `Dyadic2` matrices), and every 3-qubit step is a single `rw` using
Figure 4 Equations `(12)–(18)` and `group`!
-/

namespace RealCliffordCH

namespace Circ

namespace AppendixD3

open AppendixB AppendixD QCCirc

/-! ### 1. 2-Qubit Generator Library & Fast `FunRepresents` Automation -/

/-- Exact `FunMat` representation of Pauli `X`. -/
def matXF (i j : ℕ) : Dyadic2 :=
  if (i == 0 && j == 1) || (i == 1 && j == 0) then Dyadic2.one else Dyadic2.zero

lemma rep_matX : FunRepresents matXF matX := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matXF, matX]

/-- 2-qubit generators in `QCCirc 2`. -/
def q2_swap : QCCirc 2 := of .swap .swap
def q2_CZ : QCCirc 2 := of .CZ .CZ
def q2_CH : QCCirc 2 := of .CH .CH
def q2_PP : QCCirc 2 := of PP hasType_PP
def q2_X0 : QCCirc 2 := of (.par X .id1) (.par hasType_X .id1)
def q2_X1 : QCCirc 2 := of (.par .id1 X) (.par .id1 hasType_X)
def q2_Z0 : QCCirc 2 := of (.par .Z .id1) (.par .Z .id1)
def q2_Z1 : QCCirc 2 := of (.par .id1 .Z) (.par .id1 .Z)
def q2_H0 : QCCirc 2 := of (.par .H .id1) (.par .H .id1)
def q2_H1 : QCCirc 2 := of (.par .id1 .H) (.par .id1 .H)
def q2_CH_up : QCCirc 2 := q2_swap * q2_CH * q2_swap
def q2_CZ_tw : QCCirc 2 := q2_X0 * q2_CZ * q2_X0
def q2_CZ_bw : QCCirc 2 := q2_X1 * q2_CZ * q2_X1
def q2_CZ_ww : QCCirc 2 := q2_X0 * q2_X1 * q2_CZ * q2_X1 * q2_X0
def q2_CH_tw : QCCirc 2 := q2_X0 * q2_CH * q2_X0
def q2_CH_up_bw : QCCirc 2 := q2_X1 * q2_CH_up * q2_X1
def q2_Z0_w : QCCirc 2 := q2_X0 * q2_Z0 * q2_X0
def q2_mcZX1 : QCCirc 2 := of (mcZX 1) (hasType_mcZX 1)
def q2_mcXZ1 : QCCirc 2 := of (mcXZ 1) (hasType_mcXZ 1)

/-- `FunMat` representations for `QCCirc 2` expressions. -/
def f2_swap : FunMat := matSwapF
def f2_CZ : FunMat := matCZF
def f2_CH : FunMat := matCHF
def f2_PP : FunMat := matPPF
def f2_X0 : FunMat := kronF 2 matXF idF
def f2_X1 : FunMat := kronF 2 idF matXF
def f2_Z0 : FunMat := kronF 2 matZF idF
def f2_Z1 : FunMat := kronF 2 idF matZF
def f2_H0 : FunMat := kronF 2 matHF idF
def f2_H1 : FunMat := kronF 2 idF matHF
def f2_CH_up : FunMat := mulF 4 f2_swap (mulF 4 f2_CH f2_swap)
def f2_CZ_tw : FunMat := mulF 4 f2_X0 (mulF 4 f2_CZ f2_X0)
def f2_CZ_bw : FunMat := mulF 4 f2_X1 (mulF 4 f2_CZ f2_X1)
def f2_CZ_ww : FunMat := mulF 4 f2_X0 (mulF 4 f2_X1 (mulF 4 f2_CZ (mulF 4 f2_X1 f2_X0)))
def f2_CH_tw : FunMat := mulF 4 f2_X0 (mulF 4 f2_CH f2_X0)
def f2_CH_up_bw : FunMat := mulF 4 f2_X1 (mulF 4 f2_CH_up f2_X1)
def f2_Z0_w : FunMat := mulF 4 f2_X0 (mulF 4 f2_Z0 f2_X0)
def f2_mcZX1 : FunMat := fun i j =>
  if i == 2 && j == 3 then Dyadic2.one
  else if i == 3 && j == 2 then Dyadic2.negOne
  else if (i == 0 && j == 0) || (i == 1 && j == 1) then Dyadic2.one
  else Dyadic2.zero
def f2_mcXZ1 : FunMat := fun i j =>
  if i == 2 && j == 3 then Dyadic2.negOne
  else if i == 3 && j == 2 then Dyadic2.one
  else if (i == 0 && j == 0) || (i == 1 && j == 1) then Dyadic2.one
  else Dyadic2.zero

lemma rep_q2_one : FunRepresents idF (1 : QCCirc 2).evalMat := by
  rw [evalMat_one]; exact FunRepresents.one 4
lemma rep_q2_mul {a b : QCCirc 2} {FA FB : FunMat}
    (ha : FunRepresents FA a.evalMat) (hb : FunRepresents FB b.evalMat) :
    FunRepresents (mulF 4 FA FB) (a * b).evalMat := by
  rw [evalMat_mul]; exact ha.mul hb
lemma rep_q2_swap : FunRepresents f2_swap q2_swap.evalMat := rep_matSwap
lemma rep_q2_CZ : FunRepresents f2_CZ q2_CZ.evalMat := rep_matCZ
lemma rep_q2_CH : FunRepresents f2_CH q2_CH.evalMat := rep_matCH
lemma rep_q2_PP : FunRepresents f2_PP q2_PP.evalMat := by
  simp only [q2_PP, evalMat_of, evalMat_PP]; exact rep_matPP
lemma rep_q2_X0 : FunRepresents f2_X0 q2_X0.evalMat := by
  simp only [q2_X0, evalMat_of]; rw [Circ.evalMat_par hasType_X .id1, evalMat_X]
  simpa [f2_X0, Circ.evalMat, QMat.matId1] using FunRepresents.kron rep_matX (FunRepresents.one (2 ^ 1))
lemma rep_q2_X1 : FunRepresents f2_X1 q2_X1.evalMat := by
  simp only [q2_X1, evalMat_of]; rw [Circ.evalMat_par .id1 hasType_X, evalMat_X]
  simpa [f2_X1, Circ.evalMat, QMat.matId1] using FunRepresents.kron (FunRepresents.one (2 ^ 1)) rep_matX
lemma rep_q2_Z0 : FunRepresents f2_Z0 q2_Z0.evalMat := by
  simp only [q2_Z0, evalMat_of]; rw [Circ.evalMat_par .Z .id1]
  simpa [f2_Z0, Circ.evalMat, QMat.matId1] using FunRepresents.kron rep_matZ (FunRepresents.one (2 ^ 1))
lemma rep_q2_Z1 : FunRepresents f2_Z1 q2_Z1.evalMat := by
  simp only [q2_Z1, evalMat_of]; rw [Circ.evalMat_par .id1 .Z]
  simpa [f2_Z1, Circ.evalMat, QMat.matId1] using FunRepresents.kron (FunRepresents.one (2 ^ 1)) rep_matZ
lemma rep_q2_H0 : FunRepresents f2_H0 q2_H0.evalMat := by
  simp only [q2_H0, evalMat_of]; rw [Circ.evalMat_par .H .id1]
  simpa [f2_H0, Circ.evalMat, QMat.matId1] using FunRepresents.kron rep_matH (FunRepresents.one (2 ^ 1))
lemma rep_q2_H1 : FunRepresents f2_H1 q2_H1.evalMat := by
  simp only [q2_H1, evalMat_of]; rw [Circ.evalMat_par .id1 .H]
  simpa [f2_H1, Circ.evalMat, QMat.matId1] using FunRepresents.kron (FunRepresents.one (2 ^ 1)) rep_matH
lemma rep_q2_CH_up : FunRepresents f2_CH_up q2_CH_up.evalMat := by
  unfold q2_CH_up; rw [mul_assoc]; exact rep_q2_mul rep_q2_swap (rep_q2_mul rep_q2_CH rep_q2_swap)
lemma rep_q2_CZ_tw : FunRepresents f2_CZ_tw q2_CZ_tw.evalMat := by
  unfold q2_CZ_tw; rw [mul_assoc]; exact rep_q2_mul rep_q2_X0 (rep_q2_mul rep_q2_CZ rep_q2_X0)
lemma rep_q2_CZ_bw : FunRepresents f2_CZ_bw q2_CZ_bw.evalMat := by
  unfold q2_CZ_bw; rw [mul_assoc]; exact rep_q2_mul rep_q2_X1 (rep_q2_mul rep_q2_CZ rep_q2_X1)
lemma rep_q2_CZ_ww : FunRepresents f2_CZ_ww q2_CZ_ww.evalMat := by
  unfold q2_CZ_ww
  have hr : q2_X0 * q2_X1 * q2_CZ * q2_X1 * q2_X0 =
      q2_X0 * (q2_X1 * (q2_CZ * (q2_X1 * q2_X0))) := by group
  rw [hr]
  exact rep_q2_mul rep_q2_X0 (rep_q2_mul rep_q2_X1 (rep_q2_mul rep_q2_CZ (rep_q2_mul rep_q2_X1 rep_q2_X0)))
lemma rep_q2_CH_tw : FunRepresents f2_CH_tw q2_CH_tw.evalMat := by
  unfold q2_CH_tw; rw [mul_assoc]; exact rep_q2_mul rep_q2_X0 (rep_q2_mul rep_q2_CH rep_q2_X0)
lemma rep_q2_CH_up_bw : FunRepresents f2_CH_up_bw q2_CH_up_bw.evalMat := by
  unfold q2_CH_up_bw; rw [mul_assoc]
  exact rep_q2_mul rep_q2_X1 (rep_q2_mul rep_q2_CH_up rep_q2_X1)
lemma rep_q2_Z0_w : FunRepresents f2_Z0_w q2_Z0_w.evalMat := by
  unfold q2_Z0_w; rw [mul_assoc]
  exact rep_q2_mul rep_q2_X0 (rep_q2_mul rep_q2_Z0 rep_q2_X0)
lemma rep_q2_mcZX1 : FunRepresents f2_mcZX1 q2_mcZX1.evalMat := by
  simp only [q2_mcZX1, evalMat_of, evalMat_mcZX 1]
  intro i j; fin_cases i <;> fin_cases j <;> simp [f2_mcZX1, matMcZX]
lemma rep_q2_mcXZ1 : FunRepresents f2_mcXZ1 q2_mcXZ1.evalMat := by
  simp only [q2_mcXZ1, evalMat_of, evalMat_mcXZ 1]
  intro i j; fin_cases i <;> fin_cases j <;> simp [f2_mcXZ1, matMcXZ]

/-- **1-line 2-qubit completeness decision procedure** inside `QCCirc 2`! -/
lemma eq2_of_rep (h2 : CompleteAt 2) {a b : QCCirc 2} {FA FB : FunMat}
    (ha : FunRepresents FA a.evalMat) (hb : FunRepresents FB b.evalMat)
    (hdec : funBeq 4 FA FB = true) : a = b :=
  eq_of_complete h2 (FunRepresents.eq_of_funBeq ha hb hdec)

/-! ### 2. 3-Qubit Embeddings `emb01`, `emb12`, `emb02` and Generator Algebra in `QCCirc 3` -/

lemma ht12 {c : Circ} (hc : HasType c 2) : HasType (.par .id1 c) 3 :=
  HasType.par (n1 := 1) (n2 := 2) .id1 hc

lemma ht01 {c : Circ} (hc : HasType c 2) : HasType (.par c .id1) 3 :=
  HasType.par (n1 := 2) (n2 := 1) hc .id1

/-- Embed a 2-qubit circuit on wires `(0, 1)` of 3 qubits (`c ⊗ id1`). -/
def emb01 : QCCirc 2 →* QCCirc 3 := placeHom 3 0 2 (by omega)

/-- Embed a 2-qubit circuit on wires `(1, 2)` of 3 qubits (`id1 ⊗ c`). -/
def emb12 : QCCirc 2 →* QCCirc 3 := placeHom 3 1 2 (by omega)

/-- Swap wires `(0, 1)` on 3 qubits. -/
def s01 : QCCirc 3 := sAdj 3 0 (by omega)

/-- Swap wires `(1, 2)` on 3 qubits. -/
def s12 : QCCirc 3 := sAdj 3 1 (by omega)

/-- Swap wires `(0, 2)` on 3 qubits (`s01 * s12 * s01 = s12 * s01 * s12`). -/
def s02 : QCCirc 3 := of swap02 hasType_swap02

@[simp] lemma s01_sq : s01 * s01 = 1 := sAdj_mul_self 3 0 (by omega)
@[simp] lemma s12_sq : s12 * s12 = 1 := sAdj_mul_self 3 1 (by omega)
@[simp] lemma s01_inv : s01⁻¹ = s01 := sAdj_inv 3 0 (by omega)
@[simp] lemma s12_inv : s12⁻¹ = s12 := sAdj_inv 3 1 (by omega)

lemma emb01_of {c : Circ} (hc : HasType c 2) :
    emb01 (of c hc) = of (.par c .id1) (ht01 hc) := by
  unfold emb01; rw [placeHom_of, of_eq_iff]
  unfold place
  exact .prop (.par_cong (.empty_left hc) (.empty_left .id1))

lemma emb12_of {c : Circ} (hc : HasType c 2) :
    emb12 (of c hc) = of (.par .id1 c) (ht12 hc) := by
  unfold emb12; rw [placeHom_of, of_eq_iff]
  unfold place
  exact .prop (.trans (.empty_right (.par (hasType_idN 1) hc))
    (.par_cong (.empty_left .id1) (.refl hc)))

lemma s01_eq_emb01 : s01 = emb01 q2_swap := sAdj_eq_place 3 0 (by omega)
lemma s12_eq_emb12 : s12 = emb12 q2_swap := sAdj_eq_place 3 1 (by omega)

lemma s02_eq_012 : s02 = s01 * s12 * s01 := by
  have h1 : of (.par .swap .id1) (ht01 .swap) = s01 := by
    rw [s01_eq_emb01, q2_swap, emb01_of]
  have h2 : of (.par .id1 .swap) (ht12 .swap) = s12 := by
    rw [s12_eq_emb12, q2_swap, emb12_of]
  unfold s02 swap02
  rw [of_chain_three (ht01 .swap) (ht12 .swap) (ht01 .swap) hasType_swap02, h1, h2]

lemma s02_eq_120 : s02 = s12 * s01 * s12 := by
  rw [s02_eq_012]; exact sAdj_braid (n := 3) (i := 0) (by omega)

@[simp] lemma s02_sq : s02 * s02 = 1 := by
  rw [s02_eq_012]
  calc s01 * s12 * s01 * (s01 * s12 * s01)
      = s01 * s12 * (s01 * s01) * s12 * s01 := by group
    _ = s01 * (s12 * s12) * s01 := by rw [s01_sq]; group
    _ = s01 * s01 := by rw [s12_sq]; group
    _ = 1 := s01_sq

@[simp] lemma s02_inv : s02⁻¹ = s02 := inv_eq_of_mul_eq_one_left s02_sq

/-- Embed a 2-qubit circuit on wires `(0, 2)` of 3 qubits (wire 0 = top, wire 2 = bottom). -/
def emb02 : QCCirc 2 →* QCCirc 3 where
  toFun x := s12 * emb01 x * s12
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul]
    calc s12 * (emb01 x * emb01 y) * s12
        = s12 * emb01 x * (s12 * s12) * emb01 y * s12 := by rw [s12_sq]; group
      _ = (s12 * emb01 x * s12) * (s12 * emb01 y * s12) := by group

/-- Conjugating `emb02 x` by `s01` gives `emb12 x`! -/
lemma s01_conj_emb02 (x : QCCirc 2) : s01 * emb02 x * s01 = emb12 x := by
  refine Quotient.inductionOn x fun ⟨c, hc⟩ => ?_
  change s01 * (s12 * emb01 (of c hc) * s12) * s01 = emb12 (of c hc)
  rw [emb01_of hc, emb12_of hc]
  have h1 : s01 = of (.par .swap .id1) (ht01 .swap) := by rw [s01_eq_emb01, q2_swap, emb01_of]
  have h2 : s12 = of (.par .id1 .swap) (ht12 .swap) := by rw [s12_eq_emb12, q2_swap, emb12_of]
  rw [h1, h2]
  have hq : QCEqv 3 (conj (.par .swap .id1) (conj (.par .id1 .swap) (.par c .id1))) (.par .id1 c) :=
    qc_swap_id1_conj_g02 hc
  have hq' := (of_eq_iff (hasType_conj (ht01 .swap) (hasType_conj (ht12 .swap) (ht01 hc))) (ht12 hc)).mpr hq
  change of (.seq (.par .swap .id1) (.seq (.seq (.par .id1 .swap) (.seq (.par c .id1) (.par .id1 .swap)))
      (.par .swap .id1))) _ = _ at hq'
  rw [of_seq (ht01 .swap) (.seq (hasType_conj (ht12 .swap) (ht01 hc)) (ht01 .swap)),
      of_seq (hasType_conj (ht12 .swap) (ht01 hc)) (ht01 .swap),
      of_seq (ht12 .swap) (.seq (ht01 hc) (ht12 .swap)),
      of_seq (ht01 hc) (ht12 .swap)] at hq'
  simpa [mul_assoc] using hq'

lemma s01_conj_emb12 (x : QCCirc 2) : s01 * emb12 x * s01 = emb02 x := by
  rw [← s01_conj_emb02 x]
  calc s01 * (s01 * emb02 x * s01) * s01
      = (s01 * s01) * emb02 x * (s01 * s01) := by group
    _ = emb02 x := by rw [s01_sq]; group

lemma s12_conj_emb01 (x : QCCirc 2) : s12 * emb01 x * s12 = emb02 x := rfl

lemma s12_conj_emb02 (x : QCCirc 2) : s12 * emb02 x * s12 = emb01 x := by
  change s12 * (s12 * emb01 x * s12) * s12 = emb01 x
  calc s12 * (s12 * emb01 x * s12) * s12
      = (s12 * s12) * emb01 x * (s12 * s12) := by group
    _ = emb01 x := by rw [s12_sq]; group

lemma s02_conj_emb01 (x : QCCirc 2) : s02 * emb01 x * s02 = emb12 (q2_swap * x * q2_swap) := by
  rw [s02_eq_120, map_mul, map_mul, ← s12_eq_emb12]
  have h1 : s12 * s01 * s12 * emb01 x * (s12 * s01 * s12) =
      s12 * (s01 * (s12 * emb01 x * s12) * s01) * s12 := by group
  rw [h1, s12_conj_emb01, s01_conj_emb02]

/-- 3-qubit standard gate abbreviations (`abbrev` so `rw` matches `emb01`/`emb12`/`emb02` directly!). -/
abbrev X0 : QCCirc 3 := emb01 q2_X0
abbrev X1 : QCCirc 3 := emb01 q2_X1
abbrev X2 : QCCirc 3 := emb12 q2_X1
abbrev Z0 : QCCirc 3 := emb01 q2_Z0
abbrev Z1 : QCCirc 3 := emb01 q2_Z1
abbrev Z2 : QCCirc 3 := emb12 q2_Z1
abbrev H0 : QCCirc 3 := emb01 q2_H0
abbrev H1 : QCCirc 3 := emb01 q2_H1
abbrev H2 : QCCirc 3 := emb12 q2_H1
abbrev CZ01 : QCCirc 3 := emb01 q2_CZ
abbrev CZ12 : QCCirc 3 := emb12 q2_CZ
abbrev CZ02 : QCCirc 3 := emb02 q2_CZ
abbrev CH01 : QCCirc 3 := emb01 q2_CH
abbrev CH12 : QCCirc 3 := emb12 q2_CH
abbrev CH02 : QCCirc 3 := emb02 q2_CH
abbrev CH10 : QCCirc 3 := emb01 q2_CH_up
abbrev CH21 : QCCirc 3 := emb12 q2_CH_up
abbrev CH20 : QCCirc 3 := emb02 q2_CH_up
abbrev PP01 : QCCirc 3 := emb01 q2_PP
abbrev PP12 : QCCirc 3 := emb12 q2_PP
abbrev PP02 : QCCirc 3 := emb02 q2_PP
def ZX012 : QCCirc 3 := of mcZX2 hasType_mcZX2
def XZ012 : QCCirc 3 := of mcXZ2 hasType_mcXZ2

/-- Consistent single-wire placement checks (`emb01 q2_g1 = emb12 q2_g0`, etc.). -/
lemma emb01_top_eq_emb02_top {g : Circ} (hg : HasType g 1) :
    emb01 (of (.par g .id1) (.par hg .id1)) = emb02 (of (.par g .id1) (.par hg .id1)) := by
  have hcomm : s12 * emb01 (of (.par g .id1) (.par hg .id1)) =
      emb01 (of (.par g .id1) (.par hg .id1)) * s12 := by
    have h0 : emb01 (of (.par g .id1) (.par hg .id1)) = placeHom 3 0 1 (by omega) (of g hg) := by
      rw [emb01_of (.par hg .id1), placeHom_of, of_eq_iff]
      unfold place
      have h1 : PROPEqv 3 (.par (.par .empty g) (idN 2)) (.par g (.par .id1 .id1)) :=
        .par_cong (.empty_left hg) (.par_cong (.empty_left .id1) (.refl .id1))
      exact .prop (.trans (.par_assoc hg .id1 .id1) h1.symm)
    rw [h0, s12_eq_emb12]
    exact (placeHom_disjoint_comm (n := 3) (k1 := 0) (m1 := 1) (k2 := 1) (m2 := 2) (by omega) (by omega) _ _).symm
  change emb01 _ = s12 * emb01 _ * s12
  rw [hcomm, mul_assoc, s12_sq, mul_one]

lemma emb01_bot_eq_emb12_top {g : Circ} (hg : HasType g 1) :
    emb01 (of (.par .id1 g) (.par .id1 hg)) = emb12 (of (.par g .id1) (.par hg .id1)) := by
  rw [emb01_of (.par .id1 hg), emb12_of (.par hg .id1), of_eq_iff]
  exact .prop (.par_assoc .id1 hg .id1)

lemma q2_swap_conj_top {g : Circ} (hg : HasType g 1) :
    q2_swap * of (.par g .id1) (.par hg .id1) * q2_swap = of (.par .id1 g) (.par .id1 hg) := by
  have h := (of_eq_iff (hasType_conj .swap (.par hg .id1)) (.par .id1 hg)).mpr (swap_conj_top hg)
  change of (.seq .swap (.seq (.par g .id1) .swap)) _ = _ at h
  rw [of_seq .swap (.seq (.par hg .id1) .swap), of_seq (.par hg .id1) .swap] at h
  simpa [q2_swap, mul_assoc] using h

lemma q2_swap_conj_bot {g : Circ} (hg : HasType g 1) :
    q2_swap * of (.par .id1 g) (.par .id1 hg) * q2_swap = of (.par g .id1) (.par hg .id1) := by
  have h := (of_eq_iff (hasType_conj .swap (.par .id1 hg)) (.par hg .id1)).mpr (swap_conj_bot hg)
  change of (.seq .swap (.seq (.par .id1 g) .swap)) _ = _ at h
  rw [of_seq .swap (.seq (.par .id1 hg) .swap), of_seq (.par .id1 hg) .swap] at h
  simpa [q2_swap, mul_assoc] using h

lemma emb12_bot_eq_emb02_bot {g : Circ} (hg : HasType g 1) :
    emb12 (of (.par .id1 g) (.par .id1 hg)) = emb02 (of (.par .id1 g) (.par .id1 hg)) := by
  have h2 : s12 * emb12 (of (.par g .id1) (.par hg .id1)) * s12 =
      emb12 (of (.par .id1 g) (.par .id1 hg)) := by
    rw [s12_eq_emb12, ← map_mul, ← map_mul, q2_swap_conj_top hg]
  rw [← h2, ← emb01_bot_eq_emb12_top hg]
  rfl

lemma X0_eq_emb02 : X0 = emb02 q2_X0 := emb01_top_eq_emb02_top hasType_X
lemma X1_eq_emb12 : X1 = emb12 q2_X0 := emb01_bot_eq_emb12_top hasType_X
lemma X2_eq_emb02 : X2 = emb02 q2_X1 := emb12_bot_eq_emb02_bot hasType_X
lemma Z0_eq_emb02 : Z0 = emb02 q2_Z0 := emb01_top_eq_emb02_top .Z
lemma Z1_eq_emb12 : Z1 = emb12 q2_Z0 := emb01_bot_eq_emb12_top .Z
lemma Z2_eq_emb02 : Z2 = emb02 q2_Z1 := emb12_bot_eq_emb02_bot .Z
lemma H0_eq_emb02 : H0 = emb02 q2_H0 := emb01_top_eq_emb02_top .H
lemma H1_eq_emb12 : H1 = emb12 q2_H0 := emb01_bot_eq_emb12_top .H
lemma H2_eq_emb02 : H2 = emb02 q2_H1 := emb12_bot_eq_emb02_bot .H

/-- Disjoint wire commutations in `QCCirc 3`: wire 0 commutes with `emb12`, wire 2 with `emb01`, wire 1 with `emb02`! -/
lemma comm_w0_emb12 {g : Circ} (hg : HasType g 1) (x : QCCirc 2) :
    emb01 (of (.par g .id1) (.par hg .id1)) * emb12 x =
    emb12 x * emb01 (of (.par g .id1) (.par hg .id1)) := by
  have h0 : emb01 (of (.par g .id1) (.par hg .id1)) = placeHom 3 0 1 (by omega) (of g hg) := by
    rw [emb01_of (.par hg .id1), placeHom_of, of_eq_iff]
    unfold place
    have h1 : PROPEqv 3 (.par (.par .empty g) (idN 2)) (.par g (.par .id1 .id1)) :=
      .par_cong (.empty_left hg) (.par_cong (.empty_left .id1) (.refl .id1))
    exact .prop (.trans (.par_assoc hg .id1 .id1) h1.symm)
  rw [h0]
  exact placeHom_disjoint_comm (n := 3) (k1 := 0) (m1 := 1) (k2 := 1) (m2 := 2) (by omega) (by omega) _ _

lemma comm_w2_emb01 {g : Circ} (hg : HasType g 1) (x : QCCirc 2) :
    emb12 (of (.par .id1 g) (.par .id1 hg)) * emb01 x =
    emb01 x * emb12 (of (.par .id1 g) (.par .id1 hg)) := by
  have h2 : emb12 (of (.par .id1 g) (.par .id1 hg)) = placeHom 3 2 1 (by omega) (of g hg) := by
    rw [emb12_of (.par .id1 hg), placeHom_of, of_eq_iff]
    unfold place
    have h1 : PROPEqv 3 (.par (.par (idN 2) g) .empty) (.par (.par .id1 .id1) g) :=
      .trans (.empty_right (.par (hasType_idN 2) hg))
        (.par_cong (.par_cong (.empty_left .id1) (.refl .id1)) (.refl hg))
    exact .prop (.trans (.symm (.par_assoc .id1 .id1 hg)) h1.symm)
  rw [h2]
  exact (placeHom_disjoint_comm (n := 3) (k1 := 0) (m1 := 2) (k2 := 2) (m2 := 1) (by omega) (by omega) _ _).symm

lemma comm_w1_emb02 {g : Circ} (hg : HasType g 1) (x : QCCirc 2) :
    emb01 (of (.par .id1 g) (.par .id1 hg)) * emb02 x =
    emb02 x * emb01 (of (.par .id1 g) (.par .id1 hg)) := by
  set w : QCCirc 2 := of (.par .id1 g) (.par .id1 hg)
  have hc : emb12 w * emb01 x = emb01 x * emb12 w := comm_w2_emb01 hg x
  have hconj := congrArg (fun u => s12 * u * s12) hc
  have hL : s12 * emb12 w * s12 = emb01 w := by
    rw [emb01_bot_eq_emb12_top hg, s12_eq_emb12, ← map_mul, ← map_mul, q2_swap_conj_bot hg]
  have h1 : s12 * (emb12 w * emb01 x) * s12 = (s12 * emb12 w * s12) * emb02 x := by
    change _ = _ * (s12 * emb01 x * s12)
    calc s12 * (emb12 w * emb01 x) * s12
        = s12 * emb12 w * (s12 * s12) * emb01 x * s12 := by rw [s12_sq]; group
      _ = s12 * emb12 w * s12 * (s12 * emb01 x * s12) := by group
  have h2 : s12 * (emb01 x * emb12 w) * s12 = emb02 x * (s12 * emb12 w * s12) := by
    change _ = (s12 * emb01 x * s12) * _
    calc s12 * (emb01 x * emb12 w) * s12
        = s12 * emb01 x * (s12 * s12) * emb12 w * s12 := by rw [s12_sq]; group
      _ = s12 * emb01 x * s12 * (s12 * emb12 w * s12) := by group
  rw [h1, h2, hL] at hconj
  exact hconj

lemma X0_comm_emb12 (x : QCCirc 2) : X0 * emb12 x = emb12 x * X0 := comm_w0_emb12 hasType_X x
lemma X1_comm_emb02 (x : QCCirc 2) : X1 * emb02 x = emb02 x * X1 := comm_w1_emb02 hasType_X x
lemma X2_comm_emb01 (x : QCCirc 2) : X2 * emb01 x = emb01 x * X2 := comm_w2_emb01 hasType_X x
lemma Z0_comm_emb12 (x : QCCirc 2) : Z0 * emb12 x = emb12 x * Z0 := comm_w0_emb12 .Z x
lemma Z1_comm_emb02 (x : QCCirc 2) : Z1 * emb02 x = emb02 x * Z1 := comm_w1_emb02 .Z x
lemma Z2_comm_emb01 (x : QCCirc 2) : Z2 * emb01 x = emb01 x * Z2 := comm_w2_emb01 .Z x
lemma H0_comm_emb12 (x : QCCirc 2) : H0 * emb12 x = emb12 x * H0 := comm_w0_emb12 .H x
lemma H1_comm_emb02 (x : QCCirc 2) : H1 * emb02 x = emb02 x * H1 := comm_w1_emb02 .H x
lemma H2_comm_emb01 (x : QCCirc 2) : H2 * emb01 x = emb01 x * H2 := comm_w2_emb01 .H x

/-! ### 3. Figure 4 Equations `(12)–(18)` and Basic 3-Qubit Identities in `QCCirc 3` -/

lemma CZ02_eq : CZ02 = of CZ_02 hasType_CZ_02 := by
  change s12 * emb01 q2_CZ * s12 = _
  unfold CZ_02
  rw [of_chain_three (ht12 .swap) (ht01 .CZ) (ht12 .swap) hasType_CZ_02]
  rw [q2_CZ, emb01_of .CZ, s12_eq_emb12, q2_swap, emb12_of .swap]

lemma CH02_eq : CH02 = of CH_02 hasType_CH_02 := by
  change s12 * emb01 q2_CH * s12 = _
  unfold CH_02
  rw [of_chain_three (ht12 .swap) (ht01 .CH) (ht12 .swap) hasType_CH_02]
  rw [q2_CH, emb01_of .CH, s12_eq_emb12, q2_swap, emb12_of .swap]

lemma CZW02_eq : emb02 q2_CZ_tw = of CZ_W02 hasType_CZ_W02 := by
  have htw : q2_CZ_tw = of CZ_top_white hasType_CZ_top_white := by
    unfold q2_CZ_tw CZ_top_white
    exact (of_chain_three (.par hasType_X .id1) .CZ (.par hasType_X .id1) hasType_CZ_top_white).symm
  change s12 * emb01 q2_CZ_tw * s12 = _
  rw [htw, emb01_of hasType_CZ_top_white, s12_eq_emb12, q2_swap, emb12_of .swap]
  exact (of_chain_three (ht12 .swap) (ht01 hasType_CZ_top_white) (ht12 .swap) hasType_CZ_W02).symm

lemma ZX012_eq : ZX012 = CZ02 * CH12 * CZ02 * CH12 := by
  unfold ZX012 mcZX2
  rw [of_chain_four (ht12 .CH) hasType_CZ_02 (ht12 .CH) hasType_CZ_02 hasType_mcZX2]
  rw [← CZ02_eq, ← emb12_of .CH]; rfl

lemma XZ012_eq : XZ012 = CH12 * CZ02 * CH12 * CZ02 := by
  unfold XZ012 mcXZ2
  rw [of_chain_four hasType_CZ_02 (ht12 .CH) hasType_CZ_02 (ht12 .CH) hasType_mcXZ2]
  rw [← CZ02_eq, ← emb12_of .CH]; rfl

/-- Figure 4 Eq `(12)`: `CZ12 * CZ01 = CZ01 * CZ12`. -/
lemma eq12_3 : CZ12 * CZ01 = CZ01 * CZ12 := by
  change emb12 q2_CZ * emb01 q2_CZ = emb01 q2_CZ * emb12 q2_CZ
  rw [q2_CZ, emb01_of .CZ, emb12_of .CZ]
  exact Quotient.sound qc_CZ_id1_comm_id1_CZ

/-- Figure 4 Eq `(13)`: `CH12 * CZ01 = CZ01 * CH12`. -/
lemma eq13_3 : CH12 * CZ01 = CZ01 * CH12 := by
  change emb12 q2_CH * emb01 q2_CZ = emb01 q2_CZ * emb12 q2_CH
  rw [q2_CH, q2_CZ, emb01_of .CZ, emb12_of .CH]
  exact Quotient.sound qc_CZ_id1_comm_id1_CH

/-- Figure 4 Eq `(14)`: `ZX012 = CZ12 * CH02 * CZ12 * CH02`. -/
lemma eq14_3 : ZX012 = CZ12 * CH02 * CZ12 * CH02 := by
  have h14 : QCEqv 3 mcZX2 (.seq (.par .id1 .CZ) (.seq CH_02 (.seq (.par .id1 .CZ) CH_02))) := by
    simpa [mcZX2, chain] using QCEqv.eq14
  have hq := (of_eq_iff hasType_mcZX2
    (.seq (ht12 .CZ) (.seq hasType_CH_02 (.seq (ht12 .CZ) hasType_CH_02)))).mpr h14
  rw [of_seq (ht12 .CZ) (.seq hasType_CH_02 (.seq (ht12 .CZ) hasType_CH_02)),
      of_seq hasType_CH_02 (.seq (ht12 .CZ) hasType_CH_02),
      of_seq (ht12 .CZ) hasType_CH_02, ← CH02_eq, ← emb12_of .CZ] at hq
  change ZX012 = CZ12 * (CH02 * (CZ12 * CH02)) at hq
  simpa [mul_assoc] using hq

/-- Figure 4 Eq `(15)`: `ZX012 * ZX012 = CZ01`. -/
lemma eq15_3 : ZX012 * ZX012 = CZ01 := by
  change of mcZX2 hasType_mcZX2 * of mcZX2 hasType_mcZX2 = emb01 q2_CZ
  rw [q2_CZ, emb01_of .CZ]
  exact Quotient.sound qc_mcZX2_sq

/-- Figure 4 Eq `(16)`: `emb02 q2_CZ_tw` commutes with `CH12 * CZ02 * CH12`. -/
lemma eq16_3 :
    (CH12 * CZ02 * CH12) * emb02 q2_CZ_tw = emb02 q2_CZ_tw * (CH12 * CZ02 * CH12) := by
  rw [CZW02_eq, CZ02_eq]
  change (emb12 q2_CH * of CZ_02 hasType_CZ_02 * emb12 q2_CH) * of CZ_W02 hasType_CZ_W02 =
    of CZ_W02 hasType_CZ_W02 * (emb12 q2_CH * of CZ_02 hasType_CZ_02 * emb12 q2_CH)
  rw [q2_CH, emb12_of .CH]
  have h16 : QCEqv 3
      (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) CZ_W02)))
      (.seq CZ_W02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH)))) := by
    simpa [chain] using QCEqv.eq16
  have hq := (of_eq_iff
    (.seq (ht12 .CH) (.seq hasType_CZ_02 (.seq (ht12 .CH) hasType_CZ_W02)))
    (.seq hasType_CZ_W02 (.seq (ht12 .CH) (.seq hasType_CZ_02 (ht12 .CH))))).mpr h16
  rw [of_seq (ht12 .CH) (.seq hasType_CZ_02 (.seq (ht12 .CH) hasType_CZ_W02)),
      of_seq hasType_CZ_02 (.seq (ht12 .CH) hasType_CZ_W02),
      of_seq (ht12 .CH) hasType_CZ_W02,
      of_seq hasType_CZ_W02 (.seq (ht12 .CH) (.seq hasType_CZ_02 (ht12 .CH))),
      of_seq (ht12 .CH) (.seq hasType_CZ_02 (ht12 .CH)),
      of_seq hasType_CZ_02 (ht12 .CH)] at hq
  simpa [mul_assoc] using hq

/-- Figure 4 Eq `(17)`: `emb02 q2_CZ_tw` commutes with `CH12 * CH01 * CH12`. -/
lemma eq17_3 :
    (CH12 * CH01 * CH12) * emb02 q2_CZ_tw = emb02 q2_CZ_tw * (CH12 * CH01 * CH12) := by
  rw [CZW02_eq]
  change (emb12 q2_CH * emb01 q2_CH * emb12 q2_CH) * of CZ_W02 hasType_CZ_W02 =
    of CZ_W02 hasType_CZ_W02 * (emb12 q2_CH * emb01 q2_CH * emb12 q2_CH)
  rw [q2_CH, emb01_of .CH, emb12_of .CH]
  have h17 : QCEqv 3
      (.seq (.par .id1 .CH) (.seq (.par .CH .id1) (.seq (.par .id1 .CH) CZ_W02)))
      (.seq CZ_W02 (.seq (.par .id1 .CH) (.seq (.par .CH .id1) (.par .id1 .CH)))) := by
    simpa [chain] using QCEqv.eq17
  have hq := (of_eq_iff
    (.seq (ht12 .CH) (.seq (ht01 .CH) (.seq (ht12 .CH) hasType_CZ_W02)))
    (.seq hasType_CZ_W02 (.seq (ht12 .CH) (.seq (ht01 .CH) (ht12 .CH))))).mpr h17
  rw [of_seq (ht12 .CH) (.seq (ht01 .CH) (.seq (ht12 .CH) hasType_CZ_W02)),
      of_seq (ht01 .CH) (.seq (ht12 .CH) hasType_CZ_W02),
      of_seq (ht12 .CH) hasType_CZ_W02,
      of_seq hasType_CZ_W02 (.seq (ht12 .CH) (.seq (ht01 .CH) (ht12 .CH))),
      of_seq (ht12 .CH) (.seq (ht01 .CH) (ht12 .CH)),
      of_seq (ht01 .CH) (ht12 .CH)] at hq
  simpa [mul_assoc] using hq

/-- Figure 4 Eq `(18)`: `PP12 * CZ01 = CH01 * PP12`. -/
lemma eq18_3 : PP12 * CZ01 = CH01 * PP12 := by
  change emb12 q2_PP * emb01 q2_CZ = emb01 q2_CH * emb12 q2_PP
  rw [q2_PP, q2_CZ, q2_CH, emb01_of .CZ, emb01_of .CH, emb12_of hasType_PP]
  have h18 : QCEqv 3 (.seq (.par .id1 PP) (.par .CZ .id1)) (.seq (.par .CH .id1) (.par .id1 PP)) := by
    simpa [chain] using QCEqv.eq18
  exact Quotient.sound h18

/-! ### 4. Appendix D.2 Equations `(117)–(145)` in `QCCirc 3` (Given `h2 : CompleteAt 2`) -/

lemma X0_sq (h2 : CompleteAt 2) : X0 * X0 = 1 := by
  rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_X0 rep_q2_X0) rep_q2_one (by decide), map_one]
lemma X1_sq (h2 : CompleteAt 2) : X1 * X1 = 1 := by
  rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_X1 rep_q2_X1) rep_q2_one (by decide), map_one]
lemma X2_sq (h2 : CompleteAt 2) : X2 * X2 = 1 := by
  rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_X1 rep_q2_X1) rep_q2_one (by decide), map_one]
lemma CZ01_sq : CZ01 * CZ01 = 1 := by
  dsimp only [CZ01, q2_CZ]; rw [emb01_of .CZ]; exact Quotient.sound qc_CZ_id1_invol
lemma CZ12_sq : CZ12 * CZ12 = 1 := by
  dsimp only [CZ12, q2_CZ]; rw [emb12_of .CZ]; exact Quotient.sound qc_id1_CZ_invol
lemma CZ02_sq : CZ02 * CZ02 = 1 := by
  rw [CZ02_eq]; exact Quotient.sound qc_CZ_02_invol
lemma CH01_sq : CH01 * CH01 = 1 := by
  dsimp only [CH01, q2_CH]; rw [emb01_of .CH]; exact Quotient.sound qc_CH_id1_invol
lemma CH12_sq : CH12 * CH12 = 1 := by
  dsimp only [CH12, q2_CH]; rw [emb12_of .CH]; exact Quotient.sound qc_id1_CH_invol
lemma CH02_sq : CH02 * CH02 = 1 := by
  rw [CH02_eq]; exact Quotient.sound qc_CH_02_invol
lemma PP01_sq (h2 : CompleteAt 2) : PP01 * PP01 = 1 := by
  rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_PP rep_q2_PP) rep_q2_one (by decide), map_one]
lemma PP12_sq (h2 : CompleteAt 2) : PP12 * PP12 = 1 := by
  rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_PP rep_q2_PP) rep_q2_one (by decide), map_one]
lemma PP02_sq (h2 : CompleteAt 2) : PP02 * PP02 = 1 := by
  rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_PP rep_q2_PP) rep_q2_one (by decide), map_one]

/-- **Eq `(117)` & `(118)`**: `ZX012 * XZ012 = 1` and `XZ012 * ZX012 = 1`. -/
theorem eq117 : ZX012 * XZ012 = 1 := Quotient.sound qc_mcZX2_mcXZ2_inv
theorem eq118 : XZ012 * ZX012 = 1 := Quotient.sound qc_mcXZ2_mcZX2_inv

/-- **Eq `(127)`**: `s01 * ZX012 * s01 = ZX012` (control symmetry of `mcZX2`). -/
theorem eq127 : s01 * ZX012 * s01 = ZX012 := by
  rw [s01_eq_emb01, q2_swap, emb01_of .swap]
  have h := (of_eq_iff (hasType_conj (ht01 .swap) hasType_mcZX2) hasType_mcZX2).mpr
    qc_swap_id1_conj_mcZX2
  change of (.seq (.par .swap .id1) (.seq mcZX2 (.par .swap .id1))) _ = of mcZX2 hasType_mcZX2 at h
  rw [of_seq (ht01 .swap) (.seq hasType_mcZX2 (ht01 .swap)), of_seq hasType_mcZX2 (ht01 .swap)] at h
  simpa [ZX012, mul_assoc] using h

/-- **Eq `(124)` & `(125)` & `(126)`**. -/
theorem eq124 : ZX012 = CZ01 * XZ012 := by
  change of mcZX2 hasType_mcZX2 = emb01 q2_CZ * of mcXZ2 hasType_mcXZ2
  rw [q2_CZ, emb01_of .CZ]; exact Quotient.sound qc_mcZX2_eq_CZ_mcXZ2

theorem eq125 : ZX012 * CZ01 = CZ01 * ZX012 := by
  change of mcZX2 hasType_mcZX2 * emb01 q2_CZ = emb01 q2_CZ * of mcZX2 hasType_mcZX2
  rw [q2_CZ, emb01_of .CZ]; exact Quotient.sound qc_mcZX2_comm_CZ_id1

theorem eq126 : XZ012 * Z2 * ZX012 = CZ01 * Z2 := by
  have hZ2 : Z2 = of (.par (idN 2) .Z) (.par (hasType_idN 2) .Z) := by
    dsimp only [Z2, q2_Z1]; rw [emb12_of (.par .id1 .Z), of_eq_iff]
    have h1 : PROPEqv 3 (.par .id1 (.par .id1 .Z)) (.par (.par .id1 .id1) .Z) :=
      .symm (.par_assoc .id1 .id1 .Z)
    have h2 : PROPEqv 2 (.par .id1 .id1) (idN 2) :=
      .par_cong (.symm (.empty_left .id1)) (.refl .id1)
    exact .prop (.trans h1 (.par_cong h2 (.refl .Z)))
  rw [hZ2]
  change of mcXZ2 hasType_mcXZ2 * of (.par (idN 2) .Z) (.par (hasType_idN 2) .Z) *
      of mcZX2 hasType_mcZX2 = emb01 q2_CZ * of (.par (idN 2) .Z) (.par (hasType_idN 2) .Z)
  rw [q2_CZ, emb01_of .CZ]
  have h := (of_eq_iff (.seq hasType_mcXZ2 (.seq (.par (hasType_idN 2) .Z) hasType_mcZX2))
    (.seq (ht01 .CZ) (.par (hasType_idN 2) .Z))).mpr qc_mcXZ2_conj_id2_Z
  rw [of_seq hasType_mcXZ2 (.seq (.par (hasType_idN 2) .Z) hasType_mcZX2),
      of_seq (.par (hasType_idN 2) .Z) hasType_mcZX2,
      of_seq (ht01 .CZ) (.par (hasType_idN 2) .Z)] at h
  simpa [mul_assoc] using h

/-- **Eq `(123)`**: `Z2 * ZX012 = XZ012 * Z2`. -/
theorem eq123 : Z2 * ZX012 = XZ012 * Z2 := by
  calc Z2 * ZX012 = (ZX012 * XZ012) * Z2 * ZX012 := by rw [eq117, one_mul]
    _ = ZX012 * (XZ012 * Z2 * ZX012) := by group
    _ = ZX012 * (CZ01 * Z2) := by rw [eq126]
    _ = (ZX012 * CZ01) * Z2 := by group
    _ = (CZ01 * ZX012) * Z2 := by rw [eq125]
    _ = (CZ01 * (CZ01 * XZ012)) * Z2 := by rw [eq124]
    _ = ((CZ01 * CZ01) * XZ012) * Z2 := by group
    _ = XZ012 * Z2 := by rw [CZ01_sq, one_mul]

/-- **Eq `(130)` (3-qubit `PP` composition!)**: `PP01 * PP12 = PP02`! -/
theorem eq130 (h2 : CompleteAt 2) : PP01 * PP12 = PP02 := by
  have hs01 : q2_swap = (q2_H0 * q2_H1 * q2_CZ) * (q2_H0 * q2_H1 * q2_CZ) * (q2_H0 * q2_H1 * q2_CZ) := by
    apply eq2_of_rep h2 rep_q2_swap
    · set fA := mulF 4 (mulF 4 f2_H0 f2_H1) f2_CZ
      have hA : FunRepresents fA (q2_H0 * q2_H1 * q2_CZ).evalMat :=
        rep_q2_mul (rep_q2_mul rep_q2_H0 rep_q2_H1) rep_q2_CZ
      exact rep_q2_mul (rep_q2_mul hA hA) hA
    · decide
  have hsw_PP : q2_swap * q2_PP =
      (q2_H0 * q2_Z1 * q2_CH) * (q2_H0 * q2_Z1 * q2_CH) * (q2_H0 * q2_Z1 * q2_CH) := by
    apply eq2_of_rep h2 (rep_q2_mul rep_q2_swap rep_q2_PP)
    · set fB := mulF 4 (mulF 4 f2_H0 f2_Z1) f2_CH
      have hB : FunRepresents fB (q2_H0 * q2_Z1 * q2_CH).evalMat :=
        rep_q2_mul (rep_q2_mul rep_q2_H0 rep_q2_Z1) rep_q2_CH
      exact rep_q2_mul (rep_q2_mul hB hB) hB
    · decide
  have hPP12_H1 : PP12 * H1 = Z1 * PP12 := by
    rw [H1_eq_emb12, Z1_eq_emb12, ← map_mul, ← map_mul]
    congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_PP rep_q2_H0) (rep_q2_mul rep_q2_Z0 rep_q2_PP) (by decide)
  have hstep : PP12 * (H0 * H1 * CZ01) = (H0 * Z1 * CH01) * PP12 := by
    calc PP12 * (H0 * H1 * CZ01)
        = (PP12 * H0) * H1 * CZ01 := by group
      _ = (H0 * PP12) * H1 * CZ01 := by rw [← H0_comm_emb12 q2_PP]
      _ = H0 * (PP12 * H1) * CZ01 := by group
      _ = H0 * (Z1 * PP12) * CZ01 := by rw [hPP12_H1]
      _ = H0 * Z1 * (PP12 * CZ01) := by group
      _ = (H0 * Z1 * CH01) * PP12 := by rw [eq18_3]; group
  have hpush3 : PP12 * s01 = (s01 * PP01) * PP12 := by
    have hL : s01 = (H0 * H1 * CZ01) * (H0 * H1 * CZ01) * (H0 * H1 * CZ01) := by
      rw [s01_eq_emb01, hs01]; simp only [map_mul]
    have hR : s01 * PP01 = (H0 * Z1 * CH01) * (H0 * Z1 * CH01) * (H0 * Z1 * CH01) := by
      rw [s01_eq_emb01, ← map_mul, hsw_PP]; simp only [map_mul]
    rw [hR, hL]
    set A := H0 * H1 * CZ01
    set B := H0 * Z1 * CH01
    have hst : PP12 * A = B * PP12 := hstep
    calc PP12 * (A * A * A) = (PP12 * A) * (A * A) := by group
      _ = (B * PP12) * (A * A) := by rw [hst]
      _ = B * (PP12 * A) * A := by group
      _ = B * (B * PP12) * A := by rw [hst]
      _ = B * B * (PP12 * A) := by group
      _ = B * B * (B * PP12) := by rw [hst]
      _ = B * B * B * PP12 := by group
  calc PP01 * PP12 = (s01 * s01) * PP01 * PP12 := by rw [s01_sq, one_mul]
    _ = s01 * ((s01 * PP01) * PP12) := by group
    _ = s01 * (PP12 * s01) := by rw [← hpush3]
    _ = s01 * PP12 * s01 := by group
    _ = PP02 := s01_conj_emb12 q2_PP

lemma PP12_mul_PP01 (h2 : CompleteAt 2) : PP12 * PP01 = PP02 := by
  have h := eq130 h2
  calc PP12 * PP01 = PP12 * PP01 * (PP02 * PP02) := by rw [PP02_sq h2, mul_one]
    _ = PP12 * PP01 * ((PP01 * PP12) * PP02) := by rw [← h]
    _ = PP12 * ((PP01 * PP01) * PP12) * PP02 := by group
    _ = (PP12 * PP12) * PP02 := by rw [PP01_sq h2, one_mul]
    _ = PP02 := by rw [PP12_sq h2, one_mul]

/-- **Eq `(131)`**: `emb01 q2_CZ_tw * CZ12 = CZ12 * emb01 q2_CZ_tw`. -/
theorem eq131 (h2 : CompleteAt 2) : emb01 q2_CZ_tw * CZ12 = CZ12 * emb01 q2_CZ_tw := by
  have h6 : q2_CZ_tw = q2_Z1 * q2_CZ :=
    eq2_of_rep h2 rep_q2_CZ_tw (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (by decide)
  rw [h6, map_mul]
  have hZ1_CZ12 : Z1 * CZ12 = CZ12 * Z1 := by
    rw [Z1_eq_emb12, ← map_mul, ← map_mul]
    congr 1; exact eq2_of_rep h2 (rep_q2_mul rep_q2_Z0 rep_q2_CZ) (rep_q2_mul rep_q2_CZ rep_q2_Z0) (by decide)
  calc Z1 * CZ01 * CZ12 = Z1 * (CZ12 * CZ01) := by rw [mul_assoc, ← eq12_3]
    _ = CZ12 * Z1 * CZ01 := by rw [← mul_assoc, hZ1_CZ12]
    _ = CZ12 * (Z1 * CZ01) := by group

/-- **Eq `(132)`**: `emb01 q2_CZ_tw * CH12 = CH12 * emb01 q2_CZ_tw`. -/
theorem eq132 : emb01 q2_CZ_tw * CH12 = CH12 * emb01 q2_CZ_tw := by
  unfold q2_CZ_tw; rw [map_mul, map_mul]
  calc X0 * CZ01 * X0 * CH12 = X0 * CZ01 * (X0 * CH12) := by group
    _ = X0 * (CZ01 * CH12) * X0 := by rw [X0_comm_emb12 q2_CH]; group
    _ = (X0 * CH12) * CZ01 * X0 := by rw [← eq13_3]; group
    _ = CH12 * X0 * CZ01 * X0 := by rw [X0_comm_emb12 q2_CH]
    _ = CH12 * (X0 * CZ01 * X0) := by group

lemma PP12_conj_CZ01 (h2 : CompleteAt 2) : PP12 * CZ01 * PP12 = CH01 := by
  rw [eq18_3, mul_assoc, PP12_sq h2, mul_one]

lemma PP12_conj_CZ02 (h2 : CompleteAt 2) : PP12 * CZ02 * PP12 = CH02 := by
  have hsPP : s12 * PP12 * s12 = PP12 := by
    rw [s12_eq_emb12, ← map_mul, ← map_mul]
    congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_PP) rep_q2_swap) rep_q2_PP (by decide)
  calc PP12 * CZ02 * PP12
      = (s12 * PP12 * s12) * (s12 * CZ01 * s12) * (s12 * PP12 * s12) := by rw [hsPP]; rfl
    _ = s12 * (PP12 * CZ01 * PP12) * s12 := by
          calc s12 * PP12 * s12 * (s12 * CZ01 * s12) * (s12 * PP12 * s12)
              = s12 * PP12 * (s12 * s12) * CZ01 * (s12 * s12) * PP12 * s12 := by group
            _ = s12 * (PP12 * CZ01 * PP12) * s12 := by rw [s12_sq]; group
    _ = s12 * CH01 * s12 := by rw [PP12_conj_CZ01 h2]
    _ = CH02 := rfl

lemma CZ01_comm_CZ02 : CZ01 * CZ02 = CZ02 * CZ01 := by
  dsimp only [CZ01, q2_CZ]; rw [CZ02_eq, emb01_of .CZ]; exact Quotient.sound qc_CZ_id1_comm_CZ_02

lemma s12_conj_CH12 : s12 * CH12 * s12 = CH21 := by
  change s12 * emb12 q2_CH * s12 = emb12 (q2_swap * q2_CH * q2_swap)
  rw [s12_eq_emb12, ← map_mul, ← map_mul]

/-- **Eq `(133)`**: `CH01 * CH02 = CH02 * CH01`. -/
theorem eq133 (h2 : CompleteAt 2) : CH01 * CH02 = CH02 * CH01 := by
  rw [← PP12_conj_CZ01 h2, ← PP12_conj_CZ02 h2]
  calc PP12 * CZ01 * PP12 * (PP12 * CZ02 * PP12)
      = PP12 * CZ01 * (PP12 * PP12) * CZ02 * PP12 := by group
    _ = PP12 * (CZ01 * CZ02) * PP12 := by rw [PP12_sq h2]; group
    _ = PP12 * (CZ02 * CZ01) * PP12 := by rw [CZ01_comm_CZ02]
    _ = PP12 * CZ02 * (PP12 * PP12) * CZ01 * PP12 := by rw [PP12_sq h2]; group
    _ = PP12 * CZ02 * PP12 * (PP12 * CZ01 * PP12) := by group

/-- **Eq `(134)`**: `emb01 q2_CH_tw * CH02 = CH02 * emb01 q2_CH_tw`. -/
theorem eq134 (h2 : CompleteAt 2) : emb01 q2_CH_tw * CH02 = CH02 * emb01 q2_CH_tw := by
  have hcz : emb01 q2_CZ_tw * CZ02 = CZ02 * emb01 q2_CZ_tw := by
    have h6 : q2_CZ_tw = q2_Z1 * q2_CZ :=
      eq2_of_rep h2 rep_q2_CZ_tw (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (by decide)
    rw [h6, map_mul]
    calc Z1 * CZ01 * CZ02 = Z1 * (CZ02 * CZ01) := by rw [mul_assoc, CZ01_comm_CZ02]
      _ = (Z1 * CZ02) * CZ01 := by group
      _ = (CZ02 * Z1) * CZ01 := by rw [Z1_comm_emb02 q2_CZ]
      _ = CZ02 * (Z1 * CZ01) := by group
  have hPP_tw : PP12 * emb01 q2_CZ_tw * PP12 = emb01 q2_CH_tw := by
    unfold q2_CZ_tw q2_CH_tw; rw [map_mul, map_mul, map_mul, map_mul]
    calc PP12 * (X0 * CZ01 * X0) * PP12
        = (PP12 * X0) * CZ01 * (X0 * PP12) := by group
      _ = (X0 * PP12) * CZ01 * (PP12 * X0) := by rw [← X0_comm_emb12 q2_PP]
      _ = X0 * (PP12 * CZ01 * PP12) * X0 := by group
      _ = X0 * CH01 * X0 := by rw [PP12_conj_CZ01 h2]
  rw [← hPP_tw, ← PP12_conj_CZ02 h2]
  calc PP12 * emb01 q2_CZ_tw * PP12 * (PP12 * CZ02 * PP12)
      = PP12 * emb01 q2_CZ_tw * (PP12 * PP12) * CZ02 * PP12 := by group
    _ = PP12 * (emb01 q2_CZ_tw * CZ02) * PP12 := by rw [PP12_sq h2]; group
    _ = PP12 * (CZ02 * emb01 q2_CZ_tw) * PP12 := by rw [hcz]
    _ = PP12 * CZ02 * (PP12 * PP12) * emb01 q2_CZ_tw * PP12 := by rw [PP12_sq h2]; group
    _ = PP12 * CZ02 * PP12 * (PP12 * emb01 q2_CZ_tw * PP12) := by group

/-- **Eq `(135)`**: `CH02 * CH12 = CH12 * CH02`. -/
theorem eq135 (h2 : CompleteAt 2) : CH02 * CH12 = CH12 * CH02 := by
  have hPP_CH : q2_PP * q2_CH * q2_PP = q2_CH_up :=
    eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_CH) rep_q2_PP) rep_q2_CH_up (by decide)
  have h1 : PP12 * CH12 * PP12 = CH21 := by
    rw [← map_mul, ← map_mul, hPP_CH]
  have hcomm : CZ02 * CH21 = CH21 * CZ02 := by
    have h13 := congrArg (fun u => s12 * u * s12) eq13_3
    have hL : s12 * (CH12 * CZ01) * s12 = CH21 * CZ02 := by
      calc s12 * (CH12 * CZ01) * s12
          = s12 * CH12 * (s12 * s12) * CZ01 * s12 := by rw [s12_sq]; group
        _ = (s12 * CH12 * s12) * (s12 * CZ01 * s12) := by group
        _ = CH21 * CZ02 := by rw [s12_conj_CH12]; rfl
    have hR : s12 * (CZ01 * CH12) * s12 = CZ02 * CH21 := by
      calc s12 * (CZ01 * CH12) * s12
          = s12 * CZ01 * (s12 * s12) * CH12 * s12 := by rw [s12_sq]; group
        _ = (s12 * CZ01 * s12) * (s12 * CH12 * s12) := by group
        _ = CZ02 * CH21 := by rw [s12_conj_CH12]; rfl
    rw [hL, hR] at h13
    exact h13.symm
  have hPP_CH21 : PP12 * CH21 * PP12 = CH12 := by
    rw [← h1]
    calc PP12 * (PP12 * CH12 * PP12) * PP12 = (PP12 * PP12) * CH12 * (PP12 * PP12) := by group
      _ = CH12 := by rw [PP12_sq h2]; group
  rw [← PP12_conj_CZ02 h2, ← hPP_CH21]
  calc PP12 * CZ02 * PP12 * (PP12 * CH21 * PP12)
      = PP12 * CZ02 * (PP12 * PP12) * CH21 * PP12 := by group
    _ = PP12 * (CZ02 * CH21) * PP12 := by rw [PP12_sq h2]; group
    _ = PP12 * (CH21 * CZ02) * PP12 := by rw [hcomm]
    _ = PP12 * CH21 * (PP12 * PP12) * CZ02 * PP12 := by rw [PP12_sq h2]; group
    _ = PP12 * CH21 * PP12 * (PP12 * CZ02 * PP12) := by group

/-- **Eq `(136)`**: positive + negative control merge for `mcZX2`:
`(X0 * ZX012 * X0) * ZX012 = emb12 q2_mcZX1`! -/
theorem eq136 (h2 : CompleteAt 2) : (X0 * ZX012 * X0) * ZX012 = emb12 q2_mcZX1 := by
  have hW : X0 * CZ02 * X0 = Z2 * CZ02 := by
    rw [X0_eq_emb02, Z2_eq_emb02, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_X0 rep_q2_CZ) rep_q2_X0)
      (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (by decide)
  have hmc1 : q2_mcZX1 = q2_Z1 * q2_CH * q2_Z1 * q2_CH :=
    eq2_of_rep h2 rep_q2_mcZX1
      (rep_q2_mul (rep_q2_mul (rep_q2_mul rep_q2_Z1 rep_q2_CH) rep_q2_Z1) rep_q2_CH) (by decide)
  have hZ2_CZ02 : Z2 * CZ02 = CZ02 * Z2 := by
    rw [Z2_eq_emb02, ← map_mul, ← map_mul]
    congr 1; exact eq2_of_rep h2 (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (rep_q2_mul rep_q2_CZ rep_q2_Z1) (by decide)
  have hW_ZX : X0 * ZX012 * X0 = (Z2 * CZ02) * CH12 * (Z2 * CZ02) * CH12 := by
    rw [ZX012_eq]
    have hxc : X0 * CH12 * X0 = CH12 := by
      rw [X0_comm_emb12 q2_CH, mul_assoc, X0_sq h2, mul_one]
    calc X0 * (CZ02 * CH12 * CZ02 * CH12) * X0
        = (X0 * CZ02 * X0) * (X0 * CH12 * X0) * (X0 * CZ02 * X0) * (X0 * CH12 * X0) := by
            calc X0 * (CZ02 * CH12 * CZ02 * CH12) * X0
                = X0 * CZ02 * (X0 * X0) * CH12 * (X0 * X0) * CZ02 * (X0 * X0) * CH12 * X0 := by rw [X0_sq h2]; group
              _ = _ := by group
      _ = (Z2 * CZ02) * CH12 * (Z2 * CZ02) * CH12 := by rw [hW, hxc]
  rw [hW_ZX]
  calc (Z2 * CZ02) * CH12 * (Z2 * CZ02) * CH12 * ZX012
      = Z2 * CZ02 * CH12 * Z2 * (CZ02 * CH12 * (CZ02 * CH12 * CZ02 * CH12)) := by rw [ZX012_eq]; group
    _ = Z2 * CZ02 * CH12 * (Z2 * ZX012) * CZ02 * CH12 := by rw [ZX012_eq]; group
    _ = Z2 * CZ02 * CH12 * (XZ012 * Z2) * CZ02 * CH12 := by rw [eq123]
    _ = Z2 * CZ02 * CH12 * (CH12 * CZ02 * CH12 * CZ02) * Z2 * CZ02 * CH12 := by rw [XZ012_eq]; group
    _ = Z2 * CZ02 * (CH12 * CH12) * CZ02 * CH12 * (CZ02 * Z2 * CZ02) * CH12 := by group
    _ = Z2 * (CZ02 * CZ02) * CH12 * (Z2 * (CZ02 * CZ02)) * CH12 := by
          rw [CH12_sq, mul_one, ← hZ2_CZ02]; group
    _ = Z2 * CH12 * Z2 * CH12 := by rw [CZ02_sq]; group
    _ = emb12 q2_mcZX1 := by rw [hmc1]; simp only [map_mul]

/-- **Eq `(138)`**: positive + negative control merge for `mcXZ2`. -/
theorem eq138 (h2 : CompleteAt 2) : (X0 * XZ012 * X0) * XZ012 = emb12 q2_mcXZ1 := by
  have hinv_mc1 : (q2_mcZX1)⁻¹ = q2_mcXZ1 :=
    inv_eq_of_mul_eq_one_left (eq2_of_rep h2 (rep_q2_mul rep_q2_mcXZ1 rep_q2_mcZX1) rep_q2_one (by decide))
  have hinv_zx : ZX012⁻¹ = XZ012 := inv_eq_of_mul_eq_one_left eq118
  have hinv_x0 : X0⁻¹ = X0 := inv_eq_of_mul_eq_one_left (X0_sq h2)
  have h1 := congrArg Inv.inv (eq136 h2)
  rw [← map_inv, hinv_mc1] at h1
  have h2' : ((X0 * ZX012 * X0) * ZX012)⁻¹ = XZ012 * (X0 * XZ012 * X0) := by
    simp only [mul_inv_rev, hinv_zx, hinv_x0, mul_assoc]
  rw [h2'] at h1
  have h3 := congrArg (fun u => X0 * u * X0) h1
  have hR : X0 * emb12 q2_mcXZ1 * X0 = emb12 q2_mcXZ1 := by
    rw [X0_comm_emb12, mul_assoc, X0_sq h2, mul_one]
  rw [hR] at h3
  have hL : (X0 * XZ012 * X0) * XZ012 = X0 * (XZ012 * (X0 * XZ012 * X0)) * X0 := by
    calc (X0 * XZ012 * X0) * XZ012 = (X0 * XZ012 * X0) * XZ012 * (X0 * X0) := by rw [X0_sq h2, mul_one]
      _ = X0 * (XZ012 * (X0 * XZ012 * X0)) * X0 := by group
  rw [hL, h3]

/-- **Eq `(142)`**: `emb01 q2_CZ_tw * ZX012 = ZX012 * emb01 q2_CZ_tw`. -/
theorem eq142 (h2 : CompleteAt 2) : emb01 q2_CZ_tw * ZX012 = ZX012 * emb01 q2_CZ_tw := by
  have hcz : emb01 q2_CZ_tw * CZ02 = CZ02 * emb01 q2_CZ_tw := by
    have h6 : q2_CZ_tw = q2_Z1 * q2_CZ :=
      eq2_of_rep h2 rep_q2_CZ_tw (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (by decide)
    rw [h6, map_mul]
    calc Z1 * CZ01 * CZ02 = Z1 * (CZ02 * CZ01) := by rw [mul_assoc, CZ01_comm_CZ02]
      _ = (Z1 * CZ02) * CZ01 := by group
      _ = (CZ02 * Z1) * CZ01 := by rw [Z1_comm_emb02 q2_CZ]
      _ = CZ02 * (Z1 * CZ01) := by group
  rw [ZX012_eq]
  calc emb01 q2_CZ_tw * (CZ02 * CH12 * CZ02 * CH12)
      = (emb01 q2_CZ_tw * CZ02) * CH12 * CZ02 * CH12 := by group
    _ = CZ02 * (emb01 q2_CZ_tw * CH12) * CZ02 * CH12 := by rw [hcz]; group
    _ = CZ02 * CH12 * (emb01 q2_CZ_tw * CZ02) * CH12 := by rw [eq132]; group
    _ = CZ02 * CH12 * CZ02 * (emb01 q2_CZ_tw * CH12) := by rw [hcz]; group
    _ = CZ02 * CH12 * CZ02 * CH12 * emb01 q2_CZ_tw := by rw [eq132]; group

/-- **Eq `(139)` (3-qubit commutation of opposite-color controlled `ZX`!)**:
`ZX012` commutes with `X0 * (s12 * ZX012 * s12) * X0`! -/
theorem eq139 (h2 : CompleteAt 2) :
    ZX012 * (X0 * (s12 * ZX012 * s12) * X0) = (X0 * (s12 * ZX012 * s12) * X0) * ZX012 := by
  have hs12_CZ12 : s12 * CZ12 * s12 = CZ12 := by
    rw [s12_eq_emb12, ← map_mul, ← map_mul]
    congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_CZ) rep_q2_swap) rep_q2_CZ (by decide)
  have hU_eq : s12 * ZX012 * s12 = CZ01 * (CH21 * CZ01 * CH21) := by
    rw [ZX012_eq]
    calc s12 * (CZ02 * CH12 * CZ02 * CH12) * s12
        = (s12 * CZ02 * s12) * (s12 * CH12 * s12) * (s12 * CZ02 * s12) * (s12 * CH12 * s12) := by
            calc s12 * (CZ02 * CH12 * CZ02 * CH12) * s12
                = s12 * CZ02 * (s12 * s12) * CH12 * (s12 * s12) * CZ02 * (s12 * s12) * CH12 * s12 := by rw [s12_sq]; group
              _ = _ := by group
      _ = CZ01 * (CH21 * CZ01 * CH21) := by rw [s12_conj_emb02 q2_CZ, s12_conj_CH12]; group
  have hV_eq : PP12 * emb02 q2_CZ_tw * PP12 = emb02 q2_CH_tw := by
    have hX0_PP : PP12 * X0 = X0 * PP12 := (X0_comm_emb12 q2_PP).symm
    have hL : emb02 q2_CZ_tw = X0 * CZ02 * X0 := by
      rw [X0_eq_emb02, ← map_mul, ← map_mul]; rfl
    have hR : emb02 q2_CH_tw = X0 * CH02 * X0 := by
      rw [X0_eq_emb02, ← map_mul, ← map_mul]; rfl
    rw [hL, hR]
    calc PP12 * (X0 * CZ02 * X0) * PP12
        = (PP12 * X0) * CZ02 * (X0 * PP12) := by group
      _ = (X0 * PP12) * CZ02 * (PP12 * X0) := by rw [hX0_PP]
      _ = X0 * (PP12 * CZ02 * PP12) * X0 := by group
      _ = X0 * CH02 * X0 := by rw [PP12_conj_CZ02 h2]
  have hV_comm_CZ01 : emb02 q2_CH_tw * CZ01 = CZ01 * emb02 q2_CH_tw := by
    have hCH02_CZ01 : CH02 * CZ01 = CZ01 * CH02 := by
      dsimp only [CZ01, q2_CZ]; rw [CH02_eq, emb01_of .CZ]; exact (Quotient.sound qc_CZ_id1_comm_CH_02).symm
    have h6 : q2_CZ_tw = q2_Z1 * q2_CZ :=
      eq2_of_rep h2 rep_q2_CZ_tw (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (by decide)
    have hCH02_tw : CH02 * emb01 q2_CZ_tw = emb01 q2_CZ_tw * CH02 := by
      rw [h6, map_mul]
      calc CH02 * (Z1 * CZ01) = (CH02 * Z1) * CZ01 := by group
        _ = (Z1 * CH02) * CZ01 := by rw [← Z1_comm_emb02 q2_CH]
        _ = Z1 * (CZ01 * CH02) := by rw [mul_assoc, hCH02_CZ01]
        _ = (Z1 * CZ01) * CH02 := by group
    have hV0 : X0 * CH02 * X0 = emb02 q2_CH_tw := by
      rw [X0_eq_emb02, ← map_mul, ← map_mul]; rfl
    have hC0 : X0 * emb01 q2_CZ_tw * X0 = CZ01 := by
      unfold q2_CZ_tw; rw [map_mul, map_mul]
      calc X0 * (X0 * CZ01 * X0) * X0 = (X0 * X0) * CZ01 * (X0 * X0) := by group
        _ = CZ01 := by rw [X0_sq h2]; group
    have hconj := congrArg (fun u => X0 * u * X0) hCH02_tw
    have hL : X0 * (CH02 * emb01 q2_CZ_tw) * X0 = emb02 q2_CH_tw * CZ01 := by
      calc X0 * (CH02 * emb01 q2_CZ_tw) * X0
          = X0 * CH02 * (X0 * X0) * emb01 q2_CZ_tw * X0 := by rw [X0_sq h2]; group
        _ = (X0 * CH02 * X0) * (X0 * emb01 q2_CZ_tw * X0) := by group
        _ = emb02 q2_CH_tw * CZ01 := by rw [hV0, hC0]
    have hR : X0 * (emb01 q2_CZ_tw * CH02) * X0 = CZ01 * emb02 q2_CH_tw := by
      calc X0 * (emb01 q2_CZ_tw * CH02) * X0
          = X0 * emb01 q2_CZ_tw * (X0 * X0) * CH02 * X0 := by rw [X0_sq h2]; group
        _ = (X0 * emb01 q2_CZ_tw * X0) * (X0 * CH02 * X0) := by group
        _ = CZ01 * emb02 q2_CH_tw := by rw [hV0, hC0]
    rw [hL, hR] at hconj; exact hconj
  have hV_comm_mid : emb02 q2_CH_tw * (CH21 * CZ01 * CH21) = (CH21 * CZ01 * CH21) * emb02 q2_CH_tw := by
    have hPP_CH : PP12 * CH12 * PP12 = CH21 := by
      rw [← map_mul, ← map_mul]
      congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_CH) rep_q2_PP) rep_q2_CH_up (by decide)
    have hPP_CH01 : PP12 * CH01 * PP12 = CZ01 := by
      rw [← PP12_conj_CZ01 h2]
      calc PP12 * (PP12 * CZ01 * PP12) * PP12 = (PP12 * PP12) * CZ01 * (PP12 * PP12) := by group
        _ = CZ01 := by rw [PP12_sq h2]; group
    have hconj_mid : PP12 * (CH12 * CH01 * CH12) * PP12 = CH21 * CZ01 * CH21 := by
      calc PP12 * (CH12 * CH01 * CH12) * PP12
          = PP12 * CH12 * (PP12 * PP12) * CH01 * (PP12 * PP12) * CH12 * PP12 := by rw [PP12_sq h2]; group
        _ = (PP12 * CH12 * PP12) * (PP12 * CH01 * PP12) * (PP12 * CH12 * PP12) := by group
        _ = CH21 * CZ01 * CH21 := by rw [hPP_CH, hPP_CH01]
    rw [← hV_eq, ← hconj_mid]
    calc PP12 * emb02 q2_CZ_tw * PP12 * (PP12 * (CH12 * CH01 * CH12) * PP12)
        = PP12 * emb02 q2_CZ_tw * (PP12 * PP12) * (CH12 * CH01 * CH12) * PP12 := by group
      _ = PP12 * (emb02 q2_CZ_tw * (CH12 * CH01 * CH12)) * PP12 := by rw [PP12_sq h2]; group
      _ = PP12 * ((CH12 * CH01 * CH12) * emb02 q2_CZ_tw) * PP12 := by rw [eq17_3]
      _ = PP12 * (CH12 * CH01 * CH12) * (PP12 * PP12) * emb02 q2_CZ_tw * PP12 := by rw [PP12_sq h2]; group
      _ = PP12 * (CH12 * CH01 * CH12) * PP12 * (PP12 * emb02 q2_CZ_tw * PP12) := by group
  have hV_comm_U : emb02 q2_CH_tw * (s12 * ZX012 * s12) = (s12 * ZX012 * s12) * emb02 q2_CH_tw := by
    rw [hU_eq]
    calc emb02 q2_CH_tw * (CZ01 * (CH21 * CZ01 * CH21))
        = (emb02 q2_CH_tw * CZ01) * (CH21 * CZ01 * CH21) := by group
      _ = CZ01 * (emb02 q2_CH_tw * (CH21 * CZ01 * CH21)) := by rw [hV_comm_CZ01]; group
      _ = CZ01 * (CH21 * CZ01 * CH21) * emb02 q2_CH_tw := by rw [hV_comm_mid]; group
  have hC_conj_U : CZ12 * (s12 * ZX012 * s12) * CZ12 = (s12 * ZX012 * s12)⁻¹ := by
    have hCZ12_ZX : CZ12 * ZX012 * CZ12 = ZX012⁻¹ := by
      have hinv : (CZ12 * CH02 * CZ12 * CH02)⁻¹ = CH02 * CZ12 * CH02 * CZ12 := by
        have h1 : CZ12⁻¹ = CZ12 := inv_eq_of_mul_eq_one_left CZ12_sq
        have h2' : CH02⁻¹ = CH02 := inv_eq_of_mul_eq_one_left CH02_sq
        simp only [mul_inv_rev, h1, h2', mul_assoc]
      rw [eq14_3, hinv]
      calc CZ12 * (CZ12 * CH02 * CZ12 * CH02) * CZ12
          = (CZ12 * CZ12) * CH02 * CZ12 * CH02 * CZ12 := by group
        _ = CH02 * CZ12 * CH02 * CZ12 := by rw [CZ12_sq, one_mul]
    calc CZ12 * (s12 * ZX012 * s12) * CZ12
        = (s12 * CZ12 * s12) * (s12 * ZX012 * s12) * (s12 * CZ12 * s12) := by rw [hs12_CZ12]
      _ = s12 * (CZ12 * ZX012 * CZ12) * s12 := by
            calc s12 * CZ12 * s12 * (s12 * ZX012 * s12) * (s12 * CZ12 * s12)
                = s12 * CZ12 * (s12 * s12) * ZX012 * (s12 * s12) * CZ12 * s12 := by group
              _ = _ := by rw [s12_sq]; group
      _ = s12 * ZX012⁻¹ * s12 := by rw [hCZ12_ZX]
      _ = (s12 * ZX012 * s12)⁻¹ := by simp only [mul_inv_rev, s12_inv, mul_assoc]
  set U := s12 * ZX012 * s12
  set V := emb02 q2_CH_tw
  have hV_comm_Uinv : V * U⁻¹ = U⁻¹ * V := by
    calc V * U⁻¹ = U⁻¹ * (U * V) * U⁻¹ := by group
      _ = U⁻¹ * (V * U) * U⁻¹ := by rw [hV_comm_U]
      _ = U⁻¹ * V := by group
  have hCU : CZ12 * U = U⁻¹ * CZ12 := by
    rw [← hC_conj_U]; calc CZ12 * U = CZ12 * U * (CZ12 * CZ12) := by rw [CZ12_sq, mul_one]
      _ = _ := by group
  have hCUinv : CZ12 * U⁻¹ = U * CZ12 := by
    calc CZ12 * U⁻¹ = CZ12 * (CZ12 * U * CZ12) := by rw [hC_conj_U]
      _ = (CZ12 * CZ12) * U * CZ12 := by group
      _ = U * CZ12 := by rw [CZ12_sq, one_mul]
  have hX0_ZX : X0 * ZX012 * X0 = CZ12 * V * CZ12 * V := by
    rw [eq14_3]
    have hX0_CZ12 : X0 * CZ12 * X0 = CZ12 := by
      rw [X0_comm_emb12 q2_CZ, mul_assoc, X0_sq h2, mul_one]
    have hX0_CH02 : X0 * CH02 * X0 = V := by
      unfold V; rw [X0_eq_emb02, ← map_mul, ← map_mul]; rfl
    calc X0 * (CZ12 * CH02 * CZ12 * CH02) * X0
        = (X0 * CZ12 * X0) * (X0 * CH02 * X0) * (X0 * CZ12 * X0) * (X0 * CH02 * X0) := by
            calc X0 * (CZ12 * CH02 * CZ12 * CH02) * X0
                = X0 * CZ12 * (X0 * X0) * CH02 * (X0 * X0) * CZ12 * (X0 * X0) * CH02 * X0 := by rw [X0_sq h2]; group
              _ = _ := by group
      _ = CZ12 * V * CZ12 * V := by rw [hX0_CZ12, hX0_CH02]
  have hmain : (X0 * ZX012 * X0) * U = U * (X0 * ZX012 * X0) := by
    rw [hX0_ZX]
    calc CZ12 * V * CZ12 * V * U
        = CZ12 * V * CZ12 * (V * U) := by group
      _ = CZ12 * V * (CZ12 * U) * V := by rw [hV_comm_U]; group
      _ = CZ12 * (V * U⁻¹) * CZ12 * V := by rw [hCU]; group
      _ = (CZ12 * U⁻¹) * V * CZ12 * V := by rw [hV_comm_Uinv]; group
      _ = U * (CZ12 * V * CZ12 * V) := by rw [hCUinv]; group
  have hconj := congrArg (fun w => X0 * w * X0) hmain
  have hL_c : ZX012 * (X0 * U * X0) = X0 * ((X0 * ZX012 * X0) * U) * X0 := by
    calc ZX012 * (X0 * U * X0) = (X0 * X0) * ZX012 * (X0 * U * X0) := by rw [X0_sq h2, one_mul]
      _ = X0 * ((X0 * ZX012 * X0) * U) * X0 := by group
  have hR_c : (X0 * U * X0) * ZX012 = X0 * (U * (X0 * ZX012 * X0)) * X0 := by
    calc (X0 * U * X0) * ZX012 = (X0 * U * X0) * ZX012 * (X0 * X0) := by rw [X0_sq h2, mul_one]
      _ = X0 * (U * (X0 * ZX012 * X0)) * X0 := by group
  rw [hL_c, hR_c]; exact hconj

/-- **Eq `(140)`**: `ZX012` commutes with `X0 * (s12 * XZ012 * s12) * X0`. -/
theorem eq140 (h2 : CompleteAt 2) :
    ZX012 * (X0 * (s12 * XZ012 * s12) * X0) = (X0 * (s12 * XZ012 * s12) * X0) * ZX012 := by
  have hinv : (X0 * (s12 * ZX012 * s12) * X0)⁻¹ = X0 * (s12 * XZ012 * s12) * X0 := by
    have hzx : ZX012⁻¹ = XZ012 := inv_eq_of_mul_eq_one_left eq118
    have hx0 : X0⁻¹ = X0 := inv_eq_of_mul_eq_one_left (X0_sq h2)
    simp only [mul_inv_rev, hzx, hx0, s12_inv, mul_assoc]
  rw [← hinv]
  set W := X0 * (s12 * ZX012 * s12) * X0
  calc ZX012 * W⁻¹ = W⁻¹ * (W * ZX012) * W⁻¹ := by group
    _ = W⁻¹ * (ZX012 * W) * W⁻¹ := by rw [eq139 h2]
    _ = W⁻¹ * ZX012 := by group

/-- **Eq `(141)`**: `emb12 q2_mcZX1 * XZ012 = X0 * ZX012 * X0`. -/
theorem eq141 (h2 : CompleteAt 2) :
    emb12 q2_mcZX1 * XZ012 = X0 * ZX012 * X0 := by
  rw [← eq136 h2, mul_assoc, eq117, mul_one]

/-- **Eq `(129)`**: `PP12 * emb01 q2_mcZX1 = emb01 q2_mcXZ1 * PP12`! -/
theorem eq129 (h2 : CompleteAt 2) :
    PP12 * emb01 q2_mcZX1 = emb01 q2_mcXZ1 * PP12 := by
  have hL2 : q2_mcZX1 = q2_Z1 * q2_CH * q2_Z1 * q2_CH :=
    eq2_of_rep h2 rep_q2_mcZX1
      (rep_q2_mul (rep_q2_mul (rep_q2_mul rep_q2_Z1 rep_q2_CH) rep_q2_Z1) rep_q2_CH) (by decide)
  have hR2 : q2_mcXZ1 = q2_H1 * q2_CZ * q2_H1 * q2_CZ :=
    eq2_of_rep h2 rep_q2_mcXZ1
      (rep_q2_mul (rep_q2_mul (rep_q2_mul rep_q2_H1 rep_q2_CZ) rep_q2_H1) rep_q2_CZ) (by decide)
  have hPP12_Z1 : PP12 * Z1 = H1 * PP12 := by
    rw [Z1_eq_emb12, H1_eq_emb12, ← map_mul, ← map_mul]
    congr 1; exact eq2_of_rep h2 (rep_q2_mul rep_q2_PP rep_q2_Z0) (rep_q2_mul rep_q2_H0 rep_q2_PP) (by decide)
  have hPP12_CH01 : PP12 * CH01 = CZ01 * PP12 := by
    calc PP12 * CH01 = PP12 * (PP12 * CZ01 * PP12) := by rw [PP12_conj_CZ01 h2]
      _ = (PP12 * PP12) * CZ01 * PP12 := by group
      _ = CZ01 * PP12 := by rw [PP12_sq h2, one_mul]
  rw [hL2, hR2]; simp only [map_mul]
  calc PP12 * (Z1 * CH01 * Z1 * CH01)
      = (PP12 * Z1) * CH01 * Z1 * CH01 := by group
    _ = H1 * (PP12 * CH01) * Z1 * CH01 := by rw [hPP12_Z1]; group
    _ = H1 * CZ01 * (PP12 * Z1) * CH01 := by rw [hPP12_CH01]; group
    _ = H1 * CZ01 * H1 * (PP12 * CH01) := by rw [hPP12_Z1]; group
    _ = H1 * CZ01 * H1 * CZ01 * PP12 := by rw [hPP12_CH01]; group

/-- Conjugating Eq `(14)` by `s12`: `CZ01 * CH21 * CZ01 * CH21 = CZ12 * CH01 * CZ12 * CH01`. -/
lemma s12_conj_eq14 (h2 : CompleteAt 2) :
    CZ01 * CH21 * CZ01 * CH21 = CZ12 * CH01 * CZ12 * CH01 := by
  have hs12_CZ12 : s12 * CZ12 * s12 = CZ12 := by
    rw [s12_eq_emb12, ← map_mul, ← map_mul]
    congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_CZ) rep_q2_swap) rep_q2_CZ (by decide)
  have h14 : CZ02 * CH12 * CZ02 * CH12 = CZ12 * CH02 * CZ12 * CH02 :=
    ZX012_eq.symm.trans eq14_3
  have hc := congrArg (fun u => s12 * u * s12) h14
  have hL : s12 * (CZ02 * CH12 * CZ02 * CH12) * s12 = CZ01 * CH21 * CZ01 * CH21 := by
    calc s12 * (CZ02 * CH12 * CZ02 * CH12) * s12
        = (s12 * CZ02 * s12) * (s12 * CH12 * s12) * (s12 * CZ02 * s12) * (s12 * CH12 * s12) := by
            calc s12 * (CZ02 * CH12 * CZ02 * CH12) * s12
                = s12 * CZ02 * (s12 * s12) * CH12 * (s12 * s12) * CZ02 * (s12 * s12) * CH12 * s12 := by rw [s12_sq]; group
              _ = _ := by group
      _ = CZ01 * CH21 * CZ01 * CH21 := by rw [s12_conj_emb02 q2_CZ, s12_conj_CH12]
  have hR : s12 * (CZ12 * CH02 * CZ12 * CH02) * s12 = CZ12 * CH01 * CZ12 * CH01 := by
    calc s12 * (CZ12 * CH02 * CZ12 * CH02) * s12
        = (s12 * CZ12 * s12) * (s12 * CH02 * s12) * (s12 * CZ12 * s12) * (s12 * CH02 * s12) := by
            calc s12 * (CZ12 * CH02 * CZ12 * CH02) * s12
                = s12 * CZ12 * (s12 * s12) * CH02 * (s12 * s12) * CZ12 * (s12 * s12) * CH02 * s12 := by rw [s12_sq]; group
              _ = _ := by group
      _ = CZ12 * CH01 * CZ12 * CH01 := by rw [hs12_CZ12, s12_conj_emb02 q2_CH]
  rw [hL, hR] at hc
  exact hc

lemma s12_conj_eq14_inv (h2 : CompleteAt 2) :
    CH21 * CZ01 * CH21 * CZ01 = CH01 * CZ12 * CH01 * CZ12 := by
  have hCH21_sq : CH21 * CH21 = 1 := by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_CH_up rep_q2_CH_up) rep_q2_one (by decide), map_one]
  have hi1 : CZ01⁻¹ = CZ01 := inv_eq_of_mul_eq_one_left CZ01_sq
  have hi2 : CH21⁻¹ = CH21 := inv_eq_of_mul_eq_one_left hCH21_sq
  have hi3 : CZ12⁻¹ = CZ12 := inv_eq_of_mul_eq_one_left CZ12_sq
  have hi4 : CH01⁻¹ = CH01 := inv_eq_of_mul_eq_one_left CH01_sq
  have h := congrArg Inv.inv (s12_conj_eq14 h2)
  simpa only [mul_inv_rev, hi1, hi2, hi3, hi4, mul_assoc] using h

lemma PP12_conj_CH01 (h2 : CompleteAt 2) : PP12 * CH01 * PP12 = CZ01 := by
  rw [← PP12_conj_CZ01 h2]
  calc PP12 * (PP12 * CZ01 * PP12) * PP12 = (PP12 * PP12) * CZ01 * (PP12 * PP12) := by group
    _ = CZ01 := by rw [PP12_sq h2]; group

lemma PP12_conj_CH12 (h2 : CompleteAt 2) : PP12 * CH12 * PP12 = CH21 := by
  rw [← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_CH) rep_q2_PP) rep_q2_CH_up (by decide)

/-- **Eq `(146)` (3-qubit case of Figure 8 Eq `(45)`)**:
`CH01_tw * CZ01_ww * CH12_tw * CH01_tw * CH12_tw = CH12_tw * CH01_tw * CH12_tw * CZ01_ww * CH01_tw`. -/
theorem eq146 (h2 : CompleteAt 2) :
    emb01 q2_CH_tw * emb01 q2_CZ_ww * emb12 q2_CH_tw * emb01 q2_CH_tw * emb12 q2_CH_tw =
    emb12 q2_CH_tw * emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CZ_ww * emb01 q2_CH_tw := by
  set A := emb01 q2_CH_tw
  set B := emb01 q2_CZ_ww
  set C := emb12 q2_CH_tw
  have hA : A = X0 * CH01 * X0 := by unfold A q2_CH_tw; rw [map_mul, map_mul]
  have hB : B = X0 * (Z0 * CZ01) * X0 := by
    have h2b : q2_CZ_ww = q2_X0 * (q2_Z0 * q2_CZ) * q2_X0 :=
      eq2_of_rep h2 rep_q2_CZ_ww
        (rep_q2_mul (rep_q2_mul rep_q2_X0 (rep_q2_mul rep_q2_Z0 rep_q2_CZ)) rep_q2_X0) (by decide)
    unfold B; rw [h2b]; simp only [map_mul]
  have hC : C = CH12 * H2 := by
    have h2c : q2_CH_tw = q2_CH * q2_H1 :=
      eq2_of_rep h2 rep_q2_CH_tw (rep_q2_mul rep_q2_CH rep_q2_H1) (by decide)
    unfold C; rw [h2c, map_mul]
  have hC' : C = H2 * CH12 := by
    have h2c : q2_CH_tw = q2_H1 * q2_CH :=
      eq2_of_rep h2 rep_q2_CH_tw (rep_q2_mul rep_q2_H1 rep_q2_CH) (by decide)
    unfold C; rw [h2c, map_mul]
  have hH2_sq : H2 * H2 = 1 := by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_H1 rep_q2_H1) rep_q2_one (by decide), map_one]
  have hC_CH01_C : C * CH01 * C = CH12 * CH01 * CH12 := by
    calc C * CH01 * C = (CH12 * H2) * CH01 * (H2 * CH12) := by rw [← hC, ← hC']
      _ = CH12 * (H2 * CH01) * H2 * CH12 := by group
      _ = CH12 * (CH01 * H2) * H2 * CH12 := by rw [H2_comm_emb01 q2_CH]
      _ = CH12 * CH01 * (H2 * H2) * CH12 := by group
      _ = CH12 * CH01 * CH12 := by rw [hH2_sq]; group
  have hZ0_CH01 : CH01 * Z0 = Z0 * CH01 := by
    rw [← map_mul, ← map_mul]
    congr 1; exact eq2_of_rep h2 (rep_q2_mul rep_q2_CH rep_q2_Z0) (rep_q2_mul rep_q2_Z0 rep_q2_CH) (by decide)
  have hZ0_CZ01 : CZ01 * Z0 = Z0 * CZ01 := by
    rw [← map_mul, ← map_mul]
    congr 1; exact eq2_of_rep h2 (rep_q2_mul rep_q2_CZ rep_q2_Z0) (rep_q2_mul rep_q2_Z0 rep_q2_CZ) (by decide)
  have hM0_mid : CH01 * CZ01 * CH12 * CH01 * CH12 =
      PP12 * (CZ01 * CZ12 * CH01 * CZ12 * CZ01) * PP12 := by
    calc CH01 * CZ01 * CH12 * CH01 * CH12
        = (PP12 * CZ01 * PP12) * (PP12 * CH01 * PP12) * (PP12 * CH21 * PP12) *
            (PP12 * CZ01 * PP12) * (PP12 * CH21 * PP12) := by
            have hP2 : PP12 * CH21 * PP12 = CH12 := by
              rw [← PP12_conj_CH12 h2]
              calc PP12 * (PP12 * CH12 * PP12) * PP12 = (PP12 * PP12) * CH12 * (PP12 * PP12) := by group
                _ = CH12 := by rw [PP12_sq h2]; group
            rw [PP12_conj_CZ01 h2, PP12_conj_CH01 h2, hP2]
      _ = PP12 * (CZ01 * CH01 * CH21 * CZ01 * CH21) * PP12 := by
            calc PP12 * CZ01 * PP12 * (PP12 * CH01 * PP12) * (PP12 * CH21 * PP12) *
                  (PP12 * CZ01 * PP12) * (PP12 * CH21 * PP12)
                = PP12 * CZ01 * (PP12 * PP12) * CH01 * (PP12 * PP12) * CH21 * (PP12 * PP12) *
                    CZ01 * (PP12 * PP12) * CH21 * PP12 := by group
              _ = PP12 * (CZ01 * CH01 * CH21 * CZ01 * CH21) * PP12 := by rw [PP12_sq h2]; group
      _ = PP12 * (CZ01 * CH01 * (CH21 * CZ01 * CH21 * CZ01) * CZ01) * PP12 := by
            rw [← mul_one (CZ01 * CH01 * CH21 * CZ01 * CH21), ← CZ01_sq]; group
      _ = PP12 * (CZ01 * CH01 * (CH01 * CZ12 * CH01 * CZ12) * CZ01) * PP12 := by
            rw [s12_conj_eq14_inv h2]
      _ = PP12 * (CZ01 * (CH01 * CH01) * CZ12 * CH01 * CZ12 * CZ01) * PP12 := by group
      _ = PP12 * (CZ01 * CZ12 * CH01 * CZ12 * CZ01) * PP12 := by rw [CH01_sq]; group
  set M0 := PP12 * (CZ01 * CZ12 * CH01 * CZ12 * CZ01) * PP12
  have hLHS : A * B * C * A * C = X0 * Z0 * M0 * X0 := by
    calc A * B * C * A * C
        = (X0 * CH01 * X0) * (X0 * (Z0 * CZ01) * X0) * C * (X0 * CH01 * X0) * C := by rw [hA, hB]
      _ = X0 * CH01 * (X0 * X0) * Z0 * CZ01 * (X0 * C) * X0 * CH01 * (X0 * C) := by group
      _ = X0 * CH01 * Z0 * CZ01 * (C * X0) * X0 * CH01 * (C * X0) := by
            rw [X0_sq h2, mul_one, X0_comm_emb12 q2_CH_tw]
      _ = X0 * (CH01 * Z0) * CZ01 * C * (X0 * X0) * CH01 * C * X0 := by group
      _ = X0 * Z0 * (CH01 * CZ01 * (C * CH01 * C)) * X0 := by rw [hZ0_CH01, X0_sq h2]; group
      _ = X0 * Z0 * (CH01 * CZ01 * CH12 * CH01 * CH12) * X0 := by rw [hC_CH01_C]; group
      _ = X0 * Z0 * M0 * X0 := by rw [hM0_mid]
  have hZ0_comm_M0 : Z0 * M0 = M0 * Z0 := by
    unfold M0
    calc Z0 * (PP12 * (CZ01 * CZ12 * CH01 * CZ12 * CZ01) * PP12)
        = (Z0 * PP12) * CZ01 * CZ12 * CH01 * CZ12 * CZ01 * PP12 := by group
      _ = PP12 * (Z0 * CZ01) * CZ12 * CH01 * CZ12 * CZ01 * PP12 := by rw [Z0_comm_emb12 q2_PP]; group
      _ = PP12 * CZ01 * (Z0 * CZ12) * CH01 * CZ12 * CZ01 * PP12 := by rw [← hZ0_CZ01]; group
      _ = PP12 * CZ01 * CZ12 * (Z0 * CH01) * CZ12 * CZ01 * PP12 := by rw [Z0_comm_emb12 q2_CZ]; group
      _ = PP12 * CZ01 * CZ12 * CH01 * (Z0 * CZ12) * CZ01 * PP12 := by rw [← hZ0_CH01]; group
      _ = PP12 * CZ01 * CZ12 * CH01 * CZ12 * (Z0 * CZ01) * PP12 := by rw [Z0_comm_emb12 q2_CZ]; group
      _ = PP12 * CZ01 * CZ12 * CH01 * CZ12 * CZ01 * (Z0 * PP12) := by rw [← hZ0_CZ01]; group
      _ = PP12 * (CZ01 * CZ12 * CH01 * CZ12 * CZ01) * PP12 * Z0 := by rw [Z0_comm_emb12 q2_PP]; group
  have hZ0_inv : Z0⁻¹ = Z0 := inv_eq_of_mul_eq_one_left (by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_Z0 rep_q2_Z0) rep_q2_one (by decide), map_one])
  have hX0_inv : X0⁻¹ = X0 := inv_eq_of_mul_eq_one_left (X0_sq h2)
  have hPP12_inv : PP12⁻¹ = PP12 := inv_eq_of_mul_eq_one_left (PP12_sq h2)
  have hCZ01_inv : CZ01⁻¹ = CZ01 := inv_eq_of_mul_eq_one_left CZ01_sq
  have hCZ12_inv : CZ12⁻¹ = CZ12 := inv_eq_of_mul_eq_one_left CZ12_sq
  have hCH01_inv : CH01⁻¹ = CH01 := inv_eq_of_mul_eq_one_left CH01_sq
  have hM0_inv : M0⁻¹ = M0 := by
    unfold M0
    simp only [mul_inv_rev, hPP12_inv, hCZ01_inv, hCZ12_inv, hCH01_inv, mul_assoc]
  have hM_inv : (X0 * Z0 * M0 * X0)⁻¹ = X0 * Z0 * M0 * X0 := by
    calc (X0 * Z0 * M0 * X0)⁻¹ = X0⁻¹ * M0⁻¹ * Z0⁻¹ * X0⁻¹ := by simp only [mul_inv_rev, mul_assoc]
      _ = X0 * (M0 * Z0) * X0 := by rw [hX0_inv, hM0_inv, hZ0_inv]; group
      _ = X0 * (Z0 * M0) * X0 := by rw [← hZ0_comm_M0]
      _ = X0 * Z0 * M0 * X0 := by group
  have hA_inv : A⁻¹ = A := inv_eq_of_mul_eq_one_left (by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_CH_tw rep_q2_CH_tw) rep_q2_one (by decide), map_one])
  have hB_inv : B⁻¹ = B := inv_eq_of_mul_eq_one_left (by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_CZ_ww rep_q2_CZ_ww) rep_q2_one (by decide), map_one])
  have hC_inv : C⁻¹ = C := inv_eq_of_mul_eq_one_left (by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_CH_tw rep_q2_CH_tw) rep_q2_one (by decide), map_one])
  have hRHS : C * A * C * B * A = X0 * Z0 * M0 * X0 := by
    have hi := congrArg Inv.inv hLHS
    rw [hM_inv] at hi
    simpa only [mul_inv_rev, hA_inv, hB_inv, hC_inv, mul_assoc] using hi
  exact hLHS.trans hRHS.symm

/-! ### 5. Appendix D.2 Equation `(147)` (3-Qubit Case of Figure 8 Eq `(46)`) -/

private lemma conj_invol {G : Type*} [Group G] {p a b : G} (hp : p * p = 1) (h : p * a * p = b) :
    p * b * p = a := by
  rw [← h]; calc p * (p * a * p) * p = (p * p) * a * (p * p) := by group
    _ = a := by rw [hp]; group

private lemma s01_conj_CH01 : s01 * CH01 * s01 = CH10 := by
  rw [s01_eq_emb01, ← map_mul, ← map_mul]; rfl

private lemma s01_conj_CH10 : s01 * CH10 * s01 = CH01 := conj_invol s01_sq s01_conj_CH01

private lemma s01_conj_CZ01 (h2 : CompleteAt 2) : s01 * CZ01 * s01 = CZ01 := by
  rw [s01_eq_emb01, ← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_CZ) rep_q2_swap) rep_q2_CZ (by decide)

private lemma s01_conj_PP01 (h2 : CompleteAt 2) : s01 * PP01 * s01 = PP01 := by
  rw [s01_eq_emb01, ← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_PP) rep_q2_swap) rep_q2_PP (by decide)

private lemma s01_conj_X2 : s01 * X2 * s01 = X2 := by
  rw [s01_eq_emb01, ← X2_comm_emb01 q2_swap, mul_assoc, ← s01_eq_emb01, s01_sq, mul_one]

private lemma PP02_conj_CZ01 (h2 : CompleteAt 2) : PP02 * CZ01 * PP02 = CH10 := by
  have h := congrArg (fun u => s01 * u * s01) (PP12_conj_CZ01 h2)
  have hL : s01 * (PP12 * CZ01 * PP12) * s01 = PP02 * CZ01 * PP02 := by
    calc s01 * (PP12 * CZ01 * PP12) * s01
        = (s01 * PP12 * s01) * (s01 * CZ01 * s01) * (s01 * PP12 * s01) := by
            calc s01 * (PP12 * CZ01 * PP12) * s01
                = s01 * PP12 * (s01 * s01) * CZ01 * (s01 * s01) * PP12 * s01 := by rw [s01_sq]; group
              _ = _ := by group
      _ = PP02 * CZ01 * PP02 := by rw [s01_conj_emb12 q2_PP, s01_conj_CZ01 h2]
  rw [hL, s01_conj_CH01] at h; exact h

private lemma PP02_conj_CH10 (h2 : CompleteAt 2) : PP02 * CH10 * PP02 = CZ01 :=
  conj_invol (PP02_sq h2) (PP02_conj_CZ01 h2)

private lemma PP02_conj_CH02 (h2 : CompleteAt 2) : PP02 * CH02 * PP02 = CH20 := by
  rw [← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_CH) rep_q2_PP) rep_q2_CH_up (by decide)

private lemma PP02_conj_Z0 (h2 : CompleteAt 2) : PP02 * Z0 * PP02 = H0 := by
  rw [Z0_eq_emb02, H0_eq_emb02, ← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_Z0) rep_q2_PP) rep_q2_H0 (by decide)

private lemma PP02_conj_Z2 (h2 : CompleteAt 2) : PP02 * Z2 * PP02 = H2 := by
  rw [Z2_eq_emb02, H2_eq_emb02, ← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_Z1) rep_q2_PP) rep_q2_H1 (by decide)

private lemma PP02_conj_CH20_bw (h2 : CompleteAt 2) : PP02 * emb02 q2_CH_up_bw * PP02 = Z0 * CH02 := by
  rw [Z0_eq_emb02, ← map_mul, ← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2
    (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_CH_up_bw) rep_q2_PP)
    (rep_q2_mul rep_q2_Z0 rep_q2_CH) (by decide)

private lemma PP01_conj_CZ02 (h2 : CompleteAt 2) : PP01 * CZ02 * PP01 = CH20 := by
  have h1 : PP12 * CZ02 * PP12 = CH02 := PP12_conj_CZ02 h2
  have h2' : s02 * PP12 * s02 = PP01 := by
    rw [s02_eq_120]
    calc s12 * s01 * s12 * PP12 * (s12 * s01 * s12)
        = s12 * s01 * (s12 * PP12 * s12) * s01 * s12 := by group
      _ = s12 * (s01 * PP12 * s01) * s12 := by
            have hsPP : s12 * PP12 * s12 = PP12 := by
              rw [s12_eq_emb12, ← map_mul, ← map_mul]
              congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_PP) rep_q2_swap) rep_q2_PP (by decide)
            rw [hsPP]; group
      _ = s12 * PP02 * s12 := by rw [s01_conj_emb12 q2_PP]
      _ = PP01 := s12_conj_emb02 q2_PP
  have h3 : s02 * CZ02 * s02 = CZ02 := by
    rw [s02_eq_120]
    calc s12 * s01 * s12 * CZ02 * (s12 * s01 * s12)
        = s12 * (s01 * (s12 * CZ02 * s12) * s01) * s12 := by group
      _ = s12 * (s01 * CZ01 * s01) * s12 := by rw [s12_conj_emb02 q2_CZ]
      _ = s12 * CZ01 * s12 := by rw [s01_conj_CZ01 h2]
      _ = CZ02 := rfl
  have h4 : s02 * CH02 * s02 = CH20 := by
    rw [s02_eq_120]
    calc s12 * s01 * s12 * CH02 * (s12 * s01 * s12)
        = s12 * (s01 * (s12 * CH02 * s12) * s01) * s12 := by group
      _ = s12 * (s01 * CH01 * s01) * s12 := by rw [s12_conj_emb02 q2_CH]
      _ = s12 * CH10 * s12 := by rw [s01_conj_CH01]
      _ = CH20 := rfl
  have hc := congrArg (fun u => s02 * u * s02) h1
  have hs02_sq : s02 * s02 = 1 := by
    rw [s02_eq_012]
    calc s01 * s12 * s01 * (s01 * s12 * s01) = s01 * s12 * (s01 * s01) * s12 * s01 := by group
      _ = s01 * (s12 * s12) * s01 := by rw [s01_sq]; group
      _ = 1 := by rw [s12_sq, mul_one, s01_sq]
  have hL : s02 * (PP12 * CZ02 * PP12) * s02 = PP01 * CZ02 * PP01 := by
    calc s02 * (PP12 * CZ02 * PP12) * s02
        = (s02 * PP12 * s02) * (s02 * CZ02 * s02) * (s02 * PP12 * s02) := by
            calc s02 * (PP12 * CZ02 * PP12) * s02
                = s02 * PP12 * (s02 * s02) * CZ02 * (s02 * s02) * PP12 * s02 := by rw [hs02_sq]; group
              _ = _ := by group
      _ = PP01 * CZ02 * PP01 := by rw [h2', h3]
  rw [hL, h4] at hc; exact hc

private lemma PP01_conj_CH20 (h2 : CompleteAt 2) : PP01 * CH20 * PP01 = CZ02 :=
  conj_invol (PP01_sq h2) (PP01_conj_CZ02 h2)

private lemma PP01_conj_CZ02_bw (h2 : CompleteAt 2) :
    PP01 * emb02 q2_CZ_bw * PP01 = emb02 q2_CH_up_bw := by
  have hL : emb02 q2_CZ_bw = X2 * CZ02 * X2 := by rw [X2_eq_emb02, ← map_mul, ← map_mul]; rfl
  have hR : emb02 q2_CH_up_bw = X2 * CH20 * X2 := by rw [X2_eq_emb02, ← map_mul, ← map_mul]; rfl
  rw [hL, hR]
  calc PP01 * (X2 * CZ02 * X2) * PP01
      = (PP01 * X2) * CZ02 * (X2 * PP01) := by group
    _ = (X2 * PP01) * CZ02 * (PP01 * X2) := by rw [X2_comm_emb01 q2_PP]
    _ = X2 * (PP01 * CZ02 * PP01) * X2 := by group
    _ = X2 * CH20 * X2 := by rw [PP01_conj_CZ02 h2]

private lemma PP01_conj_CH20_bw (h2 : CompleteAt 2) :
    PP01 * emb02 q2_CH_up_bw * PP01 = emb02 q2_CZ_bw :=
  conj_invol (PP01_sq h2) (PP01_conj_CZ02_bw h2)

private lemma PP01_conj_CZ12 (h2 : CompleteAt 2) : PP01 * CZ12 * PP01 = CH21 := by
  have hc := congrArg (fun u => s01 * u * s01) (PP01_conj_CZ02 h2)
  have hL : s01 * (PP01 * CZ02 * PP01) * s01 = PP01 * CZ12 * PP01 := by
    calc s01 * (PP01 * CZ02 * PP01) * s01
        = (s01 * PP01 * s01) * (s01 * CZ02 * s01) * (s01 * PP01 * s01) := by
            calc s01 * (PP01 * CZ02 * PP01) * s01
                = s01 * PP01 * (s01 * s01) * CZ02 * (s01 * s01) * PP01 * s01 := by rw [s01_sq]; group
              _ = _ := by group
      _ = PP01 * CZ12 * PP01 := by rw [s01_conj_PP01 h2, s01_conj_emb02 q2_CZ]
  rw [hL, s01_conj_emb02 q2_CH_up] at hc; exact hc

private lemma PP01_conj_CH21 (h2 : CompleteAt 2) : PP01 * CH21 * PP01 = CZ12 :=
  conj_invol (PP01_sq h2) (PP01_conj_CZ12 h2)

private lemma PP01_conj_CH01 (h2 : CompleteAt 2) : PP01 * CH01 * PP01 = CH10 := by
  rw [← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_CH) rep_q2_PP) rep_q2_CH_up (by decide)

private lemma PP01_conj_CH10 (h2 : CompleteAt 2) : PP01 * CH10 * PP01 = CH01 :=
  conj_invol (PP01_sq h2) (PP01_conj_CH01 h2)

private lemma PP01_conj_Z1 (h2 : CompleteAt 2) : PP01 * Z1 * PP01 = H1 := by
  rw [← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_Z1) rep_q2_PP) rep_q2_H1 (by decide)

private lemma PP01_conj_H1 (h2 : CompleteAt 2) : PP01 * H1 * PP01 = Z1 :=
  conj_invol (PP01_sq h2) (PP01_conj_Z1 h2)

private lemma PP12_conj_CH01_tw (h2 : CompleteAt 2) : PP12 * emb01 q2_CH_tw * PP12 = emb01 q2_CZ_tw := by
  unfold q2_CH_tw q2_CZ_tw; rw [map_mul, map_mul, map_mul, map_mul]
  calc PP12 * (X0 * CH01 * X0) * PP12
      = (PP12 * X0) * CH01 * (X0 * PP12) := by group
    _ = (X0 * PP12) * CH01 * (PP12 * X0) := by rw [← X0_comm_emb12 q2_PP]
    _ = X0 * (PP12 * CH01 * PP12) * X0 := by group
    _ = X0 * CZ01 * X0 := by rw [PP12_conj_CH01 h2]

private lemma PP12_conj_CZ01_tw (h2 : CompleteAt 2) : PP12 * emb01 q2_CZ_tw * PP12 = emb01 q2_CH_tw :=
  conj_invol (PP12_sq h2) (PP12_conj_CH01_tw h2)

private lemma PP12_conj_CH21 (h2 : CompleteAt 2) : PP12 * CH21 * PP12 = CH12 :=
  conj_invol (PP12_sq h2) (PP12_conj_CH12 h2)

private lemma PP12_conj_H2 (h2 : CompleteAt 2) : PP12 * H2 * PP12 = Z2 := by
  rw [← map_mul, ← map_mul]
  congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_PP rep_q2_H1) rep_q2_PP) rep_q2_Z1 (by decide)

/-- Commutation `CZ01 * CH12_tw = CH12_tw * CZ01`. -/
private lemma CZ01_comm_CH12_tw (h2 : CompleteAt 2) : CZ01 * emb12 q2_CH_tw = emb12 q2_CH_tw * CZ01 := by
  have h1 : q2_CH_tw = q2_H1 * q2_CH :=
    eq2_of_rep h2 rep_q2_CH_tw (rep_q2_mul rep_q2_H1 rep_q2_CH) (by decide)
  rw [h1, map_mul]
  calc CZ01 * (H2 * CH12) = (CZ01 * H2) * CH12 := by group
    _ = (H2 * CZ01) * CH12 := by rw [← H2_comm_emb01 q2_CZ]
    _ = H2 * (CZ01 * CH12) := by group
    _ = H2 * (CH12 * CZ01) := by rw [← eq13_3]
    _ = (H2 * CH12) * CZ01 := by group

/-- Commutation `CZ01_bw * CH12 = CH12 * CZ01_bw`. -/
private lemma CZ01_bw_comm_CH12 (h2 : CompleteAt 2) : emb01 q2_CZ_bw * CH12 = CH12 * emb01 q2_CZ_bw := by
  have h1 : q2_CZ_bw = q2_Z0 * q2_CZ :=
    eq2_of_rep h2 rep_q2_CZ_bw (rep_q2_mul rep_q2_Z0 rep_q2_CZ) (by decide)
  rw [h1, map_mul]
  calc Z0 * CZ01 * CH12 = Z0 * (CZ01 * CH12) := by group
    _ = Z0 * (CH12 * CZ01) := by rw [← eq13_3]
    _ = (Z0 * CH12) * CZ01 := by group
    _ = (CH12 * Z0) * CZ01 := by rw [Z0_comm_emb12 q2_CH]
    _ = CH12 * (Z0 * CZ01) := by group

/-- Commutation `CZ01_bw * CH02 = CH02 * CZ01_bw`. -/
private lemma CZ01_bw_comm_CH02 (h2 : CompleteAt 2) : emb01 q2_CZ_bw * CH02 = CH02 * emb01 q2_CZ_bw := by
  have hCH02_CZ01 : CZ01 * CH02 = CH02 * CZ01 := by
    dsimp only [CZ01, q2_CZ]; rw [CH02_eq, emb01_of .CZ]; exact Quotient.sound qc_CZ_id1_comm_CH_02
  have h1 : q2_CZ_bw = q2_Z0 * q2_CZ :=
    eq2_of_rep h2 rep_q2_CZ_bw (rep_q2_mul rep_q2_Z0 rep_q2_CZ) (by decide)
  have hZ0_CH02 : Z0 * CH02 = CH02 * Z0 := by
    rw [Z0_eq_emb02, ← map_mul, ← map_mul]
    congr 1; exact eq2_of_rep h2 (rep_q2_mul rep_q2_Z0 rep_q2_CH) (rep_q2_mul rep_q2_CH rep_q2_Z0) (by decide)
  rw [h1, map_mul]
  calc Z0 * CZ01 * CH02 = Z0 * (CZ01 * CH02) := by group
    _ = Z0 * (CH02 * CZ01) := by rw [hCH02_CZ01]
    _ = (Z0 * CH02) * CZ01 := by group
    _ = (CH02 * Z0) * CZ01 := by rw [hZ0_CH02]
    _ = CH02 * (Z0 * CZ01) := by group

/-- Commutation `CH21 * CH20_bw = CH20_bw * CH21`. -/
private lemma CH21_comm_CH20_bw (h2 : CompleteAt 2) :
    CH21 * emb02 q2_CH_up_bw = emb02 q2_CH_up_bw * CH21 := by
  -- Conjugate `eq134 : emb01 q2_CH_tw * CH02 = CH02 * emb01 q2_CH_tw` by `s02`?
  -- Even simpler: `emb02 q2_CH_up_bw = X2 * CH20 * X2`, and `CH20 = s02 * CH02 * s02`...
  -- Or conjugate by `PP01`! `PP01 * CH21 * PP01 = CZ12` and `PP01 * CH20_bw * PP01 = CZ02_bw`!
  -- And `CZ12` commutes with `CZ02_bw` (since `CZ02_bw = Z0 * CZ02` and both `Z0`, `CZ02` commute with `CZ12`)!
  have hCZ02_CZ12 : CZ12 * CZ02 = CZ02 * CZ12 := by
    have h := congrArg (fun u => s01 * u * s01) CZ01_comm_CZ02
    have hL : s01 * (CZ01 * CZ02) * s01 = CZ01 * CZ12 := by
      calc s01 * (CZ01 * CZ02) * s01 = (s01 * CZ01 * s01) * (s01 * CZ02 * s01) := by
              calc s01 * (CZ01 * CZ02) * s01 = s01 * CZ01 * (s01 * s01) * CZ02 * s01 := by rw [s01_sq]; group
                _ = _ := by group
        _ = CZ01 * CZ12 := by rw [s01_conj_CZ01 h2, s01_conj_emb02 q2_CZ]
    -- Simpler: conjugate `eq12_3` (`CZ12 * CZ01 = CZ01 * CZ12`) by `s01`!
    have hc := congrArg (fun u => s01 * u * s01) eq12_3
    have h1 : s01 * (CZ12 * CZ01) * s01 = CZ02 * CZ01 := by
      calc s01 * (CZ12 * CZ01) * s01 = s01 * CZ12 * (s01 * s01) * CZ01 * s01 := by rw [s01_sq]; group
        _ = (s01 * CZ12 * s01) * (s01 * CZ01 * s01) := by group
        _ = CZ02 * CZ01 := by rw [s01_conj_emb12 q2_CZ, s01_conj_CZ01 h2]
    -- Actually conjugate `CZ01 * CZ02 = CZ02 * CZ01` by `s12`: gives `CZ02 * CZ01 = CZ01 * CZ02`
    -- Conjugate `CZ01 * CZ12 = CZ12 * CZ01` by `s02` (`s01*s12*s01`): `CZ02 * CZ12 = CZ12 * CZ02`!
    have hs12_CZ12 : s12 * CZ12 * s12 = CZ12 := by
      rw [s12_eq_emb12, ← map_mul, ← map_mul]
      congr 1; exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_CZ) rep_q2_swap) rep_q2_CZ (by decide)
    have h2' := congrArg (fun u => s12 * u * s12) eq12_3
    have hL2 : s12 * (CZ12 * CZ01) * s12 = CZ12 * CZ02 := by
      calc s12 * (CZ12 * CZ01) * s12 = s12 * CZ12 * (s12 * s12) * CZ01 * s12 := by rw [s12_sq]; group
        _ = (s12 * CZ12 * s12) * (s12 * CZ01 * s12) := by group
        _ = CZ12 * CZ02 := by rw [hs12_CZ12]; rfl
    have hR2 : s12 * (CZ01 * CZ12) * s12 = CZ02 * CZ12 := by
      calc s12 * (CZ01 * CZ12) * s12 = s12 * CZ01 * (s12 * s12) * CZ12 * s12 := by rw [s12_sq]; group
        _ = (s12 * CZ01 * s12) * (s12 * CZ12 * s12) := by group
        _ = CZ02 * CZ12 := by rw [hs12_CZ12]; rfl
    rw [hL2, hR2] at h2'; exact h2'
  have hCZ_comm : CZ12 * emb02 q2_CZ_bw = emb02 q2_CZ_bw * CZ12 := by
    have h1 : q2_CZ_bw = q2_Z0 * q2_CZ :=
      eq2_of_rep h2 rep_q2_CZ_bw (rep_q2_mul rep_q2_Z0 rep_q2_CZ) (by decide)
    rw [h1, map_mul, ← Z0_eq_emb02]
    calc CZ12 * (Z0 * CZ02) = (CZ12 * Z0) * CZ02 := by group
      _ = (Z0 * CZ12) * CZ02 := by rw [← Z0_comm_emb12 q2_CZ]
      _ = Z0 * (CZ12 * CZ02) := by group
      _ = Z0 * (CZ02 * CZ12) := by rw [hCZ02_CZ12]
      _ = (Z0 * CZ02) * CZ12 := by group
  rw [← PP01_conj_CZ12 h2, ← PP01_conj_CZ02_bw h2]
  calc PP01 * CZ12 * PP01 * (PP01 * emb02 q2_CZ_bw * PP01)
      = PP01 * CZ12 * (PP01 * PP01) * emb02 q2_CZ_bw * PP01 := by group
    _ = PP01 * (CZ12 * emb02 q2_CZ_bw) * PP01 := by rw [PP01_sq h2]; group
    _ = PP01 * (emb02 q2_CZ_bw * CZ12) * PP01 := by rw [hCZ_comm]
    _ = PP01 * emb02 q2_CZ_bw * (PP01 * PP01) * CZ12 * PP01 := by rw [PP01_sq h2]; group
    _ = PP01 * emb02 q2_CZ_bw * PP01 * (PP01 * CZ12 * PP01) := by group

/-- **Eq `(147)` Sub-lemma 1**: `Z1 * CH12 * CH01_tw * CH12_tw = CH01_tw * CH12_tw * CH01_tw * CH12 * Z1 * CH01_tw`. -/
private lemma eq147_part1 (h2 : CompleteAt 2) :
    Z1 * CH12 * emb01 q2_CH_tw * emb12 q2_CH_tw =
    emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw * CH12 * Z1 * emb01 q2_CH_tw := by
  have hCH12 : CH12 = emb12 q2_CH_tw * H2 := by
    change emb12 q2_CH = emb12 q2_CH_tw * emb12 q2_H1
    rw [← map_mul]; congr 1
    exact eq2_of_rep h2 rep_q2_CH (rep_q2_mul rep_q2_CH_tw rep_q2_H1) (by decide)
  have hCH12' : emb12 q2_CH_tw * H2 = CH12 := hCH12.symm
  have hZ1 : Z1 = emb01 q2_CZ_ww * CZ01 * emb01 q2_Z0_w := by
    change emb01 q2_Z1 = emb01 q2_CZ_ww * emb01 q2_CZ * emb01 q2_Z0_w
    rw [← map_mul, ← map_mul]; congr 1
    have h1 : q2_CZ_ww * q2_CZ = q2_Z1 * q2_Z0_w :=
      eq2_of_rep h2 (rep_q2_mul rep_q2_CZ_ww rep_q2_CZ) (rep_q2_mul rep_q2_Z1 rep_q2_Z0_w) (by decide)
    have h2' : q2_Z0_w * q2_Z0_w = 1 :=
      eq2_of_rep h2 (rep_q2_mul rep_q2_Z0_w rep_q2_Z0_w) rep_q2_one (by decide)
    rw [h1, mul_assoc, h2', mul_one]
  have hZ0w_comm_12 : ∀ x : QCCirc 2, emb01 q2_Z0_w * emb12 x = emb12 x * emb01 q2_Z0_w := by
    intro x; unfold q2_Z0_w; rw [map_mul, map_mul]
    calc X0 * Z0 * X0 * emb12 x = X0 * Z0 * (X0 * emb12 x) := by group
      _ = X0 * (Z0 * emb12 x) * X0 := by rw [X0_comm_emb12 x]; group
      _ = (X0 * emb12 x) * Z0 * X0 := by rw [Z0_comm_emb12 x]; group
      _ = emb12 x * (X0 * Z0 * X0) := by rw [X0_comm_emb12 x]; group
  have hZ0w_comm_CH01_tw : emb01 q2_Z0_w * emb01 q2_CH_tw = emb01 q2_CH_tw * emb01 q2_Z0_w := by
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_Z0_w rep_q2_CH_tw) (rep_q2_mul rep_q2_CH_tw rep_q2_Z0_w) (by decide)
  have hCZ01_comm_CH01_tw : CZ01 * emb01 q2_CH_tw = emb01 q2_CH_tw * CZ01 := by
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_CZ rep_q2_CH_tw) (rep_q2_mul rep_q2_CH_tw rep_q2_CZ) (by decide)
  have hCH01_tw_sq : emb01 q2_CH_tw * emb01 q2_CH_tw = 1 := by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_CH_tw rep_q2_CH_tw) rep_q2_one (by decide), map_one]
  have hH2_comm_CH12_tw : H2 * emb12 q2_CH_tw = emb12 q2_CH_tw * H2 := by
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_H1 rep_q2_CH_tw) (rep_q2_mul rep_q2_CH_tw rep_q2_H1) (by decide)
  have hM : emb01 q2_CZ_ww * emb01 q2_CH_tw * CZ01 * emb01 q2_Z0_w = Z1 * emb01 q2_CH_tw := by
    calc emb01 q2_CZ_ww * emb01 q2_CH_tw * CZ01 * emb01 q2_Z0_w
        = emb01 q2_CZ_ww * (emb01 q2_CH_tw * CZ01) * emb01 q2_Z0_w := by group
      _ = emb01 q2_CZ_ww * CZ01 * (emb01 q2_CH_tw * emb01 q2_Z0_w) := by rw [← hCZ01_comm_CH01_tw]; group
      _ = (emb01 q2_CZ_ww * CZ01 * emb01 q2_Z0_w) * emb01 q2_CH_tw := by rw [← hZ0w_comm_CH01_tw]; group
      _ = Z1 * emb01 q2_CH_tw := by rw [← hZ1]
  calc Z1 * CH12 * emb01 q2_CH_tw * emb12 q2_CH_tw
      = emb01 q2_CZ_ww * CZ01 * emb01 q2_Z0_w * (emb12 q2_CH_tw * H2) * emb01 q2_CH_tw * emb12 q2_CH_tw := by
          rw [hZ1, hCH12]
    _ = emb01 q2_CZ_ww * CZ01 * emb12 q2_CH_tw * (emb01 q2_Z0_w * H2) * emb01 q2_CH_tw * emb12 q2_CH_tw := by
          rw [mul_assoc (emb01 q2_CZ_ww * CZ01), ← mul_assoc (emb01 q2_Z0_w), hZ0w_comm_12 q2_CH_tw]; group
    _ = emb01 q2_CZ_ww * CZ01 * emb12 q2_CH_tw * H2 * (emb01 q2_Z0_w * emb01 q2_CH_tw) * emb12 q2_CH_tw := by
          rw [hZ0w_comm_12 q2_H1]; group
    _ = emb01 q2_CZ_ww * CZ01 * emb12 q2_CH_tw * (H2 * emb01 q2_CH_tw) * (emb01 q2_Z0_w * emb12 q2_CH_tw) := by
          rw [hZ0w_comm_CH01_tw]; group
    _ = emb01 q2_CZ_ww * (CZ01 * emb12 q2_CH_tw) * emb01 q2_CH_tw * (H2 * emb12 q2_CH_tw) * emb01 q2_Z0_w := by
          rw [H2_comm_emb01 q2_CH_tw, hZ0w_comm_12 q2_CH_tw]; group
    _ = emb01 q2_CZ_ww * emb12 q2_CH_tw * (CZ01 * emb01 q2_CH_tw) * (emb12 q2_CH_tw * H2) * emb01 q2_Z0_w := by
          rw [CZ01_comm_CH12_tw h2, hH2_comm_CH12_tw]; group
    _ = emb01 q2_CZ_ww * emb12 q2_CH_tw * emb01 q2_CH_tw * (CZ01 * emb12 q2_CH_tw) * H2 * emb01 q2_Z0_w := by
          rw [hCZ01_comm_CH01_tw]; group
    _ = (emb01 q2_CH_tw * emb01 q2_CH_tw) * emb01 q2_CZ_ww * emb12 q2_CH_tw * emb01 q2_CH_tw * emb12 q2_CH_tw *
          (CZ01 * H2) * emb01 q2_Z0_w := by
          rw [CZ01_comm_CH12_tw h2, hCH01_tw_sq, one_mul]; group
    _ = emb01 q2_CH_tw * (emb01 q2_CH_tw * emb01 q2_CZ_ww * emb12 q2_CH_tw * emb01 q2_CH_tw * emb12 q2_CH_tw) *
          (H2 * CZ01) * emb01 q2_Z0_w := by
          rw [← H2_comm_emb01 q2_CZ]; group
    _ = emb01 q2_CH_tw * (emb12 q2_CH_tw * emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CZ_ww * emb01 q2_CH_tw) *
          H2 * CZ01 * emb01 q2_Z0_w := by
          rw [eq146 h2]; group
    _ = emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CZ_ww *
          (emb01 q2_CH_tw * H2) * CZ01 * emb01 q2_Z0_w := by group
    _ = emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw * emb12 q2_CH_tw * (emb01 q2_CZ_ww * H2) *
          emb01 q2_CH_tw * CZ01 * emb01 q2_Z0_w := by
          rw [← H2_comm_emb01 q2_CH_tw]; group
    _ = emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw * (emb12 q2_CH_tw * H2) *
          (emb01 q2_CZ_ww * emb01 q2_CH_tw * CZ01 * emb01 q2_Z0_w) := by
          rw [← H2_comm_emb01 q2_CZ_ww]; group
    _ = emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw * CH12 * Z1 * emb01 q2_CH_tw := by
          rw [hCH12', hM]; group

/-- **Eq `(147)` Sub-lemma 2**: `CH20_bw` commutes with `CZ01_tw * CH21 * CZ01_tw`! -/
private lemma eq147_comm_U (h2 : CompleteAt 2) :
    emb02 q2_CH_up_bw * (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw) =
    (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw) * emb02 q2_CH_up_bw := by
  have htw : emb01 q2_CZ_tw = Z1 * CZ01 := by
    rw [← map_mul]; congr 1
    exact eq2_of_rep h2 rep_q2_CZ_tw (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (by decide)
  have htw' : emb01 q2_CZ_tw = CZ01 * Z1 := by
    rw [← map_mul]; congr 1
    exact eq2_of_rep h2 rep_q2_CZ_tw (rep_q2_mul rep_q2_CZ rep_q2_Z1) (by decide)
  have hCH21_sq : CH21 * CH21 = 1 := by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_CH_up rep_q2_CH_up) rep_q2_one (by decide), map_one]
  -- Eq `(17)` conjugated by `s02`: `CZ02_bw` commutes with `CH10 * CH21 * CH10`!
  have h17_conj : (CH10 * CH21 * CH10) * emb02 q2_CZ_bw = emb02 q2_CZ_bw * (CH10 * CH21 * CH10) := by
    have hs02_sq : s02 * s02 = 1 := by
      rw [s02_eq_012]
      calc s01 * s12 * s01 * (s01 * s12 * s01) = s01 * s12 * (s01 * s01) * s12 * s01 := by group
        _ = s01 * (s12 * s12) * s01 := by rw [s01_sq]; group
        _ = 1 := by rw [s12_sq, mul_one, s01_sq]
    have hs02_CH12 : s02 * CH12 * s02 = CH10 := by
      rw [s02_eq_012]
      calc s01 * s12 * s01 * CH12 * (s01 * s12 * s01)
          = s01 * (s12 * (s01 * CH12 * s01) * s12) * s01 := by group
        _ = s01 * (s12 * CH02 * s12) * s01 := by rw [s01_conj_emb12 q2_CH]
        _ = s01 * CH01 * s01 := by rw [s12_conj_emb02 q2_CH]
        _ = CH10 := s01_conj_CH01
    have hs02_CH01 : s02 * CH01 * s02 = CH21 := by
      rw [s02_eq_120]
      calc s12 * s01 * s12 * CH01 * (s12 * s01 * s12)
          = s12 * (s01 * (s12 * CH01 * s12) * s01) * s12 := by group
        _ = s12 * (s01 * CH02 * s01) * s12 := rfl
        _ = s12 * CH12 * s12 := by rw [s01_conj_emb02 q2_CH]
        _ = CH21 := s12_conj_CH12
    have hs02_CZ02_tw : s02 * emb02 q2_CZ_tw * s02 = emb02 q2_CZ_bw := by
      have hsw : q2_swap * q2_CZ_tw * q2_swap = q2_CZ_bw :=
        eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_CZ_tw) rep_q2_swap) rep_q2_CZ_bw (by decide)
      rw [s02_eq_120]
      calc s12 * s01 * s12 * emb02 q2_CZ_tw * (s12 * s01 * s12)
          = s12 * (s01 * (s12 * emb02 q2_CZ_tw * s12) * s01) * s12 := by group
        _ = s12 * (s01 * emb01 q2_CZ_tw * s01) * s12 := by rw [s12_conj_emb02 q2_CZ_tw]
        _ = s12 * emb01 q2_CZ_bw * s12 := by rw [s01_eq_emb01, ← map_mul, ← map_mul, hsw]
        _ = emb02 q2_CZ_bw := rfl
    have hc := congrArg (fun u => s02 * u * s02) eq17_3
    have hL : s02 * (CH12 * CH01 * CH12 * emb02 q2_CZ_tw) * s02 = (CH10 * CH21 * CH10) * emb02 q2_CZ_bw := by
      calc s02 * (CH12 * CH01 * CH12 * emb02 q2_CZ_tw) * s02
          = (s02 * CH12 * s02) * (s02 * CH01 * s02) * (s02 * CH12 * s02) * (s02 * emb02 q2_CZ_tw * s02) := by
              calc s02 * (CH12 * CH01 * CH12 * emb02 q2_CZ_tw) * s02
                  = s02 * CH12 * (s02 * s02) * CH01 * (s02 * s02) * CH12 * (s02 * s02) * emb02 q2_CZ_tw * s02 := by rw [hs02_sq]; group
                _ = _ := by group
        _ = (CH10 * CH21 * CH10) * emb02 q2_CZ_bw := by rw [hs02_CH12, hs02_CH01, hs02_CZ02_tw]
    have hR : s02 * (emb02 q2_CZ_tw * (CH12 * CH01 * CH12)) * s02 = emb02 q2_CZ_bw * (CH10 * CH21 * CH10) := by
      calc s02 * (emb02 q2_CZ_tw * (CH12 * CH01 * CH12)) * s02
          = (s02 * emb02 q2_CZ_tw * s02) * (s02 * CH12 * s02) * (s02 * CH01 * s02) * (s02 * CH12 * s02) := by
              calc s02 * (emb02 q2_CZ_tw * (CH12 * CH01 * CH12)) * s02
                  = s02 * emb02 q2_CZ_tw * (s02 * s02) * CH12 * (s02 * s02) * CH01 * (s02 * s02) * CH12 * s02 := by rw [hs02_sq]; group
                _ = _ := by group
        _ = emb02 q2_CZ_bw * (CH10 * CH21 * CH10) := by rw [hs02_CH12, hs02_CH01, hs02_CZ02_tw]; group
    rw [hL, hR] at hc; exact hc
  -- `CZ02_bw` commutes with `CH21`! (Conjugate `eq132` by `s02`!)
  have hCZ02_bw_CH21 : emb02 q2_CZ_bw * CH21 = CH21 * emb02 q2_CZ_bw := by
    have h1 : q2_CZ_bw = q2_Z0 * q2_CZ :=
      eq2_of_rep h2 rep_q2_CZ_bw (rep_q2_mul rep_q2_Z0 rep_q2_CZ) (by decide)
    have hCZ02_CH21 : CZ02 * CH21 = CH21 * CZ02 := by
      have hc := congrArg (fun u => s12 * u * s12) eq13_3
      have hL : s12 * (CH12 * CZ01) * s12 = CH21 * CZ02 := by
        calc s12 * (CH12 * CZ01) * s12 = s12 * CH12 * (s12 * s12) * CZ01 * s12 := by rw [s12_sq]; group
          _ = (s12 * CH12 * s12) * (s12 * CZ01 * s12) := by group
          _ = CH21 * CZ02 := by rw [s12_conj_CH12]; rfl
      have hR : s12 * (CZ01 * CH12) * s12 = CZ02 * CH21 := by
        calc s12 * (CZ01 * CH12) * s12 = s12 * CZ01 * (s12 * s12) * CH12 * s12 := by rw [s12_sq]; group
          _ = (s12 * CZ01 * s12) * (s12 * CH12 * s12) := by group
          _ = CZ02 * CH21 := by rw [s12_conj_CH12]; rfl
      rw [hL, hR] at hc; exact hc.symm
    rw [h1, map_mul, ← Z0_eq_emb02]
    calc Z0 * CZ02 * CH21 = Z0 * (CZ02 * CH21) := by group
      _ = Z0 * (CH21 * CZ02) := by rw [hCZ02_CH21]
      _ = (Z0 * CH21) * CZ02 := by group
      _ = (CH21 * Z0) * CZ02 := by rw [Z0_comm_emb12 q2_CH_up]
      _ = CH21 * (Z0 * CZ02) := by group
  have hmid : emb02 q2_CH_up_bw * (CH01 * CZ12 * CH01 * CZ12) * Z1 =
      (CH01 * CZ12 * CH01 * CZ12) * Z1 * emb02 q2_CH_up_bw := by
    have hL : emb02 q2_CH_up_bw * (CH01 * CZ12 * CH01 * CZ12) * Z1 =
        PP01 * (emb02 q2_CZ_bw * (CH10 * CH21 * CH10) * CH21 * H1) * PP01 := by
      calc emb02 q2_CH_up_bw * (CH01 * CZ12 * CH01 * CZ12) * Z1
          = (PP01 * emb02 q2_CZ_bw * PP01) * (PP01 * CH10 * PP01) * (PP01 * CH21 * PP01) *
              (PP01 * CH10 * PP01) * (PP01 * CH21 * PP01) * (PP01 * H1 * PP01) := by
              rw [PP01_conj_CZ02_bw h2, PP01_conj_CH10 h2, PP01_conj_CH21 h2, PP01_conj_H1 h2]; group
        _ = PP01 * (emb02 q2_CZ_bw * (CH10 * CH21 * CH10) * CH21 * H1) * PP01 := by
              calc PP01 * emb02 q2_CZ_bw * PP01 * (PP01 * CH10 * PP01) * (PP01 * CH21 * PP01) *
                    (PP01 * CH10 * PP01) * (PP01 * CH21 * PP01) * (PP01 * H1 * PP01)
                  = PP01 * emb02 q2_CZ_bw * (PP01 * PP01) * CH10 * (PP01 * PP01) * CH21 * (PP01 * PP01) *
                      CH10 * (PP01 * PP01) * CH21 * (PP01 * PP01) * H1 * PP01 := by group
                _ = PP01 * (emb02 q2_CZ_bw * (CH10 * CH21 * CH10) * CH21 * H1) * PP01 := by rw [PP01_sq h2]; group
    have hR : (CH01 * CZ12 * CH01 * CZ12) * Z1 * emb02 q2_CH_up_bw =
        PP01 * ((CH10 * CH21 * CH10) * CH21 * H1 * emb02 q2_CZ_bw) * PP01 := by
      calc (CH01 * CZ12 * CH01 * CZ12) * Z1 * emb02 q2_CH_up_bw
          = (PP01 * CH10 * PP01) * (PP01 * CH21 * PP01) * (PP01 * CH10 * PP01) *
              (PP01 * CH21 * PP01) * (PP01 * H1 * PP01) * (PP01 * emb02 q2_CZ_bw * PP01) := by
              rw [PP01_conj_CZ02_bw h2, PP01_conj_CH10 h2, PP01_conj_CH21 h2, PP01_conj_H1 h2]
        _ = PP01 * ((CH10 * CH21 * CH10) * CH21 * H1 * emb02 q2_CZ_bw) * PP01 := by
              calc PP01 * CH10 * PP01 * (PP01 * CH21 * PP01) * (PP01 * CH10 * PP01) *
                    (PP01 * CH21 * PP01) * (PP01 * H1 * PP01) * (PP01 * emb02 q2_CZ_bw * PP01)
                  = PP01 * CH10 * (PP01 * PP01) * CH21 * (PP01 * PP01) * CH10 * (PP01 * PP01) *
                      CH21 * (PP01 * PP01) * H1 * (PP01 * PP01) * emb02 q2_CZ_bw * PP01 := by group
                _ = PP01 * ((CH10 * CH21 * CH10) * CH21 * H1 * emb02 q2_CZ_bw) * PP01 := by rw [PP01_sq h2]; group
    rw [hL, hR]
    congr 2
    calc emb02 q2_CZ_bw * (CH10 * CH21 * CH10) * CH21 * H1
        = (CH10 * CH21 * CH10) * (emb02 q2_CZ_bw * CH21) * H1 := by rw [← h17_conj]; group
      _ = (CH10 * CH21 * CH10) * CH21 * (emb02 q2_CZ_bw * H1) := by rw [hCZ02_bw_CH21]; group
      _ = (CH10 * CH21 * CH10) * CH21 * H1 * emb02 q2_CZ_bw := by rw [← H1_comm_emb02 q2_CZ_bw]; group
  calc emb02 q2_CH_up_bw * (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw)
      = (emb02 q2_CH_up_bw * Z1) * (CH21 * CH21) * CZ01 * CH21 * CZ01 * Z1 := by
          nth_rw 1 [htw]; rw [htw', hCH21_sq]; group
    _ = Z1 * (emb02 q2_CH_up_bw * CH21) * (CH21 * CZ01 * CH21 * CZ01) * Z1 := by
          rw [← Z1_comm_emb02 q2_CH_up_bw]; group
    _ = Z1 * CH21 * (emb02 q2_CH_up_bw * (CH01 * CZ12 * CH01 * CZ12) * Z1) := by
          rw [← CH21_comm_CH20_bw h2, s12_conj_eq14_inv h2]; group
    _ = Z1 * CH21 * ((CH01 * CZ12 * CH01 * CZ12) * Z1 * emb02 q2_CH_up_bw) := by rw [hmid]
    _ = Z1 * CH21 * (CH21 * CZ01 * CH21 * CZ01) * Z1 * emb02 q2_CH_up_bw := by
          rw [← s12_conj_eq14_inv h2]; group
    _ = Z1 * (CH21 * CH21) * CZ01 * CH21 * CZ01 * Z1 * emb02 q2_CH_up_bw := by group
    _ = (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw) * emb02 q2_CH_up_bw := by
          nth_rw 1 [htw]; rw [htw', hCH21_sq]; group

/-- **Eq `(147)` Sub-lemma 3**: `CZ01 * CH20_bw * CZ01 * CH20_bw = CZ02_bw * CH10 * CZ02_bw * CH10`. -/
private lemma eq147_PP02_twist (h2 : CompleteAt 2) :
    CZ01 * emb02 q2_CH_up_bw * CZ01 * emb02 q2_CH_up_bw =
    emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw * CH10 := by
  have h1 : CZ01 * CH20 * CZ01 * CH20 = CZ02 * CH10 * CZ02 * CH10 := by
    have hc := congrArg (fun u => s01 * u * s01) (s12_conj_eq14 h2)
    have hL : s01 * (CZ01 * CH21 * CZ01 * CH21) * s01 = CZ01 * CH20 * CZ01 * CH20 := by
      calc s01 * (CZ01 * CH21 * CZ01 * CH21) * s01
          = (s01 * CZ01 * s01) * (s01 * CH21 * s01) * (s01 * CZ01 * s01) * (s01 * CH21 * s01) := by
              calc s01 * (CZ01 * CH21 * CZ01 * CH21) * s01
                  = s01 * CZ01 * (s01 * s01) * CH21 * (s01 * s01) * CZ01 * (s01 * s01) * CH21 * s01 := by rw [s01_sq]; group
                _ = _ := by group
        _ = CZ01 * CH20 * CZ01 * CH20 := by rw [s01_conj_CZ01 h2, s01_conj_emb12 q2_CH_up]
    have hR : s01 * (CZ12 * CH01 * CZ12 * CH01) * s01 = CZ02 * CH10 * CZ02 * CH10 := by
      calc s01 * (CZ12 * CH01 * CZ12 * CH01) * s01
          = (s01 * CZ12 * s01) * (s01 * CH01 * s01) * (s01 * CZ12 * s01) * (s01 * CH01 * s01) := by
              calc s01 * (CZ12 * CH01 * CZ12 * CH01) * s01
                  = s01 * CZ12 * (s01 * s01) * CH01 * (s01 * s01) * CZ12 * (s01 * s01) * CH01 * s01 := by rw [s01_sq]; group
                _ = _ := by group
        _ = CZ02 * CH10 * CZ02 * CH10 := by rw [s01_conj_emb12 q2_CZ, s01_conj_CH01]
    rw [hL, hR] at hc; exact hc
  have hX2_CZ01 : X2 * CZ01 * X2 = CZ01 := by rw [X2_comm_emb01 q2_CZ, mul_assoc, X2_sq h2, mul_one]
  have hX2_CH10 : X2 * CH10 * X2 = CH10 := by rw [X2_comm_emb01 q2_CH_up, mul_assoc, X2_sq h2, mul_one]
  have hX2_CH20 : X2 * CH20 * X2 = emb02 q2_CH_up_bw := by
    rw [X2_eq_emb02, ← map_mul, ← map_mul]; rfl
  have hX2_CZ02 : X2 * CZ02 * X2 = emb02 q2_CZ_bw := by
    rw [X2_eq_emb02, ← map_mul, ← map_mul]; rfl
  have hc := congrArg (fun u => X2 * u * X2) h1
  have hL : X2 * (CZ01 * CH20 * CZ01 * CH20) * X2 = CZ01 * emb02 q2_CH_up_bw * CZ01 * emb02 q2_CH_up_bw := by
    calc X2 * (CZ01 * CH20 * CZ01 * CH20) * X2
        = (X2 * CZ01 * X2) * (X2 * CH20 * X2) * (X2 * CZ01 * X2) * (X2 * CH20 * X2) := by
            calc X2 * (CZ01 * CH20 * CZ01 * CH20) * X2
                = X2 * CZ01 * (X2 * X2) * CH20 * (X2 * X2) * CZ01 * (X2 * X2) * CH20 * X2 := by rw [X2_sq h2]; group
              _ = _ := by group
      _ = CZ01 * emb02 q2_CH_up_bw * CZ01 * emb02 q2_CH_up_bw := by rw [hX2_CZ01, hX2_CH20]
  have hR : X2 * (CZ02 * CH10 * CZ02 * CH10) * X2 = emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw * CH10 := by
    calc X2 * (CZ02 * CH10 * CZ02 * CH10) * X2
        = (X2 * CZ02 * X2) * (X2 * CH10 * X2) * (X2 * CZ02 * X2) * (X2 * CH10 * X2) := by
            calc X2 * (CZ02 * CH10 * CZ02 * CH10) * X2
                = X2 * CZ02 * (X2 * X2) * CH10 * (X2 * X2) * CZ02 * (X2 * X2) * CH10 * X2 := by rw [X2_sq h2]; group
              _ = _ := by group
      _ = emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw * CH10 := by rw [hX2_CZ02, hX2_CH10]
  rw [hL, hR] at hc; exact hc

/-- **Eq `(147)` (3-qubit case of Figure 8 Eq `(46)`)**:
```
CH01_tw * CH10 * CZ01_tw * CH02 * CH12 * CH10 * CH01_tw * CH12_tw
  = CH12_tw * CH01_tw * CH10 * CH12 * CH02 * CZ01_tw * CH10 * CH01_tw
```
-/
theorem eq147 (h2 : CompleteAt 2) :
    emb01 q2_CH_tw * CH10 * emb01 q2_CZ_tw * CH02 * CH12 * CH10 * emb01 q2_CH_tw * emb12 q2_CH_tw =
    emb12 q2_CH_tw * emb01 q2_CH_tw * CH10 * CH12 * CH02 * emb01 q2_CZ_tw * CH10 * emb01 q2_CH_tw := by
  -- Auxiliary 2-qubit and 3-qubit identities
  have h2_init : emb01 q2_CH_tw * CH10 * emb01 q2_CZ_tw = emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * Z1 := by
    have hbw_walk : q2_CZ_bw * q2_CH_tw * q2_CH_up = q2_CH_tw * q2_CH_up * q2_CZ_bw := by
      have h1 : q2_CZ_bw * q2_CH_tw = q2_CH_tw * q2_CZ_bw :=
        eq2_of_rep h2 (rep_q2_mul rep_q2_CZ_bw rep_q2_CH_tw) (rep_q2_mul rep_q2_CH_tw rep_q2_CZ_bw) (by decide)
      have h2' : q2_CZ_bw * q2_CH_up = q2_CH_up * q2_CZ_bw :=
        eq2_of_rep h2 (rep_q2_mul rep_q2_CZ_bw rep_q2_CH_up) (rep_q2_mul rep_q2_CH_up rep_q2_CZ_bw) (by decide)
      calc q2_CZ_bw * q2_CH_tw * q2_CH_up = q2_CH_tw * (q2_CZ_bw * q2_CH_up) := by rw [h1]; group
        _ = q2_CH_tw * q2_CH_up * q2_CZ_bw := by rw [h2']; group
    have hbw_z : q2_CZ_bw * q2_Z0 * q2_Z1 = q2_CZ_tw := by
      have h1 : q2_CZ_bw * q2_Z0 = q2_CZ :=
        eq2_of_rep h2 (rep_q2_mul rep_q2_CZ_bw rep_q2_Z0) rep_q2_CZ (by decide)
      have h2' : q2_CZ * q2_Z1 = q2_CZ_tw :=
        eq2_of_rep h2 (rep_q2_mul rep_q2_CZ rep_q2_Z1) rep_q2_CZ_tw (by decide)
      rw [h1, h2']
    change emb01 q2_CH_tw * emb01 q2_CH_up * emb01 q2_CZ_tw =
      emb01 q2_CZ_bw * emb01 q2_CH_tw * emb01 q2_CH_up * emb01 q2_Z0 * emb01 q2_Z1
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1
    calc q2_CH_tw * q2_CH_up * q2_CZ_tw
        = q2_CH_tw * q2_CH_up * (q2_CZ_bw * q2_Z0 * q2_Z1) := by rw [← hbw_z]
      _ = (q2_CH_tw * q2_CH_up * q2_CZ_bw) * q2_Z0 * q2_Z1 := by group
      _ = q2_CZ_bw * q2_CH_tw * q2_CH_up * q2_Z0 * q2_Z1 := by rw [← hbw_walk]
  have hZ1_CH10 : Z1 * CH10 = CH10 * Z1 := by
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_Z1 rep_q2_CH_up) (rep_q2_mul rep_q2_CH_up rep_q2_Z1) (by decide)
  have hCH12_CH10 : CH12 * CH10 = CH10 * CH12 := by
    have hc := congrArg (fun u => s01 * u * s01) (eq133 h2)
    have hL : s01 * (CH01 * CH02) * s01 = CH10 * CH12 := by
      calc s01 * (CH01 * CH02) * s01 = s01 * CH01 * (s01 * s01) * CH02 * s01 := by rw [s01_sq]; group
        _ = (s01 * CH01 * s01) * (s01 * CH02 * s01) := by group
        _ = CH10 * CH12 := by rw [s01_conj_CH01, s01_conj_emb02 q2_CH]
    have hR : s01 * (CH02 * CH01) * s01 = CH12 * CH10 := by
      calc s01 * (CH02 * CH01) * s01 = s01 * CH02 * (s01 * s01) * CH01 * s01 := by rw [s01_sq]; group
        _ = (s01 * CH02 * s01) * (s01 * CH01 * s01) := by group
        _ = CH12 * CH10 := by rw [s01_conj_emb02 q2_CH, s01_conj_CH01]
    rw [hL, hR] at hc; exact hc.symm
  have hZ0_sq : Z0 * Z0 = 1 := by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_Z0 rep_q2_Z0) rep_q2_one (by decide), map_one]
  have hZ0_CH01_tw : Z0 * emb01 q2_CH_tw = emb01 q2_CH_tw * Z0 := by
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_Z0 rep_q2_CH_tw) (rep_q2_mul rep_q2_CH_tw rep_q2_Z0) (by decide)
  have hCH02_CH01_tw : CH02 * emb01 q2_CH_tw = emb01 q2_CH_tw * CH02 := (eq134 h2).symm
  have hCH02_CH12_tw : CH02 * emb12 q2_CH_tw = emb12 q2_CH_tw * CH02 := by
    have h1 : q2_CH_tw = q2_H1 * q2_CH :=
      eq2_of_rep h2 rep_q2_CH_tw (rep_q2_mul rep_q2_H1 rep_q2_CH) (by decide)
    have hCH02_H2 : CH02 * H2 = H2 * CH02 := by
      rw [H2_eq_emb02, ← map_mul, ← map_mul]; congr 1
      exact eq2_of_rep h2 (rep_q2_mul rep_q2_CH rep_q2_H1) (rep_q2_mul rep_q2_H1 rep_q2_CH) (by decide)
    rw [h1, map_mul]
    calc CH02 * (H2 * CH12) = (CH02 * H2) * CH12 := by group
      _ = H2 * (CH02 * CH12) := by rw [hCH02_H2]; group
      _ = (H2 * CH12) * CH02 := by rw [eq135 h2]; group
  have hCH01_tw_sq : emb01 q2_CH_tw * emb01 q2_CH_tw = 1 := by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_CH_tw rep_q2_CH_tw) rep_q2_one (by decide), map_one]
  have hCZ01_CH01_tw : CZ01 * emb01 q2_CH_tw = emb01 q2_CH_tw * CZ01 := by
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_CZ rep_q2_CH_tw) (rep_q2_mul rep_q2_CH_tw rep_q2_CZ) (by decide)
  have hCH12_tw_eq : emb12 q2_CH_tw = CH12 * H2 := by
    rw [← map_mul]; congr 1
    exact eq2_of_rep h2 rep_q2_CH_tw (rep_q2_mul rep_q2_CH rep_q2_H1) (by decide)
  have hH2_CH12_eq : H2 * CH12 = emb12 q2_CH_tw := by
    rw [← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_H1 rep_q2_CH) rep_q2_CH_tw (by decide)
  have hH2_CH02 : H2 * CH02 = CH02 * H2 := by
    rw [H2_eq_emb02, ← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_H1 rep_q2_CH) (rep_q2_mul rep_q2_CH rep_q2_H1) (by decide)
  have hCH02_Z0 : CH02 * Z0 = Z0 * CH02 := by
    rw [Z0_eq_emb02, ← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_CH rep_q2_Z0) (rep_q2_mul rep_q2_Z0 rep_q2_CH) (by decide)
  have hCH10_Z0_CH02 : PP02 * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) * PP02 =
      CZ01 * emb02 q2_CH_up_bw * CZ01 * emb02 q2_CH_up_bw := by
    have hH0_CH20 : H0 * CH20 = emb02 q2_CH_up_bw := by
      rw [H0_eq_emb02, ← map_mul]; congr 1
      exact eq2_of_rep h2 (rep_q2_mul rep_q2_H0 rep_q2_CH_up) rep_q2_CH_up_bw (by decide)
    calc PP02 * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) * PP02
        = (PP02 * CH10 * PP02) * (PP02 * Z0 * PP02) * (PP02 * CH02 * PP02) *
            (PP02 * CH10 * PP02) * (PP02 * Z0 * PP02) * (PP02 * CH02 * PP02) := by
            calc PP02 * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) * PP02
                = PP02 * CH10 * (PP02 * PP02) * Z0 * (PP02 * PP02) * CH02 * (PP02 * PP02) *
                    CH10 * (PP02 * PP02) * Z0 * (PP02 * PP02) * CH02 * PP02 := by rw [PP02_sq h2]; group
              _ = _ := by group
      _ = CZ01 * (H0 * CH20) * CZ01 * (H0 * CH20) := by
            rw [PP02_conj_CH10 h2, PP02_conj_Z0 h2, PP02_conj_CH02 h2]; group
      _ = CZ01 * emb02 q2_CH_up_bw * CZ01 * emb02 q2_CH_up_bw := by rw [hH0_CH20]
  have hCH01_comm_U : CH01 * (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw) =
      (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw) * CH01 := by
    have h1 : CH01 * emb01 q2_CZ_tw = emb01 q2_CZ_tw * CH01 := by
      rw [← map_mul, ← map_mul]; congr 1
      exact eq2_of_rep h2 (rep_q2_mul rep_q2_CH rep_q2_CZ_tw) (rep_q2_mul rep_q2_CZ_tw rep_q2_CH) (by decide)
    have h2' : CH01 * CH21 = CH21 * CH01 := by
      have hc := congrArg (fun u => s12 * u * s12) (eq135 h2)
      have hL : s12 * (CH02 * CH12) * s12 = CH01 * CH21 := by
        calc s12 * (CH02 * CH12) * s12 = s12 * CH02 * (s12 * s12) * CH12 * s12 := by rw [s12_sq]; group
          _ = (s12 * CH02 * s12) * (s12 * CH12 * s12) := by group
          _ = CH01 * CH21 := by rw [s12_conj_emb02 q2_CH, s12_conj_CH12]
      have hR : s12 * (CH12 * CH02) * s12 = CH21 * CH01 := by
        calc s12 * (CH12 * CH02) * s12 = s12 * CH12 * (s12 * s12) * CH02 * s12 := by rw [s12_sq]; group
          _ = (s12 * CH12 * s12) * (s12 * CH02 * s12) := by group
          _ = CH21 * CH01 := by rw [s12_conj_CH12, s12_conj_emb02 q2_CH]
      rw [hL, hR] at hc; exact hc
    calc CH01 * (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw)
        = (CH01 * emb01 q2_CZ_tw) * CH21 * emb01 q2_CZ_tw := by group
      _ = emb01 q2_CZ_tw * (CH01 * CH21) * emb01 q2_CZ_tw := by rw [h1]; group
      _ = emb01 q2_CZ_tw * CH21 * (CH01 * emb01 q2_CZ_tw) := by rw [h2']; group
      _ = (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw) * CH01 := by rw [h1]; group
  have hCH10_sq : CH10 * CH10 = 1 := by
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_CH_up rep_q2_CH_up) rep_q2_one (by decide), map_one]
  have hCZ01_bw_walk : emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 = emb01 q2_CH_tw * CH10 * emb01 q2_CZ_bw := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2
      (rep_q2_mul (rep_q2_mul rep_q2_CZ_bw rep_q2_CH_tw) rep_q2_CH_up)
      (rep_q2_mul (rep_q2_mul rep_q2_CH_tw rep_q2_CH_up) rep_q2_CZ_bw) (by decide)
  have h2_fin : emb01 q2_CZ_bw * Z0 * CH10 * Z1 * emb01 q2_CH_tw =
      emb01 q2_CZ_tw * CH10 * emb01 q2_CH_tw := by
    have h1 : emb01 q2_CZ_bw * Z0 = CZ01 := by
      change emb01 q2_CZ_bw * emb01 q2_Z0 = emb01 q2_CZ
      rw [← map_mul]; congr 1
      exact eq2_of_rep h2 (rep_q2_mul rep_q2_CZ_bw rep_q2_Z0) rep_q2_CZ (by decide)
    have h2' : CZ01 * Z1 = emb01 q2_CZ_tw := by
      change emb01 q2_CZ * emb01 q2_Z1 = emb01 q2_CZ_tw
      rw [← map_mul]; congr 1
      exact eq2_of_rep h2 (rep_q2_mul rep_q2_CZ rep_q2_Z1) rep_q2_CZ_tw (by decide)
    calc emb01 q2_CZ_bw * Z0 * CH10 * Z1 * emb01 q2_CH_tw
        = CZ01 * (CH10 * Z1) * emb01 q2_CH_tw := by rw [h1]; group
      _ = (CZ01 * Z1) * CH10 * emb01 q2_CH_tw := by rw [← hZ1_CH10]; group
      _ = emb01 q2_CZ_tw * CH10 * emb01 q2_CH_tw := by rw [h2']
  set U := emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw
  set Tail := CZ01 * CH02 * CH12 * Z0 * Z1 * emb01 q2_CH_tw
  have hcommU : emb02 q2_CH_up_bw * U = U * emb02 q2_CH_up_bw := eq147_comm_U h2
  -- Step 1: LHS → p75.4
  have hA : emb01 q2_CH_tw * CH10 * emb01 q2_CZ_tw * CH02 * CH12 * CH10 * emb01 q2_CH_tw * emb12 q2_CH_tw =
      emb01 q2_CZ_bw * emb01 q2_CH_tw * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
        (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw) * (CH02 * CH12 * Z0 * Z1 * emb01 q2_CH_tw) := by
    calc emb01 q2_CH_tw * CH10 * emb01 q2_CZ_tw * CH02 * CH12 * CH10 * emb01 q2_CH_tw * emb12 q2_CH_tw
        = emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * (Z1 * CH02) * (CH12 * CH10) *
            emb01 q2_CH_tw * emb12 q2_CH_tw := by rw [h2_init]; group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * CH02 * (Z1 * CH10) * CH12 *
            emb01 q2_CH_tw * emb12 q2_CH_tw := by rw [Z1_comm_emb02 q2_CH, hCH12_CH10]; group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 *
            (Z1 * CH12 * emb01 q2_CH_tw * emb12 q2_CH_tw) := by rw [hZ1_CH10]; group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 *
            (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw * CH12 * Z1 * emb01 q2_CH_tw) := by
            rw [eq147_part1 h2]
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 *
            (Z0 * (CH02 * CH02) * Z0) * emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw *
            CH12 * Z1 * emb01 q2_CH_tw := by rw [CH02_sq, mul_one, hZ0_sq]; group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
            CH02 * (Z0 * emb01 q2_CH_tw) * emb12 q2_CH_tw * emb01 q2_CH_tw * CH12 * Z1 * emb01 q2_CH_tw := by group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
            CH02 * emb01 q2_CH_tw * (Z0 * emb12 q2_CH_tw) * emb01 q2_CH_tw * CH12 * Z1 * emb01 q2_CH_tw := by
            rw [hZ0_CH01_tw]; group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
            CH02 * emb01 q2_CH_tw * emb12 q2_CH_tw * (Z0 * emb01 q2_CH_tw) * CH12 * Z1 * emb01 q2_CH_tw := by
            rw [Z0_comm_emb12 q2_CH_tw]; group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
            (CH02 * emb01 q2_CH_tw) * emb12 q2_CH_tw * emb01 q2_CH_tw * (Z0 * CH12) * Z1 * emb01 q2_CH_tw := by
            rw [hZ0_CH01_tw]; group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
            emb01 q2_CH_tw * (CH02 * emb12 q2_CH_tw) * emb01 q2_CH_tw * CH12 * Z0 * Z1 * emb01 q2_CH_tw := by
            rw [hCH02_CH01_tw, Z0_comm_emb12 q2_CH]; group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
            emb01 q2_CH_tw * emb12 q2_CH_tw * (CH02 * emb01 q2_CH_tw) * CH12 * Z0 * Z1 * emb01 q2_CH_tw := by
            rw [hCH02_CH12_tw]; group
      _ = emb01 q2_CZ_bw * emb01 q2_CH_tw * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
            (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw) * (CH02 * CH12 * Z0 * Z1 * emb01 q2_CH_tw) := by
            rw [hCH02_CH01_tw]; group
  -- Step 2: p75.4 → p76.2 (push PP02, apply eq147_PP02_twist, split PP02 = PP01 * PP12, push PP12)
  have hB : (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
      (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw) * (CH02 * CH12 * Z0 * Z1 * emb01 q2_CH_tw) =
      PP02 * (emb02 q2_CZ_bw * CH10 * PP01 * emb02 q2_CH_up_bw * U * Z2 * PP12) * Tail := by
    have hstep1 : CH10 * Z0 * CH02 * CH10 * Z0 * CH02 =
        PP02 * (emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw * CH10) * PP02 := by
      rw [← eq147_PP02_twist h2, ← hCH10_Z0_CH02]
      calc CH10 * Z0 * CH02 * CH10 * Z0 * CH02
          = (PP02 * PP02) * (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) * (PP02 * PP02) := by rw [PP02_sq h2]; group
        _ = _ := by group
    have hpushCZ01 : CZ01 * (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw) =
        (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw) * CZ01 := by
      calc CZ01 * (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw)
          = (CZ01 * emb01 q2_CH_tw) * emb12 q2_CH_tw * emb01 q2_CH_tw := by group
        _ = emb01 q2_CH_tw * (CZ01 * emb12 q2_CH_tw) * emb01 q2_CH_tw := by rw [hCZ01_CH01_tw]; group
        _ = emb01 q2_CH_tw * emb12 q2_CH_tw * (CZ01 * emb01 q2_CH_tw) := by rw [CZ01_comm_CH12_tw h2]; group
        _ = (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw) * CZ01 := by rw [hCZ01_CH01_tw]; group
    have hPP12_push : PP12 * (emb01 q2_CH_tw * CH12 * emb01 q2_CH_tw * H2) = U * Z2 * PP12 := by
      calc PP12 * (emb01 q2_CH_tw * CH12 * emb01 q2_CH_tw * H2)
          = (PP12 * (emb01 q2_CH_tw * CH12 * emb01 q2_CH_tw * H2) * PP12) * PP12 := by
              rw [mul_assoc _ PP12 PP12, PP12_sq h2, mul_one]
        _ = ((PP12 * emb01 q2_CH_tw * PP12) * (PP12 * CH12 * PP12) *
              (PP12 * emb01 q2_CH_tw * PP12) * (PP12 * H2 * PP12)) * PP12 := by
              calc PP12 * (emb01 q2_CH_tw * CH12 * emb01 q2_CH_tw * H2) * PP12 * PP12
                  = (PP12 * emb01 q2_CH_tw * (PP12 * PP12) * CH12 * (PP12 * PP12) *
                      emb01 q2_CH_tw * (PP12 * PP12) * H2 * PP12) * PP12 := by rw [PP12_sq h2]; group
                _ = _ := by group
        _ = U * Z2 * PP12 := by
              rw [PP12_conj_CH01_tw h2, PP12_conj_CH12 h2, PP12_conj_H2 h2]
    calc (CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
          (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw) * (CH02 * CH12 * Z0 * Z1 * emb01 q2_CH_tw)
        = PP02 * (emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw) * (CH10 * PP02) *
            (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw) * (CH02 * CH12 * Z0 * Z1 * emb01 q2_CH_tw) := by
            rw [hstep1]; group
      _ = PP02 * (emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw) * PP02 *
            (CZ01 * (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw)) *
            (CH02 * CH12 * Z0 * Z1 * emb01 q2_CH_tw) := by
            have hc : CH10 * PP02 = PP02 * CZ01 := by
              rw [← PP02_conj_CH10 h2]; calc CH10 * PP02 = (PP02 * PP02) * CH10 * PP02 := by rw [PP02_sq h2, one_mul]
                _ = _ := by group
            rw [hc]; group
      _ = PP02 * (emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw) * (PP01 * PP12) *
            (emb01 q2_CH_tw * (CH12 * H2) * emb01 q2_CH_tw) * Tail := by
            rw [hpushCZ01, ← eq130 h2, hCH12_tw_eq]; unfold Tail; group
      _ = PP02 * emb02 q2_CZ_bw * CH10 * (emb02 q2_CZ_bw * PP01) *
            (PP12 * (emb01 q2_CH_tw * CH12 * emb01 q2_CH_tw * H2)) * Tail := by
            have hH : emb01 q2_CH_tw * (CH12 * H2) * emb01 q2_CH_tw =
                emb01 q2_CH_tw * CH12 * emb01 q2_CH_tw * H2 := by
              calc emb01 q2_CH_tw * (CH12 * H2) * emb01 q2_CH_tw
                  = emb01 q2_CH_tw * CH12 * (H2 * emb01 q2_CH_tw) := by group
                _ = emb01 q2_CH_tw * CH12 * emb01 q2_CH_tw * H2 := by rw [H2_comm_emb01 q2_CH_tw]; group
            rw [hH]; group
      _ = PP02 * (emb02 q2_CZ_bw * CH10 * PP01 * emb02 q2_CH_up_bw * U * Z2 * PP12) * Tail := by
            have hp : emb02 q2_CZ_bw * PP01 = PP01 * emb02 q2_CH_up_bw := by
              rw [← PP01_conj_CZ02_bw h2]
              calc emb02 q2_CZ_bw * PP01 = (PP01 * PP01) * emb02 q2_CZ_bw * PP01 := by rw [PP01_sq h2, one_mul]
                _ = _ := by group
            rw [hp, hPP12_push]; group
  -- Step 3: Core miracle! Push `CH20_bw` & `CH01` across `U`, collapse `PP02 * PP01 = PP12`, cancel `CH01_tw`!
  have hC : emb01 q2_CH_tw * PP02 * (emb02 q2_CZ_bw * CH10 * PP01 * emb02 q2_CH_up_bw * U * Z2 * PP12) =
      CH12 * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 * Z0 * CH02 * CZ01 * H2 := by
    have hPP01_left : emb02 q2_CZ_bw * CH10 * PP01 = PP01 * emb02 q2_CH_up_bw * CH01 := by
      calc emb02 q2_CZ_bw * CH10 * PP01
          = PP01 * (PP01 * emb02 q2_CZ_bw * PP01) * (PP01 * CH10 * PP01) := by
              calc emb02 q2_CZ_bw * CH10 * PP01
                  = (PP01 * PP01) * emb02 q2_CZ_bw * (PP01 * PP01) * CH10 * PP01 := by rw [PP01_sq h2]; group
                _ = _ := by group
        _ = PP01 * emb02 q2_CH_up_bw * CH01 := by rw [PP01_conj_CZ02_bw h2, PP01_conj_CH10 h2]
    have hPP02_PP01 : PP02 * PP01 = PP12 := by
      rw [← PP12_mul_PP01 h2, mul_assoc, PP01_sq h2, mul_one]
    have hPP12_U : PP12 * U = (emb01 q2_CH_tw * CH12 * emb01 q2_CH_tw) * PP12 := by
      unfold U
      calc PP12 * (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw)
          = (PP12 * emb01 q2_CZ_tw * PP12) * (PP12 * CH21 * PP12) * (PP12 * emb01 q2_CZ_tw * PP12) * PP12 := by
              calc PP12 * (emb01 q2_CZ_tw * CH21 * emb01 q2_CZ_tw)
                  = PP12 * emb01 q2_CZ_tw * (PP12 * PP12) * CH21 * (PP12 * PP12) *
                      emb01 q2_CZ_tw * (PP12 * PP12) := by rw [PP12_sq h2]; group
                _ = _ := by group
        _ = (emb01 q2_CH_tw * CH12 * emb01 q2_CH_tw) * PP12 := by
              rw [PP12_conj_CZ01_tw h2, PP12_conj_CH21 h2]
    have hPP12_mid : PP12 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw * Z2) * PP12 =
        CH10 * Z0 * CH02 * CH10 * Z0 * CH02 * CZ01 * H2 := by
      have h12 : PP12 = PP02 * PP01 := hPP02_PP01.symm
      have h12' : PP12 = PP01 * PP02 := by
        rw [← eq130 h2, ← mul_assoc, PP01_sq h2, one_mul]
      calc PP12 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw * Z2) * PP12
          = PP02 * (PP01 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw) * PP01) * Z2 * PP02 := by
              calc PP12 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw * Z2) * PP12
                  = (PP02 * PP01) * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw * Z2) * (PP01 * PP02) := by
                      nth_rw 1 [h12]; nth_rw 1 [h12']
                _ = PP02 * PP01 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw) * (Z2 * PP01) * PP02 := by group
                _ = PP02 * (PP01 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw) * PP01) * Z2 * PP02 := by
                      rw [Z2_comm_emb01 q2_PP]; group
        _ = PP02 * (emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw) * Z2 * PP02 := by
              have hp : PP01 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw) * PP01 =
                  emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw := by
                calc PP01 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw) * PP01
                    = (PP01 * emb02 q2_CH_up_bw * PP01) * (PP01 * CH01 * PP01) * (PP01 * emb02 q2_CH_up_bw * PP01) := by
                        calc PP01 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw) * PP01
                            = PP01 * emb02 q2_CH_up_bw * (PP01 * PP01) * CH01 * (PP01 * PP01) *
                                emb02 q2_CH_up_bw * PP01 := by rw [PP01_sq h2]; group
                          _ = _ := by group
                  _ = emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw := by
                        rw [PP01_conj_CH20_bw h2, PP01_conj_CH01 h2]
              rw [hp]
        _ = PP02 * ((emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw * CH10) * CH10 * Z2) * PP02 := by
              calc PP02 * (emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw) * Z2 * PP02
                  = PP02 * (emb02 q2_CZ_bw * CH10 * emb02 q2_CZ_bw * (CH10 * CH10) * Z2) * PP02 := by
                      rw [hCH10_sq, mul_one]; group
                _ = _ := by group
        _ = PP02 * ((CZ01 * emb02 q2_CH_up_bw * CZ01 * emb02 q2_CH_up_bw) * CH10 * Z2) * PP02 := by
              rw [← eq147_PP02_twist h2]
        _ = (PP02 * CZ01 * PP02) * (PP02 * emb02 q2_CH_up_bw * PP02) *
            (PP02 * CZ01 * PP02) * (PP02 * emb02 q2_CH_up_bw * PP02) *
            (PP02 * CH10 * PP02) * (PP02 * Z2 * PP02) := by
              calc PP02 * ((CZ01 * emb02 q2_CH_up_bw * CZ01 * emb02 q2_CH_up_bw) * CH10 * Z2) * PP02
                  = PP02 * CZ01 * (PP02 * PP02) * emb02 q2_CH_up_bw * (PP02 * PP02) * CZ01 * (PP02 * PP02) *
                      emb02 q2_CH_up_bw * (PP02 * PP02) * CH10 * (PP02 * PP02) * Z2 * PP02 := by rw [PP02_sq h2]; group
                _ = _ := by group
        _ = CH10 * Z0 * CH02 * CH10 * Z0 * CH02 * CZ01 * H2 := by
              rw [PP02_conj_CZ01 h2, PP02_conj_CH20_bw h2, PP02_conj_CH10 h2, PP02_conj_Z2 h2]; group
    calc emb01 q2_CH_tw * PP02 * (emb02 q2_CZ_bw * CH10 * PP01 * emb02 q2_CH_up_bw * U * Z2 * PP12)
        = emb01 q2_CH_tw * (PP02 * PP01) * emb02 q2_CH_up_bw * CH01 * (emb02 q2_CH_up_bw * U) * Z2 * PP12 := by
            rw [hPP01_left]; group
      _ = emb01 q2_CH_tw * PP12 * emb02 q2_CH_up_bw * (CH01 * U) * emb02 q2_CH_up_bw * Z2 * PP12 := by
            rw [hPP02_PP01, hcommU]; group
      _ = emb01 q2_CH_tw * PP12 * (emb02 q2_CH_up_bw * U) * CH01 * emb02 q2_CH_up_bw * Z2 * PP12 := by
            rw [hCH01_comm_U]; group
      _ = emb01 q2_CH_tw * (PP12 * U) * emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw * Z2 * PP12 := by
            rw [hcommU]; group
      _ = (emb01 q2_CH_tw * emb01 q2_CH_tw) * CH12 * emb01 q2_CH_tw *
            (PP12 * (emb02 q2_CH_up_bw * CH01 * emb02 q2_CH_up_bw * Z2) * PP12) := by
            rw [hPP12_U]; group
      _ = CH12 * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 * Z0 * CH02 * CZ01 * H2 := by
            rw [hCH01_tw_sq, one_mul, hPP12_mid]; group
  -- Step 4: Collapse `CZ01 * H2 * Tail` and walk `CZ01_bw` to RHS!
  have hCH12_eq : CH12 = emb12 q2_CH_tw * H2 := by
    change emb12 q2_CH = emb12 q2_CH_tw * emb12 q2_H1
    rw [← map_mul]; congr 1
    exact eq2_of_rep h2 rep_q2_CH (rep_q2_mul rep_q2_CH_tw rep_q2_H1) (by decide)
  calc emb01 q2_CH_tw * CH10 * emb01 q2_CZ_tw * CH02 * CH12 * CH10 * emb01 q2_CH_tw * emb12 q2_CH_tw
      = emb01 q2_CZ_bw * emb01 q2_CH_tw *
          ((CH10 * Z0 * CH02 * CH10 * Z0 * CH02) *
            (emb01 q2_CH_tw * emb12 q2_CH_tw * emb01 q2_CH_tw) *
            (CH02 * CH12 * Z0 * Z1 * emb01 q2_CH_tw)) := by rw [hA]; group
    _ = emb01 q2_CZ_bw * (emb01 q2_CH_tw * PP02 *
          (emb02 q2_CZ_bw * CH10 * PP01 * emb02 q2_CH_up_bw * U * Z2 * PP12)) * Tail := by
          rw [hB]; group
    _ = emb01 q2_CZ_bw * CH12 * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 * Z0 * CH02 *
          CZ01 * (H2 * CZ01) * CH02 * CH12 * Z0 * Z1 * emb01 q2_CH_tw := by
          rw [hC]; unfold Tail; group
    _ = (emb01 q2_CZ_bw * CH12) * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 * Z0 * CH02 *
          (CZ01 * CZ01) * (H2 * CH02) * CH12 * Z0 * Z1 * emb01 q2_CH_tw := by
          rw [H2_comm_emb01 q2_CZ]; group
    _ = CH12 * emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 * Z0 *
          (CH02 * CH02) * (H2 * CH12) * Z0 * Z1 * emb01 q2_CH_tw := by
          rw [CZ01_bw_comm_CH12 h2, CZ01_sq, mul_one, hH2_CH02]; group
    _ = (emb12 q2_CH_tw * H2) * emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 *
          (Z0 * emb12 q2_CH_tw) * Z0 * Z1 * emb01 q2_CH_tw := by
          rw [CH02_sq, mul_one, hH2_CH12_eq]; nth_rw 1 [hCH12_eq]; group
    _ = emb12 q2_CH_tw * (H2 * emb01 q2_CZ_bw) * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 *
          emb12 q2_CH_tw * (Z0 * Z0) * Z1 * emb01 q2_CH_tw := by
          rw [Z0_comm_emb12 q2_CH_tw]; group
    _ = emb12 q2_CH_tw * emb01 q2_CZ_bw * (H2 * emb01 q2_CH_tw) * CH10 * Z0 * CH02 * CH10 *
          emb12 q2_CH_tw * Z1 * emb01 q2_CH_tw := by
          rw [H2_comm_emb01 q2_CZ_bw, hZ0_sq, mul_one]; group
    _ = emb12 q2_CH_tw * emb01 q2_CZ_bw * emb01 q2_CH_tw * (H2 * CH10) * Z0 * CH02 * CH10 *
          emb12 q2_CH_tw * Z1 * emb01 q2_CH_tw := by
          rw [H2_comm_emb01 q2_CH_tw]; group
    _ = emb12 q2_CH_tw * emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * (H2 * Z0) * CH02 * CH10 *
          emb12 q2_CH_tw * Z1 * emb01 q2_CH_tw := by
          rw [H2_comm_emb01 q2_CH_up]; group
    _ = emb12 q2_CH_tw * emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * (H2 * CH02) * CH10 *
          emb12 q2_CH_tw * Z1 * emb01 q2_CH_tw := by
          rw [H2_comm_emb01 q2_Z0]; group
    _ = emb12 q2_CH_tw * emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * CH02 * (H2 * CH10) *
          emb12 q2_CH_tw * Z1 * emb01 q2_CH_tw := by
          rw [hH2_CH02]; group
    _ = emb12 q2_CH_tw * emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10 * Z0 * CH02 * CH10 *
          (H2 * emb12 q2_CH_tw) * Z1 * emb01 q2_CH_tw := by
          rw [H2_comm_emb01 q2_CH_up]; group
    _ = emb12 q2_CH_tw * (emb01 q2_CZ_bw * emb01 q2_CH_tw * CH10) * Z0 * CH02 * (CH10 * CH12) *
          Z1 * emb01 q2_CH_tw := by
          have h1 : H2 * emb12 q2_CH_tw = CH12 := by
            rw [← map_mul]; congr 1
            exact eq2_of_rep h2 (rep_q2_mul rep_q2_H1 rep_q2_CH_tw) rep_q2_CH (by decide)
          rw [h1]; group
    _ = emb12 q2_CH_tw * emb01 q2_CH_tw * CH10 * emb01 q2_CZ_bw * (Z0 * CH02) * CH12 * CH10 *
          Z1 * emb01 q2_CH_tw := by
          rw [hCZ01_bw_walk, ← hCH12_CH10]; group
    _ = emb12 q2_CH_tw * emb01 q2_CH_tw * CH10 * (emb01 q2_CZ_bw * CH02) * Z0 * CH12 * CH10 *
          Z1 * emb01 q2_CH_tw := by
          rw [← hCH02_Z0]; group
    _ = emb12 q2_CH_tw * emb01 q2_CH_tw * CH10 * CH02 * emb01 q2_CZ_bw * (Z0 * CH12) * CH10 *
          Z1 * emb01 q2_CH_tw := by
          rw [CZ01_bw_comm_CH02 h2]; group
    _ = emb12 q2_CH_tw * emb01 q2_CH_tw * CH10 * CH02 * (emb01 q2_CZ_bw * CH12) * Z0 * CH10 *
          Z1 * emb01 q2_CH_tw := by
          rw [Z0_comm_emb12 q2_CH]; group
    _ = emb12 q2_CH_tw * emb01 q2_CH_tw * CH10 * (CH02 * CH12) *
          (emb01 q2_CZ_bw * Z0 * CH10 * Z1 * emb01 q2_CH_tw) := by
          rw [CZ01_bw_comm_CH12 h2]; group
    _ = emb12 q2_CH_tw * emb01 q2_CH_tw * CH10 * CH12 * CH02 * emb01 q2_CZ_tw * CH10 * emb01 q2_CH_tw := by
          rw [eq135 h2, h2_fin]; group

end AppendixD3

end Circ

end RealCliffordCH

end
