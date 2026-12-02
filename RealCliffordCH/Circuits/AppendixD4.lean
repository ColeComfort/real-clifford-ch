module

public import RealCliffordCH.Circuits.AppendixD3

@[expose] public section

/-!
# Appendix D.3: 4-Qubit Multi-Controlled Gate Laws (`mcZ_anc 3`, `mcH_anc 2`, Eq `(246)`)

This module proves the 4-qubit auxiliary equations from **Appendix D.3** of Clément (2026) inside
`QCCirc 4`, parameterized by `h2 : CompleteAt 2` (for Eq `(246)`) and `h3 : CompleteAt 3` (for
`mcZ_anc 3` and `mcH_anc 2` laws via strong induction / Lemma D.3).

Key results proved here:
- **`eq246`**: `PP01 * PP23 = PP02 * PP13` (3-line consequence of `AppendixD3.eq130`, needs only `CompleteAt 2`!).
- **`mcZ3_eq_def`**, **`eq150`**: explicit decompositions of `mcZ_anc 3` in `QCCirc 4`.
- **`eq154`–`eq160`**: `mcZ_anc 3` commutes with `Z3`, `H3`, `X3`, `CZ13`, `CZ23`, `CZ03` and is
  symmetric under `s12`.
- **`eq161`**, **`eq162`**: `s01` control symmetry of `mcZ_anc 3` and `mcH_anc 2`.
- **`eq163`**, **`eq165`**, **`eq166`**, **`eq167`**: `mcZ_anc 3` commutes with `CH23`, reverse
  factorization, and involutions `mcZ_anc 3² = 1`, `mcH_anc 2² = 1`.
- **`eq170_0` / `eq170_1` / `eq170_2`** and **`eq171_0` / `eq171_1`**: positive/negative control
  merges for `mcZ_anc 3` and `mcH_anc 2`.
-/

namespace RealCliffordCH

namespace Circ

namespace AppendixD4

open AppendixB AppendixD QCCirc AppendixD3

/-! ### 1. 4-Qubit Swaps, Embeddings (`QCCirc 3 →* QCCirc 4`, `QCCirc 2 →* QCCirc 4`), and Generators -/

def s01 : QCCirc 4 := sAdj 4 0 (by omega)
def s12 : QCCirc 4 := sAdj 4 1 (by omega)
def s23 : QCCirc 4 := sAdj 4 2 (by omega)

@[simp] lemma s01_sq : s01 * s01 = 1 := sAdj_mul_self 4 0 (by omega)
@[simp] lemma s12_sq : s12 * s12 = 1 := sAdj_mul_self 4 1 (by omega)
@[simp] lemma s23_sq : s23 * s23 = 1 := sAdj_mul_self 4 2 (by omega)
@[simp] lemma s01_inv : s01⁻¹ = s01 := sAdj_inv 4 0 (by omega)
@[simp] lemma s12_inv : s12⁻¹ = s12 := sAdj_inv 4 1 (by omega)
@[simp] lemma s23_inv : s23⁻¹ = s23 := sAdj_inv 4 2 (by omega)

lemma s01_comm_s23 : s01 * s23 = s23 * s01 := sAdj_comm (n := 4) (i := 0) (j := 2) (by omega) (by omega)
lemma s01_braid_s12 : s01 * s12 * s01 = s12 * s01 * s12 := sAdj_braid (n := 4) (i := 0) (by omega)
lemma s12_braid_s23 : s12 * s23 * s12 = s23 * s12 * s23 := sAdj_braid (n := 4) (i := 1) (by omega)

/-- Embed `QCCirc 3` on wires `(0, 1, 2)` of 4 qubits (`c ⊗ id1`). -/
def emb012 : QCCirc 3 →* QCCirc 4 := placeHom 4 0 3 (by omega)

/-- Embed `QCCirc 3` on wires `(1, 2, 3)` of 4 qubits (`id1 ⊗ c`). -/
def emb123 : QCCirc 3 →* QCCirc 4 := placeHom 4 1 3 (by omega)

/-- Embed `QCCirc 3` on wires `(0, 1, 3)` of 4 qubits via `s23`-conjugation of `emb012`. -/
def emb013 : QCCirc 3 →* QCCirc 4 where
  toFun x := s23 * emb012 x * s23
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul]
    calc s23 * (emb012 x * emb012 y) * s23
        = s23 * emb012 x * (s23 * s23) * emb012 y * s23 := by rw [s23_sq]; group
      _ = s23 * emb012 x * s23 * (s23 * emb012 y * s23) := by group

/-- Embed `QCCirc 3` on wires `(0, 2, 3)` of 4 qubits via `s01`-conjugation of `emb123`. -/
def emb023 : QCCirc 3 →* QCCirc 4 where
  toFun x := s01 * emb123 x * s01
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul]
    calc s01 * (emb123 x * emb123 y) * s01
        = s01 * emb123 x * (s01 * s01) * emb123 y * s01 := by rw [s01_sq]; group
      _ = s01 * emb123 x * s01 * (s01 * emb123 y * s01) := by group

/-- 2-qubit embeddings into `QCCirc 4`. -/
def e01 : QCCirc 2 →* QCCirc 4 := emb012.comp AppendixD3.emb01
def e12 : QCCirc 2 →* QCCirc 4 := emb012.comp AppendixD3.emb12
def e23 : QCCirc 2 →* QCCirc 4 := emb123.comp AppendixD3.emb12
def e02 : QCCirc 2 →* QCCirc 4 := emb012.comp AppendixD3.emb02
def e13 : QCCirc 2 →* QCCirc 4 := emb123.comp AppendixD3.emb02
def e03 : QCCirc 2 →* QCCirc 4 := emb013.comp AppendixD3.emb02

lemma e01_eq_place : e01 = placeHom 4 0 2 (by omega) := by
  ext x; unfold e01 emb012 AppendixD3.emb01
  exact (placeHom_comp (n := 4) (k1 := 0) (m1 := 3) (k2 := 0) (m2 := 2) (by omega) (by omega) x)

lemma e12_eq_place : e12 = placeHom 4 1 2 (by omega) := by
  ext x; unfold e12 emb012 AppendixD3.emb12
  exact (placeHom_comp (n := 4) (k1 := 0) (m1 := 3) (k2 := 1) (m2 := 2) (by omega) (by omega) x)

lemma e23_eq_place : e23 = placeHom 4 2 2 (by omega) := by
  ext x; unfold e23 emb123 AppendixD3.emb12
  exact (placeHom_comp (n := 4) (k1 := 1) (m1 := 3) (k2 := 1) (m2 := 2) (by omega) (by omega) x)

lemma emb123_emb01_eq_e12 (x : QCCirc 2) : emb123 (AppendixD3.emb01 x) = e12 x := by
  rw [e12_eq_place]; unfold emb123 AppendixD3.emb01
  exact placeHom_comp (n := 4) (k1 := 1) (m1 := 3) (k2 := 0) (m2 := 2) (by omega) (by omega) x

lemma emb012_s01 : emb012 AppendixD3.s01 = s01 := by
  rw [AppendixD3.s01_eq_emb01]; change e01 q2_swap = s01
  rw [e01_eq_place, s01, sAdj_eq_place]; rfl

lemma emb012_s12 : emb012 AppendixD3.s12 = s12 := by
  rw [AppendixD3.s12_eq_emb12]; change e12 q2_swap = s12
  rw [e12_eq_place, s12, sAdj_eq_place]; rfl

lemma emb123_s01 : emb123 AppendixD3.s01 = s12 := by
  rw [AppendixD3.s01_eq_emb01, emb123_emb01_eq_e12, e12_eq_place, s12, sAdj_eq_place]; rfl

lemma emb123_s12 : emb123 AppendixD3.s12 = s23 := by
  rw [AppendixD3.s12_eq_emb12]; change e23 q2_swap = s23
  rw [e23_eq_place, s23, sAdj_eq_place]; rfl

lemma e01_comm_e23 (x y : QCCirc 2) : e01 x * e23 y = e23 y * e01 x := by
  rw [e01_eq_place, e23_eq_place]
  exact placeHom_disjoint_comm (n := 4) (k1 := 0) (m1 := 2) (k2 := 2) (m2 := 2) (by omega) (by omega) x y

lemma s23_comm_e01 (x : QCCirc 2) : s23 * e01 x = e01 x * s23 := by
  rw [← emb123_s12, AppendixD3.s12_eq_emb12]; exact (e01_comm_e23 x q2_swap).symm

lemma s01_comm_e23 (x : QCCirc 2) : s01 * e23 x = e23 x * s01 := by
  rw [← emb012_s01, AppendixD3.s01_eq_emb01]; exact e01_comm_e23 q2_swap x

lemma emb013_emb01 (x : QCCirc 2) : emb013 (AppendixD3.emb01 x) = e01 x := by
  change s23 * e01 x * s23 = e01 x
  rw [s23_comm_e01 x, mul_assoc, s23_sq, mul_one]

lemma emb013_emb12 (x : QCCirc 2) : emb013 (AppendixD3.emb12 x) = e13 x := by
  change s23 * e12 x * s23 = emb123 (AppendixD3.s12 * AppendixD3.emb01 x * AppendixD3.s12)
  rw [map_mul, map_mul, emb123_s12, emb123_emb01_eq_e12]

lemma emb023_emb12 (x : QCCirc 2) : emb023 (AppendixD3.emb12 x) = e23 x := by
  change s01 * e23 x * s01 = e23 x
  rw [s01_comm_e23 x, mul_assoc, s01_sq, mul_one]

lemma emb023_emb01 (x : QCCirc 2) : emb023 (AppendixD3.emb01 x) = e02 x := by
  change s01 * emb123 (AppendixD3.emb01 x) * s01 = emb012 (AppendixD3.emb02 x)
  rw [emb123_emb01_eq_e12, ← AppendixD3.s01_conj_emb12 x, map_mul, map_mul, emb012_s01]; rfl

lemma emb023_emb02 (x : QCCirc 2) : emb023 (AppendixD3.emb02 x) = e03 x := by
  change s01 * e13 x * s01 = s23 * e02 x * s23
  rw [← emb013_emb12 x]
  change s01 * (s23 * e12 x * s23) * s01 = s23 * e02 x * s23
  calc s01 * (s23 * e12 x * s23) * s01
      = (s01 * s23) * e12 x * (s23 * s01) := by group
    _ = s23 * s01 * e12 x * (s01 * s23) := by rw [s01_comm_s23]
    _ = s23 * (s01 * e12 x * s01) * s23 := by group
    _ = s23 * e02 x * s23 := by
          have h : s01 * e12 x * s01 = e02 x := by
            rw [← emb123_emb01_eq_e12]; exact emb023_emb01 x
          rw [h]

lemma s01_conj_e13 (x : QCCirc 2) : s01 * e13 x * s01 = e03 x := emb023_emb02 x
lemma s01_conj_e03 (x : QCCirc 2) : s01 * e03 x * s01 = e13 x := by
  rw [← s01_conj_e13 x]; calc s01 * (s01 * e13 x * s01) * s01 = (s01 * s01) * e13 x * (s01 * s01) := by group
    _ = e13 x := by rw [s01_sq]; group

lemma s12_conj_e01 (x : QCCirc 2) : s12 * e01 x * s12 = e02 x := by
  rw [← emb012_s12]
  change emb012 AppendixD3.s12 * emb012 (AppendixD3.emb01 x) * emb012 AppendixD3.s12 = _
  rw [← map_mul, ← map_mul]; rfl

lemma s12_conj_e02 (x : QCCirc 2) : s12 * e02 x * s12 = e01 x := by
  rw [← s12_conj_e01 x]; calc s12 * (s12 * e01 x * s12) * s12 = (s12 * s12) * e01 x * (s12 * s12) := by group
    _ = e01 x := by rw [s12_sq]; group

lemma s12_conj_e13 (x : QCCirc 2) : s12 * e13 x * s12 = e23 x := by
  rw [← emb123_s01]
  change emb123 AppendixD3.s01 * emb123 (AppendixD3.emb02 x) * emb123 AppendixD3.s01 = emb123 (AppendixD3.emb12 x)
  rw [← map_mul, ← map_mul, AppendixD3.s01_conj_emb02 x]

lemma s12_conj_e23 (x : QCCirc 2) : s12 * e23 x * s12 = e13 x := by
  rw [← s12_conj_e13 x]; calc s12 * (s12 * e13 x * s12) * s12 = (s12 * s12) * e13 x * (s12 * s12) := by group
    _ = e13 x := by rw [s12_sq]; group

lemma s12_comm_e03 (x : QCCirc 2) : s12 * e03 x = e03 x * s12 := by
  have hs : s12 * e03 x * s12 = e03 x := by
    have h23 : s23 * e01 x * s23 = e01 x := by rw [s23_comm_e01 x, mul_assoc, s23_sq, mul_one]
    calc s12 * e03 x * s12 = s12 * (s23 * e02 x * s23) * s12 := rfl
      _ = (s12 * s23) * (s12 * e01 x * s12) * (s23 * s12) := by rw [← s12_conj_e01 x]; group
      _ = (s12 * s23 * s12) * e01 x * (s12 * s23 * s12) := by group
      _ = (s23 * s12 * s23) * e01 x * (s23 * s12 * s23) := by rw [s12_braid_s23]
      _ = s23 * s12 * (s23 * e01 x * s23) * s12 * s23 := by group
      _ = s23 * (s12 * e01 x * s12) * s23 := by rw [h23]; group
      _ = s23 * e02 x * s23 := by rw [s12_conj_e01 x]
      _ = e03 x := rfl
  calc s12 * e03 x = s12 * e03 x * (s12 * s12) := by rw [s12_sq, mul_one]
    _ = (s12 * e03 x * s12) * s12 := by group
    _ = e03 x * s12 := by rw [hs]

lemma e02_comm_e13 (x y : QCCirc 2) : e02 x * e13 y = e13 y * e02 x := by
  have h := congrArg (fun u => s12 * u * s12) (e01_comm_e23 x y)
  have hL : s12 * (e01 x * e23 y) * s12 = e02 x * e13 y := by
    calc s12 * (e01 x * e23 y) * s12 = s12 * e01 x * (s12 * s12) * e23 y * s12 := by rw [s12_sq]; group
      _ = (s12 * e01 x * s12) * (s12 * e23 y * s12) := by group
      _ = e02 x * e13 y := by rw [s12_conj_e01, s12_conj_e23]
  have hR : s12 * (e23 y * e01 x) * s12 = e13 y * e02 x := by
    calc s12 * (e23 y * e01 x) * s12 = s12 * e23 y * (s12 * s12) * e01 x * s12 := by rw [s12_sq]; group
      _ = (s12 * e23 y * s12) * (s12 * e01 x * s12) := by group
      _ = e13 y * e02 x := by rw [s12_conj_e23, s12_conj_e01]
  rw [hL, hR] at h; exact h

lemma e03_comm_e12 (x y : QCCirc 2) : e03 x * e12 y = e12 y * e03 x := by
  have h := congrArg (fun u => s01 * u * s01) (e02_comm_e13 y x).symm
  have h1 : s01 * e02 y * s01 = e12 y := by
    rw [← emb023_emb01 y]
    change s01 * (s01 * emb123 (AppendixD3.emb01 y) * s01) * s01 = e12 y
    rw [emb123_emb01_eq_e12]
    calc s01 * (s01 * e12 y * s01) * s01 = (s01 * s01) * e12 y * (s01 * s01) := by group
      _ = e12 y := by rw [s01_sq]; group
  have hL : s01 * (e13 x * e02 y) * s01 = e03 x * e12 y := by
    calc s01 * (e13 x * e02 y) * s01 = s01 * e13 x * (s01 * s01) * e02 y * s01 := by rw [s01_sq]; group
      _ = (s01 * e13 x * s01) * (s01 * e02 y * s01) := by group
      _ = e03 x * e12 y := by rw [s01_conj_e13, h1]
  have hR : s01 * (e02 y * e13 x) * s01 = e12 y * e03 x := by
    calc s01 * (e02 y * e13 x) * s01 = s01 * e02 y * (s01 * s01) * e13 x * s01 := by rw [s01_sq]; group
      _ = (s01 * e02 y * s01) * (s01 * e13 x * s01) := by group
      _ = e12 y * e03 x := by rw [h1, s01_conj_e13]
  rw [hL, hR] at h; exact h

/-- Standard 4-qubit gate abbreviations. -/
abbrev X0 : QCCirc 4 := e01 q2_X0
abbrev X1 : QCCirc 4 := e01 q2_X1
abbrev X2 : QCCirc 4 := e23 q2_X0
abbrev X3 : QCCirc 4 := e23 q2_X1
abbrev Z0 : QCCirc 4 := e01 q2_Z0
abbrev Z1 : QCCirc 4 := e01 q2_Z1
abbrev Z2 : QCCirc 4 := e23 q2_Z0
abbrev Z3 : QCCirc 4 := e23 q2_Z1
abbrev H0 : QCCirc 4 := e01 q2_H0
abbrev H1 : QCCirc 4 := e01 q2_H1
abbrev H2 : QCCirc 4 := e23 q2_H0
abbrev H3 : QCCirc 4 := e23 q2_H1
abbrev CZ01 : QCCirc 4 := e01 q2_CZ
abbrev CZ12 : QCCirc 4 := e12 q2_CZ
abbrev CZ23 : QCCirc 4 := e23 q2_CZ
abbrev CZ02 : QCCirc 4 := e02 q2_CZ
abbrev CZ13 : QCCirc 4 := e13 q2_CZ
abbrev CZ03 : QCCirc 4 := e03 q2_CZ
abbrev CH01 : QCCirc 4 := e01 q2_CH
abbrev CH12 : QCCirc 4 := e12 q2_CH
abbrev CH23 : QCCirc 4 := e23 q2_CH
abbrev CH02 : QCCirc 4 := e02 q2_CH
abbrev CH13 : QCCirc 4 := e13 q2_CH
abbrev CH03 : QCCirc 4 := e03 q2_CH
abbrev PP01 : QCCirc 4 := e01 q2_PP
abbrev PP12 : QCCirc 4 := e12 q2_PP
abbrev PP23 : QCCirc 4 := e23 q2_PP
abbrev PP02 : QCCirc 4 := e02 q2_PP
abbrev PP13 : QCCirc 4 := e13 q2_PP
abbrev PP03 : QCCirc 4 := e03 q2_PP
abbrev ZX123 : QCCirc 4 := emb123 AppendixD3.ZX012
abbrev XZ123 : QCCirc 4 := emb123 AppendixD3.XZ012

/-- `mcZ_anc 3` in `QCCirc 4`. -/
def mcZ3 : QCCirc 4 := of (mcZ_anc 3) (hasType_mcZ_anc 3)

/-- `mcH_anc 2` in `QCCirc 4`. -/
def mcH2 : QCCirc 4 := of (mcH_anc 2) (hasType_mcH_anc 2)

/-! ### 2. Fast 3-Qubit `FunRepresents` Automation & Single-Wire Identities -/

def f3_ZX : FunMat := fun i j =>
  if i == 6 && j == 7 then Dyadic2.one
  else if i == 7 && j == 6 then Dyadic2.negOne
  else if i == j && i < 6 then Dyadic2.one
  else Dyadic2.zero

def f3_XZ : FunMat := fun i j =>
  if i == 6 && j == 7 then Dyadic2.negOne
  else if i == 7 && j == 6 then Dyadic2.one
  else if i == j && i < 6 then Dyadic2.one
  else Dyadic2.zero

def f3_emb02 (F : FunMat) : FunMat := fun i j =>
  if (i / 2) % 2 == (j / 2) % 2 then F ((i / 4) * 2 + i % 2) ((j / 4) * 2 + j % 2)
  else Dyadic2.zero

lemma rep_q3_one : FunRepresents idF (1 : QCCirc 3).evalMat := by
  rw [evalMat_one]; exact FunRepresents.one 8

lemma rep_q3_mul {a b : QCCirc 3} {FA FB : FunMat}
    (ha : FunRepresents FA a.evalMat) (hb : FunRepresents FB b.evalMat) :
    FunRepresents (mulF 8 FA FB) (a * b).evalMat := by
  rw [evalMat_mul]; exact FunRepresents.mul ha hb

lemma rep_q3_emb01 {a : QCCirc 2} {F : FunMat} (h : FunRepresents F a.evalMat) :
    FunRepresents (kronF 2 F idF) (AppendixD3.emb01 a).evalMat := by
  refine Quotient.inductionOn a (fun c => ?_) h
  intro h; change FunRepresents (kronF 2 F idF) (AppendixD3.emb01 (of c.1 c.2)).evalMat
  rw [AppendixD3.emb01_of c.2, evalMat_of, Circ.evalMat_par c.2 .id1]
  have hc : FunRepresents F (c.1.evalMat 2) := h
  simpa [Circ.evalMat, QMat.matId1] using FunRepresents.kron hc (FunRepresents.one (2 ^ 1))

lemma rep_q3_emb12 {a : QCCirc 2} {F : FunMat} (h : FunRepresents F a.evalMat) :
    FunRepresents (kronF 4 idF F) (AppendixD3.emb12 a).evalMat := by
  refine Quotient.inductionOn a (fun c => ?_) h
  intro h; change FunRepresents (kronF 4 idF F) (AppendixD3.emb12 (of c.1 c.2)).evalMat
  rw [AppendixD3.emb12_of c.2, evalMat_of, Circ.evalMat_par .id1 c.2]
  have hc : FunRepresents F (c.1.evalMat 2) := h
  simpa [Circ.evalMat, QMat.matId1] using FunRepresents.kron (FunRepresents.one (2 ^ 1)) hc

lemma rep_q3_emb02 {a : QCCirc 2} {F : FunMat} (h : FunRepresents F a.evalMat) :
    FunRepresents (f3_emb02 F) (AppendixD3.emb02 a).evalMat := by
  have hsw : ∀ i k : Fin 8,
      (QMat.kron (1 : QMat 1) QMat.matSwap) i k =
        if k.val = (i.val / 4) * 4 + (i.val % 2) * 2 + (i.val / 2) % 2 then 1 else 0 := by
    intro i k; fin_cases i <;> fin_cases k <;> simp [QMat.kron, QMat.matSwap, Matrix.one_apply]
  have hs12 : (AppendixD3.s12).evalMat = QMat.kron (1 : QMat 1) QMat.matSwap := by
    rw [AppendixD3.s12_eq_emb12, q2_swap, AppendixD3.emb12_of .swap, evalMat_of, Circ.evalMat_par .id1 .swap]
    rfl
  have he01 : (AppendixD3.emb01 a).evalMat = QMat.kron a.evalMat (1 : QMat 1) := by
    refine Quotient.inductionOn a (fun c => ?_)
    change (AppendixD3.emb01 (of c.1 c.2)).evalMat = QMat.kron (of c.1 c.2).evalMat (1 : QMat 1)
    rw [AppendixD3.emb01_of c.2, evalMat_of, evalMat_of, Circ.evalMat_par c.2 .id1]; rfl
  have hmat : (AppendixD3.emb02 a).evalMat =
      QMat.kron (1 : QMat 1) QMat.matSwap * QMat.kron a.evalMat (1 : QMat 1) *
      QMat.kron (1 : QMat 1) QMat.matSwap := by
    change (AppendixD3.s12 * AppendixD3.emb01 a * AppendixD3.s12).evalMat = _
    rw [evalMat_mul, evalMat_mul, hs12, he01]
  rw [hmat]
  intro i j
  let si : Fin 8 := ⟨(i.val / 4) * 4 + (i.val % 2) * 2 + (i.val / 2) % 2, by omega⟩
  let sj : Fin 8 := ⟨(j.val / 4) * 4 + (j.val % 2) * 2 + (j.val / 2) % 2, by omega⟩
  have h1 : ∀ k : Fin 8, (QMat.kron (1 : QMat 1) QMat.matSwap) i k = if k = si then 1 else 0 := by
    intro k; rw [hsw i k]; simp only [Fin.ext_iff, si]
  have h2 : ∀ k : Fin 8, (QMat.kron (1 : QMat 1) QMat.matSwap) k j = if k = sj then 1 else 0 := by
    intro k; rw [hsw k j]
    have hiff : j.val = k.val / 4 * 4 + k.val % 2 * 2 + k.val / 2 % 2 ↔ k = sj := by
      dsimp [sj]; fin_cases k <;> fin_cases j <;> decide
    simp only [hiff]
  simp only [Matrix.mul_apply, h1, h2, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff, Nat.pow_one, f3_emb02]
  have hsi_mod : si.val % 2 = (i.val / 2) % 2 := by dsimp [si]; omega
  have hsj_mod : sj.val % 2 = (j.val / 2) % 2 := by dsimp [sj]; omega
  have hsi_div : si.val / 2 = (i.val / 4) * 2 + i.val % 2 := by dsimp [si]; omega
  have hsj_div : sj.val / 2 = (j.val / 4) * 2 + j.val % 2 := by dsimp [sj]; omega
  have hsi_lt : si.val / 2 < 4 := by omega
  have hsj_lt : sj.val / 2 < 4 := by omega
  by_cases hmod : (i.val / 2) % 2 = (j.val / 2) % 2
  · have hmod' : si.val % 2 = sj.val % 2 := by rw [hsi_mod, hsj_mod]; exact hmod
    simp only [hmod, beq_self_eq_true, ↓reduceIte, hmod', mul_one]
    have := h ⟨si.val / 2, hsi_lt⟩ ⟨sj.val / 2, hsj_lt⟩
    simpa only [hsi_div, hsj_div] using this
  · have hbeq : ((i.val / 2) % 2 == (j.val / 2) % 2) = false := beq_false_of_ne hmod
    have hne : si.val % 2 ≠ sj.val % 2 := by rw [hsi_mod, hsj_mod]; exact hmod
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hne, mul_zero]
    simp [Dyadic2.toQSqrt2, Dyadic2.zero]; rfl

lemma rep_q3_ZX : FunRepresents f3_ZX AppendixD3.ZX012.evalMat := by
  simp only [AppendixD3.ZX012, evalMat_of, evalMat_mcZX2]
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [f3_ZX, matMcZX2, Dyadic2.toQSqrt2, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero] <;> rfl

lemma rep_q3_XZ : FunRepresents f3_XZ AppendixD3.XZ012.evalMat := by
  simp only [AppendixD3.XZ012, evalMat_of, evalMat_mcXZ2]
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [f3_XZ, matMcXZ2, Dyadic2.toQSqrt2, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero] <;> rfl

/-- **1-line 3-qubit completeness decision procedure** inside `QCCirc 3`! -/
lemma eq3_of_rep (h3 : CompleteAt 3) {a b : QCCirc 3} {FA FB : FunMat}
    (ha : FunRepresents FA a.evalMat) (hb : FunRepresents FB b.evalMat)
    (hdec : funBeq 8 FA FB = true) : a = b :=
  eq_of_complete h3 (FunRepresents.eq_of_funBeq ha hb hdec)

lemma Z3_eq_e13 : Z3 = e13 q2_Z1 := by
  change emb123 AppendixD3.Z2 = emb123 (AppendixD3.emb02 q2_Z1)
  rw [AppendixD3.Z2_eq_emb02]

lemma Z3_eq_e03 : Z3 = e03 q2_Z1 := by
  rw [Z3_eq_e13, ← emb013_emb12 q2_Z1]
  change emb013 AppendixD3.Z2 = emb013 (AppendixD3.emb02 q2_Z1)
  rw [AppendixD3.Z2_eq_emb02]

lemma H3_eq_e13 : H3 = e13 q2_H1 := by
  change emb123 AppendixD3.H2 = emb123 (AppendixD3.emb02 q2_H1)
  rw [AppendixD3.H2_eq_emb02]

lemma H3_eq_e03 : H3 = e03 q2_H1 := by
  rw [H3_eq_e13, ← emb013_emb12 q2_H1]
  change emb013 AppendixD3.H2 = emb013 (AppendixD3.emb02 q2_H1)
  rw [AppendixD3.H2_eq_emb02]

lemma X0_eq_e03 : X0 = e03 q2_X0 := by
  change e01 q2_X0 = e03 q2_X0
  rw [← emb013_emb01 q2_X0]
  change emb013 AppendixD3.X0 = emb013 (AppendixD3.emb02 q2_X0)
  rw [AppendixD3.X0_eq_emb02]

/-! ### 3. Equation `(246)`: `PP01 * PP23 = PP02 * PP13` (3 Lines from `eq130`!) -/

/-- **Appendix D.3 Eq `(246)`**: `PP01 * PP23 = PP02 * PP13` (needs ONLY `h2 : CompleteAt 2`!). -/
theorem eq246 (h2 : CompleteAt 2) : PP01 * PP23 = PP02 * PP13 := by
  have h012 : PP01 * PP12 = PP02 := by
    change emb012 AppendixD3.PP01 * emb012 AppendixD3.PP12 = emb012 AppendixD3.PP02
    rw [← map_mul, AppendixD3.eq130 h2]
  have h123 : PP12 * PP23 = PP13 := by
    change e12 q2_PP * e23 q2_PP = e13 q2_PP
    rw [← emb123_emb01_eq_e12 q2_PP]
    change emb123 AppendixD3.PP01 * emb123 AppendixD3.PP12 = emb123 AppendixD3.PP02
    rw [← map_mul, AppendixD3.eq130 h2]
  have h12_sq : PP12 * PP12 = 1 := by
    change emb012 AppendixD3.PP12 * emb012 AppendixD3.PP12 = 1
    rw [← map_mul, AppendixD3.PP12_sq h2, map_one]
  rw [← h012, ← h123]
  calc PP01 * PP23 = PP01 * (PP12 * PP12) * PP23 := by rw [h12_sq, mul_one]
    _ = PP01 * PP12 * (PP12 * PP23) := by group

/-! ### 4. Exact Decompositions of `mcZ3` and `mcH2` in `QCCirc 4` -/

lemma emb012_of {c : Circ} (hc : HasType c 3) :
    emb012 (of c hc) = of (.par c .id1) (.par hc .id1) := by
  unfold emb012; rw [placeHom_of, of_eq_iff]; unfold place
  exact .prop (.par_cong (.empty_left hc) (.empty_left .id1))

lemma emb123_of {c : Circ} (hc : HasType c 3) :
    emb123 (of c hc) = of (.par .id1 c) (.par .id1 hc) := by
  unfold emb123; rw [placeHom_of, of_eq_iff]; unfold place
  exact .prop (.trans (.empty_right (.par (hasType_idN 1) hc))
    (.par_cong (.empty_left .id1) (.refl hc)))

lemma mcZ3_eq_def : mcZ3 = CZ03 * XZ123 * CZ03 * ZX123 := by
  have ht_sw : HasType (.par (idN 1) swap02) 4 := HasType.par (n1 := 1) (n2 := 3) (hasType_idN 1) hasType_swap02
  have ht_mc2 : HasType (.par (mcZ_anc 2) .id1) 4 := HasType.par (n1 := 3) (n2 := 1) (hasType_mcZ_anc 2) .id1
  have ht_zx : HasType (.par (idN 1) mcZX2) 4 := HasType.par (n1 := 1) (n2 := 3) (hasType_idN 1) hasType_mcZX2
  have ht_xz : HasType (.par (idN 1) mcXZ2) 4 := HasType.par (n1 := 1) (n2 := 3) (hasType_idN 1) hasType_mcXZ2
  have ht_g2 : HasType (chain 4 [.par (idN 1) swap02, .par (mcZ_anc 2) .id1, .par (idN 1) swap02]) 4 :=
    hasType_chain _ (by simp [ht_sw, ht_mc2])
  have hg1 : of (.par (idN 1) mcZX2) ht_zx = ZX123 := by
    unfold ZX123 AppendixD3.ZX012; rw [emb123_of hasType_mcZX2, of_eq_iff]
    exact .prop (.par_cong (.empty_left .id1) (.refl hasType_mcZX2))
  have hg3 : of (.par (idN 1) mcXZ2) ht_xz = XZ123 := by
    unfold XZ123 AppendixD3.XZ012; rw [emb123_of hasType_mcXZ2, of_eq_iff]
    exact .prop (.par_cong (.empty_left .id1) (.refl hasType_mcXZ2))
  have hsw : of (.par (idN 1) swap02) ht_sw = emb123 AppendixD3.s02 := by
    unfold AppendixD3.s02; rw [emb123_of hasType_swap02, of_eq_iff]
    exact .prop (.par_cong (.empty_left .id1) (.refl hasType_swap02))
  have hmc2 : of (.par (mcZ_anc 2) .id1) ht_mc2 = CZ01 := by
    unfold mcZ_anc
    change of (.par (.par .CZ .id1) .id1) _ = emb012 (AppendixD3.emb01 (of .CZ .CZ))
    rw [AppendixD3.emb01_of .CZ, emb012_of (AppendixD3.ht01 .CZ)]
  have hg2_eq : emb123 AppendixD3.s02 * CZ01 * emb123 AppendixD3.s02 = CZ03 := by
    have h23 : s23 * CZ01 * s23 = CZ01 := by rw [s23_comm_e01 q2_CZ, mul_assoc, s23_sq, mul_one]
    rw [AppendixD3.s02_eq_120, map_mul, map_mul, emb123_s12, emb123_s01]
    calc s23 * s12 * s23 * CZ01 * (s23 * s12 * s23)
        = s23 * s12 * (s23 * CZ01 * s23) * s12 * s23 := by group
      _ = s23 * (s12 * CZ01 * s12) * s23 := by rw [h23]; group
      _ = s23 * CZ02 * s23 := by rw [s12_conj_e01 q2_CZ]
      _ = CZ03 := rfl
  have hg2 : of (chain 4 [.par (idN 1) swap02, .par (mcZ_anc 2) .id1, .par (idN 1) swap02]) ht_g2 = CZ03 := by
    rw [of_chain_three ht_sw ht_mc2 ht_sw, hsw, hmc2, hg2_eq]
  have ht_all : HasType (chain 4 [.par (idN 1) mcZX2,
      chain 4 [.par (idN 1) swap02, .par (mcZ_anc 2) .id1, .par (idN 1) swap02],
      .par (idN 1) mcXZ2,
      chain 4 [.par (idN 1) swap02, .par (mcZ_anc 2) .id1, .par (idN 1) swap02]]) 4 :=
    hasType_chain _ (by simp [ht_zx, ht_g2, ht_xz])
  have hmcZ3 : mcZ3 = of (chain 4 [.par (idN 1) mcZX2,
      chain 4 [.par (idN 1) swap02, .par (mcZ_anc 2) .id1, .par (idN 1) swap02],
      .par (idN 1) mcXZ2,
      chain 4 [.par (idN 1) swap02, .par (mcZ_anc 2) .id1, .par (idN 1) swap02]]) ht_all := rfl
  rw [hmcZ3, of_chain_four ht_zx ht_g2 ht_xz ht_g2, hg1, hg2, hg3]

lemma mcH2_eq_def : mcH2 = PP23 * mcZ3 * PP23 := by
  have ht_pp : HasType (.par (idN 2) PP) 4 := HasType.par (n1 := 2) (n2 := 2) (hasType_idN 2) hasType_PP
  have hpp : of (.par (idN 2) PP) ht_pp = PP23 := by
    change _ = e23 q2_PP
    rw [e23_eq_place, q2_PP, placeHom_of, of_eq_iff]; unfold place
    exact .prop (.symm (.empty_right ht_pp))
  have ht_all : HasType (chain 4 [.par (idN 2) PP, mcZ_anc 3, .par (idN 2) PP]) 4 :=
    hasType_chain _ (by simp [ht_pp, hasType_mcZ_anc 3])
  have hmcH2 : mcH2 = of (chain 4 [.par (idN 2) PP, mcZ_anc 3, .par (idN 2) PP]) ht_all := rfl
  rw [hmcH2, of_chain_three ht_pp (hasType_mcZ_anc 3) ht_pp, hpp]; rfl

/-! ### 5. Core 4-Qubit Laws of `mcZ_anc 3` and `mcH_anc 2` (Given `h3 : CompleteAt 3`) -/

lemma CZ03_sq : CZ03 * CZ03 = 1 := by
  change emb013 AppendixD3.CZ02 * emb013 AppendixD3.CZ02 = 1
  rw [← map_mul, AppendixD3.CZ02_sq, map_one]
lemma CZ13_sq : CZ13 * CZ13 = 1 := by
  change emb123 AppendixD3.CZ02 * emb123 AppendixD3.CZ02 = 1
  rw [← map_mul, AppendixD3.CZ02_sq, map_one]
lemma CZ12_sq : CZ12 * CZ12 = 1 := by
  change emb012 AppendixD3.CZ12 * emb012 AppendixD3.CZ12 = 1
  rw [← map_mul, AppendixD3.CZ12_sq, map_one]
lemma CZ02_sq : CZ02 * CZ02 = 1 := by
  change emb012 AppendixD3.CZ02 * emb012 AppendixD3.CZ02 = 1
  rw [← map_mul, AppendixD3.CZ02_sq, map_one]
lemma CH23_sq : CH23 * CH23 = 1 := by
  change emb123 AppendixD3.CH12 * emb123 AppendixD3.CH12 = 1
  rw [← map_mul, AppendixD3.CH12_sq, map_one]
lemma PP23_sq (h2 : CompleteAt 2) : PP23 * PP23 = 1 := by
  change emb123 AppendixD3.PP12 * emb123 AppendixD3.PP12 = 1
  rw [← map_mul, AppendixD3.PP12_sq h2, map_one]
lemma X0_sq (h2 : CompleteAt 2) : X0 * X0 = 1 := by
  change emb012 AppendixD3.X0 * emb012 AppendixD3.X0 = 1
  rw [← map_mul, AppendixD3.X0_sq h2, map_one]

lemma CZ03_comm_CZ13 : CZ03 * CZ13 = CZ13 * CZ03 := by
  change e03 q2_CZ * e13 q2_CZ = e13 q2_CZ * e03 q2_CZ
  rw [← emb013_emb12 q2_CZ]
  change emb013 AppendixD3.CZ02 * emb013 AppendixD3.CZ12 = emb013 AppendixD3.CZ12 * emb013 AppendixD3.CZ02
  rw [← map_mul, ← map_mul]; congr 1
  -- `CZ02 * CZ12 = CZ12 * CZ02` in `QCCirc 3`:
  have h := congrArg (fun u => AppendixD3.s12 * u * AppendixD3.s12) AppendixD3.eq12_3
  have hs : AppendixD3.s12 * AppendixD3.CZ12 * AppendixD3.s12 = AppendixD3.CZ12 := by
    rw [AppendixD3.s12_eq_emb12, ← map_mul, ← map_mul]; congr 1
    have hcomm : q2_swap * q2_CZ = q2_CZ * q2_swap := by
      rw [q2_swap, q2_CZ, ← of_seq .swap .CZ, ← of_seq .CZ .swap, of_eq_iff]
      simpa [chain] using QCEqv.eq9
    have hsq : q2_swap * q2_swap = 1 := by
      rw [q2_swap, ← of_seq .swap .swap]
      change of (.seq .swap .swap) _ = of (idN 2) (hasType_idN 2)
      rw [of_eq_iff]; exact .prop (.trans .swap_invol (.par_cong (.symm (.empty_left .id1)) (.refl .id1)))
    rw [hcomm, mul_assoc, hsq, mul_one]
  have hL : AppendixD3.s12 * (AppendixD3.CZ12 * AppendixD3.CZ01) * AppendixD3.s12 =
      AppendixD3.CZ12 * AppendixD3.CZ02 := by
    calc AppendixD3.s12 * (AppendixD3.CZ12 * AppendixD3.CZ01) * AppendixD3.s12
        = (AppendixD3.s12 * AppendixD3.CZ12 * AppendixD3.s12) *
            (AppendixD3.s12 * AppendixD3.CZ01 * AppendixD3.s12) := by
            calc _ = AppendixD3.s12 * AppendixD3.CZ12 * (AppendixD3.s12 * AppendixD3.s12) *
                AppendixD3.CZ01 * AppendixD3.s12 := by rw [AppendixD3.s12_sq]; group
              _ = _ := by group
      _ = AppendixD3.CZ12 * AppendixD3.CZ02 := by rw [hs]; rfl
  have hR : AppendixD3.s12 * (AppendixD3.CZ01 * AppendixD3.CZ12) * AppendixD3.s12 =
      AppendixD3.CZ02 * AppendixD3.CZ12 := by
    calc AppendixD3.s12 * (AppendixD3.CZ01 * AppendixD3.CZ12) * AppendixD3.s12
        = (AppendixD3.s12 * AppendixD3.CZ01 * AppendixD3.s12) *
            (AppendixD3.s12 * AppendixD3.CZ12 * AppendixD3.s12) := by
            calc _ = AppendixD3.s12 * AppendixD3.CZ01 * (AppendixD3.s12 * AppendixD3.s12) *
                AppendixD3.CZ12 * AppendixD3.s12 := by rw [AppendixD3.s12_sq]; group
              _ = _ := by group
      _ = AppendixD3.CZ02 * AppendixD3.CZ12 := by rw [hs]; rfl
  rw [hL, hR] at h; exact h.symm

/-- **Eq `(150)`**: `mcZ3 = CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23`. -/
theorem eq150 :
    mcZ3 = CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 := by
  have hZX : ZX123 = CZ13 * CH23 * CZ13 * CH23 := by
    change emb123 AppendixD3.ZX012 = _
    rw [AppendixD3.ZX012_eq, map_mul, map_mul, map_mul]; rfl
  have hXZ : XZ123 = CH23 * CZ13 * CH23 * CZ13 := by
    change emb123 AppendixD3.XZ012 = _
    rw [AppendixD3.XZ012_eq, map_mul, map_mul, map_mul]; rfl
  rw [mcZ3_eq_def, hZX, hXZ]
  calc CZ03 * (CH23 * CZ13 * CH23 * CZ13) * CZ03 * (CZ13 * CH23 * CZ13 * CH23)
      = CZ03 * CH23 * CZ13 * CH23 * (CZ13 * CZ03) * CZ13 * CH23 * CZ13 * CH23 := by group
    _ = CZ03 * CH23 * CZ13 * CH23 * CZ03 * (CZ13 * CZ13) * CH23 * CZ13 * CH23 := by
        rw [← CZ03_comm_CZ13]; group
    _ = CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 := by rw [CZ13_sq]; group

/-- **Eq `(151)`**: `e03 q2_mcXZ1 * XZ123 = XZ123 * e03 q2_mcXZ1` (5 lines via `CompleteAt 3`!). -/
theorem eq151 (h3 : CompleteAt 3) :
    e03 q2_mcXZ1 * XZ123 = XZ123 * e03 q2_mcXZ1 := by
  set X03 := e03 q2_mcXZ1
  have hXZ : XZ123 = CH23 * CZ13 * CH23 * CZ13 := by
    change emb123 AppendixD3.XZ012 = _
    rw [AppendixD3.XZ012_eq, map_mul, map_mul, map_mul]; rfl
  have hCH : X03 * CH23 = CZ02 * CH23 * X03 := by
    change e03 q2_mcXZ1 * e23 q2_CH = e02 q2_CZ * e23 q2_CH * e03 q2_mcXZ1
    rw [← emb023_emb02 q2_mcXZ1, ← emb023_emb12 q2_CH, ← emb023_emb01 q2_CZ, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    exact eq3_of_rep h3
      (rep_q3_mul (rep_q3_emb02 rep_q2_mcXZ1) (rep_q3_emb12 rep_q2_CH))
      (rep_q3_mul (rep_q3_mul (rep_q3_emb01 rep_q2_CZ) (rep_q3_emb12 rep_q2_CH)) (rep_q3_emb02 rep_q2_mcXZ1))
      (by decide)
  have hCZ : X03 * CZ13 = CZ01 * CZ13 * X03 := by
    change e03 q2_mcXZ1 * e13 q2_CZ = e01 q2_CZ * e13 q2_CZ * e03 q2_mcXZ1
    rw [← emb013_emb12 q2_CZ, ← emb013_emb01 q2_CZ]
    change emb013 (AppendixD3.emb02 q2_mcXZ1) * emb013 (AppendixD3.emb12 q2_CZ) =
      emb013 (AppendixD3.emb01 q2_CZ) * emb013 (AppendixD3.emb12 q2_CZ) * emb013 (AppendixD3.emb02 q2_mcXZ1)
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1
    exact eq3_of_rep h3
      (rep_q3_mul (rep_q3_emb02 rep_q2_mcXZ1) (rep_q3_emb12 rep_q2_CZ))
      (rep_q3_mul (rep_q3_mul (rep_q3_emb01 rep_q2_CZ) (rep_q3_emb12 rep_q2_CZ)) (rep_q3_emb02 rep_q2_mcXZ1))
      (by decide)
  have hZ02_CH : CZ02 * CH23 = CH23 * CZ02 := by
    change e02 q2_CZ * e23 q2_CH = e23 q2_CH * e02 q2_CZ
    rw [← emb023_emb01 q2_CZ, ← emb023_emb12 q2_CH, ← map_mul, ← map_mul]
    congr 1; exact AppendixD3.eq13_3.symm
  have hZ02_CZ13 : CZ02 * CZ13 = CZ13 * CZ02 := e02_comm_e13 q2_CZ q2_CZ
  have hZ01_CH23 : CZ01 * CH23 = CH23 * CZ01 := e01_comm_e23 q2_CZ q2_CH
  have hZ01_CZ13 : CZ01 * CZ13 = CZ13 * CZ01 := by
    change e01 q2_CZ * e13 q2_CZ = e13 q2_CZ * e01 q2_CZ
    rw [← emb013_emb01 q2_CZ, ← emb013_emb12 q2_CZ, ← map_mul, ← map_mul]
    congr 1; exact AppendixD3.eq12_3.symm
  have hZ01_sq : CZ01 * CZ01 = 1 := by
    change emb012 AppendixD3.CZ01 * emb012 AppendixD3.CZ01 = 1
    rw [← map_mul, AppendixD3.CZ01_sq, map_one]
  have hZ01_Z02 : CZ01 * CZ02 = CZ02 * CZ01 := by
    change emb012 AppendixD3.CZ01 * emb012 AppendixD3.CZ02 = emb012 AppendixD3.CZ02 * emb012 AppendixD3.CZ01
    rw [← map_mul, ← map_mul, AppendixD3.CZ01_comm_CZ02]
  rw [hXZ]
  calc X03 * (CH23 * CZ13 * CH23 * CZ13)
      = (X03 * CH23) * CZ13 * CH23 * CZ13 := by group
    _ = CZ02 * CH23 * (X03 * CZ13) * CH23 * CZ13 := by rw [hCH]; group
    _ = CZ02 * CH23 * CZ01 * CZ13 * (X03 * CH23) * CZ13 := by rw [hCZ]; group
    _ = CZ02 * CH23 * CZ01 * CZ13 * CZ02 * CH23 * (X03 * CZ13) := by rw [hCH]; group
    _ = CZ02 * CH23 * CZ01 * CZ13 * CZ02 * CH23 * CZ01 * CZ13 * X03 := by rw [hCZ]; group
    _ = CZ02 * (CH23 * CZ01) * (CZ13 * CZ02) * (CH23 * CZ01) * CZ13 * X03 := by group
    _ = CZ02 * CZ01 * (CH23 * CZ02) * (CZ13 * CZ01) * CH23 * CZ13 * X03 := by
          rw [← hZ01_CH23, ← hZ02_CZ13]; group
    _ = CZ02 * CZ01 * CZ02 * CH23 * CZ01 * CZ13 * CH23 * CZ13 * X03 := by
          rw [← hZ02_CH, ← hZ01_CZ13]; group
    _ = (CZ02 * CZ01) * CZ02 * (CH23 * CZ01) * CZ13 * CH23 * CZ13 * X03 := by group
    _ = CZ01 * (CZ02 * CZ02) * CZ01 * CH23 * CZ13 * CH23 * CZ13 * X03 := by
          rw [← hZ01_Z02, ← hZ01_CH23]; group
    _ = (CZ01 * CZ01) * CH23 * CZ13 * CH23 * CZ13 * X03 := by rw [CZ02_sq]; group
    _ = CH23 * CZ13 * CH23 * CZ13 * X03 := by rw [hZ01_sq, one_mul]

/-- **Eq `(154)`**: `mcZ3 * Z3 = Z3 * mcZ3` (direct from `qc_mcZ_anc_comm_last_Z 3`). -/
theorem eq154 : mcZ3 * Z3 = Z3 * mcZ3 := by
  have hZ3 : Z3 = of (.par (idN 3) .Z) (.par (hasType_idN 3) .Z) := by
    change e23 q2_Z1 = _
    rw [e23_eq_place, q2_Z1, placeHom_of, of_eq_iff]; unfold place
    have h1 : PROPEqv 4 (.par (.par (idN 2) (.par .id1 .Z)) .empty) (.par (idN 2) (.par .id1 .Z)) :=
      .empty_right (.par (hasType_idN 2) (.par .id1 .Z))
    have h2 : PROPEqv 4 (.par (idN 2) (.par .id1 .Z)) (.par (.par (idN 2) .id1) .Z) :=
      .symm (.par_assoc (hasType_idN 2) .id1 .Z)
    exact .prop (.trans h1 h2)
  rw [hZ3]; exact Quotient.sound (qc_mcZ_anc_comm_last_Z 3)

/-- **Eq `(155)`**: `mcZ3 * H3 = H3 * mcZ3` (8 lines via `eq151` + `CompleteAt 3`!). -/
theorem eq155 (h2 : CompleteAt 2) (h3 : CompleteAt 3) : mcZ3 * H3 = H3 * mcZ3 := by
  set X03 := e03 q2_mcXZ1
  set Z03 := e03 q2_mcZX1
  have hZX03_inv : X03 * Z03 = 1 := by
    change e03 q2_mcXZ1 * e03 q2_mcZX1 = 1
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_mcXZ1 rep_q2_mcZX1) rep_q2_one (by decide), map_one]
  have hZX03_inv' : Z03 * X03 = 1 := by
    change e03 q2_mcZX1 * e03 q2_mcXZ1 = 1
    rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_mcZX1 rep_q2_mcXZ1) rep_q2_one (by decide), map_one]
  have h151_XZ : X03 * XZ123 = XZ123 * X03 := eq151 h3
  have h151_Z_XZ : Z03 * XZ123 = XZ123 * Z03 := by
    calc Z03 * XZ123 = Z03 * XZ123 * (X03 * Z03) := by rw [hZX03_inv, mul_one]
      _ = Z03 * (XZ123 * X03) * Z03 := by group
      _ = (Z03 * X03) * XZ123 * Z03 := by rw [← h151_XZ]; group
      _ = XZ123 * Z03 := by rw [hZX03_inv', one_mul]
  have h151_Z_ZX : Z03 * ZX123 = ZX123 * Z03 := by
    have hinv : XZ123 * ZX123 = 1 := by
      change emb123 AppendixD3.XZ012 * emb123 AppendixD3.ZX012 = 1
      rw [← map_mul, AppendixD3.eq118, map_one]
    have hinv' : ZX123 * XZ123 = 1 := by
      change emb123 AppendixD3.ZX012 * emb123 AppendixD3.XZ012 = 1
      rw [← map_mul, AppendixD3.eq117, map_one]
    calc Z03 * ZX123 = (ZX123 * XZ123) * Z03 * ZX123 := by rw [hinv', one_mul]
      _ = ZX123 * (XZ123 * Z03) * ZX123 := by group
      _ = ZX123 * Z03 * (XZ123 * ZX123) := by rw [← h151_Z_XZ]; group
      _ = ZX123 * Z03 := by rw [hinv, mul_one]
  have hH_ZX : ZX123 * H3 = H3 * XZ123 := by
    change emb123 AppendixD3.ZX012 * emb123 AppendixD3.H2 = emb123 AppendixD3.H2 * emb123 AppendixD3.XZ012
    rw [← map_mul, ← map_mul]; congr 1
    exact eq3_of_rep h3 (rep_q3_mul rep_q3_ZX (rep_q3_emb12 rep_q2_H1))
      (rep_q3_mul (rep_q3_emb12 rep_q2_H1) rep_q3_XZ) (by decide)
  have hH_XZ : XZ123 * H3 = H3 * ZX123 := by
    change emb123 AppendixD3.XZ012 * emb123 AppendixD3.H2 = emb123 AppendixD3.H2 * emb123 AppendixD3.ZX012
    rw [← map_mul, ← map_mul]; congr 1
    exact eq3_of_rep h3 (rep_q3_mul rep_q3_XZ (rep_q3_emb12 rep_q2_H1))
      (rep_q3_mul (rep_q3_emb12 rep_q2_H1) rep_q3_ZX) (by decide)
  have hC_H1 : CZ03 * H3 = H3 * CZ03 * Z03 := by
    rw [H3_eq_e03]; change e03 q2_CZ * e03 q2_H1 = e03 q2_H1 * e03 q2_CZ * e03 q2_mcZX1
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_CZ rep_q2_H1)
      (rep_q2_mul (rep_q2_mul rep_q2_H1 rep_q2_CZ) rep_q2_mcZX1) (by decide)
  have hC_H2 : CZ03 * H3 = H3 * X03 * CZ03 := by
    rw [H3_eq_e03]; change e03 q2_CZ * e03 q2_H1 = e03 q2_H1 * e03 q2_mcXZ1 * e03 q2_CZ
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_CZ rep_q2_H1)
      (rep_q2_mul (rep_q2_mul rep_q2_H1 rep_q2_mcXZ1) rep_q2_CZ) (by decide)
  have hXC : X03 * CZ03 = CZ03 * Z03 := by
    change e03 q2_mcXZ1 * e03 q2_CZ = e03 q2_CZ * e03 q2_mcZX1
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_mcXZ1 rep_q2_CZ) (rep_q2_mul rep_q2_CZ rep_q2_mcZX1) (by decide)
  have hZC : Z03 * CZ03 = CZ03 * X03 := by
    change e03 q2_mcZX1 * e03 q2_CZ = e03 q2_CZ * e03 q2_mcXZ1
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_mcZX1 rep_q2_CZ) (rep_q2_mul rep_q2_CZ rep_q2_mcXZ1) (by decide)
  have hswap_ZX_XZ : CZ03 * ZX123 * CZ03 * XZ123 = CZ03 * XZ123 * CZ03 * ZX123 := by
    have h124 : ZX123 = CZ12 * XZ123 := by
      change emb123 AppendixD3.ZX012 = e12 q2_CZ * emb123 AppendixD3.XZ012
      rw [← emb123_emb01_eq_e12 q2_CZ, ← map_mul]; congr 1; exact AppendixD3.eq124
    have h124' : XZ123 = CZ12 * ZX123 := by
      rw [h124, ← mul_assoc, CZ12_sq, one_mul]
    calc CZ03 * ZX123 * CZ03 * XZ123
        = CZ03 * (CZ12 * XZ123) * CZ03 * (CZ12 * ZX123) := by nth_rw 1 [h124]; nth_rw 2 [h124']
      _ = (CZ03 * CZ12) * XZ123 * (CZ03 * CZ12) * ZX123 := by group
      _ = CZ12 * CZ03 * (XZ123 * CZ12) * CZ03 * ZX123 := by rw [e03_comm_e12 q2_CZ q2_CZ]; group
      _ = CZ12 * CZ03 * (CZ12 * XZ123) * CZ03 * ZX123 := by
            have hcomm : XZ123 * CZ12 = CZ12 * XZ123 := by
              change emb123 AppendixD3.XZ012 * e12 q2_CZ = e12 q2_CZ * emb123 AppendixD3.XZ012
              rw [← emb123_emb01_eq_e12 q2_CZ, ← map_mul, ← map_mul]; congr 1
              have hinv := congrArg Inv.inv AppendixD3.eq125
              have h1 : AppendixD3.ZX012⁻¹ = AppendixD3.XZ012 := inv_eq_of_mul_eq_one_left AppendixD3.eq118
              have h2' : AppendixD3.CZ01⁻¹ = AppendixD3.CZ01 := inv_eq_of_mul_eq_one_left AppendixD3.CZ01_sq
              simpa only [mul_inv_rev, h1, h2'] using hinv.symm
            rw [hcomm]
      _ = CZ12 * (CZ03 * CZ12) * XZ123 * CZ03 * ZX123 := by group
      _ = (CZ12 * CZ12) * CZ03 * XZ123 * CZ03 * ZX123 := by rw [e03_comm_e12 q2_CZ q2_CZ]; group
      _ = CZ03 * XZ123 * CZ03 * ZX123 := by rw [CZ12_sq, one_mul]
  rw [mcZ3_eq_def]
  calc CZ03 * XZ123 * CZ03 * ZX123 * H3
      = CZ03 * XZ123 * (CZ03 * H3) * XZ123 := by rw [mul_assoc, hH_ZX]; group
    _ = CZ03 * (XZ123 * H3) * CZ03 * (Z03 * XZ123) := by rw [hC_H1]; group
    _ = (CZ03 * H3) * ZX123 * CZ03 * XZ123 * Z03 := by rw [hH_XZ, h151_Z_XZ]; group
    _ = H3 * (X03 * CZ03) * ZX123 * CZ03 * XZ123 * Z03 := by rw [hC_H2]; group
    _ = H3 * CZ03 * (Z03 * ZX123) * CZ03 * XZ123 * Z03 := by rw [hXC]; group
    _ = H3 * CZ03 * ZX123 * (Z03 * CZ03) * XZ123 * Z03 := by rw [h151_Z_ZX]; group
    _ = H3 * CZ03 * ZX123 * CZ03 * (X03 * XZ123) * Z03 := by rw [hZC]; group
    _ = H3 * CZ03 * ZX123 * CZ03 * XZ123 * (X03 * Z03) := by rw [h151_XZ]; group
    _ = H3 * (CZ03 * ZX123 * CZ03 * XZ123) := by rw [hZX03_inv]; group
    _ = H3 * (CZ03 * XZ123 * CZ03 * ZX123) := by rw [hswap_ZX_XZ]

/-- **Eq `(156)`**: `mcZ3 * X3 = X3 * mcZ3`. -/
theorem eq156 (h2 : CompleteAt 2) (h3 : CompleteAt 3) : mcZ3 * X3 = X3 * mcZ3 := by
  have hX3 : X3 = H3 * Z3 * H3 := by
    change e23 q2_X1 = e23 q2_H1 * e23 q2_Z1 * e23 q2_H1
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 rep_q2_X1 (rep_q2_mul (rep_q2_mul rep_q2_H1 rep_q2_Z1) rep_q2_H1) (by decide)
  rw [hX3]
  calc mcZ3 * (H3 * Z3 * H3) = (mcZ3 * H3) * Z3 * H3 := by group
    _ = H3 * (mcZ3 * Z3) * H3 := by rw [eq155 h2 h3]; group
    _ = H3 * Z3 * (mcZ3 * H3) := by rw [eq154]; group
    _ = H3 * Z3 * H3 * mcZ3 := by rw [eq155 h2 h3]; group

/-- **Eq `(157)`**: `s12 * mcZ3 * s12 = mcZ3` (control symmetry of wires `1` and `2`). -/
theorem eq157 : s12 * mcZ3 * s12 = mcZ3 := by
  have hsZX : s12 * ZX123 * s12 = ZX123 := by
    rw [← emb123_s01]; change emb123 AppendixD3.s01 * emb123 AppendixD3.ZX012 * emb123 AppendixD3.s01 = _
    rw [← map_mul, ← map_mul, AppendixD3.eq127]
  have hsXZ : s12 * XZ123 * s12 = XZ123 := by
    have hinv : ZX123⁻¹ = XZ123 := inv_eq_of_mul_eq_one_left (by
      change emb123 AppendixD3.XZ012 * emb123 AppendixD3.ZX012 = 1
      rw [← map_mul, AppendixD3.eq118, map_one])
    rw [← hinv]
    have h := congrArg Inv.inv hsZX
    simpa only [mul_inv_rev, s12_inv, mul_assoc] using h
  have hsCZ03 : s12 * CZ03 * s12 = CZ03 := by
    rw [s12_comm_e03 q2_CZ, mul_assoc, s12_sq, mul_one]
  rw [mcZ3_eq_def]
  calc s12 * (CZ03 * XZ123 * CZ03 * ZX123) * s12
      = (s12 * CZ03 * s12) * (s12 * XZ123 * s12) * (s12 * CZ03 * s12) * (s12 * ZX123 * s12) := by
          calc _ = s12 * CZ03 * (s12 * s12) * XZ123 * (s12 * s12) * CZ03 * (s12 * s12) * ZX123 * s12 := by
                  rw [s12_sq]; group
            _ = _ := by group
    _ = CZ03 * XZ123 * CZ03 * ZX123 := by rw [hsCZ03, hsXZ, hsZX]

/-- **Eq `(161)`**: `s01 * mcZ3 * s01 = mcZ3` (control symmetry of wires `0` and `1`!).
Proved in 10 lines directly from `eq150` + `CompleteAt 3` (Appendix D.3 p. 92)! -/
theorem eq161 (h2 : CompleteAt 2) (h3 : CompleteAt 3) : s01 * mcZ3 * s01 = mcZ3 := by
  -- Define `CN := CNOT_{0→1} = H1 * CZ01 * H1` (on wires 0, 1).
  let q2_CN : QCCirc 2 := q2_H1 * q2_CZ * q2_H1
  let CN : QCCirc 4 := e01 q2_CN
  have hCN_sq : CN * CN = 1 := by
    change e01 q2_CN * e01 q2_CN = 1
    rw [← map_mul, eq2_of_rep h2
      (rep_q2_mul (rep_q2_mul (rep_q2_mul rep_q2_H1 rep_q2_CZ) rep_q2_H1)
                  (rep_q2_mul (rep_q2_mul rep_q2_H1 rep_q2_CZ) rep_q2_H1))
      rep_q2_one (by decide), map_one]
  have hCN_comm_CH23 : CN * CH23 = CH23 * CN := e01_comm_e23 q2_CN q2_CH
  -- 3-qubit identity on `{0, 1, 2}`: `CZ02 * CZ12 = CN * CZ12 * CN` (via `CompleteAt 3`)!
  have h148_3 : AppendixD3.CZ02 * AppendixD3.CZ12 =
      AppendixD3.emb01 q2_CN * AppendixD3.CZ12 * AppendixD3.emb01 q2_CN := by
    let f2_CN : FunMat := fun i j =>
      if (i == 0 && j == 0) || (i == 1 && j == 1) || (i == 2 && j == 3) || (i == 3 && j == 2)
      then Dyadic2.one else Dyadic2.zero
    have hrep_CN : FunRepresents f2_CN q2_CN.evalMat :=
      FunRepresents.of_funBeq (rep_q2_mul (rep_q2_mul rep_q2_H1 rep_q2_CZ) rep_q2_H1) (by decide)
    exact eq3_of_rep h3
      (rep_q3_mul (rep_q3_emb02 rep_q2_CZ) (rep_q3_emb12 rep_q2_CZ))
      (rep_q3_mul (rep_q3_mul (rep_q3_emb01 hrep_CN) (rep_q3_emb12 rep_q2_CZ)) (rep_q3_emb01 hrep_CN))
      (by decide)
  have h148_013 : CZ03 * CZ13 = CN * CZ13 * CN := by
    change e03 q2_CZ * e13 q2_CZ = e01 q2_CN * e13 q2_CZ * e01 q2_CN
    rw [← emb013_emb01 q2_CN, ← emb013_emb12 q2_CZ]
    change emb013 AppendixD3.CZ02 * emb013 AppendixD3.CZ12 =
      emb013 (AppendixD3.emb01 q2_CN) * emb013 AppendixD3.CZ12 * emb013 (AppendixD3.emb01 q2_CN)
    rw [← map_mul, ← map_mul, ← map_mul, h148_3]
  have hCN_CZ12 : CN * CZ12 * CN = CZ12 * CZ02 := by
    change emb012 (AppendixD3.emb01 q2_CN) * emb012 AppendixD3.CZ12 * emb012 (AppendixD3.emb01 q2_CN) =
      emb012 AppendixD3.CZ12 * emb012 AppendixD3.CZ02
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1
    rw [← h148_3]
    exact eq3_of_rep h3
      (rep_q3_mul (rep_q3_emb02 rep_q2_CZ) (rep_q3_emb12 rep_q2_CZ))
      (rep_q3_mul (rep_q3_emb12 rep_q2_CZ) (rep_q3_emb02 rep_q2_CZ))
      (by decide)
  -- 3-qubit `ZX/XZ` identities on `{1,2,3}` and `{0,2,3}`:
  have h124_123 : CH23 * CZ13 * CH23 * CZ13 = CZ13 * CH23 * CZ13 * CH23 * CZ12 := by
    change emb123 AppendixD3.CH12 * emb123 AppendixD3.CZ02 * emb123 AppendixD3.CH12 * emb123 AppendixD3.CZ02 =
      emb123 AppendixD3.CZ02 * emb123 AppendixD3.CH12 * emb123 AppendixD3.CZ02 * emb123 AppendixD3.CH12 * e12 q2_CZ
    rw [← emb123_emb01_eq_e12 q2_CZ, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    rw [← AppendixD3.XZ012_eq, ← AppendixD3.ZX012_eq]
    calc AppendixD3.XZ012 = (AppendixD3.CZ01 * AppendixD3.CZ01) * AppendixD3.XZ012 := by
            rw [AppendixD3.CZ01_sq, one_mul]
      _ = AppendixD3.CZ01 * (AppendixD3.CZ01 * AppendixD3.XZ012) := by group
      _ = AppendixD3.CZ01 * AppendixD3.ZX012 := by rw [← AppendixD3.eq124]
      _ = AppendixD3.ZX012 * AppendixD3.CZ01 := AppendixD3.eq125.symm
  have h124_023 : CZ03 * CH23 * CZ03 * CH23 = CH23 * CZ03 * CH23 * CZ03 * CZ02 := by
    have h := congrArg (fun u => s01 * u * s01) h124_123
    have hsCH23 : s01 * CH23 * s01 = CH23 := by rw [s01_comm_e23 q2_CH, mul_assoc, s01_sq, mul_one]
    have hsCZ12 : s01 * CZ12 * s01 = CZ02 := by
      change s01 * e12 q2_CZ * s01 = e02 q2_CZ
      rw [← emb123_emb01_eq_e12 q2_CZ]; exact emb023_emb01 q2_CZ
    have hL : s01 * (CH23 * CZ13 * CH23 * CZ13) * s01 = CH23 * CZ03 * CH23 * CZ03 := by
      calc _ = (s01 * CH23 * s01) * (s01 * CZ13 * s01) * (s01 * CH23 * s01) * (s01 * CZ13 * s01) := by
              calc _ = s01 * CH23 * (s01 * s01) * CZ13 * (s01 * s01) * CH23 * (s01 * s01) * CZ13 * s01 := by
                      rw [s01_sq]; group
                _ = _ := by group
        _ = CH23 * CZ03 * CH23 * CZ03 := by rw [hsCH23, s01_conj_e13 q2_CZ]
    have hR : s01 * (CZ13 * CH23 * CZ13 * CH23 * CZ12) * s01 = CZ03 * CH23 * CZ03 * CH23 * CZ02 := by
      calc _ = (s01 * CZ13 * s01) * (s01 * CH23 * s01) * (s01 * CZ13 * s01) *
              (s01 * CH23 * s01) * (s01 * CZ12 * s01) := by
              calc _ = s01 * CZ13 * (s01 * s01) * CH23 * (s01 * s01) * CZ13 * (s01 * s01) *
                    CH23 * (s01 * s01) * CZ12 * s01 := by rw [s01_sq]; group
                _ = _ := by group
        _ = CZ03 * CH23 * CZ03 * CH23 * CZ02 := by rw [s01_conj_e13 q2_CZ, hsCH23, hsCZ12]
    rw [hL, hR] at h
    calc CZ03 * CH23 * CZ03 * CH23
        = CZ03 * CH23 * CZ03 * CH23 * (CZ02 * CZ02) := by rw [CZ02_sq, mul_one]
      _ = (CZ03 * CH23 * CZ03 * CH23 * CZ02) * CZ02 := by group
      _ = CH23 * CZ03 * CH23 * CZ03 * CZ02 := by rw [← h]
  have h15_123 : CZ13 * CH23 * CZ13 * CH23 * CZ13 * CH23 * CZ13 = CZ12 * CH23 := by
    have hsq : ZX123 * ZX123 = CZ12 := by
      change emb123 AppendixD3.ZX012 * emb123 AppendixD3.ZX012 = e12 q2_CZ
      rw [← emb123_emb01_eq_e12 q2_CZ, ← map_mul, AppendixD3.eq15_3]
    have hZX : ZX123 = CZ13 * CH23 * CZ13 * CH23 := by
      change emb123 AppendixD3.ZX012 = _
      rw [AppendixD3.ZX012_eq, map_mul, map_mul, map_mul]; rfl
    rw [hZX] at hsq
    calc CZ13 * CH23 * CZ13 * CH23 * CZ13 * CH23 * CZ13
        = CZ13 * CH23 * CZ13 * CH23 * CZ13 * CH23 * CZ13 * (CH23 * CH23) := by rw [CH23_sq, mul_one]
      _ = (CZ13 * CH23 * CZ13 * CH23 * (CZ13 * CH23 * CZ13 * CH23)) * CH23 := by group
      _ = CZ12 * CH23 := by rw [hsq]
  -- Commutations of `CZ12` and `CZ02` with `CZ03`, `CZ13`, `CH23`:
  have hZ12_C0 : CZ12 * CZ03 = CZ03 * CZ12 := (e03_comm_e12 q2_CZ q2_CZ).symm
  have hZ12_C1 : CZ12 * CZ13 = CZ13 * CZ12 := by
    change e12 q2_CZ * emb123 AppendixD3.CZ02 = emb123 AppendixD3.CZ02 * e12 q2_CZ
    rw [← emb123_emb01_eq_e12 q2_CZ, ← map_mul, ← map_mul, AppendixD3.CZ01_comm_CZ02]
  have hZ12_H : CZ12 * CH23 = CH23 * CZ12 := by
    change e12 q2_CZ * emb123 AppendixD3.CH12 = emb123 AppendixD3.CH12 * e12 q2_CZ
    rw [← emb123_emb01_eq_e12 q2_CZ, ← map_mul, ← map_mul, AppendixD3.eq13_3]
  have hZ02_C1 : CZ02 * CZ13 = CZ13 * CZ02 := e02_comm_e13 q2_CZ q2_CZ
  have hZ02_C0 : CZ02 * CZ03 = CZ03 * CZ02 := by
    change e02 q2_CZ * e03 q2_CZ = e03 q2_CZ * e02 q2_CZ
    rw [← emb023_emb01 q2_CZ, ← emb023_emb02 q2_CZ, ← map_mul, ← map_mul]
    congr 1; exact AppendixD3.CZ01_comm_CZ02
  have hZ02_H : CZ02 * CH23 = CH23 * CZ02 := by
    change e02 q2_CZ * e23 q2_CH = e23 q2_CH * e02 q2_CZ
    rw [← emb023_emb01 q2_CZ, ← emb023_emb12 q2_CH, ← map_mul, ← map_mul]
    congr 1; exact AppendixD3.eq13_3.symm
  -- Now prove `LHS * RHS⁻¹ = 1` following the verified 10-step Python proof of p. 92!
  have hs01_mcZ3 : s01 * mcZ3 * s01 = CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 := by
    have hsCH23 : s01 * CH23 * s01 = CH23 := by rw [s01_comm_e23 q2_CH, mul_assoc, s01_sq, mul_one]
    rw [eq150]
    calc s01 * (CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23) * s01
        = (s01 * CZ03 * s01) * (s01 * CH23 * s01) * (s01 * CZ13 * s01) * (s01 * CH23 * s01) *
          (s01 * CZ03 * s01) * (s01 * CH23 * s01) * (s01 * CZ13 * s01) * (s01 * CH23 * s01) := by
            calc _ = s01 * CZ03 * (s01 * s01) * CH23 * (s01 * s01) * CZ13 * (s01 * s01) * CH23 *
                (s01 * s01) * CZ03 * (s01 * s01) * CH23 * (s01 * s01) * CZ13 * (s01 * s01) * CH23 * s01 := by
                  rw [s01_sq]; group
              _ = _ := by group
      _ = CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 := by
            rw [s01_conj_e03 q2_CZ, s01_conj_e13 q2_CZ, hsCH23]
  have hprod_one :
      (CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03) *
      (CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23) = 1 := by
    set C0 := CZ03; set C1 := CZ13; set H := CH23
    have hC01 : C0 * C1 = C1 * C0 := CZ03_comm_CZ13
    have hZ12_tail : CZ12 * (C0 * H * C0 * H * C1 * H * C0 * H) =
        (C0 * H * C0 * H * C1 * H * C0 * H) * CZ12 := by
      calc CZ12 * (C0 * H * C0 * H * C1 * H * C0 * H)
          = (CZ12 * C0) * H * C0 * H * C1 * H * C0 * H := by group
        _ = C0 * (CZ12 * H) * C0 * H * C1 * H * C0 * H := by rw [hZ12_C0]; group
        _ = C0 * H * (CZ12 * C0) * H * C1 * H * C0 * H := by rw [hZ12_H]; group
        _ = C0 * H * C0 * (CZ12 * H) * C1 * H * C0 * H := by rw [hZ12_C0]; group
        _ = C0 * H * C0 * H * (CZ12 * C1) * H * C0 * H := by rw [hZ12_H]; group
        _ = C0 * H * C0 * H * C1 * (CZ12 * H) * C0 * H := by rw [hZ12_C1]; group
        _ = C0 * H * C0 * H * C1 * H * (CZ12 * C0) * H := by rw [hZ12_H]; group
        _ = C0 * H * C0 * H * C1 * H * C0 * (CZ12 * H) := by rw [hZ12_C0]; group
        _ = (C0 * H * C0 * H * C1 * H * C0 * H) * CZ12 := by rw [hZ12_H]; group
    have hZ02_tail : CZ02 * (C1 * H * C0 * H) = (C1 * H * C0 * H) * CZ02 := by
      calc CZ02 * (C1 * H * C0 * H) = (CZ02 * C1) * H * C0 * H := by group
        _ = C1 * (CZ02 * H) * C0 * H := by rw [hZ02_C1]; group
        _ = C1 * H * (CZ02 * C0) * H := by rw [hZ02_H]; group
        _ = C1 * H * C0 * (CZ02 * H) := by rw [hZ02_C0]; group
        _ = (C1 * H * C0 * H) * CZ02 := by rw [hZ02_H]; group
    have hC1_C0 : C1 * C0 = CN * C1 * CN := by rw [← hC01]; exact h148_013
    calc (H * C1 * H * C0 * H * C1 * H * C0) * (C1 * H * C0 * H * C1 * H * C0 * H)
        = H * C1 * H * C0 * H * C1 * H * (C0 * C1) * H * C0 * H * C1 * H * C0 * H := by group
      _ = H * C1 * H * C0 * (H * C1 * H * C1) * (C0 * H * C0 * H * C1 * H * C0 * H) := by
            rw [hC01]; group
      _ = H * C1 * H * C0 * (C1 * H * C1 * H) * (CZ12 * (C0 * H * C0 * H * C1 * H * C0 * H)) := by
            rw [h124_123]; group
      _ = H * C1 * H * C0 * C1 * H * C1 * H * (C0 * H * C0 * H) * (C1 * H * C0 * H) * CZ12 := by
            rw [hZ12_tail]; group
      _ = H * C1 * H * C0 * C1 * H * C1 * (H * H) * C0 * H * C0 * (CZ02 * (C1 * H * C0 * H)) * CZ12 := by
            rw [h124_023]; group
      _ = H * C1 * H * C0 * C1 * H * C1 * C0 * H * C0 * C1 * H * C0 * H * CZ02 * CZ12 := by
            rw [hZ02_tail, CH23_sq, mul_one]; group
      _ = H * C1 * H * (C0 * C1) * H * (C1 * C0) * H * (C0 * C1) * H * (C0 * C1) * C1 * H * CZ02 * CZ12 := by
            calc H * C1 * H * C0 * C1 * H * C1 * C0 * H * C0 * C1 * H * C0 * H * CZ02 * CZ12
                = H * C1 * H * C0 * C1 * H * C1 * C0 * H * C0 * C1 * H * C0 * (C1 * C1) * H * CZ02 * CZ12 := by
                    rw [CZ13_sq, mul_one]
              _ = _ := by group
      _ = H * C1 * H * (CN * C1 * CN) * H * (CN * C1 * CN) * H * (CN * C1 * CN) * H *
            (CN * C1 * CN) * C1 * H * CZ02 * CZ12 := by rw [h148_013, hC1_C0]
      _ = H * C1 * H * CN * C1 * (CN * H) * CN * C1 * (CN * H) * CN * C1 * (CN * H) * CN * C1 *
            CN * C1 * H * CZ02 * CZ12 := by group
      _ = H * C1 * H * CN * C1 * H * (CN * CN) * C1 * H * (CN * CN) * C1 * H * (CN * CN) * C1 *
            CN * C1 * H * CZ02 * CZ12 := by rw [hCN_comm_CH23]; group
      _ = H * C1 * H * CN * (C1 * H * C1 * H * C1 * H * C1) * CN * C1 * H * CZ02 * CZ12 := by
            rw [hCN_sq]; group
      _ = H * C1 * H * CN * (CZ12 * H) * CN * C1 * H * CZ02 * CZ12 := by rw [h15_123]
      _ = H * C1 * H * (CN * CZ12 * CN) * H * C1 * H * CZ02 * CZ12 := by
            calc H * C1 * H * CN * (CZ12 * H) * CN * C1 * H * CZ02 * CZ12
                = H * C1 * H * CN * CZ12 * (H * CN) * C1 * H * CZ02 * CZ12 := by group
              _ = H * C1 * H * (CN * CZ12 * CN) * H * C1 * H * CZ02 * CZ12 := by rw [← hCN_comm_CH23]; group
      _ = H * C1 * H * (CZ12 * (CZ02 * H)) * C1 * H * CZ02 * CZ12 := by rw [hCN_CZ12]; group
      _ = H * C1 * H * (CZ12 * H) * (CZ02 * C1) * H * CZ02 * CZ12 := by rw [hZ02_H]; group
      _ = H * C1 * H * H * (CZ12 * C1) * (CZ02 * H) * CZ02 * CZ12 := by rw [hZ12_H, hZ02_C1]; group
      _ = H * C1 * (H * H) * C1 * (CZ12 * H) * (CZ02 * CZ02) * CZ12 := by rw [hZ12_C1, hZ02_H]; group
      _ = H * (C1 * C1) * H * (CZ12 * CZ12) := by rw [CH23_sq, CZ02_sq, hZ12_H]; group
      _ = 1 := by rw [CZ13_sq, CZ12_sq, mul_one, mul_one, CH23_sq]
  -- Since `mcZ3⁻¹ = CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03`, `mcZ3⁻¹ * (s01 * mcZ3 * s01) = 1`!
  have hmcZ3_inv : mcZ3⁻¹ = CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 := by
    have hi0 : CZ03⁻¹ = CZ03 := inv_eq_of_mul_eq_one_left CZ03_sq
    have hi1 : CZ13⁻¹ = CZ13 := inv_eq_of_mul_eq_one_left CZ13_sq
    have hiH : CH23⁻¹ = CH23 := inv_eq_of_mul_eq_one_left CH23_sq
    rw [eq150]; simp only [mul_inv_rev, hi0, hi1, hiH, mul_assoc]
  have hmul : mcZ3⁻¹ * (s01 * mcZ3 * s01) = 1 := by rw [hmcZ3_inv, hs01_mcZ3]; exact hprod_one
  calc s01 * mcZ3 * s01 = mcZ3 * (mcZ3⁻¹ * (s01 * mcZ3 * s01)) := by group
    _ = mcZ3 := by rw [hmul, mul_one]

/-- **Eq `(162)`**: `s01 * mcH2 * s01 = mcH2`. -/
theorem eq162 (h2 : CompleteAt 2) (h3 : CompleteAt 3) : s01 * mcH2 * s01 = mcH2 := by
  have hsPP : s01 * PP23 * s01 = PP23 := by rw [s01_comm_e23 q2_PP, mul_assoc, s01_sq, mul_one]
  rw [mcH2_eq_def]
  calc s01 * (PP23 * mcZ3 * PP23) * s01
      = (s01 * PP23 * s01) * (s01 * mcZ3 * s01) * (s01 * PP23 * s01) := by
          calc _ = s01 * PP23 * (s01 * s01) * mcZ3 * (s01 * s01) * PP23 * s01 := by rw [s01_sq]; group
            _ = _ := by group
    _ = PP23 * mcZ3 * PP23 := by rw [hsPP, eq161 h2 h3]

/-- **Eq `(159)`**: `mcZ3 * CZ13 = CZ13 * mcZ3` (and `CZ03`, `CZ23` by control symmetry!). -/
theorem eq159 (h2 : CompleteAt 2) : mcZ3 * CZ13 = CZ13 * mcZ3 := by
  have htw_XZ : e13 q2_CZ_tw * XZ123 = XZ123 * e13 q2_CZ_tw := by
    change emb123 (AppendixD3.emb02 q2_CZ_tw) * emb123 AppendixD3.XZ012 =
      emb123 AppendixD3.XZ012 * emb123 (AppendixD3.emb02 q2_CZ_tw)
    rw [← map_mul, ← map_mul]; congr 1
    rw [AppendixD3.CZW02_eq]; exact Quotient.sound qc_CZ_W02_comm_mcXZ2
  have htw_ZX : e13 q2_CZ_tw * ZX123 = ZX123 * e13 q2_CZ_tw := by
    have h117 : ZX123 * XZ123 = 1 := by
      change emb123 AppendixD3.ZX012 * emb123 AppendixD3.XZ012 = 1
      rw [← map_mul, AppendixD3.eq117, map_one]
    have h118 : XZ123 * ZX123 = 1 := by
      change emb123 AppendixD3.XZ012 * emb123 AppendixD3.ZX012 = 1
      rw [← map_mul, AppendixD3.eq118, map_one]
    calc e13 q2_CZ_tw * ZX123 = (ZX123 * XZ123) * e13 q2_CZ_tw * ZX123 := by rw [h117, one_mul]
      _ = ZX123 * (XZ123 * e13 q2_CZ_tw) * ZX123 := by group
      _ = ZX123 * e13 q2_CZ_tw * (XZ123 * ZX123) := by rw [← htw_XZ]; group
      _ = ZX123 * e13 q2_CZ_tw := by rw [h118, mul_one]
  have htw_CZ03 : e13 q2_CZ_tw * CZ03 = CZ03 * e13 q2_CZ_tw := by
    have hZ3_CZ03 : Z3 * CZ03 = CZ03 * Z3 := by
      rw [Z3_eq_e03]; change e03 q2_Z1 * e03 q2_CZ = e03 q2_CZ * e03 q2_Z1
      rw [← map_mul, ← map_mul]; congr 1
      exact eq2_of_rep h2 (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (rep_q2_mul rep_q2_CZ rep_q2_Z1) (by decide)
    have htw_eq : e13 q2_CZ_tw = Z3 * CZ13 := by
      rw [Z3_eq_e13]; change e13 q2_CZ_tw = e13 q2_Z1 * e13 q2_CZ
      rw [← map_mul]; congr 1
      exact eq2_of_rep h2 rep_q2_CZ_tw (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (by decide)
    rw [htw_eq]
    calc Z3 * CZ13 * CZ03 = Z3 * (CZ03 * CZ13) := by rw [mul_assoc, ← CZ03_comm_CZ13]
      _ = (Z3 * CZ03) * CZ13 := by group
      _ = CZ03 * (Z3 * CZ13) := by rw [hZ3_CZ03]; group
  have htw_mcZ3 : mcZ3 * e13 q2_CZ_tw = e13 q2_CZ_tw * mcZ3 := by
    rw [mcZ3_eq_def]
    calc CZ03 * XZ123 * CZ03 * ZX123 * e13 q2_CZ_tw
        = CZ03 * XZ123 * CZ03 * (ZX123 * e13 q2_CZ_tw) := by group
      _ = CZ03 * XZ123 * (CZ03 * e13 q2_CZ_tw) * ZX123 := by rw [← htw_ZX]; group
      _ = CZ03 * (XZ123 * e13 q2_CZ_tw) * CZ03 * ZX123 := by rw [← htw_CZ03]; group
      _ = (CZ03 * e13 q2_CZ_tw) * XZ123 * CZ03 * ZX123 := by rw [← htw_XZ]; group
      _ = e13 q2_CZ_tw * (CZ03 * XZ123 * CZ03 * ZX123) := by rw [← htw_CZ03]; group
  have hCZ13_eq : CZ13 = Z3 * e13 q2_CZ_tw := by
    rw [Z3_eq_e13]; change e13 q2_CZ = e13 q2_Z1 * e13 q2_CZ_tw
    rw [← map_mul]; congr 1
    exact eq2_of_rep h2 rep_q2_CZ (rep_q2_mul rep_q2_Z1 rep_q2_CZ_tw) (by decide)
  rw [hCZ13_eq]
  calc mcZ3 * (Z3 * e13 q2_CZ_tw) = (mcZ3 * Z3) * e13 q2_CZ_tw := by group
    _ = Z3 * (mcZ3 * e13 q2_CZ_tw) := by rw [eq154]; group
    _ = Z3 * e13 q2_CZ_tw * mcZ3 := by rw [htw_mcZ3]; group

lemma eq159_0 (h2 : CompleteAt 2) (h3 : CompleteAt 3) : mcZ3 * CZ03 = CZ03 * mcZ3 := by
  have h := congrArg (fun u => s01 * u * s01) (eq159 h2)
  have hL : s01 * (mcZ3 * CZ13) * s01 = mcZ3 * CZ03 := by
    calc _ = (s01 * mcZ3 * s01) * (s01 * CZ13 * s01) := by
            calc _ = s01 * mcZ3 * (s01 * s01) * CZ13 * s01 := by rw [s01_sq]; group
              _ = _ := by group
      _ = mcZ3 * CZ03 := by rw [eq161 h2 h3, s01_conj_e13 q2_CZ]
  have hR : s01 * (CZ13 * mcZ3) * s01 = CZ03 * mcZ3 := by
    calc _ = (s01 * CZ13 * s01) * (s01 * mcZ3 * s01) := by
            calc _ = s01 * CZ13 * (s01 * s01) * mcZ3 * s01 := by rw [s01_sq]; group
              _ = _ := by group
      _ = CZ03 * mcZ3 := by rw [s01_conj_e13 q2_CZ, eq161 h2 h3]
  rw [hL, hR] at h; exact h

/-- **Eq `(165)`**: `mcZ3 = XZ123 * CZ03 * ZX123 * CZ03`. -/
theorem eq165 (h2 : CompleteAt 2) (h3 : CompleteAt 3) : mcZ3 = XZ123 * CZ03 * ZX123 * CZ03 := by
  calc mcZ3 = CZ03 * (mcZ3 * CZ03) := by rw [eq159_0 h2 h3, ← mul_assoc, CZ03_sq, one_mul]
    _ = CZ03 * (CZ03 * XZ123 * CZ03 * ZX123) * CZ03 := by rw [mcZ3_eq_def]; group
    _ = (CZ03 * CZ03) * XZ123 * CZ03 * ZX123 * CZ03 := by group
    _ = XZ123 * CZ03 * ZX123 * CZ03 := by rw [CZ03_sq, one_mul]

/-- **Eq `(166)`**: `mcZ3 * mcZ3 = 1`! -/
theorem eq166 (h2 : CompleteAt 2) (h3 : CompleteAt 3) : mcZ3 * mcZ3 = 1 := by
  have h117 : ZX123 * XZ123 = 1 := by
    change emb123 AppendixD3.ZX012 * emb123 AppendixD3.XZ012 = 1
    rw [← map_mul, AppendixD3.eq117, map_one]
  have h118 : XZ123 * ZX123 = 1 := by
    change emb123 AppendixD3.XZ012 * emb123 AppendixD3.ZX012 = 1
    rw [← map_mul, AppendixD3.eq118, map_one]
  nth_rw 1 [mcZ3_eq_def]
  rw [eq165 h2 h3]
  calc CZ03 * XZ123 * CZ03 * ZX123 * (XZ123 * CZ03 * ZX123 * CZ03)
      = CZ03 * XZ123 * CZ03 * (ZX123 * XZ123) * CZ03 * ZX123 * CZ03 := by group
    _ = CZ03 * XZ123 * (CZ03 * CZ03) * ZX123 * CZ03 := by rw [h117]; group
    _ = CZ03 * (XZ123 * ZX123) * CZ03 := by rw [CZ03_sq]; group
    _ = CZ03 * CZ03 := by rw [h118]; group
    _ = 1 := CZ03_sq

/-- **Eq `(167)`**: `mcH2 * mcH2 = 1`! -/
theorem eq167 (h2 : CompleteAt 2) (h3 : CompleteAt 3) : mcH2 * mcH2 = 1 := by
  rw [mcH2_eq_def]
  calc PP23 * mcZ3 * PP23 * (PP23 * mcZ3 * PP23)
      = PP23 * mcZ3 * (PP23 * PP23) * mcZ3 * PP23 := by group
    _ = PP23 * (mcZ3 * mcZ3) * PP23 := by rw [PP23_sq h2]; group
    _ = PP23 * PP23 := by rw [eq166 h2 h3]; group
    _ = 1 := PP23_sq h2

/-- **Eq `(163)`**: `mcZ3 * CH23 = CH23 * mcZ3` (4 lines from `eq150`, `eq161`, `eq166`, `eq159_0`!). -/
theorem eq163 (h2 : CompleteAt 2) (h3 : CompleteAt 3) : mcZ3 * CH23 = CH23 * mcZ3 := by
  have hinv : mcZ3⁻¹ = mcZ3 := inv_eq_of_mul_eq_one_left (eq166 h2 h3)
  have hrev : mcZ3 = CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 := by
    have hi0 : CZ03⁻¹ = CZ03 := inv_eq_of_mul_eq_one_left CZ03_sq
    have hi1 : CZ13⁻¹ = CZ13 := inv_eq_of_mul_eq_one_left CZ13_sq
    have hiH : CH23⁻¹ = CH23 := inv_eq_of_mul_eq_one_left CH23_sq
    rw [← hinv, eq150]; simp only [mul_inv_rev, hi0, hi1, hiH, mul_assoc]
  have hs : CH23 * mcZ3 * CH23 = CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 := by
    nth_rw 1 [hrev]
    calc CH23 * (CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03) * CH23
        = (CH23 * CH23) * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 := by group
      _ = CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 := by rw [CH23_sq, one_mul]
  have hs01_mcZ3 : s01 * mcZ3 * s01 = CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 := by
    have hsCH23 : s01 * CH23 * s01 = CH23 := by rw [s01_comm_e23 q2_CH, mul_assoc, s01_sq, mul_one]
    rw [eq150]
    calc s01 * (CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23) * s01
        = (s01 * CZ03 * s01) * (s01 * CH23 * s01) * (s01 * CZ13 * s01) * (s01 * CH23 * s01) *
          (s01 * CZ03 * s01) * (s01 * CH23 * s01) * (s01 * CZ13 * s01) * (s01 * CH23 * s01) := by
            calc _ = s01 * CZ03 * (s01 * s01) * CH23 * (s01 * s01) * CZ13 * (s01 * s01) * CH23 *
                (s01 * s01) * CZ03 * (s01 * s01) * CH23 * (s01 * s01) * CZ13 * (s01 * s01) * CH23 * s01 := by
                  rw [s01_sq]; group
              _ = _ := by group
      _ = CZ13 * CH23 * CZ03 * CH23 * CZ13 * CH23 * CZ03 * CH23 := by
            rw [s01_conj_e03 q2_CZ, s01_conj_e13 q2_CZ, hsCH23]
  have hconj : CH23 * mcZ3 * CH23 = mcZ3 := by rw [hs, ← hs01_mcZ3, eq161 h2 h3]
  calc mcZ3 * CH23 = (CH23 * mcZ3 * CH23) * CH23 := by rw [hconj]
    _ = CH23 * mcZ3 * (CH23 * CH23) := by group
    _ = CH23 * mcZ3 := by rw [CH23_sq, mul_one]

/-- **Eq `(170)` (wire `0`)**: `(X0 * mcZ3 * X0) * mcZ3 = CZ12` (6 lines!). -/
theorem eq170_0 (h2 : CompleteAt 2) (h3 : CompleteAt 3) :
    (X0 * mcZ3 * X0) * mcZ3 = CZ12 := by
  have hX0_123 : ∀ x : QCCirc 3, X0 * emb123 x = emb123 x * X0 := by
    intro x
    have hX0 : X0 = placeHom 4 0 1 (by omega) (of X hasType_X) := by
      change e01 q2_X0 = _
      rw [e01_eq_place, q2_X0, placeHom_of, placeHom_of, of_eq_iff]; unfold place
      have h1 : PROPEqv 4 (.par (.par .empty (.par X .id1)) (idN 2)) (.par (.par X .id1) (idN 2)) :=
        .par_cong (.empty_left (.par hasType_X .id1)) (.refl (hasType_idN 2))
      have h2' : PROPEqv 4 (.par (.par X .id1) (idN 2)) (.par X (.par .id1 (idN 2))) :=
        .par_assoc hasType_X .id1 (hasType_idN 2)
      have h3' : PROPEqv 3 (.par .id1 (idN 2)) (idN 3) := by
        exact .trans (.par_cong (.symm (.empty_left .id1)) (.refl (hasType_idN 2)))
          (prop_idN_add 1 2)
      exact .prop (.trans h1 (.trans h2' (.par_cong (.symm (.empty_left hasType_X)) h3')))
    rw [hX0]; unfold emb123
    exact placeHom_disjoint_comm (n := 4) (k1 := 0) (m1 := 1) (k2 := 1) (m2 := 3) (by omega) (by omega) _ x
  have hX0_CZ03 : X0 * CZ03 * X0 = Z3 * CZ03 := by
    rw [X0_eq_e03, Z3_eq_e03]
    change e03 q2_X0 * e03 q2_CZ * e03 q2_X0 = e03 q2_Z1 * e03 q2_CZ
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_X0 rep_q2_CZ) rep_q2_X0)
      (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (by decide)
  have hZ3_CZ03 : Z3 * CZ03 = CZ03 * Z3 := by
    rw [Z3_eq_e03]; change e03 q2_Z1 * e03 q2_CZ = e03 q2_CZ * e03 q2_Z1
    rw [← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul rep_q2_Z1 rep_q2_CZ) (rep_q2_mul rep_q2_CZ rep_q2_Z1) (by decide)
  have hZ3_XZ : Z3 * XZ123 * Z3 = ZX123 := by
    change emb123 AppendixD3.Z2 * emb123 AppendixD3.XZ012 * emb123 AppendixD3.Z2 = emb123 AppendixD3.ZX012
    rw [← map_mul, ← map_mul]; congr 1
    have hZ2_sq : AppendixD3.Z2 * AppendixD3.Z2 = 1 := by
      rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_Z1 rep_q2_Z1) rep_q2_one (by decide), map_one]
    calc AppendixD3.Z2 * AppendixD3.XZ012 * AppendixD3.Z2
        = AppendixD3.Z2 * (AppendixD3.XZ012 * AppendixD3.Z2) := by group
      _ = AppendixD3.Z2 * (AppendixD3.Z2 * AppendixD3.ZX012) := by rw [← AppendixD3.eq123]
      _ = (AppendixD3.Z2 * AppendixD3.Z2) * AppendixD3.ZX012 := by group
      _ = AppendixD3.ZX012 := by rw [hZ2_sq, one_mul]
  have hZX_eq : ZX123 = CZ12 * XZ123 := by
    change emb123 AppendixD3.ZX012 = e12 q2_CZ * emb123 AppendixD3.XZ012
    rw [← emb123_emb01_eq_e12 q2_CZ, ← map_mul, AppendixD3.eq124]
  have hX0_mcZ3 : X0 * mcZ3 * X0 = CZ12 * mcZ3 := by
    have hXZ_fix : X0 * XZ123 * X0 = XZ123 := by rw [hX0_123 AppendixD3.XZ012, mul_assoc, X0_sq h2, mul_one]
    have hZX_fix : X0 * ZX123 * X0 = ZX123 := by rw [hX0_123 AppendixD3.ZX012, mul_assoc, X0_sq h2, mul_one]
    rw [mcZ3_eq_def]
    calc X0 * (CZ03 * XZ123 * CZ03 * ZX123) * X0
        = (X0 * CZ03 * X0) * (X0 * XZ123 * X0) * (X0 * CZ03 * X0) * (X0 * ZX123 * X0) := by
            calc _ = X0 * CZ03 * (X0 * X0) * XZ123 * (X0 * X0) * CZ03 * (X0 * X0) * ZX123 * X0 := by
                    rw [X0_sq h2]; group
              _ = _ := by group
      _ = (CZ03 * Z3) * XZ123 * (Z3 * CZ03) * ZX123 := by
            rw [hX0_CZ03, hXZ_fix, hZX_fix]; nth_rw 1 [hZ3_CZ03]
      _ = CZ03 * (Z3 * XZ123 * Z3) * CZ03 * ZX123 := by group
      _ = CZ03 * (CZ12 * XZ123) * CZ03 * ZX123 := by rw [hZ3_XZ, hZX_eq]
      _ = (CZ03 * CZ12) * XZ123 * CZ03 * ZX123 := by group
      _ = CZ12 * (CZ03 * XZ123 * CZ03 * ZX123) := by rw [e03_comm_e12 q2_CZ q2_CZ]; group
  rw [hX0_mcZ3, mul_assoc, eq166 h2 h3, mul_one]

/-- **Eq `(170)` (wire `1`)**: `(X1 * mcZ3 * X1) * mcZ3 = CZ02`. -/
theorem eq170_1 (h2 : CompleteAt 2) (h3 : CompleteAt 3) :
    (X1 * mcZ3 * X1) * mcZ3 = CZ02 := by
  have hsX : s01 * X0 * s01 = X1 := by
    rw [← emb012_s01]; change emb012 AppendixD3.s01 * emb012 AppendixD3.X0 * emb012 AppendixD3.s01 = emb012 AppendixD3.X1
    rw [← map_mul, ← map_mul]; congr 1
    rw [AppendixD3.s01_eq_emb01, ← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_X0) rep_q2_swap) rep_q2_X1 (by decide)
  have hsCZ : s01 * CZ12 * s01 = CZ02 := by
    change s01 * e12 q2_CZ * s01 = e02 q2_CZ
    rw [← emb123_emb01_eq_e12 q2_CZ]; exact emb023_emb01 q2_CZ
  have h := congrArg (fun u => s01 * u * s01) (eq170_0 h2 h3)
  have hL : s01 * ((X0 * mcZ3 * X0) * mcZ3) * s01 = (X1 * mcZ3 * X1) * mcZ3 := by
    calc _ = (s01 * X0 * s01) * (s01 * mcZ3 * s01) * (s01 * X0 * s01) * (s01 * mcZ3 * s01) := by
            calc _ = s01 * X0 * (s01 * s01) * mcZ3 * (s01 * s01) * X0 * (s01 * s01) * mcZ3 * s01 := by
                    rw [s01_sq]; group
              _ = _ := by group
      _ = (X1 * mcZ3 * X1) * mcZ3 := by rw [hsX, eq161 h2 h3]
  rw [hL, hsCZ] at h; exact h

/-- **Eq `(170)` (wire `2`)**: `(X2 * mcZ3 * X2) * mcZ3 = CZ01`. -/
theorem eq170_2 (h2 : CompleteAt 2) (h3 : CompleteAt 3) :
    (X2 * mcZ3 * X2) * mcZ3 = CZ01 := by
  have hsX : s12 * X1 * s12 = X2 := by
    rw [← emb012_s12]; change emb012 AppendixD3.s12 * emb012 AppendixD3.X1 * emb012 AppendixD3.s12 = _
    have hX2 : X2 = emb012 AppendixD3.X2 := by
      change emb123 (AppendixD3.emb12 q2_X0) = emb012 (AppendixD3.emb12 q2_X1)
      rw [← AppendixD3.X1_eq_emb12]; change emb123 (AppendixD3.emb01 q2_X1) = emb012 (AppendixD3.emb12 q2_X1)
      rw [emb123_emb01_eq_e12]; rfl
    rw [hX2, ← map_mul, ← map_mul]; congr 1
    rw [AppendixD3.X1_eq_emb12, AppendixD3.s12_eq_emb12, ← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep h2 (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_X0) rep_q2_swap) rep_q2_X1 (by decide)
  have h := congrArg (fun u => s12 * u * s12) (eq170_1 h2 h3)
  have hL : s12 * ((X1 * mcZ3 * X1) * mcZ3) * s12 = (X2 * mcZ3 * X2) * mcZ3 := by
    calc _ = (s12 * X1 * s12) * (s12 * mcZ3 * s12) * (s12 * X1 * s12) * (s12 * mcZ3 * s12) := by
            calc _ = s12 * X1 * (s12 * s12) * mcZ3 * (s12 * s12) * X1 * (s12 * s12) * mcZ3 * s12 := by
                    rw [s12_sq]; group
              _ = _ := by group
      _ = (X2 * mcZ3 * X2) * mcZ3 := by rw [hsX, eq157]
  rw [hL, s12_conj_e02 q2_CZ] at h; exact h

/-- **Eq `(171)` (wire `0`)**: `(X0 * mcH2 * X0) * mcH2 = CH12`. -/
theorem eq171_0 (h2 : CompleteAt 2) (h3 : CompleteAt 3) :
    (X0 * mcH2 * X0) * mcH2 = CH12 := by
  have hPP_CZ12 : PP23 * CZ12 * PP23 = CH12 := by
    change emb123 AppendixD3.PP12 * e12 q2_CZ * emb123 AppendixD3.PP12 = e12 q2_CH
    rw [← emb123_emb01_eq_e12 q2_CZ, ← emb123_emb01_eq_e12 q2_CH, ← map_mul, ← map_mul,
        AppendixD3.PP12_conj_CZ01 h2]
  have hcomm : X0 * PP23 = PP23 * X0 := e01_comm_e23 q2_X0 q2_PP
  rw [mcH2_eq_def]
  calc (X0 * (PP23 * mcZ3 * PP23) * X0) * (PP23 * mcZ3 * PP23)
      = (X0 * PP23) * mcZ3 * (PP23 * X0) * PP23 * mcZ3 * PP23 := by group
    _ = PP23 * X0 * mcZ3 * (X0 * PP23) * PP23 * mcZ3 * PP23 := by rw [← hcomm]
    _ = PP23 * ((X0 * mcZ3 * X0) * mcZ3) * PP23 := by
          calc _ = PP23 * X0 * mcZ3 * X0 * (PP23 * PP23) * mcZ3 * PP23 := by group
            _ = _ := by rw [PP23_sq h2]; group
    _ = PP23 * CZ12 * PP23 := by rw [eq170_0 h2 h3]
    _ = CH12 := hPP_CZ12

/-- **Eq `(171)` (wire `1`)**: `(X1 * mcH2 * X1) * mcH2 = CH02`. -/
theorem eq171_1 (h2 : CompleteAt 2) (h3 : CompleteAt 3) :
    (X1 * mcH2 * X1) * mcH2 = CH02 := by
  have hPP_CZ02 : PP23 * CZ02 * PP23 = CH02 := by
    change e23 q2_PP * e02 q2_CZ * e23 q2_PP = e02 q2_CH
    rw [← emb023_emb12 q2_PP, ← emb023_emb01 q2_CZ, ← emb023_emb01 q2_CH, ← map_mul, ← map_mul]
    congr 1; exact AppendixD3.PP12_conj_CZ01 h2
  have hcomm : X1 * PP23 = PP23 * X1 := e01_comm_e23 q2_X1 q2_PP
  rw [mcH2_eq_def]
  calc (X1 * (PP23 * mcZ3 * PP23) * X1) * (PP23 * mcZ3 * PP23)
      = (X1 * PP23) * mcZ3 * (PP23 * X1) * PP23 * mcZ3 * PP23 := by group
    _ = PP23 * X1 * mcZ3 * (X1 * PP23) * PP23 * mcZ3 * PP23 := by rw [← hcomm]
    _ = PP23 * ((X1 * mcZ3 * X1) * mcZ3) * PP23 := by
          calc _ = PP23 * X1 * mcZ3 * X1 * (PP23 * PP23) * mcZ3 * PP23 := by group
            _ = _ := by rw [PP23_sq h2]; group
    _ = PP23 * CZ02 * PP23 := by rw [eq170_1 h2 h3]
    _ = CH02 := hPP_CZ02

end AppendixD4

end Circ

end RealCliffordCH

end
