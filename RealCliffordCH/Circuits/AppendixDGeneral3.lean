module

public import RealCliffordCH.Circuits.AppendixDGeneral2

@[expose] public section

/-!
# Appendix D.5–D.6 (Part 3): Full Control Symmetry, Involution, Control Merges & Ancilla Commutation

Continuing `AppendixDGeneral2.lean`, this module completes Appendices D.5 and D.6 of Clément (2026)
under strong induction `hIH : ∀ m < n, CompleteAt m`:
- **Section 1**: Fast 4-qubit permutation-conjugation & signed-permutation `FunRepresents`,
  4-qubit helper circuits (`q4_Wzx`, `q4_Wxz`, `q4_Dzx`, `q4_g1p`, `q4_g3p`, `q4_A1`, `q4_A3`,
  `q4_B1`, `q4_B3`), and `embSkip3`/`embSkip4` double-skipping identities.
- **Section 2**: `eq293`, `eq294`, `eq295`, `eq306`, and full **`eq307`** (all `n ≥ 3`, all `i + 2 ≤ n - 1`).
-/

namespace RealCliffordCH

namespace Circ

namespace AppendixDGeneral3

open AppendixB AppendixD QCCirc AppendixD3 AppendixDGeneral AppendixDGeneral2

/-! ### 1. Fast 4-Qubit Permutation-Conjugation & Signed-Permutation `FunRepresents` -/

/-- Involutive permutation on `Fin 16` induces exact conjugation on `FunRepresents` with ZERO `mulF 16`! -/
lemma rep_q4_perm_conj {π : Fin 16 → Fin 16} (hinv : ∀ x, π (π x) = x)
    {u a : QCCirc 4} {F : FunMat}
    (hu : ∀ i j : Fin 16, u.evalMat i j = if j = π i then (1 : QSqrt2) else 0)
    (ha : FunRepresents F a.evalMat) :
    FunRepresents (fun i j => if hi : i < 16 then if hj : j < 16 then
        F (π ⟨i, hi⟩).val (π ⟨j, hj⟩).val else Dyadic2.zero else Dyadic2.zero)
      (u * a * u).evalMat := by
  intro i j
  rw [evalMat_mul, evalMat_mul]
  have hi : i.val < 16 := i.isLt
  have hj : j.val < 16 := j.isLt
  simp only [hi, hj, ↓reduceDIte]
  let i' : Fin 16 := ⟨i.val, hi⟩
  let j' : Fin 16 := ⟨j.val, hj⟩
  change (F (π i').val (π j').val).toQSqrt2 =
    ∑ k : Fin 16, (∑ l : Fin 16, u.evalMat i' l * a.evalMat l k) * u.evalMat k j'
  have ha' : (F (π i').val (π j').val).toQSqrt2 = a.evalMat (π i') (π j') := ha (π i') (π j')
  rw [ha']
  simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hiff : ∀ k : Fin 16, (j' = π k) ↔ (k = π j') := fun k => by
    constructor <;> intro h <;> simp [h, hinv]
  simp only [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Concrete 4-qubit bit-index permutations for `s01`, `s12`, `s23`, `X0`, `X1`. -/
def p4_s01 (x : Fin 16) : Fin 16 :=
  ⟨((x.val / 4) % 2) * 8 + (x.val / 8) * 4 + (x.val % 4), by omega⟩
def p4_s12 (x : Fin 16) : Fin 16 :=
  ⟨(x.val / 8) * 8 + ((x.val / 2) % 2) * 4 + ((x.val / 4) % 2) * 2 + (x.val % 2), by omega⟩
def p4_s23 (x : Fin 16) : Fin 16 :=
  ⟨(x.val / 4) * 4 + (x.val % 2) * 2 + ((x.val / 2) % 2), by omega⟩
def p4_X0 (x : Fin 16) : Fin 16 :=
  ⟨(1 - x.val / 8) * 8 + (x.val % 8), by omega⟩
def p4_X1 (x : Fin 16) : Fin 16 :=
  ⟨(x.val / 8) * 8 + (1 - (x.val / 4) % 2) * 4 + (x.val % 4), by omega⟩

lemma p4_s01_inv (x : Fin 16) : p4_s01 (p4_s01 x) = x := by fin_cases x <;> decide
lemma p4_s12_inv (x : Fin 16) : p4_s12 (p4_s12 x) = x := by fin_cases x <;> decide
lemma p4_s23_inv (x : Fin 16) : p4_s23 (p4_s23 x) = x := by fin_cases x <;> decide
lemma p4_X0_inv (x : Fin 16) : p4_X0 (p4_X0 x) = x := by fin_cases x <;> decide
lemma p4_X1_inv (x : Fin 16) : p4_X1 (p4_X1 x) = x := by fin_cases x <;> decide

private lemma toQSqrt2_kronF_eq_ite {k : ℕ} {A B : FunMat} (i j : Fin 16)
    {p : Fin 16 → Fin 16} (h : ∀ a b : Fin 16,
      Dyadic2.beq (kronF k A B a.val b.val) (if b == p a then Dyadic2.one else Dyadic2.zero) = true) :
    (kronF k A B i.val j.val).toQSqrt2 = if j = p i then (1 : QSqrt2) else 0 := by
  have h1 := Dyadic2.eq_of_beq (h i j)
  rw [h1]
  by_cases hj : j = p i
  · simp [hj, Dyadic2.toQSqrt2, Dyadic2.one]; rfl
  · have hb : (j == p i) = false := beq_false_of_ne hj
    simp [hj, hb, Dyadic2.toQSqrt2, Dyadic2.zero]; rfl

private lemma evalMat_p4_s01 (i j : Fin 16) :
    AppendixD4.s01.evalMat i j = if j = p4_s01 i then (1 : QSqrt2) else 0 := by
  have h : AppendixD4.s01 = AppendixD4.e01 q2_swap := by
    rw [AppendixD4.e01_eq_place]; unfold AppendixD4.s01; rw [sAdj_eq_place]; rfl
  rw [h, ← (rep_q4_e01 rep_q2_swap) i j]
  exact toQSqrt2_kronF_eq_ite i j (by decide)

private lemma evalMat_p4_s12 (i j : Fin 16) :
    AppendixD4.s12.evalMat i j = if j = p4_s12 i then (1 : QSqrt2) else 0 := by
  have h : AppendixD4.s12 = AppendixD4.emb012 (AppendixD3.emb12 q2_swap) := by
    rw [← AppendixD3.s12_eq_emb12]; exact AppendixD4.emb012_s12.symm
  rw [h, ← (rep_q4_emb012 (AppendixD4.rep_q3_emb12 rep_q2_swap)) i j]
  exact toQSqrt2_kronF_eq_ite i j (by decide)

private lemma evalMat_p4_s23 (i j : Fin 16) :
    AppendixD4.s23.evalMat i j = if j = p4_s23 i then (1 : QSqrt2) else 0 := by
  have h : AppendixD4.s23 = AppendixD4.e23 q2_swap := by
    rw [AppendixD4.e23_eq_place]; unfold AppendixD4.s23; rw [sAdj_eq_place]; rfl
  rw [h, ← (rep_q4_e23 rep_q2_swap) i j]
  exact toQSqrt2_kronF_eq_ite i j (by decide)

private lemma evalMat_p4_X0 (i j : Fin 16) :
    AppendixD4.X0.evalMat i j = if j = p4_X0 i then (1 : QSqrt2) else 0 := by
  have h : AppendixD4.X0 = AppendixD4.e01 q2_X0 := rfl
  rw [h, ← (rep_q4_e01 rep_q2_X0) i j]
  exact toQSqrt2_kronF_eq_ite i j (by decide)

def q4_X1 : QCCirc 4 := AppendixD4.e01 q2_X1

private lemma evalMat_p4_X1 (i j : Fin 16) :
    q4_X1.evalMat i j = if j = p4_X1 i then (1 : QSqrt2) else 0 := by
  rw [q4_X1, ← (rep_q4_e01 rep_q2_X1) i j]
  exact toQSqrt2_kronF_eq_ite i j (by decide)

lemma rep_q4_conj_s01 {a : QCCirc 4} {F : FunMat} (ha : FunRepresents F a.evalMat) :
    FunRepresents (fun i j => if hi : i < 16 then if hj : j < 16 then
      F (p4_s01 ⟨i, hi⟩).val (p4_s01 ⟨j, hj⟩).val else Dyadic2.zero else Dyadic2.zero)
      (AppendixD4.s01 * a * AppendixD4.s01).evalMat :=
  rep_q4_perm_conj p4_s01_inv evalMat_p4_s01 ha

lemma rep_q4_conj_s12 {a : QCCirc 4} {F : FunMat} (ha : FunRepresents F a.evalMat) :
    FunRepresents (fun i j => if hi : i < 16 then if hj : j < 16 then
      F (p4_s12 ⟨i, hi⟩).val (p4_s12 ⟨j, hj⟩).val else Dyadic2.zero else Dyadic2.zero)
      (AppendixD4.s12 * a * AppendixD4.s12).evalMat :=
  rep_q4_perm_conj p4_s12_inv evalMat_p4_s12 ha

lemma rep_q4_conj_s23 {a : QCCirc 4} {F : FunMat} (ha : FunRepresents F a.evalMat) :
    FunRepresents (fun i j => if hi : i < 16 then if hj : j < 16 then
      F (p4_s23 ⟨i, hi⟩).val (p4_s23 ⟨j, hj⟩).val else Dyadic2.zero else Dyadic2.zero)
      (AppendixD4.s23 * a * AppendixD4.s23).evalMat :=
  rep_q4_perm_conj p4_s23_inv evalMat_p4_s23 ha

lemma rep_q4_conj_X0 {a : QCCirc 4} {F : FunMat} (ha : FunRepresents F a.evalMat) :
    FunRepresents (fun i j => if hi : i < 16 then if hj : j < 16 then
      F (p4_X0 ⟨i, hi⟩).val (p4_X0 ⟨j, hj⟩).val else Dyadic2.zero else Dyadic2.zero)
      (AppendixD4.X0 * a * AppendixD4.X0).evalMat :=
  rep_q4_perm_conj p4_X0_inv evalMat_p4_X0 ha

lemma rep_q4_conj_X1 {a : QCCirc 4} {F : FunMat} (ha : FunRepresents F a.evalMat) :
    FunRepresents (fun i j => if hi : i < 16 then if hj : j < 16 then
      F (p4_X1 ⟨i, hi⟩).val (p4_X1 ⟨j, hj⟩).val else Dyadic2.zero else Dyadic2.zero)
      (q4_X1 * a * q4_X1).evalMat :=
  rep_q4_perm_conj p4_X1_inv evalMat_p4_X1 ha

/-- Flat `FunMat`s for 4-qubit gates. -/
def f4_mcZ3 : FunMat := fun i j =>
  if i == j then (if i == 14 || i == 15 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero

def f4_A1 : FunMat := fun i j =>
  if i == 14 && j == 15 then Dyadic2.one
  else if i == 15 && j == 14 then Dyadic2.negOne
  else if i == j && i < 14 then Dyadic2.one
  else Dyadic2.zero

def f4_A3 : FunMat := fun i j =>
  if i == 14 && j == 15 then Dyadic2.negOne
  else if i == 15 && j == 14 then Dyadic2.one
  else if i == j && i < 14 then Dyadic2.one
  else Dyadic2.zero

def f4_B1 : FunMat := fun i j =>
  if i == 13 && j == 15 then Dyadic2.one
  else if i == 15 && j == 13 then Dyadic2.negOne
  else if i == j && i != 13 && i != 15 then Dyadic2.one
  else Dyadic2.zero

def f4_B3 : FunMat := fun i j =>
  if i == 13 && j == 15 then Dyadic2.negOne
  else if i == 15 && j == 13 then Dyadic2.one
  else if i == j && i != 13 && i != 15 then Dyadic2.one
  else Dyadic2.zero

def f4_Wzx : FunMat := fun i j =>
  if i == 9 && j == 11 then Dyadic2.one
  else if i == 11 && j == 9 then Dyadic2.negOne
  else if i == j && i != 9 && i != 11 then Dyadic2.one
  else Dyadic2.zero

def f4_Wxz : FunMat := fun i j =>
  if i == 9 && j == 11 then Dyadic2.negOne
  else if i == 11 && j == 9 then Dyadic2.one
  else if i == j && i != 9 && i != 11 then Dyadic2.one
  else Dyadic2.zero

def f4_Dzx : FunMat := fun i j =>
  if i == 6 && j == 7 then Dyadic2.one
  else if i == 7 && j == 6 then Dyadic2.negOne
  else if i == j && i != 6 && i != 7 then Dyadic2.one
  else Dyadic2.zero

def f4_g1 : FunMat := kronF 8 idF AppendixD4.f3_ZX
def f4_g3 : FunMat := kronF 8 idF AppendixD4.f3_XZ
def f4_g1p : FunMat := fun i j =>
  if (i == 9 && j == 11) || (i == 13 && j == 15) then Dyadic2.one
  else if (i == 11 && j == 9) || (i == 15 && j == 13) then Dyadic2.negOne
  else if i == j && i != 9 && i != 11 && i != 13 && i != 15 then Dyadic2.one
  else Dyadic2.zero
def f4_g3p : FunMat := fun i j =>
  if (i == 9 && j == 11) || (i == 13 && j == 15) then Dyadic2.negOne
  else if (i == 11 && j == 9) || (i == 15 && j == 13) then Dyadic2.one
  else if i == j && i != 9 && i != 11 && i != 13 && i != 15 then Dyadic2.one
  else Dyadic2.zero

def q4_A1 : QCCirc 4 := qMcZX 4 (by omega)
def q4_A3 : QCCirc 4 := qMcXZ 4 (by omega)
def q4_B1 : QCCirc 4 := AppendixD4.s23 * q4_A1 * AppendixD4.s23
def q4_B3 : QCCirc 4 := AppendixD4.s23 * q4_A3 * AppendixD4.s23
def q4_g1 : QCCirc 4 := AppendixD4.emb123 AppendixD3.ZX012
def q4_g3 : QCCirc 4 := AppendixD4.emb123 AppendixD3.XZ012
def q4_g1p : QCCirc 4 := AppendixD4.s23 * AppendixD4.emb023 AppendixD3.ZX012 * AppendixD4.s23
def q4_g3p : QCCirc 4 := AppendixD4.s23 * AppendixD4.emb023 AppendixD3.XZ012 * AppendixD4.s23

/-- `CCZ(0, 2, 3)` (`□` on wire 1) and `CH(white 1 → 2)`, defining `Wzx` and `Wxz`. -/
def q4_CCZ023 : QCCirc 4 :=
  AppendixD4.s12 * (AppendixD4.s23 * AppendixD4.mcZ3 * AppendixD4.s23) * AppendixD4.s12
def q4_CHw12 : QCCirc 4 := q4_X1 * AppendixD4.e12 q2_CH * q4_X1
def q4_Wzx : QCCirc 4 := q4_CCZ023 * q4_CHw12 * q4_CCZ023 * q4_CHw12
def q4_Wxz : QCCirc 4 := q4_CHw12 * q4_CCZ023 * q4_CHw12 * q4_CCZ023

/-- `CCZ(1, 2, 3)` (`□` on wire 0) and `CH(white 0 → 3)`, defining `Dzx`. -/
def q4_CCZ123 : QCCirc 4 :=
  AppendixD4.s01 * q4_CCZ023 * AppendixD4.s01
def q4_CHw03 : QCCirc 4 := AppendixD4.X0 * AppendixD4.e03 q2_CH * AppendixD4.X0
def q4_Dzx : QCCirc 4 := q4_CCZ123 * q4_CHw03 * q4_CCZ123 * q4_CHw03

/-- `CH(white 1 → 3)` for `eq296`. -/
def q4_CHw13 : QCCirc 4 := q4_X1 * AppendixD4.e13 q2_CH * q4_X1

lemma rep_q4_mcZ3 : FunRepresents f4_mcZ3 AppendixD4.mcZ3.evalMat := by
  intro i j
  have h : AppendixD4.mcZ3.evalMat = matMcZAnc 3 := evalMat_qMcZ 4 (by omega)
  rw [h]; simp only [matMcZAnc, Matrix.of_apply, f4_mcZ3]
  by_cases hij : i = j
  · subst hij
    have hi : i.val < 16 := i.isLt
    by_cases h14 : i.val = 14 ∨ i.val = 15
    · rcases h14 with h14 | h14 <;> simp [h14, Dyadic2.toQSqrt2, Dyadic2.negOne] <;> rfl
    · have hdiv : i.val / 2 ≠ 7 := by omega
      have hne14 : i.val ≠ 14 := by omega
      have hne15 : i.val ≠ 15 := by omega
      simp [hne14, hne15, hdiv, Dyadic2.toQSqrt2, Dyadic2.one]; rfl
  · have hne : i.val ≠ j.val := fun h' => hij (Fin.ext h')
    simp [hij, hne, Dyadic2.toQSqrt2, Dyadic2.zero]; rfl

lemma rep_q4_A1 : FunRepresents f4_A1 q4_A1.evalMat := by
  intro i j
  have h : q4_A1.evalMat = matMcZX 3 := evalMat_qMcZX 4 (by omega)
  rw [h]; simp only [matMcZX, Matrix.of_apply, f4_A1]
  have hi : i.val < 16 := i.isLt; have hj : j.val < 16 := j.isLt
  by_cases h14 : i.val = 14 ∧ j.val = 15
  · simp [h14.1, h14.2, Dyadic2.toQSqrt2, Dyadic2.one]; rfl
  · by_cases h15 : i.val = 15 ∧ j.val = 14
    · simp [h15.1, h15.2, Dyadic2.toQSqrt2, Dyadic2.negOne]; rfl
    · by_cases hij : i = j
      · subst hij
        by_cases hlt : i.val < 14
        · have hdiv : i.val / 2 ≠ 7 := by omega
          have hne14 : i.val ≠ 14 := by omega
          have hne15 : i.val ≠ 15 := by omega
          simp [hlt, hdiv, hne14, hne15, Dyadic2.toQSqrt2, Dyadic2.one]; rfl
        · have hcase : i.val = 14 ∨ i.val = 15 := by omega
          rcases hcase with h' | h' <;> simp [h', Dyadic2.toQSqrt2, Dyadic2.zero] <;> rfl
      · have hne : i.val ≠ j.val := fun h' => hij (Fin.ext h')
        have hnot : ¬(i.val / 2 = 7 ∧ j.val / 2 = 7) := by omega
        have hb1 : ¬(i.val = 14 ∧ j.val = 15) := h14
        have hb2 : ¬(i.val = 15 ∧ j.val = 14) := h15
        simp [hij, hne, hb1, hb2, hnot, Dyadic2.toQSqrt2, Dyadic2.zero]; rfl

lemma rep_q4_A3 : FunRepresents f4_A3 q4_A3.evalMat := by
  intro i j
  have h : q4_A3.evalMat = matMcXZ 3 := evalMat_qMcXZ 4 (by omega)
  rw [h]; simp only [matMcXZ, Matrix.of_apply, f4_A3]
  have hi : i.val < 16 := i.isLt; have hj : j.val < 16 := j.isLt
  by_cases h14 : i.val = 14 ∧ j.val = 15
  · simp [h14.1, h14.2, Dyadic2.toQSqrt2, Dyadic2.negOne]; rfl
  · by_cases h15 : i.val = 15 ∧ j.val = 14
    · simp [h15.1, h15.2, Dyadic2.toQSqrt2, Dyadic2.one]; rfl
    · by_cases hij : i = j
      · subst hij
        by_cases hlt : i.val < 14
        · have hdiv : i.val / 2 ≠ 7 := by omega
          have hne14 : i.val ≠ 14 := by omega
          have hne15 : i.val ≠ 15 := by omega
          simp [hlt, hdiv, hne14, hne15, Dyadic2.toQSqrt2, Dyadic2.one]; rfl
        · have hcase : i.val = 14 ∨ i.val = 15 := by omega
          rcases hcase with h' | h' <;> simp [h', Dyadic2.toQSqrt2, Dyadic2.zero] <;> rfl
      · have hne : i.val ≠ j.val := fun h' => hij (Fin.ext h')
        have hnot : ¬(i.val / 2 = 7 ∧ j.val / 2 = 7) := by omega
        simp [hij, hne, h14, h15, hnot, Dyadic2.toQSqrt2, Dyadic2.zero]; rfl

lemma rep_q4_B1 : FunRepresents f4_B1 q4_B1.evalMat :=
  FunRepresents.of_funBeq (rep_q4_conj_s23 rep_q4_A1) (by decide)

lemma rep_q4_B3 : FunRepresents f4_B3 q4_B3.evalMat :=
  FunRepresents.of_funBeq (rep_q4_conj_s23 rep_q4_A3) (by decide)

lemma rep_q4_g1 : FunRepresents f4_g1 q4_g1.evalMat :=
  rep_q4_emb123 AppendixD4.rep_q3_ZX

lemma rep_q4_g3 : FunRepresents f4_g3 q4_g3.evalMat :=
  rep_q4_emb123 AppendixD4.rep_q3_XZ

lemma rep_q4_g1p : FunRepresents f4_g1p q4_g1p.evalMat := by
  have h : q4_g1p = AppendixD4.s23 * (AppendixD4.s01 * AppendixD4.emb123 AppendixD3.ZX012 * AppendixD4.s01) * AppendixD4.s23 := rfl
  rw [h]
  exact FunRepresents.of_funBeq (rep_q4_conj_s23 (rep_q4_conj_s01 rep_q4_g1)) (by decide)

lemma rep_q4_g3p : FunRepresents f4_g3p q4_g3p.evalMat := by
  have h : q4_g3p = AppendixD4.s23 * (AppendixD4.s01 * AppendixD4.emb123 AppendixD3.XZ012 * AppendixD4.s01) * AppendixD4.s23 := rfl
  rw [h]
  exact FunRepresents.of_funBeq (rep_q4_conj_s23 (rep_q4_conj_s01 rep_q4_g3)) (by decide)

/-- Diagonal left-multiplication helper on 4 qubits (zero `mulF 16`!). -/
private def diagMul4 (d : ℕ → Bool) (F : FunMat) : FunMat := fun i j =>
  if d i then Dyadic2.neg (F i j) else F i j

private lemma rep_q4_diag_mul {d : ℕ → Bool} {a b : QCCirc 4} {F : FunMat}
    (ha : FunRepresents (fun i j => if i == j then (if d i then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero) a.evalMat)
    (hb : FunRepresents F b.evalMat) :
    FunRepresents (diagMul4 d F) (a * b).evalMat := by
  intro i j
  rw [evalMat_mul]
  change (diagMul4 d F i.val j.val).toQSqrt2 = ∑ k : Fin 16, a.evalMat i k * b.evalMat k j
  have hrow : ∀ k : Fin 16, a.evalMat i k = if i = k then (if d i.val then (-1 : QSqrt2) else 1) else 0 := by
    intro k; rw [← ha i k]
    by_cases hik : i = k
    · subst hik; by_cases hd : d i.val <;> simp [hd, Dyadic2.toQSqrt2, Dyadic2.one, Dyadic2.negOne] <;> rfl
    · have hne : i.val ≠ k.val := fun h' => hik (Fin.ext h')
      simp [hik, hne, Dyadic2.toQSqrt2, Dyadic2.zero]; rfl
  simp only [hrow, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← hb i j]
  unfold diagMul4
  by_cases hd : d i.val
  · simp [hd, Dyadic2.toQSqrt2_neg]
  · simp [hd]

/-- Diagonal right-multiplication helper on 4 qubits (zero `mulF 16`!). -/
private def mulDiag4 (F : FunMat) (d : ℕ → Bool) : FunMat := fun i j =>
  if d j then Dyadic2.neg (F i j) else F i j

private lemma rep_q4_mul_diag {d : ℕ → Bool} {a b : QCCirc 4} {F : FunMat}
    (ha : FunRepresents F a.evalMat)
    (hb : FunRepresents (fun i j => if i == j then (if d i then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero) b.evalMat) :
    FunRepresents (mulDiag4 F d) (a * b).evalMat := by
  intro i j
  rw [evalMat_mul]
  change (mulDiag4 F d i.val j.val).toQSqrt2 = ∑ k : Fin 16, a.evalMat i k * b.evalMat k j
  have hcol : ∀ k : Fin 16, b.evalMat k j = if k = j then (if d j.val then (-1 : QSqrt2) else 1) else 0 := by
    intro k; rw [← hb k j]
    by_cases hkj : k = j
    · subst hkj; by_cases hd : d k.val <;> simp [hd, Dyadic2.toQSqrt2, Dyadic2.one, Dyadic2.negOne] <;> rfl
    · have hne : k.val ≠ j.val := fun h' => hkj (Fin.ext h')
      simp [hkj, hne, Dyadic2.toQSqrt2, Dyadic2.zero]; rfl
  simp only [hcol, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← ha i j]
  unfold mulDiag4
  by_cases hd : d j.val
  · simp [hd, Dyadic2.toQSqrt2_neg]
  · simp [hd]

lemma rep_q4_CCZ023 : FunRepresents
    (fun i j => if i == j then (if (i == 11 || i == 15) then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero)
    q4_CCZ023.evalMat :=
  FunRepresents.of_funBeq (rep_q4_conj_s12 (rep_q4_conj_s23 rep_q4_mcZ3)) (by decide)

lemma rep_q4_CHw12 : FunRepresents
    (fun i j => if hi : i < 16 then if hj : j < 16 then
      (kronF 2 (kronF 4 idF matCHF) idF) (p4_X1 ⟨i, hi⟩).val (p4_X1 ⟨j, hj⟩).val
      else Dyadic2.zero else Dyadic2.zero)
    q4_CHw12.evalMat :=
  rep_q4_conj_X1 (rep_q4_emb012 (AppendixD4.rep_q3_emb12 rep_q2_CH))

lemma rep_q4_Wzx : FunRepresents f4_Wzx q4_Wzx.evalMat := by
  have h1 := rep_q4_diag_mul (d := fun i => i == 11 || i == 15) rep_q4_CCZ023 rep_q4_CHw12
  have h2 : q4_Wzx = (q4_CCZ023 * q4_CHw12) * (q4_CCZ023 * q4_CHw12) := by
    unfold q4_Wzx; simp only [mul_assoc]
  rw [h2]
  exact FunRepresents.of_funBeq (rep_q4_mul h1 h1) (by decide)

lemma rep_q4_Wxz : FunRepresents f4_Wxz q4_Wxz.evalMat := by
  have h1 := rep_q4_mul_diag (d := fun i => i == 11 || i == 15) rep_q4_CHw12 rep_q4_CCZ023
  have h2 : q4_Wxz = (q4_CHw12 * q4_CCZ023) * (q4_CHw12 * q4_CCZ023) := by
    unfold q4_Wxz; simp only [mul_assoc]
  rw [h2]
  exact FunRepresents.of_funBeq (rep_q4_mul h1 h1) (by decide)

lemma rep_q4_CCZ123 : FunRepresents
    (fun i j => if i == j then (if (i == 7 || i == 15) then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero)
    q4_CCZ123.evalMat :=
  FunRepresents.of_funBeq (rep_q4_conj_s01 rep_q4_CCZ023) (by decide)

lemma rep_q4_CHw03 : FunRepresents
    (fun i j => if hi : i < 16 then if hj : j < 16 then
      (kronF 2 (AppendixD4.f3_emb02 matCHF) idF)
        (p4_s23 (p4_X0 ⟨i, hi⟩)).val (p4_s23 (p4_X0 ⟨j, hj⟩)).val
      else Dyadic2.zero else Dyadic2.zero)
    q4_CHw03.evalMat := by
  have heq : q4_CHw03 = AppendixD4.X0 * (AppendixD4.s23 * AppendixD4.emb012 (AppendixD3.emb02 q2_CH) * AppendixD4.s23) * AppendixD4.X0 := rfl
  rw [heq]
  exact FunRepresents.of_funBeq
    (rep_q4_conj_X0 (rep_q4_conj_s23 (rep_q4_emb012 (AppendixD4.rep_q3_emb02 rep_q2_CH)))) (by decide)

lemma rep_q4_Dzx : FunRepresents f4_Dzx q4_Dzx.evalMat := by
  have h1 := rep_q4_diag_mul (d := fun i => i == 7 || i == 15) rep_q4_CCZ123 rep_q4_CHw03
  have h2 : q4_Dzx = (q4_CCZ123 * q4_CHw03) * (q4_CCZ123 * q4_CHw03) := by
    unfold q4_Dzx; simp only [mul_assoc]
  rw [h2]
  exact FunRepresents.of_funBeq (rep_q4_mul h1 h1) (by decide)

lemma rep_q4_CHw13 : FunRepresents
    (fun i j => if hi : i < 16 then if hj : j < 16 then
      (kronF 8 idF (AppendixD4.f3_emb02 matCHF)) (p4_X1 ⟨i, hi⟩).val (p4_X1 ⟨j, hj⟩).val
      else Dyadic2.zero else Dyadic2.zero)
    q4_CHw13.evalMat :=
  rep_q4_conj_X1 (rep_q4_emb123 (AppendixD4.rep_q3_emb02 rep_q2_CH))

/-- All 4-qubit identities needed by `eq293`–`eq296` (each 1 line by `hIH 4`, max 1 `mulF 16`!). -/
private lemma q4_Wzx_Wxz (h4 : CompleteAt 4) : q4_Wzx * q4_Wxz = 1 :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_Wzx rep_q4_Wxz) rep_q4_one (by decide)

private lemma q4_Wzx_comm_g1 (h4 : CompleteAt 4) : q4_Wzx * q4_g1 = q4_g1 * q4_Wzx :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_Wzx rep_q4_g1) (rep_q4_mul rep_q4_g1 rep_q4_Wzx) (by decide)

private lemma q4_Wzx_comm_g3 (h4 : CompleteAt 4) : q4_Wzx * q4_g3 = q4_g3 * q4_Wzx :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_Wzx rep_q4_g3) (rep_q4_mul rep_q4_g3 rep_q4_Wzx) (by decide)

private lemma q4_Wxz_comm_g1 (h4 : CompleteAt 4) : q4_g1 * q4_Wxz = q4_Wxz * q4_g1 :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_g1 rep_q4_Wxz) (rep_q4_mul rep_q4_Wxz rep_q4_g1) (by decide)

private lemma q4_Wzx_mul_g3p (h4 : CompleteAt 4) : q4_Wzx * q4_g3p = q4_B3 :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_Wzx rep_q4_g3p) rep_q4_B3 (by decide)

private lemma q4_g1p_mul_Wxz (h4 : CompleteAt 4) : q4_g1p * q4_Wxz = q4_B1 :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_g1p rep_q4_Wxz) rep_q4_B1 (by decide)

private lemma q4_g1_eq_Dzx_A1 (h4 : CompleteAt 4) : q4_g1 = q4_Dzx * q4_A1 :=
  eq4_of_rep h4 rep_q4_g1 (rep_q4_mul rep_q4_Dzx rep_q4_A1) (by decide)

private lemma q4_Dzx_comm_B1 (h4 : CompleteAt 4) : q4_B1 * q4_Dzx = q4_Dzx * q4_B1 :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_B1 rep_q4_Dzx) (rep_q4_mul rep_q4_Dzx rep_q4_B1) (by decide)

private lemma q4_s01_conj_A1 (h4 : CompleteAt 4) : AppendixD4.s01 * q4_A1 * AppendixD4.s01 = q4_A1 :=
  eq4_of_rep h4 (rep_q4_conj_s01 rep_q4_A1) rep_q4_A1 (by decide)

private lemma q4_s01_conj_A3 (h4 : CompleteAt 4) : AppendixD4.s01 * q4_A3 * AppendixD4.s01 = q4_A3 :=
  eq4_of_rep h4 (rep_q4_conj_s01 rep_q4_A3) rep_q4_A3 (by decide)

private lemma q4_s01_conj_B1 (h4 : CompleteAt 4) : AppendixD4.s01 * q4_B1 * AppendixD4.s01 = q4_B1 :=
  eq4_of_rep h4 (rep_q4_conj_s01 rep_q4_B1) rep_q4_B1 (by decide)

private lemma q4_s01_conj_B3 (h4 : CompleteAt 4) : AppendixD4.s01 * q4_B3 * AppendixD4.s01 = q4_B3 :=
  eq4_of_rep h4 (rep_q4_conj_s01 rep_q4_B3) rep_q4_B3 (by decide)

private lemma q4_CHw13_comm_A1 (h4 : CompleteAt 4) : q4_CHw13 * q4_A1 = q4_A1 * q4_CHw13 :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_CHw13 rep_q4_A1) (rep_q4_mul rep_q4_A1 rep_q4_CHw13) (by decide)

private lemma q4_CHw13_comm_A3 (h4 : CompleteAt 4) : q4_CHw13 * q4_A3 = q4_A3 * q4_CHw13 :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_CHw13 rep_q4_A3) (rep_q4_mul rep_q4_A3 rep_q4_CHw13) (by decide)

private lemma q4_CHw13_comm_B1 (h4 : CompleteAt 4) : q4_CHw13 * q4_B1 = q4_B1 * q4_CHw13 :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_CHw13 rep_q4_B1) (rep_q4_mul rep_q4_B1 rep_q4_CHw13) (by decide)

private lemma q4_CHw13_comm_B3 (h4 : CompleteAt 4) : q4_CHw13 * q4_B3 = q4_B3 * q4_CHw13 :=
  eq4_of_rep h4 (rep_q4_mul rep_q4_CHw13 rep_q4_B3) (rep_q4_mul rep_q4_B3 rep_q4_CHw13) (by decide)

private lemma q4_mid_eq (h4 : CompleteAt 4) :
    q4_g1p * q4_g3 * q4_g3p * q4_Dzx = q4_B1 * q4_A3 * q4_B3 := by
  let fL1 : FunMat := fun i j =>
    match i, j with
    | 6, 7 => Dyadic2.negOne | 7, 6 => Dyadic2.one
    | 9, 11 => Dyadic2.one | 11, 9 => Dyadic2.negOne
    | 13, 14 => Dyadic2.one | 14, 15 => Dyadic2.negOne | 15, 13 => Dyadic2.negOne
    | i, j => if i == j && i != 6 && i != 7 && i != 9 && i != 11 && i != 13 && i != 14 && i != 15
      then Dyadic2.one else Dyadic2.zero
  let fL2 : FunMat := fun i j =>
    match i, j with
    | 6, 7 => Dyadic2.one | 7, 6 => Dyadic2.negOne
    | 9, 11 => Dyadic2.negOne | 11, 9 => Dyadic2.one
    | 13, 15 => Dyadic2.negOne | 15, 13 => Dyadic2.one
    | i, j => if i == j && i != 6 && i != 7 && i != 9 && i != 11 && i != 13 && i != 15
      then Dyadic2.one else Dyadic2.zero
  let fR1 : FunMat := fun i j =>
    match i, j with
    | 13, 14 => Dyadic2.one | 14, 15 => Dyadic2.negOne | 15, 13 => Dyadic2.negOne
    | i, j => if i == j && i != 13 && i != 14 && i != 15 then Dyadic2.one else Dyadic2.zero
  have rL1 : FunRepresents fL1 (q4_g1p * q4_g3).evalMat :=
    FunRepresents.of_funBeq (rep_q4_mul rep_q4_g1p rep_q4_g3) (by decide)
  have rL2 : FunRepresents fL2 (q4_g3p * q4_Dzx).evalMat :=
    FunRepresents.of_funBeq (rep_q4_mul rep_q4_g3p rep_q4_Dzx) (by decide)
  have rR1 : FunRepresents fR1 (q4_B1 * q4_A3).evalMat :=
    FunRepresents.of_funBeq (rep_q4_mul rep_q4_B1 rep_q4_A3) (by decide)
  have hassoc : q4_g1p * q4_g3 * q4_g3p * q4_Dzx = (q4_g1p * q4_g3) * (q4_g3p * q4_Dzx) := by
    simp only [mul_assoc]
  rw [hassoc]
  exact eq4_of_rep h4 (rep_q4_mul rL1 rL2) (rep_q4_mul rR1 rep_q4_B3) (by decide)

/-! ### 2. `embBot4`/`embSkip3`/`embSkip4` Bridges & `eq293`, `eq294`, `eq295`, `eq306`, Full `eq307` -/

lemma embSkip4_apply {n : ℕ} (hn : 4 ≤ n) (x : QCCirc (n - 1)) :
    embSkip4 n hn x = qSwap n (n - 4) (by omega) * qSwap n (n - 3) (by omega) *
      qSwap n (n - 2) (by omega) * embTop n (by omega) x *
      (qSwap n (n - 2) (by omega) * qSwap n (n - 3) (by omega) * qSwap n (n - 4) (by omega)) := by
  simp [embSkip4, conjHom, uSkip4, mul_inv_rev, mul_assoc]

lemma embBot4_s01 {n : ℕ} (hn : 4 ≤ n) :
    embBot4 n hn AppendixD4.s01 = qSwap n (n - 4) (by omega) := by
  have h : AppendixD4.s01 = AppendixD4.e01 q2_swap := by
    rw [AppendixD4.e01_eq_place]; unfold AppendixD4.s01; rw [sAdj_eq_place]; rfl
  rw [h, AppendixD4.e01_eq_place]; unfold embBot4 qSwap; rw [placeHom_comp, sAdj_eq_place]
  have hsub : n - 4 + 0 = n - 4 := by omega
  simp [hsub]; rfl

lemma embBot4_s12 {n : ℕ} (hn : 4 ≤ n) :
    embBot4 n hn AppendixD4.s12 = qSwap n (n - 3) (by omega) := by
  rw [← AppendixD4.emb123_s01, embBot4_emb123 hn, embBot3_s01 (by omega)]

lemma embBot4_s23 {n : ℕ} (hn : 4 ≤ n) :
    embBot4 n hn AppendixD4.s23 = qSwap n (n - 2) (by omega) := by
  rw [← AppendixD4.emb123_s12, embBot4_emb123 hn, embBot3_s12 (by omega)]

private lemma q4_shift_emb012 (x : QCCirc 3) :
    AppendixD4.s01 * AppendixD4.s12 * AppendixD4.s23 * AppendixD4.emb012 x *
      (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s01) = AppendixD4.emb123 x := by
  have hs3 : AppendixD4.s01 * AppendixD4.s12 * AppendixD4.s23 =
      of (sigma 3) (hasType_sigma 3) := by
    have h1 : of (sigma 1) (hasType_sigma 1) = q2_swap := by
      unfold sigma q2_swap; rw [of_eq_iff]
      have hA : PROPEqv 2 (.par .swap .empty) .swap := .empty_right .swap
      have hB : PROPEqv 2 (.par .id1 .id1) (idN 2) :=
        .symm (.par_cong (.empty_left .id1) (.refl .id1))
      exact .prop (.trans (.seq_cong hB hA) (.id_right .swap))
    have h2 : of (sigma 2) (hasType_sigma 2) = AppendixD3.s01 * AppendixD3.s12 := by
      have hseq : of (sigma 2) (hasType_sigma 2) =
          of (.par .swap (idN 1)) (HasType.par (n1 := 2) (n2 := 1) .swap (hasType_idN 1)) *
          of (.par .id1 (sigma 1)) (HasType.par (n1 := 1) (n2 := 2) .id1 (hasType_sigma 1)) := by
        rw [← of_seq (HasType.par (n1 := 2) (n2 := 1) .swap (hasType_idN 1))
          (HasType.par (n1 := 1) (n2 := 2) .id1 (hasType_sigma 1))]
        rw [of_eq_iff]; exact .refl (hasType_sigma 2)
      rw [hseq]
      congr 1
      · unfold AppendixD3.s01; rw [sAdj_eq_place, placeHom_of, of_eq_iff]; unfold place
        exact .prop (.symm (.par_cong (.empty_left .swap) (.refl (hasType_idN 1))))
      · rw [AppendixD3.s12_eq_emb12, ← h1]; unfold AppendixD3.emb12; rw [placeHom_of, of_eq_iff]
        unfold place
        exact .prop (.symm (.trans (.empty_right (HasType.par (n1 := 1) (n2 := 2) (hasType_idN 1) (hasType_sigma 1)))
          (.par_cong (.empty_left .id1) (.refl (hasType_sigma 1)))))
    have h3 : of (sigma 3) (hasType_sigma 3) =
        AppendixD4.s01 * AppendixD4.emb123 (of (sigma 2) (hasType_sigma 2)) := by
      have hseq : of (sigma 3) (hasType_sigma 3) =
          of (.par .swap (idN 2)) (HasType.par (n1 := 2) (n2 := 2) .swap (hasType_idN 2)) *
          of (.par .id1 (sigma 2)) (HasType.par (n1 := 1) (n2 := 3) .id1 (hasType_sigma 2)) := by
        rw [← of_seq (HasType.par (n1 := 2) (n2 := 2) .swap (hasType_idN 2))
          (HasType.par (n1 := 1) (n2 := 3) .id1 (hasType_sigma 2))]
        rw [of_eq_iff]; exact .refl (hasType_sigma 3)
      rw [hseq]
      congr 1
      · unfold AppendixD4.s01; rw [sAdj_eq_place, placeHom_of, of_eq_iff]; unfold place
        exact .prop (.symm (.par_cong (.empty_left .swap) (.refl (hasType_idN 2))))
      · rw [AppendixD4.emb123_of (hasType_sigma 2)]
    rw [h3, h2, map_mul, AppendixD4.emb123_s01, AppendixD4.emb123_s12, mul_assoc]
  have hnat : of (sigma 3) (hasType_sigma 3) * AppendixD4.emb012 x =
      AppendixD4.emb123 x * of (sigma 3) (hasType_sigma 3) := by
    induction x using Quotient.inductionOn with
    | h c =>
      rcases c with ⟨c, hc⟩
      change of (sigma 3) (hasType_sigma 3) * AppendixD4.emb012 (of c hc) =
        AppendixD4.emb123 (of c hc) * of (sigma 3) (hasType_sigma 3)
      rw [AppendixD4.emb012_of hc, AppendixD4.emb123_of hc, ← of_seq, ← of_seq, of_eq_iff]
      exact .prop (.swap_nat hc)
  have hinv : (AppendixD4.s01 * AppendixD4.s12 * AppendixD4.s23) *
      (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s01) = 1 := by
    calc AppendixD4.s01 * AppendixD4.s12 * AppendixD4.s23 * (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s01)
        = AppendixD4.s01 * AppendixD4.s12 * (AppendixD4.s23 * AppendixD4.s23) * AppendixD4.s12 * AppendixD4.s01 := by
            simp only [mul_assoc]
      _ = AppendixD4.s01 * (AppendixD4.s12 * AppendixD4.s12) * AppendixD4.s01 := by
            rw [AppendixD4.s23_sq, mul_one]; simp only [mul_assoc]
      _ = AppendixD4.s01 * AppendixD4.s01 := by rw [AppendixD4.s12_sq, mul_one]
      _ = 1 := AppendixD4.s01_sq
  calc AppendixD4.s01 * AppendixD4.s12 * AppendixD4.s23 * AppendixD4.emb012 x *
        (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s01)
      = (of (sigma 3) (hasType_sigma 3) * AppendixD4.emb012 x) *
          (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s01) := by rw [← hs3]
    _ = AppendixD4.emb123 x * (of (sigma 3) (hasType_sigma 3) *
          (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s01)) := by rw [hnat, mul_assoc]
    _ = AppendixD4.emb123 x := by rw [← hs3, hinv, mul_one]

lemma embSkip3_embBot3 {n : ℕ} (hn : 4 ≤ n) (x : QCCirc 3) :
    embSkip3 n (by omega) (embBot3 (n - 1) (by omega) x) = embBot4 n hn (AppendixD4.emb023 x) := by
  rw [embSkip3_apply, embTop_embBot3 hn x]
  have h1 : placeHom n (n - 4) 3 (by omega) x = embBot4 n hn (AppendixD4.emb012 x) :=
    (embBot4_emb012 hn x).symm
  rw [h1, ← embBot4_s12 hn, ← embBot4_s23 hn]
  simp only [← map_mul]; congr 1
  have h0 : AppendixD4.s23 * AppendixD4.emb012 x * AppendixD4.s23 = AppendixD4.emb013 x := rfl
  have h2 : AppendixD4.s12 * AppendixD4.emb013 x * AppendixD4.s12 = AppendixD4.emb023 x := by
    unfold AppendixD4.emb023; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← q4_shift_emb012 x]
    calc AppendixD4.s12 * AppendixD4.emb013 x * AppendixD4.s12
        = (AppendixD4.s01 * AppendixD4.s01) * AppendixD4.s12 * (AppendixD4.s23 * AppendixD4.emb012 x * AppendixD4.s23) * AppendixD4.s12 * (AppendixD4.s01 * AppendixD4.s01) := by
            rw [AppendixD4.s01_sq, one_mul, mul_one]; rfl
      _ = AppendixD4.s01 * (AppendixD4.s01 * AppendixD4.s12 * AppendixD4.s23 * AppendixD4.emb012 x *
            (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s01)) * AppendixD4.s01 := by simp only [mul_assoc]
  calc AppendixD4.s12 * AppendixD4.s23 * AppendixD4.emb012 x * (AppendixD4.s23 * AppendixD4.s12)
      = AppendixD4.s12 * (AppendixD4.s23 * AppendixD4.emb012 x * AppendixD4.s23) * AppendixD4.s12 := by
          simp only [mul_assoc]
    _ = AppendixD4.emb023 x := by rw [h0, h2]

lemma embSkip4_embBot3 {n : ℕ} (hn : 4 ≤ n) (x : QCCirc 3) :
    embSkip4 n hn (embBot3 (n - 1) (by omega) x) = embBot3 n (by omega) x := by
  rw [embSkip4_apply, embTop_embBot3 hn x]
  have h1 : placeHom n (n - 4) 3 (by omega) x = embBot4 n hn (AppendixD4.emb012 x) :=
    (embBot4_emb012 hn x).symm
  rw [h1, ← embBot4_s01 hn, ← embBot4_s12 hn, ← embBot4_s23 hn, ← embBot4_emb123 hn x]
  simp only [← map_mul]; congr 1
  exact q4_shift_emb012 x

/-- Double-skipping symmetry: skipping wire `n - 3` after skipping `n - 4` equals skipping `n - 4`
after skipping `n - 3` (the circuit is idle on BOTH `n - 4` and `n - 3`!). -/
lemma embSkip3_embSkip3_eq_embSkip4_embSkip3 {n : ℕ} (hn : 5 ≤ n) (x : QCCirc (n - 2)) :
    embSkip3 n (by omega) (embSkip3 (n - 1) (by omega) (QCCirc.cast (by omega) x)) =
      embSkip4 n (by omega) (embSkip3 (n - 1) (by omega) (QCCirc.cast (by omega) x)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp only [QCCirc.cast_rfl]
  set s1 := qSwap (k + 5) (k + 1) (by omega)
  set s2 := qSwap (k + 5) (k + 2) (by omega)
  set s3 := qSwap (k + 5) (k + 3) (by omega)
  set y := embTop (k + 5) (by omega) (embTop (k + 4) (by omega) x)
  have hy_s3 : s3 * y = y * s3 := by
    have hy' : y = placeHom (k + 5) 0 (k + 3) (by omega) x := by
      have h := embTop_embTop (n := k + 5) (by omega) x
      rw [QCCirc.cast_rfl] at h; exact h
    rw [hy']; dsimp only [s3]; unfold qSwap; rw [sAdj_eq_place]
    exact (placeHom_disjoint_comm (n := k + 5) (k1 := 0) (m1 := k + 3) (k2 := k + 3) (m2 := 2)
      (by omega) (by omega) x q2_swap).symm
  have hs1_top : embTop (k + 5) (by omega) (qSwap (k + 4) (k + 1) (by omega)) = s1 :=
    embTop_qSwap (n := k + 5) (i := k + 1) (by omega) (by omega)
  have hs2_top : embTop (k + 5) (by omega) (qSwap (k + 4) (k + 2) (by omega)) = s2 :=
    embTop_qSwap (n := k + 5) (i := k + 2) (by omega) (by omega)
  have hinner : embTop (k + 5) (by omega) (embSkip3 (k + 4) (by omega) x) =
      s1 * s2 * y * (s2 * s1) := by
    rw [embSkip3_apply (n := k + 4) (by omega) x]
    change embTop (k + 5) (by omega) (qSwap (k + 4) (k + 1) (by omega) *
      qSwap (k + 4) (k + 2) (by omega) * embTop (k + 4) (by omega) x *
      (qSwap (k + 4) (k + 2) (by omega) * qSwap (k + 4) (k + 1) (by omega))) = _
    simp only [map_mul, hs1_top, hs2_top]; rfl
  have hL : embSkip3 (k + 5) (by omega) (embSkip3 (k + 4) (by omega) x) =
      s2 * s3 * (s1 * s2 * y * (s2 * s1)) * (s3 * s2) := by
    rw [embSkip3_apply, hinner]; rfl
  have hR : embSkip4 (k + 5) (by omega) (embSkip3 (k + 4) (by omega) x) =
      s1 * s2 * s3 * (s1 * s2 * y * (s2 * s1)) * (s3 * s2 * s1) := by
    rw [embSkip4_apply, hinner]; rfl
  change embSkip3 (k + 5) (by omega) (embSkip3 (k + 4) (by omega) x) =
    embSkip4 (k + 5) (by omega) (embSkip3 (k + 4) (by omega) x)
  rw [hL, hR]
  have hs13 : s1 * s3 = s3 * s1 := sAdj_comm (n := k + 5) (i := k + 1) (j := k + 3) (by omega) (by omega)
  have hbr12 : s1 * s2 * s1 = s2 * s1 * s2 := sAdj_braid (n := k + 5) (i := k + 1) (by omega)
  have hbr23 : s2 * s3 * s2 = s3 * s2 * s3 := sAdj_braid (n := k + 5) (i := k + 2) (by omega)
  have hword : s1 * s2 * s3 * s1 * s2 = s2 * s3 * s1 * s2 * s3 := by
    calc s1 * s2 * s3 * s1 * s2
        = s1 * s2 * (s3 * s1) * s2 := by simp only [mul_assoc]
      _ = (s1 * s2 * s1) * s3 * s2 := by rw [← hs13]; simp only [mul_assoc]
      _ = s2 * s1 * (s2 * s3 * s2) := by rw [hbr12]; simp only [mul_assoc]
      _ = s2 * (s1 * s3) * s2 * s3 := by rw [hbr23]; simp only [mul_assoc]
      _ = s2 * s3 * s1 * s2 * s3 := by rw [hs13]; simp only [mul_assoc]
  have hword_rev : s2 * s1 * s3 * s2 * s1 = s3 * s2 * s1 * s3 * s2 := by
    calc s2 * s1 * s3 * s2 * s1
        = s2 * (s1 * s3) * s2 * s1 := by simp only [mul_assoc]
      _ = s2 * s3 * (s1 * s2 * s1) := by rw [hs13]; simp only [mul_assoc]
      _ = (s2 * s3 * s2) * s1 * s2 := by rw [hbr12]; simp only [mul_assoc]
      _ = s3 * s2 * (s3 * s1) * s2 := by rw [hbr23]; simp only [mul_assoc]
      _ = s3 * s2 * s1 * s3 * s2 := by rw [← hs13]; simp only [mul_assoc]
  have hy_conj : s3 * y * s3 = y := by rw [hy_s3, mul_assoc, qSwap_sq, mul_one]
  calc s2 * s3 * (s1 * s2 * y * (s2 * s1)) * (s3 * s2)
      = (s2 * s3 * s1 * s2) * (s3 * y * s3) * (s2 * s1 * s3 * s2) := by rw [hy_conj]; simp only [mul_assoc]
    _ = (s2 * s3 * s1 * s2 * s3) * y * (s3 * s2 * s1 * s3 * s2) := by simp only [mul_assoc]
    _ = (s1 * s2 * s3 * s1 * s2) * y * (s2 * s1 * s3 * s2 * s1) := by rw [← hword, ← hword_rev]
    _ = s1 * s2 * s3 * (s1 * s2 * y * (s2 * s1)) * (s3 * s2 * s1) := by simp only [mul_assoc]

lemma s_n4_comm_embSkip3_embSkip3 {n : ℕ} (hn : 5 ≤ n) (x : QCCirc (n - 2)) :
    let g := embSkip3 n (by omega) (embSkip3 (n - 1) (by omega) (QCCirc.cast (by omega) x))
    qSwap n (n - 4) (by omega) * g * qSwap n (n - 4) (by omega) = g := by
  dsimp only
  have h := embSkip3_embSkip3_eq_embSkip4_embSkip3 hn x
  have hL : qSwap n (n - 4) (by omega) * embSkip3 n (by omega) (embSkip3 (n - 1) (by omega) (QCCirc.cast (by omega) x)) *
      qSwap n (n - 4) (by omega) = embSkip4 n (by omega) (embSkip3 (n - 1) (by omega) (QCCirc.cast (by omega) x)) := by
    rw [embSkip3_apply, embSkip4_apply]; simp only [mul_assoc]
  rw [hL, ← h]

/-- Helper: `embTop (qMcZ (n - 1))` commutes with `qCZ n (n - 3)` and `CZ(n-4, n-1)` for `n ≥ 5`. -/
private lemma m2_comm_CZ_n4_n1 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    let m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
    let cz03 := embBot4 n (by omega) (AppendixD4.e03 q2_CZ)
    m2 * cz03 = cz03 * m2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  dsimp only
  set m2 := embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega))
  set s1 := qSwap (k + 5) (k + 1) (by omega)
  set s3 := qSwap (k + 5) (k + 3) (by omega)
  set cz12 := qCZ (k + 5) (k + 2) (by omega)
  have hm2_cz12 : m2 * cz12 = cz12 * m2 := by
    have hcz : embTop (k + 5) (by omega) (qCZ (k + 4) (k + 2) (by omega)) = cz12 :=
      embTop_qCZ (n := k + 5) (i := k + 2) (by omega) (by omega)
    rw [← hcz]; simp only [m2, ← map_mul]; congr 1
    have hmcZ4 : (qMcZ (k + 4) (by omega)).evalMat =
        blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then matMcZAnc 1 else 1) :=
      evalMat_qMcZ_blockN (k + 2) 1
    have hcz4 : (qCZ (k + 4) (k + 2) (by omega)).evalMat = blockN (k + 2) 2 (fun _ => QMat.matCZ) := by
      have h : qCZ (k + 4) (k + 2) (by omega) = embBot2 (k + 2 + 2) (by omega) q2_CZ := rfl
      rw [h, evalMat_embBot2_blockN (k + 2) q2_CZ]; rfl
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
      (by rw [evalMat_mul, hmcZ4, hcz4, blockN_mul])
      (by rw [evalMat_mul, hcz4, hmcZ4, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rep_matMcZAnc1.mul rep_matCZ) (rep_matCZ.mul rep_matMcZAnc1) (by decide)
    · simp [hq]
  have hm2_s1 : s1 * m2 * s1 = m2 := by
    have hs1 : embTop (k + 5) (by omega) (qSwap (k + 4) (k + 1) (by omega)) = s1 :=
      embTop_qSwap (n := k + 5) (i := k + 1) (by omega) (by omega)
    rw [← hs1]; simp only [m2, ← map_mul]; congr 1
    have hmcZ4 : (qMcZ (k + 4) (by omega)).evalMat =
        blockN (k + 1) 3 (fun q => if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 2 else 1) :=
      evalMat_qMcZ_blockN (k + 1) 2
    have hs4 : (qSwap (k + 4) (k + 1) (by omega)).evalMat =
        blockN (k + 1) 3 (fun _ => AppendixD3.s01.evalMat) := by
      have h : qSwap (k + 4) (k + 1) (by omega) = embBot3 (k + 1 + 3) (by omega) AppendixD3.s01 :=
        (embBot3_s01 (n := k + 4) (by omega)).symm
      rw [h, evalMat_embBot3_blockN (k + 1) AppendixD3.s01]
    apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
      (by rw [evalMat_mul, evalMat_mul, hs4, hmcZ4, blockN_mul, blockN_mul])
      hmcZ4
    intro q; by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]
      have rs01 := AppendixD4.rep_q3_emb01 rep_q2_swap
      exact FunRepresents.eq_of_funBeq ((rs01.mul rep_matMcZAnc2).mul rs01) rep_matMcZAnc2 (by decide)
    · simp only [hq, ↓reduceIte, mul_one]
      have rs01 := AppendixD4.rep_q3_emb01 rep_q2_swap
      exact FunRepresents.eq_of_funBeq (rs01.mul rs01) (FunRepresents.one (2 ^ 3)) (by decide)
  have hm2_s3 : s3 * m2 * s3 = m2 := eq274 (k + 5) (by omega) hIH
  have hcz03_eq : embBot4 (k + 5) (by omega) (AppendixD4.e03 q2_CZ) = s1 * (s3 * cz12 * s3) * s1 := by
    have hcz12' : embBot4 (k + 5) (by omega) (AppendixD4.e12 q2_CZ) = cz12 := by
      rw [← AppendixD4.emb123_emb01_eq_e12, embBot4_emb123 (n := k + 5) (by omega)]
      exact embBot3_CZ01 (n := k + 5) (by omega)
    have hs1' : embBot4 (k + 5) (by omega) AppendixD4.s01 = s1 := embBot4_s01 (n := k + 5) (by omega)
    have hs3' : embBot4 (k + 5) (by omega) AppendixD4.s23 = s3 := embBot4_s23 (n := k + 5) (by omega)
    rw [← hcz12', ← hs1', ← hs3']
    simp only [← map_mul]; congr 1
    have h1 : AppendixD4.s23 * AppendixD4.e12 q2_CZ * AppendixD4.s23 = AppendixD4.e13 q2_CZ := by
      rw [← AppendixD4.emb123_emb01_eq_e12, ← AppendixD4.emb123_s12]
      simp only [← map_mul]; rfl
    rw [h1, AppendixD4.s01_conj_e13]
  rw [hcz03_eq]
  have hm2_13 : m2 * (s3 * cz12 * s3) = (s3 * cz12 * s3) * m2 := by
    have hs3 : s3 * s3 = 1 := qSwap_sq (by omega)
    calc m2 * (s3 * cz12 * s3) = (s3 * m2 * s3) * (s3 * cz12 * s3) := by rw [hm2_s3]
      _ = s3 * m2 * (s3 * s3) * cz12 * s3 := by simp only [mul_assoc]
      _ = s3 * (m2 * cz12) * s3 := by rw [hs3, mul_one]; simp only [mul_assoc]
      _ = s3 * (cz12 * m2) * s3 := by rw [hm2_cz12]
      _ = s3 * cz12 * (s3 * s3) * m2 * s3 := by rw [hs3, mul_one]; simp only [mul_assoc]
      _ = (s3 * cz12 * s3) * (s3 * m2 * s3) := by simp only [mul_assoc]
      _ = (s3 * cz12 * s3) * m2 := by rw [hm2_s3]
  have hs1 : s1 * s1 = 1 := qSwap_sq (by omega)
  calc m2 * (s1 * (s3 * cz12 * s3) * s1) = (s1 * m2 * s1) * (s1 * (s3 * cz12 * s3) * s1) := by rw [hm2_s1]
    _ = s1 * m2 * (s1 * s1) * (s3 * cz12 * s3) * s1 := by simp only [mul_assoc]
    _ = s1 * (m2 * (s3 * cz12 * s3)) * s1 := by rw [hs1, mul_one]; simp only [mul_assoc]
    _ = s1 * ((s3 * cz12 * s3) * m2) * s1 := by rw [hm2_13]
    _ = s1 * (s3 * cz12 * s3) * (s1 * s1) * m2 * s1 := by rw [hs1, mul_one]; simp only [mul_assoc]
    _ = (s1 * (s3 * cz12 * s3) * s1) * (s1 * m2 * s1) := by simp only [mul_assoc]
    _ = (s1 * (s3 * cz12 * s3) * s1) * m2 := by rw [hm2_s1]

/-- **Equation `(293)_n`** (`n ≥ 5`): `embBot4 n q4_Wzx` commutes with `qMcZ n`. -/
theorem eq293 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    embBot4 n (by omega) q4_Wzx * qMcZ n (by omega) =
      qMcZ n (by omega) * embBot4 n (by omega) q4_Wzx := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h4 : CompleteAt 4 := hIH 4 (by omega)
  set W := embBot4 (k + 5) (by omega) q4_Wzx
  set g1 := embBot3 (k + 5) (by omega) AppendixD3.ZX012
  set g3 := embBot3 (k + 5) (by omega) AppendixD3.XZ012
  set sw02 := embBot3 (k + 5) (by omega) AppendixD3.s02
  set m2 := embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega))
  set g2 := sw02 * m2 * sw02
  have hW_g1 : W * g1 = g1 * W := by
    rw [show g1 = embBot4 (k + 5) (by omega) q4_g1 from (embBot4_emb123 (n := k + 5) (by omega) _).symm]
    simp only [W, ← map_mul]; congr 1; exact q4_Wzx_comm_g1 h4
  have hW_g3 : W * g3 = g3 * W := by
    rw [show g3 = embBot4 (k + 5) (by omega) q4_g3 from (embBot4_emb123 (n := k + 5) (by omega) _).symm]
    simp only [W, ← map_mul]; congr 1; exact q4_Wzx_comm_g3 h4
  have hsw_sq : sw02 * sw02 = 1 := by simp only [sw02, ← map_mul, AppendixD3.s02_sq, map_one]
  have hsw_eq : sw02 = embBot4 (k + 5) (by omega) (AppendixD4.emb123 AppendixD3.s02) :=
    (embBot4_emb123 (n := k + 5) (by omega) AppendixD3.s02).symm
  have hCHw_g2 : embBot4 (k + 5) (by omega) q4_CHw12 * g2 = g2 * embBot4 (k + 5) (by omega) q4_CHw12 := by
    set Xlast := qX (k + 5) (k + 4) (by omega)
    set CHr := qSwap (k + 5) (k + 3) (by omega) * qCH (k + 5) (k + 3) (by omega) * qSwap (k + 5) (k + 3) (by omega)
    have hconj : sw02 * embBot4 (k + 5) (by omega) q4_CHw12 * sw02 = Xlast * CHr * Xlast := by
      have hXl : Xlast = embBot4 (k + 5) (by omega) (AppendixD4.e23 q2_X1) := by
        rw [embBot4_e23 (n := k + 5) (by omega)]; unfold Xlast qX embBot2 q2_X1
        rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
        have h3' : k + 5 - 2 = k + 3 := by omega
        have h1 : k + 5 - (k + 4) - 1 = 0 := by omega
        have h2' : k + 5 - (k + 3) - 2 = 0 := by omega
        rw [h3', h1, h2']
        have he : HasType (idN (k + 3)) (k + 3) := hasType_idN (k + 3)
        have hB : PROPEqv ((k + 3 + 1) + 1) (.par (.par (idN (k + 4)) X) .empty) (.par (idN (k + 4)) X) :=
          .empty_right (n := (k + 3 + 1) + 1) (.par (hasType_idN (k + 4)) hasType_X)
        have hD : PROPEqv ((k + 3 + 1) + 1) (.par (.par (idN (k + 3)) .id1) X)
            (.par (idN (k + 3)) (.par .id1 X)) :=
          .par_assoc (n1 := k + 3) (n2 := 1) (n3 := 1) he .id1 hasType_X
        have hE : PROPEqv ((k + 3) + (1 + 1)) (.par (idN (k + 3)) (.par .id1 X))
            (.par (.par (idN (k + 3)) (.par .id1 X)) .empty) :=
          .symm (.empty_right (n := (k + 3) + (1 + 1)) (.par he (.par .id1 hasType_X)))
        exact .prop (.trans hB (.trans hD hE))
      have hCHr' : CHr = embBot4 (k + 5) (by omega) (AppendixD4.s23 * AppendixD4.e23 q2_CH * AppendixD4.s23) := by
        simp only [map_mul, embBot4_s23 (n := k + 5) (by omega), embBot4_e23 (n := k + 5) (by omega)]; rfl
      rw [hsw_eq, hXl, hCHr']; simp only [← map_mul]; congr 1
      have h4_eq : AppendixD4.emb123 AppendixD3.s02 * q4_CHw12 * AppendixD4.emb123 AppendixD3.s02 =
          AppendixD4.e23 q2_X1 * (AppendixD4.s23 * AppendixD4.e23 q2_CH * AppendixD4.s23) * AppendixD4.e23 q2_X1 := by
        have hX1 : q4_X1 = AppendixD4.emb123 AppendixD3.X0 :=
          eq4_of_rep h4 (rep_q4_e01 rep_q2_X1) (rep_q4_emb123 (AppendixD4.rep_q3_emb01 rep_q2_X0)) (by decide)
        have hL' : q4_CHw12 = AppendixD4.emb123 (AppendixD3.X0 * AppendixD3.CH01 * AppendixD3.X0) := by
          unfold q4_CHw12; rw [hX1, ← AppendixD4.emb123_emb01_eq_e12]; simp only [map_mul]
        have hR' : AppendixD4.e23 q2_X1 * (AppendixD4.s23 * AppendixD4.e23 q2_CH * AppendixD4.s23) * AppendixD4.e23 q2_X1 =
            AppendixD4.emb123 (AppendixD3.X2 * (AppendixD3.s12 * AppendixD3.CH12 * AppendixD3.s12) * AppendixD3.X2) := by
          simp only [map_mul, AppendixD4.emb123_s12]; rfl
        rw [hL', hR']; simp only [← map_mul]; congr 1
        let f2_L : FunMat := fun i j =>
          if i < 2 && j < 2 then matHF i j else if i == j && 2 ≤ i then Dyadic2.one else Dyadic2.zero
        let f2_R : FunMat := fun i j =>
          if i % 2 == 0 && j % 2 == 0 then matHF (i / 2) (j / 2)
          else if i == j && i % 2 == 1 then Dyadic2.one else Dyadic2.zero
        have r2_L : FunRepresents f2_L (q2_X0 * q2_CH * q2_X0).evalMat :=
          FunRepresents.of_funBeq (rep_q2_mul (rep_q2_mul rep_q2_X0 rep_q2_CH) rep_q2_X0) (by decide)
        have r2_mid : FunRepresents (fun i j =>
            if i % 2 == 1 && j % 2 == 1 then matHF (i / 2) (j / 2)
            else if i == j && i % 2 == 0 then Dyadic2.one else Dyadic2.zero)
            (q2_swap * q2_CH * q2_swap).evalMat :=
          FunRepresents.of_funBeq (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_CH) rep_q2_swap) (by decide)
        have r2_R : FunRepresents f2_R (q2_X1 * (q2_swap * q2_CH * q2_swap) * q2_X1).evalMat :=
          FunRepresents.of_funBeq (rep_q2_mul (rep_q2_mul rep_q2_X1 r2_mid) rep_q2_X1) (by decide)
        have rR_flat : FunRepresents (kronF 4 idF f2_R)
            (AppendixD3.X2 * (AppendixD3.s12 * AppendixD3.CH12 * AppendixD3.s12) * AppendixD3.X2).evalMat := by
          have : AppendixD3.X2 * (AppendixD3.s12 * AppendixD3.CH12 * AppendixD3.s12) * AppendixD3.X2 =
              AppendixD3.emb12 (q2_X1 * (q2_swap * q2_CH * q2_swap) * q2_X1) := by
            simp only [map_mul, AppendixD3.s12_eq_emb12]
          rw [this]; exact AppendixD4.rep_q3_emb12 r2_R
        have rL_flat : FunRepresents (kronF 2 f2_L idF)
            (AppendixD3.X0 * AppendixD3.CH01 * AppendixD3.X0).evalMat := by
          have : AppendixD3.X0 * AppendixD3.CH01 * AppendixD3.X0 =
              AppendixD3.emb01 (q2_X0 * q2_CH * q2_X0) := by simp only [map_mul]
          rw [this]; exact AppendixD4.rep_q3_emb01 r2_L
        have hcomm : AppendixD3.s02 * (AppendixD3.X0 * AppendixD3.CH01 * AppendixD3.X0) =
            (AppendixD3.X2 * (AppendixD3.s12 * AppendixD3.CH12 * AppendixD3.s12) * AppendixD3.X2) * AppendixD3.s02 :=
          AppendixD4.eq3_of_rep (hIH 3 (by omega))
            (AppendixD4.rep_q3_mul rep_q3_s02 rL_flat)
            (AppendixD4.rep_q3_mul rR_flat rep_q3_s02) (by decide)
        have hL_eq : AppendixD3.emb01 (q2_X0 * q2_CH * q2_X0) =
            AppendixD3.X0 * AppendixD3.CH01 * AppendixD3.X0 := by simp only [map_mul]
        rw [hL_eq, hcomm, mul_assoc, AppendixD3.s02_sq, mul_one]
      exact h4_eq
    have hXl_m2 : Xlast * m2 = m2 * Xlast := (embTop_comm_last (by omega) _ _).symm
    have hCHr_m2 : CHr * m2 = m2 * CHr := eq280_rev (k + 5) (by omega) hIH
    have hm2_conj : (Xlast * CHr * Xlast) * m2 = m2 * (Xlast * CHr * Xlast) :=
      (Commute.mul_left (Commute.mul_left hXl_m2 hCHr_m2) hXl_m2)
    have hm2_sw : (sw02 * embBot4 (k + 5) (by omega) q4_CHw12 * sw02) * m2 =
        m2 * (sw02 * embBot4 (k + 5) (by omega) q4_CHw12 * sw02) := by
      rw [hconj]; exact hm2_conj
    calc embBot4 (k + 5) (by omega) q4_CHw12 * g2
        = sw02 * ((sw02 * embBot4 (k + 5) (by omega) q4_CHw12 * sw02) * m2) * sw02 := by
            calc embBot4 (k + 5) (by omega) q4_CHw12 * (sw02 * m2 * sw02)
                = (sw02 * sw02) * embBot4 (k + 5) (by omega) q4_CHw12 * sw02 * m2 * sw02 := by
                    rw [hsw_sq, one_mul]; simp only [mul_assoc]
              _ = _ := by simp only [mul_assoc]
      _ = sw02 * (m2 * (sw02 * embBot4 (k + 5) (by omega) q4_CHw12 * sw02)) * sw02 := by rw [hm2_sw]
      _ = sw02 * m2 * sw02 * embBot4 (k + 5) (by omega) q4_CHw12 * (sw02 * sw02) := by simp only [mul_assoc]
      _ = g2 * embBot4 (k + 5) (by omega) q4_CHw12 := by rw [hsw_sq, mul_one]
  have hCCZ_g2 : embBot4 (k + 5) (by omega) q4_CCZ023 * g2 = g2 * embBot4 (k + 5) (by omega) q4_CCZ023 := by
    have hsw_ccz : sw02 * embBot4 (k + 5) (by omega) q4_CCZ023 * sw02 = embBot4 (k + 5) (by omega) AppendixD4.mcZ3 := by
      rw [hsw_eq]; simp only [← map_mul]; congr 1
      have hs02_4 : AppendixD4.emb123 AppendixD3.s02 = AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s23 := by
        rw [AppendixD3.s02_eq_120, map_mul, map_mul, AppendixD4.emb123_s12, AppendixD4.emb123_s01]
      rw [hs02_4]; unfold q4_CCZ023
      calc AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s23 *
            (AppendixD4.s12 * (AppendixD4.s23 * AppendixD4.mcZ3 * AppendixD4.s23) * AppendixD4.s12) *
            (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s23)
          = (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s23) * AppendixD4.s12 * AppendixD4.s23 * AppendixD4.mcZ3 *
            AppendixD4.s23 * AppendixD4.s12 * (AppendixD4.s23 * AppendixD4.s12 * AppendixD4.s23) := by simp only [mul_assoc]
        _ = (AppendixD4.s12 * AppendixD4.s23 * AppendixD4.s12) * AppendixD4.s12 * AppendixD4.s23 * AppendixD4.mcZ3 *
            AppendixD4.s23 * AppendixD4.s12 * (AppendixD4.s12 * AppendixD4.s23 * AppendixD4.s12) := by
            rw [← AppendixD4.s12_braid_s23]
        _ = AppendixD4.s12 * AppendixD4.s23 * (AppendixD4.s12 * AppendixD4.s12) * AppendixD4.s23 * AppendixD4.mcZ3 *
            AppendixD4.s23 * (AppendixD4.s12 * AppendixD4.s12) * AppendixD4.s23 * AppendixD4.s12 := by simp only [mul_assoc]
        _ = AppendixD4.s12 * (AppendixD4.s23 * AppendixD4.s23) * AppendixD4.mcZ3 *
            (AppendixD4.s23 * AppendixD4.s23) * AppendixD4.s12 := by
            rw [AppendixD4.s12_sq]; simp only [mul_one, mul_assoc]
        _ = AppendixD4.s12 * AppendixD4.mcZ3 * AppendixD4.s12 := by
            rw [AppendixD4.s23_sq]; simp only [mul_one, mul_assoc]
        _ = AppendixD4.mcZ3 := AppendixD4.eq157
    have hmcZ3_m2 : embBot4 (k + 5) (by omega) AppendixD4.mcZ3 * m2 = m2 * embBot4 (k + 5) (by omega) AppendixD4.mcZ3 := by
      rw [AppendixD4.mcZ3_eq_def, map_mul, map_mul, map_mul]
      have hCZ03_m2 : embBot4 (k + 5) (by omega) AppendixD4.CZ03 * m2 = m2 * embBot4 (k + 5) (by omega) AppendixD4.CZ03 :=
        (m2_comm_CZ_n4_n1 (k + 5) (by omega) hIH).symm
      have hCH12_m2 : qCH (k + 5) (k + 3) (by omega) * m2 = m2 * qCH (k + 5) (k + 3) (by omega) :=
        eq280 (k + 5) (by omega) hIH
      have hCZ02_m2 : embBot3 (k + 5) (by omega) AppendixD3.CZ02 * m2 = m2 * embBot3 (k + 5) (by omega) AppendixD3.CZ02 := by
        have hcz : embBot3 (k + 5) (by omega) AppendixD3.CZ02 =
            qSwap (k + 5) (k + 3) (by omega) * qCZ (k + 5) (k + 2) (by omega) * qSwap (k + 5) (k + 3) (by omega) := by
          have hs' : embBot3 (k + 5) (by omega) AppendixD3.s12 = qSwap (k + 5) (k + 3) (by omega) :=
            embBot3_s12 (n := k + 5) (by omega)
          have hcz' : embBot3 (k + 5) (by omega) AppendixD3.CZ01 = qCZ (k + 5) (k + 2) (by omega) :=
            embBot3_CZ01 (n := k + 5) (by omega)
          rw [← hs', ← hcz']; simp only [← map_mul]; rfl
        have hm2_cz01 : qCZ (k + 5) (k + 2) (by omega) * m2 = m2 * qCZ (k + 5) (k + 2) (by omega) := by
          have h1 : embTop (k + 5) (by omega) (qCZ (k + 4) (k + 2) (by omega)) = qCZ (k + 5) (k + 2) (by omega) :=
            embTop_qCZ (n := k + 5) (i := k + 2) (by omega) (by omega)
          rw [← h1]; simp only [m2, ← map_mul]; congr 1
          have hmcZ4 : (qMcZ (k + 4) (by omega)).evalMat =
              blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then matMcZAnc 1 else 1) :=
            evalMat_qMcZ_blockN (k + 2) 1
          have hcz4 : (qCZ (k + 4) (k + 2) (by omega)).evalMat = blockN (k + 2) 2 (fun _ => QMat.matCZ) := by
            have h : qCZ (k + 4) (k + 2) (by omega) = embBot2 (k + 2 + 2) (by omega) q2_CZ := rfl
            rw [h, evalMat_embBot2_blockN (k + 2) q2_CZ]; rfl
          apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
            (by rw [evalMat_mul, hcz4, hmcZ4, blockN_mul])
            (by rw [evalMat_mul, hmcZ4, hcz4, blockN_mul])
          intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
          · simp only [hq, ↓reduceIte]
            exact FunRepresents.eq_of_funBeq (rep_matCZ.mul rep_matMcZAnc1) (rep_matMcZAnc1.mul rep_matCZ) (by decide)
          · simp [hq]
        rw [hcz]
        set s := qSwap (k + 5) (k + 3) (by omega)
        have hs2 : s * s = 1 := qSwap_sq (by omega)
        have h274 : s * m2 * s = m2 := eq274 (k + 5) (by omega) hIH
        calc s * qCZ (k + 5) (k + 2) (by omega) * s * m2
            = s * qCZ (k + 5) (k + 2) (by omega) * s * (s * m2 * s) := by rw [h274]
          _ = s * qCZ (k + 5) (k + 2) (by omega) * (s * s) * m2 * s := by simp only [mul_assoc]
          _ = s * (qCZ (k + 5) (k + 2) (by omega) * m2) * s := by rw [hs2, mul_one]; simp only [mul_assoc]
          _ = s * (m2 * qCZ (k + 5) (k + 2) (by omega)) * s := by rw [hm2_cz01]
          _ = s * m2 * (s * s) * qCZ (k + 5) (k + 2) (by omega) * s := by rw [hs2, mul_one]; simp only [mul_assoc]
          _ = (s * m2 * s) * (s * qCZ (k + 5) (k + 2) (by omega) * s) := by simp only [mul_assoc]
          _ = m2 * (s * qCZ (k + 5) (k + 2) (by omega) * s) := by rw [h274]
      have hXZ_m2 : embBot4 (k + 5) (by omega) AppendixD4.XZ123 * m2 = m2 * embBot4 (k + 5) (by omega) AppendixD4.XZ123 := by
        have h1 : embBot4 (k + 5) (by omega) AppendixD4.XZ123 =
            qCH (k + 5) (k + 3) (by omega) * embBot3 (k + 5) (by omega) AppendixD3.CZ02 *
            qCH (k + 5) (k + 3) (by omega) * embBot3 (k + 5) (by omega) AppendixD3.CZ02 := by
          rw [AppendixD4.XZ123, embBot4_emb123 (n := k + 5) (by omega), AppendixD3.XZ012_eq]
          simp only [map_mul, embBot3_CH12 (n := k + 5) (by omega)]; rfl
        rw [h1]
        exact (((Commute.mul_left hCH12_m2 hCZ02_m2).mul_left hCH12_m2).mul_left hCZ02_m2)
      have hZX_m2 : embBot4 (k + 5) (by omega) AppendixD4.ZX123 * m2 = m2 * embBot4 (k + 5) (by omega) AppendixD4.ZX123 := by
        have h1 : embBot4 (k + 5) (by omega) AppendixD4.ZX123 =
            embBot3 (k + 5) (by omega) AppendixD3.CZ02 * qCH (k + 5) (k + 3) (by omega) *
            embBot3 (k + 5) (by omega) AppendixD3.CZ02 * qCH (k + 5) (k + 3) (by omega) := by
          rw [AppendixD4.ZX123, embBot4_emb123 (n := k + 5) (by omega), AppendixD3.ZX012_eq]
          simp only [map_mul, embBot3_CH12 (n := k + 5) (by omega)]; rfl
        rw [h1]
        exact (((Commute.mul_left hCZ02_m2 hCH12_m2).mul_left hCZ02_m2).mul_left hCH12_m2)
      exact (((Commute.mul_left hCZ03_m2 hXZ_m2).mul_left hCZ03_m2).mul_left hZX_m2)
    have hm2_sw : (sw02 * embBot4 (k + 5) (by omega) q4_CCZ023 * sw02) * m2 =
        m2 * (sw02 * embBot4 (k + 5) (by omega) q4_CCZ023 * sw02) := by
      rw [hsw_ccz]; exact hmcZ3_m2
    calc embBot4 (k + 5) (by omega) q4_CCZ023 * g2
        = sw02 * ((sw02 * embBot4 (k + 5) (by omega) q4_CCZ023 * sw02) * m2) * sw02 := by
            calc embBot4 (k + 5) (by omega) q4_CCZ023 * (sw02 * m2 * sw02)
                = (sw02 * sw02) * embBot4 (k + 5) (by omega) q4_CCZ023 * sw02 * m2 * sw02 := by
                    rw [hsw_sq, one_mul]; simp only [mul_assoc]
              _ = _ := by simp only [mul_assoc]
      _ = sw02 * (m2 * (sw02 * embBot4 (k + 5) (by omega) q4_CCZ023 * sw02)) * sw02 := by rw [hm2_sw]
      _ = sw02 * m2 * sw02 * embBot4 (k + 5) (by omega) q4_CCZ023 * (sw02 * sw02) := by simp only [mul_assoc]
      _ = g2 * embBot4 (k + 5) (by omega) q4_CCZ023 := by rw [hsw_sq, mul_one]
  have hW_g2 : W * g2 = g2 * W := by
    have hW_def : W = embBot4 (k + 5) (by omega) q4_CCZ023 * embBot4 (k + 5) (by omega) q4_CHw12 *
        embBot4 (k + 5) (by omega) q4_CCZ023 * embBot4 (k + 5) (by omega) q4_CHw12 := by
      dsimp only [W]; unfold q4_Wzx; simp only [map_mul]
    rw [hW_def]
    exact (((Commute.mul_left hCCZ_g2 hCHw_g2).mul_left hCCZ_g2).mul_left hCHw_g2)
  rw [qMcZ_unfold (k + 5) (by omega)]
  exact (((Commute.mul_right hW_g2 hW_g3).mul_right hW_g2).mul_right hW_g1)

/-- **Equation `(294)_n`** (`n ≥ 5`): double unfolding of `qMcZ n` using `g2p` (idle on BOTH `n-4` and `n-3`)! -/
theorem eq294 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    let g1 := embBot3 n (by omega) AppendixD3.ZX012
    let g3 := embBot3 n (by omega) AppendixD3.XZ012
    let g1p := embBot4 n (by omega) q4_g1p
    let g3p := embBot4 n (by omega) q4_g3p
    let g2p := embSkip3 n (by omega) (embSkip3 (n - 1) (by omega) (qMcZ (n - 2) (by omega)))
    qMcZ n (by omega) = g3p * g2p * g1p * g3 * g3p * g2p * g1p * g1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  dsimp only
  set g1 := embBot3 (k + 5) (by omega) AppendixD3.ZX012
  set g3 := embBot3 (k + 5) (by omega) AppendixD3.XZ012
  set g1p := embBot4 (k + 5) (by omega) q4_g1p
  set g3p := embBot4 (k + 5) (by omega) q4_g3p
  set g2p_sm : QCCirc (k + 4) := embSkip3 (k + 4) (by omega) (qMcZ (k + 3) (by omega))
  set g2p := embSkip3 (k + 5) (by omega) g2p_sm
  set sw02 := embBot3 (k + 5) (by omega) AppendixD3.s02
  set m2 := embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega))
  set g2 := sw02 * m2 * sw02
  set s23 := qSwap (k + 5) (k + 2) (by omega)
  set s34 := qSwap (k + 5) (k + 3) (by omega)
  set g1p_sm : QCCirc (k + 4) :=
    qSwap (k + 4) (k + 2) (by omega) * embBot3 (k + 4) (by omega) AppendixD3.ZX012 * qSwap (k + 4) (k + 2) (by omega)
  set g3p_sm : QCCirc (k + 4) :=
    qSwap (k + 4) (k + 2) (by omega) * embBot3 (k + 4) (by omega) AppendixD3.XZ012 * qSwap (k + 4) (k + 2) (by omega)
  have hg1p_eq : g1p = embSkip3 (k + 5) (by omega) g1p_sm := by
    dsimp only [g1p, q4_g1p, g1p_sm]
    simp only [map_mul, embBot4_s23 (n := k + 5) (by omega)]
    have hsw : embSkip3 (k + 5) (by omega) (qSwap (k + 4) (k + 2) (by omega)) = qSwap (k + 5) (k + 3) (by omega) :=
      embSkip3_qSwap (n := k + 5) (by omega)
    have h3 : embSkip3 (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.ZX012) =
        embBot4 (k + 5) (by omega) (AppendixD4.emb023 AppendixD3.ZX012) :=
      embSkip3_embBot3 (n := k + 5) (by omega) AppendixD3.ZX012
    rw [hsw, h3]; rfl
  have hg3p_eq : g3p = embSkip3 (k + 5) (by omega) g3p_sm := by
    dsimp only [g3p, q4_g3p, g3p_sm]
    simp only [map_mul, embBot4_s23 (n := k + 5) (by omega)]
    have hsw : embSkip3 (k + 5) (by omega) (qSwap (k + 4) (k + 2) (by omega)) = qSwap (k + 5) (k + 3) (by omega) :=
      embSkip3_qSwap (n := k + 5) (by omega)
    have h3 : embSkip3 (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.XZ012) =
        embBot4 (k + 5) (by omega) (AppendixD4.emb023 AppendixD3.XZ012) :=
      embSkip3_embBot3 (n := k + 5) (by omega) AppendixD3.XZ012
    rw [hsw, h3]; rfl
  have hg2_eq : g2 = embSkip3 (k + 5) (by omega)
      (qSwap (k + 4) (k + 2) (by omega) * qMcZ (k + 4) (by omega) * qSwap (k + 4) (k + 2) (by omega)) := by
    have hs23_top : embTop (k + 5) (by omega) (qSwap (k + 4) (k + 2) (by omega)) = s23 :=
      embTop_qSwap (n := k + 5) (i := k + 2) (by omega) (by omega)
    rw [embSkip3_apply]; simp only [map_mul, hs23_top]
    have hsw : sw02 = s23 * s34 * s23 := by
      have hs01 : embBot3 (k + 5) (by omega) AppendixD3.s01 = s23 := embBot3_s01 (n := k + 5) (by omega)
      have hs12 : embBot3 (k + 5) (by omega) AppendixD3.s12 = s34 := embBot3_s12 (n := k + 5) (by omega)
      rw [show sw02 = embBot3 (k + 5) (by omega) (AppendixD3.s01 * AppendixD3.s12 * AppendixD3.s01) by
        dsimp only [sw02]; rw [← AppendixD3.s02_eq_012]]
      simp only [map_mul, hs01, hs12]
    change sw02 * m2 * sw02 = s23 * s34 * (s23 * m2 * s23) * (s34 * s23)
    rw [hsw]; simp only [mul_assoc]
  have hsw4 : (qSwap (k + 4) (k + 2) (by omega)).evalMat =
      blockN (k + 1) 3 (fun _ => AppendixD3.s12.evalMat) := by
    have h : qSwap (k + 4) (k + 2) (by omega) = embBot3 (k + 1 + 3) (by omega) AppendixD3.s12 :=
      (embBot3_s12 (n := k + 4) (by omega)).symm
    rw [h, evalMat_embBot3_blockN (k + 1) AppendixD3.s12]
  have hmcZ4 : (qMcZ (k + 4) (by omega)).evalMat =
      blockN (k + 1) 3 (fun q => if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 2 else 1) :=
    evalMat_qMcZ_blockN (k + 1) 2
  have hg2p_mat : g2p_sm.evalMat =
      blockN (k + 1) 3 (fun q => QMat.kron (1 : QMat 1)
        (if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 1 else 1)) := by
    have h := evalMat_embSkip3_blockN (m := k + 1) (evalMat_qMcZ_blockN (k + 1) 1)
    rw [QCCirc.cast_rfl] at h; exact h
  have hg1p_mat : g1p_sm.evalMat =
      blockN (k + 1) 3 (fun _ => AppendixD3.s12.evalMat * AppendixD3.ZX012.evalMat * AppendixD3.s12.evalMat) := by
    dsimp only [g1p_sm]
    rw [evalMat_mul, evalMat_mul, hsw4, evalMat_embBot3_blockN (k + 1) AppendixD3.ZX012, blockN_mul, blockN_mul]
  have hg3p_mat : g3p_sm.evalMat =
      blockN (k + 1) 3 (fun _ => AppendixD3.s12.evalMat * AppendixD3.XZ012.evalMat * AppendixD3.s12.evalMat) := by
    dsimp only [g3p_sm]
    rw [evalMat_mul, evalMat_mul, hsw4, evalMat_embBot3_blockN (k + 1) AppendixD3.XZ012, blockN_mul, blockN_mul]
  have rs12 := AppendixD4.rep_q3_emb12 rep_q2_swap
  have rg1p3 : FunRepresents (fun i j =>
      match i, j with
      | 5, 7 => Dyadic2.one | 7, 5 => Dyadic2.negOne
      | i, j => if i == j && i != 5 && i != 7 then Dyadic2.one else Dyadic2.zero)
      (AppendixD3.s12.evalMat * AppendixD3.ZX012.evalMat * AppendixD3.s12.evalMat) :=
    FunRepresents.of_funBeq ((rs12.mul AppendixD4.rep_q3_ZX).mul rs12) (by decide)
  have rg3p3 : FunRepresents (fun i j =>
      match i, j with
      | 5, 7 => Dyadic2.negOne | 7, 5 => Dyadic2.one
      | i, j => if i == j && i != 5 && i != 7 then Dyadic2.one else Dyadic2.zero)
      (AppendixD3.s12.evalMat * AppendixD3.XZ012.evalMat * AppendixD3.s12.evalMat) :=
    FunRepresents.of_funBeq ((rs12.mul AppendixD4.rep_q3_XZ).mul rs12) (by decide)
  have rg2_3 : FunRepresents (fun i j =>
      if i == j then (if i == 5 || i == 7 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero)
      (AppendixD3.s12.evalMat * matMcZAnc 2 * AppendixD3.s12.evalMat) :=
    FunRepresents.of_funBeq ((rs12.mul rep_matMcZAnc2).mul rs12) (by decide)
  have rg2p_3 : FunRepresents (kronF 4 idF f2_mcZAnc1)
      (QMat.kron (1 : QMat 1) (matMcZAnc 1)) :=
    FunRepresents.kron (FunRepresents.one (2 ^ 1)) rep_matMcZAnc1
  have hg2_L : g2 = g3p * g2p * g1p * g2p := by
    rw [hg2_eq, hg3p_eq, hg1p_eq]; dsimp only [g2p]; simp only [← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
      (by rw [evalMat_mul, evalMat_mul, hsw4, hmcZ4, blockN_mul, blockN_mul])
      (by rw [evalMat_mul, evalMat_mul, evalMat_mul, hg3p_mat, hg2p_mat, hg1p_mat, blockN_mul, blockN_mul, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]
      let rA : FunMat := fun i j =>
        match i, j with
        | 5, 7 => Dyadic2.one | 7, 5 => Dyadic2.one
        | 2, 2 => Dyadic2.negOne | 3, 3 => Dyadic2.negOne | 6, 6 => Dyadic2.negOne
        | i, j => if i == j && i != 2 && i != 3 && i != 5 && i != 6 && i != 7 then Dyadic2.one else Dyadic2.zero
      let rB : FunMat := fun i j =>
        match i, j with
        | 5, 7 => Dyadic2.negOne | 7, 5 => Dyadic2.negOne
        | 2, 2 => Dyadic2.negOne | 3, 3 => Dyadic2.negOne | 6, 6 => Dyadic2.negOne
        | i, j => if i == j && i != 2 && i != 3 && i != 5 && i != 6 && i != 7 then Dyadic2.one else Dyadic2.zero
      have hA : FunRepresents rA ((AppendixD3.s12.evalMat * AppendixD3.XZ012.evalMat * AppendixD3.s12.evalMat) *
          QMat.kron (1 : QMat 1) (matMcZAnc 1)) :=
        FunRepresents.of_funBeq (rg3p3.mul rg2p_3) (by decide)
      have hB : FunRepresents rB ((AppendixD3.s12.evalMat * AppendixD3.ZX012.evalMat * AppendixD3.s12.evalMat) *
          QMat.kron (1 : QMat 1) (matMcZAnc 1)) :=
        FunRepresents.of_funBeq (rg1p3.mul rg2p_3) (by decide)
      rw [Matrix.mul_assoc _ (AppendixD3.s12.evalMat * AppendixD3.ZX012.evalMat * AppendixD3.s12.evalMat) _]
      exact FunRepresents.eq_of_funBeq rg2_3 (hA.mul hB) (by decide)
    · simp only [hq, ↓reduceIte, kron_one_one 1 2, mul_one]
      have h1 : AppendixD3.s12.evalMat * AppendixD3.s12.evalMat = 1 :=
        FunRepresents.eq_of_funBeq (rs12.mul rs12) (FunRepresents.one (2 ^ 3)) (by decide)
      rw [h1]
      exact (FunRepresents.eq_of_funBeq (rg3p3.mul rg1p3) (FunRepresents.one (2 ^ 3)) (by decide)).symm
  have hg2_R : g2 = g2p * g3p * g2p * g1p := by
    rw [hg2_eq, hg3p_eq, hg1p_eq]; dsimp only [g2p]; simp only [← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
      (by rw [evalMat_mul, evalMat_mul, hsw4, hmcZ4, blockN_mul, blockN_mul])
      (by rw [evalMat_mul, evalMat_mul, evalMat_mul, hg2p_mat, hg3p_mat, hg1p_mat, blockN_mul, blockN_mul, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]
      let rA : FunMat := fun i j =>
        match i, j with
        | 5, 7 => Dyadic2.negOne | 7, 5 => Dyadic2.negOne
        | 2, 2 => Dyadic2.negOne | 3, 3 => Dyadic2.negOne | 6, 6 => Dyadic2.negOne
        | i, j => if i == j && i != 2 && i != 3 && i != 5 && i != 6 && i != 7 then Dyadic2.one else Dyadic2.zero
      let rB : FunMat := fun i j =>
        match i, j with
        | 5, 7 => Dyadic2.one | 7, 5 => Dyadic2.one
        | 2, 2 => Dyadic2.negOne | 3, 3 => Dyadic2.negOne | 6, 6 => Dyadic2.negOne
        | i, j => if i == j && i != 2 && i != 3 && i != 5 && i != 6 && i != 7 then Dyadic2.one else Dyadic2.zero
      have hA : FunRepresents rA (QMat.kron (1 : QMat 1) (matMcZAnc 1) *
          (AppendixD3.s12.evalMat * AppendixD3.XZ012.evalMat * AppendixD3.s12.evalMat)) :=
        FunRepresents.of_funBeq (rg2p_3.mul rg3p3) (by decide)
      have hB : FunRepresents rB (QMat.kron (1 : QMat 1) (matMcZAnc 1) *
          (AppendixD3.s12.evalMat * AppendixD3.ZX012.evalMat * AppendixD3.s12.evalMat)) :=
        FunRepresents.of_funBeq (rg2p_3.mul rg1p3) (by decide)
      rw [Matrix.mul_assoc _ (QMat.kron (1 : QMat 1) (matMcZAnc 1)) _]
      exact FunRepresents.eq_of_funBeq rg2_3 (hA.mul hB) (by decide)
    · simp only [hq, ↓reduceIte, kron_one_one 1 2, one_mul, mul_one]
      have h1 : AppendixD3.s12.evalMat * AppendixD3.s12.evalMat = 1 :=
        FunRepresents.eq_of_funBeq (rs12.mul rs12) (FunRepresents.one (2 ^ 3)) (by decide)
      rw [h1]
      exact (FunRepresents.eq_of_funBeq (rg3p3.mul rg1p3) (FunRepresents.one (2 ^ 3)) (by decide)).symm
  have hg2p_sq : g2p * g2p = 1 := by
    dsimp only [g2p]; rw [← map_mul, ← map_one (embSkip3 (k + 5) (by omega))]; congr 1
    apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
      (by rw [evalMat_mul, hg2p_mat, blockN_mul])
      (by rw [evalMat_one, ← blockN_one (k + 1) 3])
    intro q; by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rg2p_3.mul rg2p_3) (FunRepresents.one (2 ^ 3)) (by decide)
    · simp only [hq, ↓reduceIte, kron_one_one 1 2, mul_one]
  have hg2p_g3 : g2p * g3 = g3 * g2p := by
    have hg2p_s4 : g2p = embSkip4 (k + 5) (by omega) g2p_sm :=
      embSkip3_embSkip3_eq_embSkip4_embSkip3 (n := k + 5) (by omega) (qMcZ (k + 3) (by omega))
    have hg3_s4 : g3 = embSkip4 (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.XZ012) :=
      (embSkip4_embBot3 (n := k + 5) (by omega) AppendixD3.XZ012).symm
    rw [hg2p_s4, hg3_s4]; simp only [← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
      (by rw [evalMat_mul, hg2p_mat, evalMat_embBot3_blockN (k + 1) AppendixD3.XZ012, blockN_mul])
      (by rw [evalMat_mul, evalMat_embBot3_blockN (k + 1) AppendixD3.XZ012, hg2p_mat, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rg2p_3.mul AppendixD4.rep_q3_XZ) (AppendixD4.rep_q3_XZ.mul rg2p_3) (by decide)
    · simp only [hq, ↓reduceIte, kron_one_one 1 2, one_mul, mul_one]
  rw [qMcZ_unfold (k + 5) (by omega)]
  change g2 * g3 * g2 * g1 = _
  nth_rw 1 [hg2_L]; rw [hg2_R]
  calc g3p * g2p * g1p * g2p * g3 * (g2p * g3p * g2p * g1p) * g1
      = g3p * g2p * g1p * (g2p * g3) * g2p * g3p * g2p * g1p * g1 := by simp only [mul_assoc]
    _ = g3p * g2p * g1p * g3 * (g2p * g2p) * g3p * g2p * g1p * g1 := by rw [hg2p_g3]; simp only [mul_assoc]
    _ = g3p * g2p * g1p * g3 * g3p * g2p * g1p * g1 := by rw [hg2p_sq, mul_one]

/-- General disjointness helper: any 2-qubit gate on `{n-4, n-3}` (`e01 c`) commutes with any
double-skipped circuit `embSkip3 (embSkip3 x)` (which is idle on BOTH `n-4` and `n-3`)! -/
lemma embBot4_e01_comm_embSkip3_embSkip3 {k : ℕ} (c : QCCirc 2) (x : QCCirc (k + 3)) :
    let g2p := embSkip3 (k + 5) (by omega) (embSkip3 (k + 4) (by omega) x)
    embBot4 (k + 5) (by omega) (AppendixD4.e01 c) * g2p =
      g2p * embBot4 (k + 5) (by omega) (AppendixD4.e01 c) := by
  dsimp only
  set s1 := qSwap (k + 5) (k + 1) (by omega)
  set s2 := qSwap (k + 5) (k + 2) (by omega)
  set s3 := qSwap (k + 5) (k + 3) (by omega)
  set y := embTop (k + 5) (by omega) (embTop (k + 4) (by omega) x)
  set u := s2 * s3 * s1 * s2
  have hu_inv : (s2 * s1 * s3 * s2) * u = 1 := by
    dsimp only [u]
    calc (s2 * s1 * s3 * s2) * (s2 * s3 * s1 * s2)
        = s2 * s1 * s3 * (s2 * s2) * s3 * s1 * s2 := by simp only [mul_assoc]
      _ = s2 * s1 * (s3 * s3) * s1 * s2 := by rw [qSwap_sq, mul_one]; simp only [mul_assoc]
      _ = s2 * (s1 * s1) * s2 := by rw [qSwap_sq, mul_one]; simp only [mul_assoc]
      _ = s2 * s2 := by rw [qSwap_sq, mul_one]
      _ = 1 := qSwap_sq (by omega)
  have hg2p_eq : embSkip3 (k + 5) (by omega) (embSkip3 (k + 4) (by omega) x) =
      u * y * (s2 * s1 * s3 * s2) := by
    have hs1_top : embTop (k + 5) (by omega) (qSwap (k + 4) (k + 1) (by omega)) = s1 :=
      embTop_qSwap (n := k + 5) (i := k + 1) (by omega) (by omega)
    have hs2_top : embTop (k + 5) (by omega) (qSwap (k + 4) (k + 2) (by omega)) = s2 :=
      embTop_qSwap (n := k + 5) (i := k + 2) (by omega) (by omega)
    have hinner : embTop (k + 5) (by omega) (embSkip3 (k + 4) (by omega) x) =
        s1 * s2 * y * (s2 * s1) := by
      rw [embSkip3_apply (n := k + 4) (by omega) x]
      change embTop (k + 5) (by omega) (qSwap (k + 4) (k + 1) (by omega) *
        qSwap (k + 4) (k + 2) (by omega) * embTop (k + 4) (by omega) x *
        (qSwap (k + 4) (k + 2) (by omega) * qSwap (k + 4) (k + 1) (by omega))) = _
      simp only [map_mul, hs1_top, hs2_top]; rfl
    rw [embSkip3_apply (n := k + 5) (by omega), hinner]
    change s2 * s3 * (s1 * s2 * y * (s2 * s1)) * (s3 * s2) = u * y * (s2 * s1 * s3 * s2)
    dsimp only [u]; simp only [mul_assoc]
  have he01_eq : embBot4 (k + 5) (by omega) (AppendixD4.e01 c) =
      u * embBot4 (k + 5) (by omega) (AppendixD4.e23 c) * (s2 * s1 * s3 * s2) := by
    have hs1' : embBot4 (k + 5) (by omega) AppendixD4.s01 = s1 := embBot4_s01 (n := k + 5) (by omega)
    have hs2' : embBot4 (k + 5) (by omega) AppendixD4.s12 = s2 := embBot4_s12 (n := k + 5) (by omega)
    have hs3' : embBot4 (k + 5) (by omega) AppendixD4.s23 = s3 := embBot4_s23 (n := k + 5) (by omega)
    dsimp only [u]; rw [← hs1', ← hs2', ← hs3']; simp only [← map_mul]; congr 1
    have h23 : AppendixD4.s23 * AppendixD4.e03 c * AppendixD4.s23 = AppendixD4.e02 c := by
      unfold AppendixD4.e03
      calc AppendixD4.s23 * (AppendixD4.s23 * AppendixD4.e02 c * AppendixD4.s23) * AppendixD4.s23
          = (AppendixD4.s23 * AppendixD4.s23) * AppendixD4.e02 c * (AppendixD4.s23 * AppendixD4.s23) := by
              simp only [mul_assoc]
        _ = AppendixD4.e02 c := by rw [AppendixD4.s23_sq, one_mul, mul_one]
    have hstep : AppendixD4.s12 * (AppendixD4.s23 * (AppendixD4.s01 * (AppendixD4.s12 * AppendixD4.e23 c * AppendixD4.s12) * AppendixD4.s01) * AppendixD4.s23) * AppendixD4.s12 =
        AppendixD4.e01 c := by
      rw [AppendixD4.s12_conj_e23, AppendixD4.s01_conj_e13, h23, AppendixD4.s12_conj_e02]
    rw [← hstep]; simp only [mul_assoc]
  have hy_e23 : embBot4 (k + 5) (by omega) (AppendixD4.e23 c) * y =
      y * embBot4 (k + 5) (by omega) (AppendixD4.e23 c) := by
    have hy' : y = placeHom (k + 5) 0 (k + 3) (by omega) x := by
      have h := embTop_embTop (n := k + 5) (by omega) x
      rw [QCCirc.cast_rfl] at h; exact h
    have hc' : embBot4 (k + 5) (by omega) (AppendixD4.e23 c) =
        placeHom (k + 5) (k + 3) 2 (by omega) c := embBot4_e23 (n := k + 5) (by omega) c
    rw [hy', hc']
    exact (placeHom_disjoint_comm (n := k + 5) (k1 := 0) (m1 := k + 3) (k2 := k + 3) (m2 := 2)
      (by omega) (by omega) x c).symm
  rw [hg2p_eq, he01_eq]
  calc u * embBot4 (k + 5) (by omega) (AppendixD4.e23 c) * (s2 * s1 * s3 * s2) * (u * y * (s2 * s1 * s3 * s2))
      = u * embBot4 (k + 5) (by omega) (AppendixD4.e23 c) * ((s2 * s1 * s3 * s2) * u) * y * (s2 * s1 * s3 * s2) := by
          simp only [mul_assoc]
    _ = u * (embBot4 (k + 5) (by omega) (AppendixD4.e23 c) * y) * (s2 * s1 * s3 * s2) := by
          rw [hu_inv, mul_one]; simp only [mul_assoc]
    _ = u * (y * embBot4 (k + 5) (by omega) (AppendixD4.e23 c)) * (s2 * s1 * s3 * s2) := by rw [hy_e23]
    _ = u * y * ((s2 * s1 * s3 * s2) * u) * embBot4 (k + 5) (by omega) (AppendixD4.e23 c) * (s2 * s1 * s3 * s2) := by
          rw [hu_inv, mul_one]; simp only [mul_assoc]
    _ = u * y * (s2 * s1 * s3 * s2) * (u * embBot4 (k + 5) (by omega) (AppendixD4.e23 c) * (s2 * s1 * s3 * s2)) := by
          simp only [mul_assoc]

private def q3_C_xz : QCCirc 3 :=
  AppendixD3.s01 * AppendixD3.s12 * AppendixD3.XZ012 * AppendixD3.s12 * AppendixD3.s01

private def q3_C_zx : QCCirc 3 :=
  AppendixD3.s01 * AppendixD3.s12 * AppendixD3.ZX012 * AppendixD3.s12 * AppendixD3.s01

private def q3_CHw02 : QCCirc 3 :=
  AppendixD3.X0 * AppendixD3.emb02 q2_CH * AppendixD3.X0

private def f3_C_xz : FunMat := fun i j =>
  match i, j with
  | 3, 7 => Dyadic2.negOne | 7, 3 => Dyadic2.one
  | i, j => if i == j && i != 3 && i != 7 then Dyadic2.one else Dyadic2.zero

private def f3_C_zx : FunMat := fun i j =>
  match i, j with
  | 3, 7 => Dyadic2.one | 7, 3 => Dyadic2.negOne
  | i, j => if i == j && i != 3 && i != 7 then Dyadic2.one else Dyadic2.zero

private lemma rep_q3_C_xz : FunRepresents f3_C_xz q3_C_xz.evalMat := by
  have rs01 := AppendixD4.rep_q3_emb01 rep_q2_swap
  have rs12 := AppendixD4.rep_q3_emb12 rep_q2_swap
  have r1 : FunRepresents (fun i j =>
      match i, j with
      | 5, 7 => Dyadic2.negOne | 7, 5 => Dyadic2.one
      | i, j => if i == j && i != 5 && i != 7 then Dyadic2.one else Dyadic2.zero)
      (AppendixD3.s12 * AppendixD3.XZ012 * AppendixD3.s12).evalMat :=
    FunRepresents.of_funBeq (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul rs12 AppendixD4.rep_q3_XZ) rs12) (by decide)
  have h : q3_C_xz = AppendixD3.s01 * (AppendixD3.s12 * AppendixD3.XZ012 * AppendixD3.s12) * AppendixD3.s01 := by
    unfold q3_C_xz; simp only [mul_assoc]
  rw [h]
  exact FunRepresents.of_funBeq (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul rs01 r1) rs01) (by decide)

private lemma rep_q3_C_zx : FunRepresents f3_C_zx q3_C_zx.evalMat := by
  have rs01 := AppendixD4.rep_q3_emb01 rep_q2_swap
  have rs12 := AppendixD4.rep_q3_emb12 rep_q2_swap
  have r1 : FunRepresents (fun i j =>
      match i, j with
      | 5, 7 => Dyadic2.one | 7, 5 => Dyadic2.negOne
      | i, j => if i == j && i != 5 && i != 7 then Dyadic2.one else Dyadic2.zero)
      (AppendixD3.s12 * AppendixD3.ZX012 * AppendixD3.s12).evalMat :=
    FunRepresents.of_funBeq (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul rs12 AppendixD4.rep_q3_ZX) rs12) (by decide)
  have h : q3_C_zx = AppendixD3.s01 * (AppendixD3.s12 * AppendixD3.ZX012 * AppendixD3.s12) * AppendixD3.s01 := by
    unfold q3_C_zx; simp only [mul_assoc]
  rw [h]
  exact FunRepresents.of_funBeq (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul rs01 r1) rs01) (by decide)

private def f3_CHw02 : FunMat := fun i j =>
  if i < 4 && j < 4 then
    if i / 2 == j / 2 then matHF (i % 2) (j % 2) else Dyadic2.zero
  else if i == j && 4 ≤ i then Dyadic2.one else Dyadic2.zero

private lemma rep_q3_CHw02 : FunRepresents f3_CHw02 q3_CHw02.evalMat := by
  have rX0 := AppendixD4.rep_q3_emb01 rep_q2_X0
  have rCH := AppendixD4.rep_q3_emb02 rep_q2_CH
  exact FunRepresents.of_funBeq (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul rX0 rCH) rX0) (by decide)

private lemma rep_q4_e01_CZ : FunRepresents
    (fun i j => if i == j then (if decide (12 ≤ i) then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero)
    (AppendixD4.e01 q2_CZ).evalMat :=
  FunRepresents.of_funBeq (rep_q4_e01 rep_q2_CZ) (by decide)

private lemma q4_CCZ123_unfold (h4 : CompleteAt 4) :
    q4_CCZ123 = AppendixD4.e01 q2_CZ * AppendixD4.emb023 q3_C_xz *
      AppendixD4.e01 q2_CZ * AppendixD4.emb023 q3_C_zx := by
  have r_xz := rep_q4_conj_s01 (rep_q4_emb123 rep_q3_C_xz)
  have r_zx := rep_q4_conj_s01 (rep_q4_emb123 rep_q3_C_zx)
  have rL := rep_q4_diag_mul (d := fun i => decide (12 ≤ i)) rep_q4_e01_CZ r_xz
  have rR := rep_q4_diag_mul (d := fun i => decide (12 ≤ i)) rep_q4_e01_CZ r_zx
  have hassoc : AppendixD4.e01 q2_CZ * AppendixD4.emb023 q3_C_xz *
      AppendixD4.e01 q2_CZ * AppendixD4.emb023 q3_C_zx =
      (AppendixD4.e01 q2_CZ * AppendixD4.emb023 q3_C_xz) *
      (AppendixD4.e01 q2_CZ * AppendixD4.emb023 q3_C_zx) := by simp only [mul_assoc]
  rw [hassoc]
  exact eq4_of_rep h4 rep_q4_CCZ123 (rep_q4_mul rL rR) (by decide)

private lemma q4_CHw03_eq_emb023 (h4 : CompleteAt 4) :
    q4_CHw03 = AppendixD4.emb023 q3_CHw02 := by
  unfold AppendixD4.emb023; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  exact eq4_of_rep h4 rep_q4_CHw03 (rep_q4_conj_s01 (rep_q4_emb123 rep_q3_CHw02)) (by decide)

private lemma q4_CHw13_eq_emb123 (h4 : CompleteAt 4) :
    q4_CHw13 = AppendixD4.emb123 q3_CHw02 :=
  eq4_of_rep h4 rep_q4_CHw13 (rep_q4_emb123 rep_q3_CHw02) (by decide)

/-- **Equation `(295)_n`** (`n ≥ 5`): symmetric 4-qubit unfolding of `qMcZ n`! -/
theorem eq295 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    let A1 := embBot4 n (by omega) q4_A1
    let A3 := embBot4 n (by omega) q4_A3
    let B1 := embBot4 n (by omega) q4_B1
    let B3 := embBot4 n (by omega) q4_B3
    let g2p := embSkip3 n (by omega) (embSkip3 (n - 1) (by omega) (qMcZ (n - 2) (by omega)))
    qMcZ n (by omega) = B3 * g2p * B1 * A3 * B3 * g2p * B1 * A1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h4 : CompleteAt 4 := hIH 4 (by omega)
  dsimp only
  set g1 := embBot4 (k + 5) (by omega) q4_g1
  set g3 := embBot4 (k + 5) (by omega) q4_g3
  set g1p := embBot4 (k + 5) (by omega) q4_g1p
  set g3p := embBot4 (k + 5) (by omega) q4_g3p
  set Wzx := embBot4 (k + 5) (by omega) q4_Wzx
  set Wxz := embBot4 (k + 5) (by omega) q4_Wxz
  set Dzx := embBot4 (k + 5) (by omega) q4_Dzx
  set A1 := embBot4 (k + 5) (by omega) q4_A1
  set A3 := embBot4 (k + 5) (by omega) q4_A3
  set B1 := embBot4 (k + 5) (by omega) q4_B1
  set B3 := embBot4 (k + 5) (by omega) q4_B3
  set g2p_sm : QCCirc (k + 4) := embSkip3 (k + 4) (by omega) (qMcZ (k + 3) (by omega))
  set g2p := embSkip3 (k + 5) (by omega) g2p_sm
  have hg2p_mat : g2p_sm.evalMat =
      blockN (k + 1) 3 (fun q => QMat.kron (1 : QMat 1)
        (if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 1 else 1)) := by
    have h := evalMat_embSkip3_blockN (m := k + 1) (evalMat_qMcZ_blockN (k + 1) 1)
    rw [QCCirc.cast_rfl] at h; exact h
  have rg2p_3 : FunRepresents (kronF 4 idF f2_mcZAnc1)
      (QMat.kron (1 : QMat 1) (matMcZAnc 1)) :=
    FunRepresents.kron (FunRepresents.one (2 ^ 1)) rep_matMcZAnc1
  have h_emb023_comm : ∀ (C : QCCirc 3) (F : FunMat), FunRepresents F C.evalMat →
      funBeq (2 ^ 3) (mulF (2 ^ 3) F (kronF 4 idF f2_mcZAnc1))
        (mulF (2 ^ 3) (kronF 4 idF f2_mcZAnc1) F) = true →
      embBot4 (k + 5) (by omega) (AppendixD4.emb023 C) * g2p =
        g2p * embBot4 (k + 5) (by omega) (AppendixD4.emb023 C) := by
    intro C F rC hbeq
    have hC_s3 : embBot4 (k + 5) (by omega) (AppendixD4.emb023 C) =
        embSkip3 (k + 5) (by omega) (embBot3 (k + 4) (by omega) C) :=
      (embSkip3_embBot3 (n := k + 5) (by omega) C).symm
    rw [hC_s3]
    dsimp only [g2p]; simp only [← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
      (by rw [evalMat_mul, evalMat_embBot3_blockN (k + 1) C, hg2p_mat, blockN_mul])
      (by rw [evalMat_mul, hg2p_mat, evalMat_embBot3_blockN (k + 1) C, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rC.mul rg2p_3) (rg2p_3.mul rC) hbeq
    · simp only [hq, ↓reduceIte, kron_one_one 1 2, one_mul, mul_one]
  have hCCZ123_g2p : embBot4 (k + 5) (by omega) q4_CCZ123 * g2p =
      g2p * embBot4 (k + 5) (by omega) q4_CCZ123 := by
    rw [q4_CCZ123_unfold h4]; simp only [map_mul]
    have h1 := embBot4_e01_comm_embSkip3_embSkip3 (k := k) q2_CZ (qMcZ (k + 3) (by omega))
    have h2 := h_emb023_comm q3_C_xz f3_C_xz rep_q3_C_xz (by decide)
    have h3 := h_emb023_comm q3_C_zx f3_C_zx rep_q3_C_zx (by decide)
    exact (((Commute.mul_left h1 h2).mul_left h1).mul_left h3)
  have hCHw03_g2p : embBot4 (k + 5) (by omega) q4_CHw03 * g2p =
      g2p * embBot4 (k + 5) (by omega) q4_CHw03 := by
    rw [q4_CHw03_eq_emb023 h4]
    exact h_emb023_comm q3_CHw02 f3_CHw02 rep_q3_CHw02 (by decide)
  have hDzx_g2p : g2p * Dzx = Dzx * g2p := by
    have hD : Dzx = embBot4 (k + 5) (by omega) q4_CCZ123 * embBot4 (k + 5) (by omega) q4_CHw03 *
        embBot4 (k + 5) (by omega) q4_CCZ123 * embBot4 (k + 5) (by omega) q4_CHw03 := by
      dsimp only [Dzx]; unfold q4_Dzx; simp only [map_mul]
    rw [hD]
    exact (((Commute.mul_left hCCZ123_g2p hCHw03_g2p).mul_left hCCZ123_g2p).mul_left hCHw03_g2p).symm
  have hWW : Wzx * Wxz = 1 := by simp only [Wzx, Wxz, ← map_mul, q4_Wzx_Wxz h4, map_one]
  have hWzx_g3p : Wzx * g3p = B3 := by simp only [Wzx, g3p, B3, ← map_mul, q4_Wzx_mul_g3p h4]
  have hg1p_Wxz : g1p * Wxz = B1 := by simp only [g1p, Wxz, B1, ← map_mul, q4_g1p_mul_Wxz h4]
  have hWxz_g1 : g1 * Wxz = Wxz * g1 := by simp only [g1, Wxz, ← map_mul, q4_Wxz_comm_g1 h4]
  have hg1_Dzx : g1 = Dzx * A1 := by simp only [g1, Dzx, A1, ← map_mul, q4_g1_eq_Dzx_A1 h4]
  have hB1_Dzx : B1 * Dzx = Dzx * B1 := by simp only [B1, Dzx, ← map_mul, q4_Dzx_comm_B1 h4]
  have hmid : g1p * g3 * g3p * Dzx = B1 * A3 * B3 := by
    simp only [g1p, g3, g3p, Dzx, B1, A3, B3, ← map_mul, q4_mid_eq h4]
  have h293 : Wzx * qMcZ (k + 5) (by omega) = qMcZ (k + 5) (by omega) * Wzx := eq293 (k + 5) (by omega) hIH
  have h294 : qMcZ (k + 5) (by omega) = g3p * g2p * g1p * g3 * g3p * g2p * g1p * g1 := by
    have h := eq294 (k + 5) (by omega) hIH
    dsimp only at h
    have hg1' : embBot3 (k + 5) (by omega) AppendixD3.ZX012 = g1 :=
      (embBot4_emb123 (n := k + 5) (by omega) AppendixD3.ZX012).symm
    have hg3' : embBot3 (k + 5) (by omega) AppendixD3.XZ012 = g3 :=
      (embBot4_emb123 (n := k + 5) (by omega) AppendixD3.XZ012).symm
    rw [hg1', hg3'] at h
    exact h
  calc qMcZ (k + 5) (by omega)
      = qMcZ (k + 5) (by omega) * (Wzx * Wxz) := by rw [hWW, mul_one]
    _ = (qMcZ (k + 5) (by omega) * Wzx) * Wxz := by simp only [mul_assoc]
    _ = Wzx * qMcZ (k + 5) (by omega) * Wxz := by rw [← h293]
    _ = Wzx * (g3p * g2p * g1p * g3 * g3p * g2p * g1p * g1) * Wxz := by rw [h294]
    _ = (Wzx * g3p) * g2p * g1p * g3 * g3p * g2p * g1p * (g1 * Wxz) := by simp only [mul_assoc]
    _ = B3 * g2p * g1p * g3 * g3p * g2p * (g1p * Wxz) * g1 := by rw [hWzx_g3p, hWxz_g1]; simp only [mul_assoc]
    _ = B3 * g2p * g1p * g3 * g3p * g2p * B1 * (Dzx * A1) := by rw [hg1p_Wxz, hg1_Dzx]
    _ = B3 * g2p * g1p * g3 * g3p * g2p * (B1 * Dzx) * A1 := by simp only [mul_assoc]
    _ = B3 * g2p * g1p * g3 * g3p * (g2p * Dzx) * B1 * A1 := by rw [hB1_Dzx]; simp only [mul_assoc]
    _ = B3 * g2p * (g1p * g3 * g3p * Dzx) * g2p * B1 * A1 := by rw [hDzx_g2p]; simp only [mul_assoc]
    _ = B3 * g2p * (B1 * A3 * B3) * g2p * B1 * A1 := by rw [hmid]
    _ = B3 * g2p * B1 * A3 * B3 * g2p * B1 * A1 := by simp only [mul_assoc]

/-- **Equation `(306)_n`** (`n ≥ 5`): swapping controls `n - 4` and `n - 3` fixes `qMcZ n`! -/
theorem eq306 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qSwap n (n - 4) (by omega) * qMcZ n (by omega) * qSwap n (n - 4) (by omega) =
      qMcZ n (by omega) := by
  have h4 : CompleteAt 4 := hIH 4 (by omega)
  set s := qSwap n (n - 4) (by omega)
  have hs_sq : s * s = 1 := qSwap_sq (by omega)
  have hs_4 : s = embBot4 n (by omega) AppendixD4.s01 := (embBot4_s01 (by omega)).symm
  set A1 := embBot4 n (by omega) q4_A1
  set A3 := embBot4 n (by omega) q4_A3
  set B1 := embBot4 n (by omega) q4_B1
  set B3 := embBot4 n (by omega) q4_B3
  set g2p := embSkip3 n (by omega) (embSkip3 (n - 1) (by omega) (qMcZ (n - 2) (by omega)))
  have hconj : ∀ x : QCCirc n, s * x * s = x → s * x = x * s := fun x hx => by
    calc s * x = (s * x * s) * s := by rw [mul_assoc, hs_sq, mul_one]
      _ = x * s := by rw [hx]
  have hA1 : s * A1 = A1 * s := hconj A1 (by rw [hs_4]; simp only [A1, ← map_mul, q4_s01_conj_A1 h4])
  have hA3 : s * A3 = A3 * s := hconj A3 (by rw [hs_4]; simp only [A3, ← map_mul, q4_s01_conj_A3 h4])
  have hB1 : s * B1 = B1 * s := hconj B1 (by rw [hs_4]; simp only [B1, ← map_mul, q4_s01_conj_B1 h4])
  have hB3 : s * B3 = B3 * s := hconj B3 (by rw [hs_4]; simp only [B3, ← map_mul, q4_s01_conj_B3 h4])
  have hg2p : s * g2p = g2p * s := hconj g2p (by
    have h := s_n4_comm_embSkip3_embSkip3 hn (qMcZ (n - 2) (by omega))
    dsimp only at h; rw [QCCirc.cast_rfl] at h; exact h)
  have hcomm : s * qMcZ n (by omega) = qMcZ n (by omega) * s := by
    rw [eq295 n hn hIH]
    exact (((((((Commute.mul_right hB3 hg2p).mul_right hB1).mul_right hA3).mul_right hB3).mul_right hg2p).mul_right hB1).mul_right hA1)
  rw [hcomm, mul_assoc, hs_sq, mul_one]

/-- **Equation `(307)_n`** (ALL `n ≥ 3`, ALL `i + 2 ≤ n - 1`): swapping ANY two adjacent controls
fixes `qMcZ n`! -/
theorem eq307 (n : ℕ) (hn : 3 ≤ n) (hIH : ∀ m < n, CompleteAt m)
    (i : ℕ) (hi : i + 2 ≤ n - 1) :
    qSwap n i (by omega) * qMcZ n (by omega) * qSwap n i (by omega) = qMcZ n (by omega) := by
  by_cases h3 : n = 3
  · subst h3
    have hi0 : i = 0 := by omega
    subst hi0
    have hs : qSwap 3 0 (by omega) = AppendixD3.s01 := by unfold qSwap AppendixD3.s01; rfl
    have hZ : qMcZ 3 (by omega) = AppendixD3.emb01 q2_CZ := by
      unfold qMcZ AppendixD3.emb01 q2_CZ; rw [QCCirc.cast_rfl, placeHom_of, of_eq_iff]; unfold place
      exact .prop (.symm (.par_cong (.empty_left .CZ) (.empty_left .id1)))
    rw [hs, hZ, AppendixD3.s01_eq_emb01, ← map_mul, ← map_mul]; congr 1
    exact eq2_of_rep (hIH 2 (by omega))
      (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_CZ) rep_q2_swap) rep_q2_CZ (by decide)
  · by_cases h4 : n = 4
    · subst h4
      have hZ : qMcZ 4 (by omega) = AppendixD4.mcZ3 := rfl
      rw [hZ]
      have hcase : i = 0 ∨ i = 1 := by omega
      rcases hcase with rfl | rfl
      · exact AppendixD4.eq161 (hIH 2 (by omega)) (hIH 3 (by omega))
      · exact AppendixD4.eq157
    · have hn5 : 5 ≤ n := by omega
      by_cases h1 : i = n - 3
      · subst h1; exact eq275 n (by omega) hIH
      · by_cases h2 : i = n - 4
        · subst h2; exact eq306 n hn5 hIH
        · exact eq307_far n hn5 hIH (i := i) (by omega)

/-! ### 3. `eq296`, `eq298` and Involution & Control Symmetry (`eq311`, `eq312`, `eq313`) -/

/-- **Equation `(296)_n`** (`n ≥ 5`): `CH(white n-3 → n-1)` commutes with `qMcZ n`. -/
theorem eq296 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    embBot4 n (by omega) q4_CHw13 * qMcZ n (by omega) =
      qMcZ n (by omega) * embBot4 n (by omega) q4_CHw13 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h4 : CompleteAt 4 := hIH 4 (by omega)
  set C := embBot4 (k + 5) (by omega) q4_CHw13
  set A1 := embBot4 (k + 5) (by omega) q4_A1
  set A3 := embBot4 (k + 5) (by omega) q4_A3
  set B1 := embBot4 (k + 5) (by omega) q4_B1
  set B3 := embBot4 (k + 5) (by omega) q4_B3
  set g2p_sm : QCCirc (k + 4) := embSkip3 (k + 4) (by omega) (qMcZ (k + 3) (by omega))
  set g2p := embSkip3 (k + 5) (by omega) g2p_sm
  have hA1 : C * A1 = A1 * C := by simp only [C, A1, ← map_mul, q4_CHw13_comm_A1 h4]
  have hA3 : C * A3 = A3 * C := by simp only [C, A3, ← map_mul, q4_CHw13_comm_A3 h4]
  have hB1 : C * B1 = B1 * C := by simp only [C, B1, ← map_mul, q4_CHw13_comm_B1 h4]
  have hB3 : C * B3 = B3 * C := by simp only [C, B3, ← map_mul, q4_CHw13_comm_B3 h4]
  have hg2p : C * g2p = g2p * C := by
    have hC_s4 : C = embSkip4 (k + 5) (by omega) (embBot3 (k + 4) (by omega) q3_CHw02) := by
      dsimp only [C]
      rw [q4_CHw13_eq_emb123 h4, embBot4_emb123 (n := k + 5) (by omega)]
      exact (embSkip4_embBot3 (n := k + 5) (by omega) q3_CHw02).symm
    have hg2p_s4 : g2p = embSkip4 (k + 5) (by omega) g2p_sm :=
      embSkip3_embSkip3_eq_embSkip4_embSkip3 (n := k + 5) (by omega) (qMcZ (k + 3) (by omega))
    rw [hC_s4, hg2p_s4]; simp only [← map_mul]; congr 1
    have hg2p_mat : g2p_sm.evalMat =
        blockN (k + 1) 3 (fun q => QMat.kron (1 : QMat 1)
          (if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 1 else 1)) := by
      have h := evalMat_embSkip3_blockN (m := k + 1) (evalMat_qMcZ_blockN (k + 1) 1)
      rw [QCCirc.cast_rfl] at h; exact h
    have rg2p_3 : FunRepresents (kronF 4 idF f2_mcZAnc1)
        (QMat.kron (1 : QMat 1) (matMcZAnc 1)) :=
      FunRepresents.kron (FunRepresents.one (2 ^ 1)) rep_matMcZAnc1
    apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
      (by rw [evalMat_mul, evalMat_embBot3_blockN (k + 1) q3_CHw02, hg2p_mat, blockN_mul])
      (by rw [evalMat_mul, hg2p_mat, evalMat_embBot3_blockN (k + 1) q3_CHw02, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rep_q3_CHw02.mul rg2p_3) (rg2p_3.mul rep_q3_CHw02) (by decide)
    · simp only [hq, ↓reduceIte, kron_one_one 1 2, one_mul, mul_one]
  rw [eq295 (k + 5) (by omega) hIH]
  exact (((((((Commute.mul_right hB3 hg2p).mul_right hB1).mul_right hA3).mul_right hB3).mul_right hg2p).mul_right hB1).mul_right hA1)

/-- **Equation `(298)_n`** (ALL `n ≥ 3`): `qCH n (n - 2)` commutes with `qMcZ n`! -/
theorem eq298 (n : ℕ) (hn : 3 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qMcZ n (by omega) * qCH n (n - 2) (by omega) =
      qCH n (n - 2) (by omega) * qMcZ n (by omega) := by
  by_cases h3 : n = 3
  · subst h3
    have hZ : qMcZ 3 (by omega) = AppendixD3.CZ01 := by
      unfold qMcZ AppendixD3.CZ01 AppendixD3.emb01 q2_CZ
      rw [QCCirc.cast_rfl, placeHom_of, of_eq_iff]; unfold place
      exact .prop (.symm (.par_cong (.empty_left .CZ) (.empty_left .id1)))
    have hC : qCH 3 1 (by omega) = AppendixD3.CH12 := by
      unfold qCH AppendixD3.CH12 AppendixD3.emb12 q2_CH; rfl
    rw [hZ, hC]; exact AppendixD3.eq13_3.symm
  · by_cases h4 : n = 4
    · subst h4
      have hZ : qMcZ 4 (by omega) = AppendixD4.mcZ3 := rfl
      have hC : qCH 4 2 (by omega) = AppendixD4.CH23 := by
        unfold qCH AppendixD4.CH23; rw [AppendixD4.e23_eq_place]
      rw [hZ, hC]; exact AppendixD4.eq163 (hIH 2 (by omega)) (hIH 3 (by omega))
    · have hn5 : 5 ≤ n := by omega
      have h3c : CompleteAt 3 := hIH 3 (by omega)
      have h2c : CompleteAt 2 := hIH 2 (by omega)
      set s := qSwap n (n - 3) (by omega)
      set CHw := embBot2 n (by omega) (q2_X0 * q2_CH * q2_X0)
      have hconj_CHw : s * embBot4 n (by omega) q4_CHw13 * s = CHw := by
        rw [q4_CHw13_eq_emb123 (hIH 4 (by omega)), embBot4_emb123 (n := n) (by omega),
            show s = embBot3 n (by omega) AppendixD3.s01 from (embBot3_s01 (n := n) (by omega)).symm]
        have hCHw3 : CHw = embBot3 n (by omega) (AppendixD3.emb12 (q2_X0 * q2_CH * q2_X0)) :=
          (embBot3_emb12 (n := n) (by omega) _).symm
        rw [hCHw3]; simp only [← map_mul]; congr 1
        have rs01 := AppendixD4.rep_q3_emb01 rep_q2_swap
        have rR := AppendixD4.rep_q3_emb12 (rep_q2_mul (rep_q2_mul rep_q2_X0 rep_q2_CH) rep_q2_X0)
        exact AppendixD4.eq3_of_rep h3c
          (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul rs01 rep_q3_CHw02) rs01) rR (by decide)
      have hCHw_comm : CHw * qMcZ n (by omega) = qMcZ n (by omega) * CHw := by
        have h296 := eq296 n hn5 hIH
        have h275 := eq275 n (by omega) hIH
        have hs2 : s * s = 1 := qSwap_sq (by omega)
        rw [← hconj_CHw]
        calc s * embBot4 n (by omega) q4_CHw13 * s * qMcZ n (by omega)
            = s * embBot4 n (by omega) q4_CHw13 * s * (s * qMcZ n (by omega) * s) := by rw [h275]
          _ = s * embBot4 n (by omega) q4_CHw13 * (s * s) * qMcZ n (by omega) * s := by simp only [mul_assoc]
          _ = s * (embBot4 n (by omega) q4_CHw13 * qMcZ n (by omega)) * s := by rw [hs2, mul_one]; simp only [mul_assoc]
          _ = s * (qMcZ n (by omega) * embBot4 n (by omega) q4_CHw13) * s := by rw [h296]
          _ = s * qMcZ n (by omega) * (s * s) * embBot4 n (by omega) q4_CHw13 * s := by rw [hs2, mul_one]; simp only [mul_assoc]
          _ = (s * qMcZ n (by omega) * s) * (s * embBot4 n (by omega) q4_CHw13 * s) := by simp only [mul_assoc]
          _ = qMcZ n (by omega) * (s * embBot4 n (by omega) q4_CHw13 * s) := by rw [h275]
      have hCH_eq : qCH n (n - 2) (by omega) = qH n (n - 1) (by omega) * CHw := by
        have hH2 : qH n (n - 1) (by omega) = embBot2 n (by omega) q2_H1 := by
          rw [← embBot3_H2 (n := n) (by omega), ← embBot3_emb12 (n := n) (by omega) q2_H1]
        have hCH2 : qCH n (n - 2) (by omega) = embBot2 n (by omega) q2_CH := rfl
        rw [hH2, hCH2]; dsimp only [CHw]; rw [← map_mul]; congr 1
        exact eq2_of_rep h2c rep_q2_CH
          (rep_q2_mul rep_q2_H1 (rep_q2_mul (rep_q2_mul rep_q2_X0 rep_q2_CH) rep_q2_X0)) (by decide)
      rw [hCH_eq]
      exact (Commute.mul_right (eq285 n (by omega) hIH) hCHw_comm.symm)

/-- **Equation `(311)_n`** (ALL `n ≥ 1`): `qMcZ n * qMcZ n = 1`! -/
theorem eq311 (n : ℕ) (hn : 1 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qMcZ n (by omega) * qMcZ n (by omega) = 1 := by
  by_cases h1 : n = 1
  · subst h1; unfold qMcZ; rw [QCCirc.cast_rfl, ← of_seq, ← of_idN 1, of_eq_iff]
    exact AppendixD.qc_mcZ_anc_invol_0
  · by_cases h2 : n = 2
    · subst h2; unfold qMcZ; rw [QCCirc.cast_rfl, ← of_seq, ← of_idN 2, of_eq_iff]
      exact AppendixD.qc_mcZ_anc_invol_1
    · by_cases h3 : n = 3
      · subst h3; unfold qMcZ; rw [QCCirc.cast_rfl, ← of_seq, ← of_idN 3, of_eq_iff]
        exact AppendixD.qc_mcZ_anc_invol_2
      · by_cases h4 : n = 4
        · subst h4
          have hZ : qMcZ 4 (by omega) = AppendixD4.mcZ3 := rfl
          rw [hZ]; exact AppendixD4.eq166 (hIH 2 (by omega)) (hIH 3 (by omega))
        · have hn5 : 5 ≤ n := by omega
          set Z := qMcZ n (by omega)
          set g1 := embBot3 n (by omega) AppendixD3.ZX012
          set g3 := embBot3 n (by omega) AppendixD3.XZ012
          set sw02 := embBot3 n (by omega) AppendixD3.s02
          set m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
          set g2 := sw02 * m2 * sw02
          have hZ_CZ02 : Z * embBot3 n (by omega) AppendixD3.CZ02 =
              embBot3 n (by omega) AppendixD3.CZ02 * Z := by
            set s := qSwap n (n - 3) (by omega)
            have hcz : embBot3 n (by omega) AppendixD3.CZ02 = s * qCZ n (n - 2) (by omega) * s := by
              rw [show s = embBot3 n (by omega) AppendixD3.s01 from (embBot3_s01 (n := n) (by omega)).symm,
                  show qCZ n (n - 2) (by omega) = embBot3 n (by omega) AppendixD3.CZ12 from (embBot3_CZ12 (n := n) (by omega)).symm]
              simp only [← map_mul]; congr 1
              exact AppendixD4.eq3_of_rep (hIH 3 (by omega))
                (AppendixD4.rep_q3_emb02 rep_q2_CZ)
                (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_emb01 rep_q2_swap)
                  (AppendixD4.rep_q3_emb12 rep_q2_CZ)) (AppendixD4.rep_q3_emb01 rep_q2_swap)) (by decide)
            have hs2 : s * s = 1 := qSwap_sq (by omega)
            have h275 : s * Z * s = Z := eq275 n (by omega) hIH
            have h273 : Z * qCZ n (n - 2) (by omega) = qCZ n (n - 2) (by omega) * Z :=
              eq273 n (by omega) hIH
            rw [hcz]
            calc Z * (s * qCZ n (n - 2) (by omega) * s)
                = (s * Z * s) * (s * qCZ n (n - 2) (by omega) * s) := by rw [h275]
              _ = s * Z * (s * s) * qCZ n (n - 2) (by omega) * s := by simp only [mul_assoc]
              _ = s * (Z * qCZ n (n - 2) (by omega)) * s := by rw [hs2, mul_one]; simp only [mul_assoc]
              _ = s * (qCZ n (n - 2) (by omega) * Z) * s := by rw [h273]
              _ = s * qCZ n (n - 2) (by omega) * (s * s) * Z * s := by rw [hs2, mul_one]; simp only [mul_assoc]
              _ = (s * qCZ n (n - 2) (by omega) * s) * (s * Z * s) := by simp only [mul_assoc]
              _ = (s * qCZ n (n - 2) (by omega) * s) * Z := by rw [h275]
          have hZ_CH12 : Z * qCH n (n - 2) (by omega) = qCH n (n - 2) (by omega) * Z :=
            eq298 n (by omega) hIH
          have hZ_g3 : Z * g3 = g3 * Z := by
            have hg3 : g3 = qCH n (n - 2) (by omega) * embBot3 n (by omega) AppendixD3.CZ02 *
                qCH n (n - 2) (by omega) * embBot3 n (by omega) AppendixD3.CZ02 := by
              dsimp only [g3]; rw [AppendixD3.XZ012_eq]
              simp only [map_mul, embBot3_CH12 (n := n) (by omega)]
            rw [hg3]
            exact (((Commute.mul_right hZ_CH12 hZ_CZ02).mul_right hZ_CH12).mul_right hZ_CZ02)
          have hg3_g1 : g3 * g1 = 1 := by
            simp only [g3, g1, ← map_mul, AppendixD3.eq118, map_one]
          have hg1_g3 : g1 * g3 = 1 := by
            simp only [g3, g1, ← map_mul, AppendixD3.eq117, map_one]
          have hg2_sq : g2 * g2 = 1 := by
            have hsw_sq : sw02 * sw02 = 1 := by simp only [sw02, ← map_mul, AppendixD3.s02_sq, map_one]
            have hm2_sq : m2 * m2 = 1 := by
              dsimp only [m2]; rw [← map_mul, ← map_one (embTop n (by omega))]; congr 1
              obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 2 := ⟨n - 3, by omega⟩
              have hsub : ∀ m, m = k + 2 → (hm : 1 ≤ m) → qMcZ m hm * qMcZ m hm = 1 := by
                rintro _ rfl _
                have hZ_blk : (qMcZ (k + 2) (by omega)).evalMat =
                    blockN k 2 (fun q => if q.val = 2 ^ k - 1 then matMcZAnc 1 else 1) :=
                  evalMat_qMcZ_blockN k 1
                apply eq_of_blockN (fun m hm => hIH m (by omega)) (m := k) (r := 2) (by omega)
                  (by rw [evalMat_mul, hZ_blk, blockN_mul])
                  (by rw [evalMat_one, ← blockN_one k 2])
                intro q; by_cases hq : q.val = 2 ^ k - 1
                · simp only [hq, ↓reduceIte]
                  exact FunRepresents.eq_of_funBeq (rep_matMcZAnc1.mul rep_matMcZAnc1) (FunRepresents.one 4) (by decide)
                · simp [hq]
              exact hsub (n - 1) hk (by omega)
            calc g2 * g2 = sw02 * m2 * (sw02 * sw02) * m2 * sw02 := by dsimp only [g2]; simp only [mul_assoc]
              _ = sw02 * (m2 * m2) * sw02 := by rw [hsw_sq, mul_one]; simp only [mul_assoc]
              _ = sw02 * sw02 := by rw [hm2_sq, mul_one]
              _ = 1 := hsw_sq
          have hU1 : Z = g2 * g3 * g2 * g1 := qMcZ_unfold n (by omega)
          have hU2 : Z = g2 * g1 * g2 * g3 := (qMcZ_unfold_alt n (by omega) hIH).symm
          calc Z * Z = Z * (g3 * g1) * Z := by rw [hg3_g1, mul_one]
            _ = (Z * g3) * g1 * Z := by simp only [mul_assoc]
            _ = g3 * Z * g1 * Z := by rw [hZ_g3]
            _ = g3 * (g2 * g1 * g2 * g3) * g1 * (g2 * g3 * g2 * g1) := by nth_rw 1 [hU2]; rw [hU1]
            _ = g3 * g2 * g1 * g2 * (g3 * g1) * g2 * g3 * g2 * g1 := by simp only [mul_assoc]
            _ = g3 * g2 * g1 * (g2 * g2) * g3 * g2 * g1 := by rw [hg3_g1, mul_one]; simp only [mul_assoc]
            _ = g3 * g2 * (g1 * g3) * g2 * g1 := by rw [hg2_sq, mul_one]; simp only [mul_assoc]
            _ = g3 * (g2 * g2) * g1 := by rw [hg1_g3, mul_one]; simp only [mul_assoc]
            _ = g3 * g1 := by rw [hg2_sq, mul_one]
            _ = 1 := hg3_g1

/-- **Equation `(312)_n`** (ALL `n ≥ 2`): `qMcH n * qMcH n = 1`! -/
theorem eq312 (n : ℕ) (hn : 2 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qMcH n (by omega) * qMcH n (by omega) = 1 := by
  by_cases h2 : n = 2
  · subst h2; unfold qMcH; rw [QCCirc.cast_rfl, ← of_seq, ← of_idN 2, of_eq_iff]
    exact AppendixD.qc_mcH_anc_invol_0
  · by_cases h3 : n = 3
    · subst h3; unfold qMcH; rw [QCCirc.cast_rfl, ← of_seq, ← of_idN 3, of_eq_iff]
      exact AppendixD.qc_mcH_anc_invol_1
    · rw [qMcH_unfold n (by omega)]
      set P := qPP n (n - 2) (by omega)
      set Z := qMcZ n (by omega)
      have hP2 : P * P = 1 := qPP_sq (by omega) (hIH 2 (by omega))
      have hZ2 : Z * Z = 1 := eq311 n (by omega) hIH
      calc P * Z * P * (P * Z * P) = P * Z * (P * P) * Z * P := by simp only [mul_assoc]
        _ = P * (Z * Z) * P := by rw [hP2, mul_one]; simp only [mul_assoc]
        _ = P * P := by rw [hZ2, mul_one]
        _ = 1 := hP2

/-- **Equation `(313)_n`** (ALL `n ≥ 4`, ALL `i + 2 ≤ n - 2`): swapping any two adjacent controls
fixes `qMcH n`! -/
theorem eq313 (n : ℕ) (hn : 4 ≤ n) (hIH : ∀ m < n, CompleteAt m)
    (i : ℕ) (hi : i + 2 ≤ n - 2) :
    qSwap n i (by omega) * qMcH n (by omega) * qSwap n i (by omega) = qMcH n (by omega) := by
  rw [qMcH_unfold n hn]
  set s := qSwap n i (by omega)
  set P := qPP n (n - 2) (by omega)
  set Z := qMcZ n (by omega)
  have hsP : s * P = P * s := by
    dsimp only [s, P]; unfold qSwap qPP; rw [sAdj_eq_place]
    exact placeHom_disjoint_comm (n := n) (k1 := i) (m1 := 2) (k2 := n - 2) (m2 := 2)
      (by omega) (by omega) q2_swap q2_PP
  calc s * (P * Z * P) * s = (s * P) * Z * (P * s) := by simp only [mul_assoc]
    _ = P * s * Z * (s * P) := by rw [hsP, ← hsP]
    _ = P * (s * Z * s) * P := by simp only [mul_assoc]
    _ = P * Z * P := by rw [eq307 n (by omega) hIH i (by omega)]

end AppendixDGeneral3

end Circ

end RealCliffordCH

end
