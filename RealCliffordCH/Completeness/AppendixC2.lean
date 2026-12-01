module

public import RealCliffordCH.Circuits.AppendixB
public import RealCliffordCH.Completeness.TwoQubit
public import RealCliffordCH.Algebraic.AppendixA2
public import Mathlib.Tactic

@[expose] public section

/-!
# Appendix C.2: Complete, Unconditional Proof of Lemma 7.5 (`D2` Soundness w.r.t. Figure 6)

This module proves **Lemma 7.5** (Appendix C.2, pp. 64–66 of Clément 2026) **unconditionally with
zero `sorry`s and zero custom axioms**:

```lean
theorem lemma_7_5 : Lemma7_5
  -- ∀ w1 w2 : WordG 4, GenG.EqvFig6 w1 w2 → QCEqv 2 (D2 w1) (D2 w2)
```

## Proof Architecture

1. By our unconditional proof of **Lemma A.1** (`GenG.EqvFig7.lemma_A_1` in `EquationalG.lean`,
   re-exported by `AppendixA2.lean`),
   every relation of Figure 6 (`EqvFig6`) is derivable from the 12-axiom Figure 7 theory (`EqvFig7`).
   On `N = 4`, Axiom `(d4*)` is vacuous (`6 ≤ 4` is false), leaving ONLY 11 axioms:
   `(a1*)`, `(a2)`, `(a3)`, `(b1*)`, `(b4*)`, `(b6*)`, `(c1)`, `(c5)`, `(d2)`, `(d3*)`, `(e2*)`.
2. Using the 2-qubit string-diagram calculus of **Appendix B** (`AppendixB.lean`), we prove that
   conjugation by `swap`, `I ⊗ X`, and `CNOT` acts as the exact permutations `(1 2)`, `(0 1)(2 3)`,
   and `(2 3)` on all `D2Gen` generators (`neg`, `X`, `H`).
3. Via the pure-associativity conjugation lemma `conj (conj x y) a = conj x (conj y (conj x a))`,
   this action lifts in one line each to `X ⊗ I`, `CNOT_top_white = X_{0,1}`, `CNOT_up = X_{1,3}`,
   `CNOT_up_bot_white = X_{0,2}`, and `(X⊗X) ∘ swap = X_{0,3}` — simultaneously discharging ALL
   cases of `(c1)`, `(c5)`, `(e2*)`, and `(d2)`!
4. Combined with `(a1*)`, `(a2)`, `(a3)`, `(b1*)`, `(b4*)`, `(b6*)`, and `(d3*)` (from Figure 4
   Equation `(11)` via `qc_d3_star_2q`), this proves `D2_eqvFig7`, hence **`lemma_7_5`**, and hence
   **unconditional 2-qubit completeness (`two_qubit_completeness_from_fig6`) depending ONLY on
   external Theorem 4.4 of [17] (`CompletenessFig6 4`)**!
-/

namespace RealCliffordCH

namespace Circ

namespace AppendixC2

open AppendixB

/-! ### Helper Lemmas: `D2` vs `QCEqv 2` and Conjugation Action Combinators -/

lemma D2_single (g : GenG 4) : QCEqv 2 (D2 [g]) (D2Gen g) :=
  id_right (hasType_D2Gen g)

lemma D2_pair (g1 g2 : GenG 4) : QCEqv 2 (D2 [g1, g2]) (.seq (D2Gen g1) (D2Gen g2)) :=
  seq_right (hasType_D2Gen g1) (D2_single g2)

lemma D2_of_eq_pair {g1 g2 h1 h2 : GenG 4}
    (h : QCEqv 2 (.seq (D2Gen g1) (D2Gen g2)) (.seq (D2Gen h1) (D2Gen h2))) :
    QCEqv 2 (D2 [g1, g2]) (D2 [h1, h2]) :=
  .trans (D2_pair g1 g2) (.trans h (D2_pair h1 h2).symm)

lemma D2_of_invol {g : GenG 4} (h : QCEqv 2 (.seq (D2Gen g) (D2Gen g)) (idN 2)) :
    QCEqv 2 (D2 [g, g]) (D2 []) :=
  .trans (D2_pair g g) h

/-- Pure-associativity conjugation nesting: `conj (conj x y) a = conj x (conj y (conj x a))`! -/
lemma conj_by_conj {n : ℕ} {x y a : Circ} (hx : HasType x n) (hy : HasType y n) (ha : HasType a n) :
    QCEqv n (conj (conj x y) a) (conj x (conj y (conj x a))) := by
  have hxy : HasType (.seq y x) n := .seq hy hx
  have h1 : QCEqv n (.seq (conj x y) (.seq a (conj x y)))
      (.seq x (.seq (.seq y x) (.seq a (.seq x (.seq y x))))) :=
    seq_assoc (.seq ha (hasType_conj hx hy)) hxy hx
  have h2 : QCEqv n (.seq (.seq y x) (.seq a (.seq x (.seq y x))))
      (.seq y (.seq x (.seq a (.seq x (.seq y x))))) :=
    seq_assoc (.seq ha (hasType_conj hx hy)) hx hy
  have h3 : QCEqv n (.seq a (.seq x (.seq y x))) (.seq (.seq a x) (.seq y x)) :=
    (seq_assoc hxy hx ha).symm
  have h4 : QCEqv n (.seq x (.seq (.seq a x) (.seq y x))) (.seq (conj x a) (.seq y x)) :=
    (seq_assoc hxy (.seq ha hx) hx).symm
  have h5 : QCEqv n (.seq (conj x a) (.seq y x)) (.seq (.seq (conj x a) y) x) :=
    (seq_assoc hx hy (hasType_conj hx ha)).symm
  have h6 : QCEqv n (.seq y (.seq (.seq (conj x a) y) x)) (.seq (conj y (conj x a)) x) :=
    (seq_assoc hx (.seq (hasType_conj hx ha) hy) hy).symm
  exact .trans h1 (seq_right hx (.trans h2 (.trans
    (seq_right hy (.trans (seq_right hx h3) (.trans h4 h5))) h6)))

/-- `conj (X ⊗ X) a = conj (X ⊗ I) (conj (I ⊗ X) a)`. -/
lemma conj_XX_eq {a : Circ} (ha : HasType a 2) :
    QCEqv 2 (conj (.par X X) a) (conj (.par X .id1) (conj (.par .id1 X) a)) := by
  have h1 : QCEqv 2 (.par X X) (.seq (.par X .id1) (.par .id1 X)) :=
    (par_top_bot_eq_par hasType_X hasType_X).symm
  have h2 : QCEqv 2 (.par X X) (.seq (.par .id1 X) (.par X .id1)) :=
    (par_bot_top_eq_par hasType_X hasType_X).symm
  have s1 : QCEqv 2 (conj (.par X X) a)
      (.seq (.seq (.par X .id1) (.par .id1 X)) (.seq a (.seq (.par .id1 X) (.par X .id1)))) :=
    .seq_cong (seq_right ha h2) h1
  have a1 := AppendixB.seq_assoc (.seq ha (.seq (.par .id1 hasType_X) (.par hasType_X .id1))) (.par .id1 hasType_X) (.par hasType_X .id1)
  have a2 := (AppendixB.seq_assoc (.par hasType_X .id1) (.par .id1 hasType_X) ha).symm
  have a3 := (AppendixB.seq_assoc (.par hasType_X .id1) (.seq ha (.par .id1 hasType_X)) (.par .id1 hasType_X)).symm
  exact .trans s1 (.trans a1 (seq_right (.par hasType_X .id1) (.trans (seq_right (.par .id1 hasType_X) a2) a3)))

/-- Clean equality helper: `D2Gen (.H u v huv)` is proof-irrelevant in `huv` and equals `D2Gen (.H u' v' huv')` when `u = u' ∧ v = v'`. -/
lemma D2Gen_H_congr {u v u' v' : Fin 4} {huv : u ≠ v} {huv' : u' ≠ v'}
    (hu : u = u') (hv : v = v') : D2Gen (.H u v huv) = D2Gen (.H u' v' huv') := by
  subst hu hv; rfl

lemma D2Gen_X_congr {u v u' v' : Fin 4} {huv : u ≠ v} {huv' : u' ≠ v'}
    (hu : u = u') (hv : v = v') : D2Gen (.X u v huv) = D2Gen (.X u' v' huv') := by
  subst hu hv; rfl

lemma D2Gen_X_symm (u v : Fin 4) (huv : u ≠ v) :
    D2Gen (.X u v huv) = D2Gen (.X v u huv.symm) := by
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | rfl

/-! ### Step 1: Involutions `(a1*)`, `(a2)`, `(a3)` on `Fin 4` -/

lemma D2_a1_star : QCEqv 2 (D2 [.neg 0, .neg 0]) (D2 []) :=
  D2_of_invol qc_CZ_both_white_invol

lemma D2Gen_X_invol (a b : Fin 4) (hab : a ≠ b) :
    QCEqv 2 (.seq (D2Gen (.X a b hab)) (D2Gen (.X a b hab))) (idN 2) := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  · exact qc_CNOT_top_white_invol
  · exact qc_CNOT_up_bot_white_invol
  · exact qc_X03_invol
  · exact qc_CNOT_top_white_invol
  · exact qc_swap_invol
  · exact qc_CNOT_up_invol
  · exact qc_CNOT_up_bot_white_invol
  · exact qc_swap_invol
  · exact qc_CNOT_invol
  · exact qc_X03_invol
  · exact qc_CNOT_up_invol
  · exact qc_CNOT_invol

lemma D2_a2 (a b : Fin 4) (hab : a ≠ b) : QCEqv 2 (D2 [.X a b hab, .X a b hab]) (D2 []) :=
  D2_of_invol (D2Gen_X_invol a b hab)

lemma D2Gen_H_invol (a b : Fin 4) (hab : a ≠ b) :
    QCEqv 2 (.seq (D2Gen (.H a b hab)) (D2Gen (.H a b hab))) (idN 2) := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  · exact qc_CH_top_white_invol
  · exact qc_CH_up_bot_white_invol
  · exact conj_invol qc_CNOT_up_invol qc_CH_top_white_invol
  · exact conj_invol qc_id_X_invol qc_CH_top_white_invol
  · exact conj_invol qc_CNOT_invol qc_CH_up_invol
  · exact qc_CH_up_invol
  · exact conj_invol qc_X_id_invol qc_CH_up_bot_white_invol
  · exact conj_invol qc_CNOT_up_invol qc_CH_invol
  · exact qc_CH_invol
  · -- (3, 0): chain 2 [CNOT_up, I⊗X, CH_top_white, I⊗X, CNOT_up]
    have h1 : QCEqv 2 (D2Gen (.H 3 0 (by decide))) (conj CNOT_up (conj (.par .id1 X) CH_top_white)) := by
      dsimp only [D2Gen, chain, List.foldl]
      have a1 := (seq_assoc hasType_CNOT_up (.par .id1 hasType_X) hasType_CH_top_white).symm
      have a2 := (seq_assoc hasType_CNOT_up (.seq hasType_CH_top_white (.par .id1 hasType_X)) (.par .id1 hasType_X)).symm
      exact seq_right hasType_CNOT_up (.trans (seq_right (.par .id1 hasType_X) a1) a2)
    exact .trans (.seq_cong h1 h1)
      (conj_invol qc_CNOT_up_invol (conj_invol qc_id_X_invol qc_CH_top_white_invol))
  · exact conj_invol qc_X_id_invol qc_CH_up_invol
  · exact conj_invol qc_id_X_invol qc_CH_invol

lemma D2_a3 (a b : Fin 4) (hab : a ≠ b) : QCEqv 2 (D2 [.H a b hab, .H a b hab]) (D2 []) :=
  D2_of_invol (D2Gen_H_invol a b hab)

/-! ### Step 2: Commutation Axioms `(b1*)`, `(b4*)`, `(b6*)` on `Fin 4` -/

lemma D2_b1_star : QCEqv 2 (D2 [.neg 0, .neg 1]) (D2 [.neg 1, .neg 0]) :=
  D2_of_eq_pair qc_CZ_both_white_comm_CZ_top_white

lemma D2_b4_star :
    QCEqv 2 (D2 [.neg 1, .H 0 2 (by decide)]) (D2 [.H 0 2 (by decide), .neg 1]) :=
  D2_of_eq_pair qc_CZ_top_white_comm_CH_up_bot_white

lemma D2_b6_star :
    QCEqv 2 (D2 [.H 0 1 (by decide), .H 2 3 (by decide)])
            (D2 [.H 2 3 (by decide), .H 0 1 (by decide)]) :=
  D2_of_eq_pair qc_CH_comm_CH_top_white.symm

/-! ### Step 3: Exact `S_4` Conjugation Action of `swap`, `I⊗X`, `X⊗I`, `CNOT` on ALL `D2Gen` Generators! -/

/-- Permutations on `Fin 4` corresponding to `swap`, `I ⊗ X`, `X ⊗ I`, `CNOT`. -/
def pSwap : Equiv.Perm (Fin 4) := Equiv.swap 1 2
def pIX   : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
def pXI   : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
def pCNOT : Equiv.Perm (Fin 4) := Equiv.swap 2 3

private lemma D2Gen_H30_eq :
    QCEqv 2 (D2Gen (.H 3 0 (by decide))) (conj CNOT_up (conj (.par .id1 X) CH_top_white)) := by
  dsimp only [D2Gen, chain, List.foldl]
  have a1 := (seq_assoc hasType_CNOT_up (.par .id1 hasType_X) hasType_CH_top_white).symm
  have a2 := (seq_assoc hasType_CNOT_up (.seq hasType_CH_top_white (.par .id1 hasType_X)) (.par .id1 hasType_X)).symm
  exact seq_right hasType_CNOT_up (.trans (seq_right (.par .id1 hasType_X) a1) a2)

/-- Helper: `conj (X ⊗ X) (conj CNOT_up a) = conj CNOT_up (conj (I ⊗ X) a)`! -/
private lemma conj_XX_CNOT_up {a : Circ} (ha : HasType a 2) :
    QCEqv 2 (conj (.par X X) (conj CNOT_up a)) (conj CNOT_up (conj (.par .id1 X) a)) := by
  have hcomm1 : QCEqv 2 (.seq (.par X X) CNOT_up) (.seq CNOT_up (.par .id1 X)) :=
    ((mul_invol_right_iff (.seq hasType_CNOT_up (.par .id1 hasType_X)) (.par hasType_X hasType_X)
      qc_CNOT_up_invol).mp
      (.trans (AppendixB.seq_assoc hasType_CNOT_up (.par .id1 hasType_X) hasType_CNOT_up)
        qc_CNOT_up_conj_id_X)).symm
  have hcomm2 : QCEqv 2 (.seq CNOT_up (.par X X)) (.seq (.par .id1 X) CNOT_up) := by
    have h1 := (mul_invol_left_iff (.seq (.par .id1 hasType_X) hasType_CNOT_up)
      (.par hasType_X hasType_X) qc_CNOT_up_invol).mp qc_CNOT_up_conj_id_X
    exact h1.symm
  -- ((X⊗X) ∘ (CNOT_up ∘ (a ∘ CNOT_up))) ∘ (X⊗X)
  -- = ((X⊗X) ∘ CNOT_up) ∘ (a ∘ (CNOT_up ∘ (X⊗X)))
  -- = (CNOT_up ∘ (I⊗X)) ∘ (a ∘ ((I⊗X) ∘ CNOT_up))
  -- = CNOT_up ∘ ((I⊗X) ∘ (a ∘ (I⊗X))) ∘ CNOT_up
  have s1 : QCEqv 2 (conj (.par X X) (conj CNOT_up a))
      (.seq (.seq (.par X X) CNOT_up) (.seq a (.seq CNOT_up (.par X X)))) := by
    have p1 := seq_assoc (.par hasType_X hasType_X) hasType_CNOT_up ha
    have p2 := seq_assoc (.par hasType_X hasType_X) (.seq ha hasType_CNOT_up) hasType_CNOT_up
    have p3 := (seq_assoc (.seq ha (.seq hasType_CNOT_up (.par hasType_X hasType_X))) hasType_CNOT_up (.par hasType_X hasType_X)).symm
    exact .trans (seq_right (.par hasType_X hasType_X) (.trans p2 (seq_right hasType_CNOT_up p1))) p3
  have s2 : QCEqv 2 (.seq (.seq CNOT_up (.par .id1 X)) (.seq a (.seq (.par .id1 X) CNOT_up)))
      (conj CNOT_up (conj (.par .id1 X) a)) := by
    have p1 := seq_assoc (.seq ha (.seq (.par .id1 hasType_X) hasType_CNOT_up)) (.par .id1 hasType_X) hasType_CNOT_up
    have p2 := (seq_assoc hasType_CNOT_up (.par .id1 hasType_X) ha).symm
    have p3 := (seq_assoc hasType_CNOT_up (.seq ha (.par .id1 hasType_X)) (.par .id1 hasType_X)).symm
    exact .trans p1 (seq_right hasType_CNOT_up (.trans (seq_right (.par .id1 hasType_X) p2) p3))
  exact .trans s1 (.trans (.seq_cong (seq_right ha hcomm2) hcomm1) s2)

/-- Helper: `conj CNOT (conj (X ⊗ I) a) = conj (X ⊗ X) (conj CNOT a)`! -/
private lemma conj_CNOT_X_id {a : Circ} (ha : HasType a 2) :
    QCEqv 2 (conj CNOT (conj (.par X .id1) a)) (conj (.par X X) (conj CNOT a)) := by
  have hcomm1 : QCEqv 2 (.seq CNOT (.par X .id1)) (.seq (.par X X) CNOT) :=
    (mul_invol_right_iff (.seq hasType_CNOT (.par hasType_X .id1)) (.par hasType_X hasType_X)
      qc_CNOT_invol).mp (.trans (seq_assoc hasType_CNOT (.par hasType_X .id1) hasType_CNOT) qc_CNOT_conj_X_id)
  have hcomm2 : QCEqv 2 (.seq (.par X .id1) CNOT) (.seq CNOT (.par X X)) :=
    (mul_invol_left_iff (.seq (.par hasType_X .id1) hasType_CNOT) (.par hasType_X hasType_X)
      qc_CNOT_invol).mp qc_CNOT_conj_X_id
  have s1 : QCEqv 2 (conj CNOT (conj (.par X .id1) a))
      (.seq (.seq CNOT (.par X .id1)) (.seq a (.seq (.par X .id1) CNOT))) := by
    have p1 := seq_assoc hasType_CNOT (.par hasType_X .id1) ha
    have p2 := seq_assoc hasType_CNOT (.seq ha (.par hasType_X .id1)) (.par hasType_X .id1)
    have p3 := (seq_assoc (.seq ha (.seq (.par hasType_X .id1) hasType_CNOT)) (.par hasType_X .id1) hasType_CNOT).symm
    exact .trans (seq_right hasType_CNOT (.trans p2 (seq_right (.par hasType_X .id1) p1))) p3
  have s2 : QCEqv 2 (.seq (.seq (.par X X) CNOT) (.seq a (.seq CNOT (.par X X))))
      (conj (.par X X) (conj CNOT a)) := by
    have p1 := seq_assoc (.seq ha (.seq hasType_CNOT (.par hasType_X hasType_X))) hasType_CNOT (.par hasType_X hasType_X)
    have p2 := (seq_assoc (.par hasType_X hasType_X) hasType_CNOT ha).symm
    have p3 := (seq_assoc (.par hasType_X hasType_X) (.seq ha hasType_CNOT) hasType_CNOT).symm
    exact .trans p1 (seq_right (.par hasType_X hasType_X) (.trans (seq_right hasType_CNOT p2) p3))
  exact .trans s1 (.trans (.seq_cong (seq_right ha hcomm2) hcomm1) s2)

/-- Helper: `conj (CNOT_up ∘ CNOT) CH = ...` — actually `conj CNOT (conj CNOT_up a) = conj swap (conj CNOT a)`! -/
private lemma conj_CNOT_CNOT_up {a : Circ} (ha : HasType a 2) :
    QCEqv 2 (conj CNOT (conj CNOT_up a)) (conj .swap (conj CNOT a)) := by
  have hcs : QCEqv 2 (.seq CNOT CNOT_up) (.seq .swap CNOT) :=
    (mul_invol_right_iff (.seq hasType_CNOT hasType_CNOT_up) .swap qc_CNOT_invol).mp
      (.trans (seq_assoc hasType_CNOT hasType_CNOT_up hasType_CNOT) qc_CNOT_CNOT_up_CNOT)
  have hsc : QCEqv 2 (.seq CNOT_up CNOT) (.seq CNOT .swap) :=
    (mul_invol_left_iff (.seq hasType_CNOT_up hasType_CNOT) .swap qc_CNOT_invol).mp
      qc_CNOT_CNOT_up_CNOT
  have s1 : QCEqv 2 (conj CNOT (conj CNOT_up a))
      (.seq (.seq CNOT CNOT_up) (.seq a (.seq CNOT_up CNOT))) := by
    have p1 := seq_assoc hasType_CNOT hasType_CNOT_up ha
    have p2 := seq_assoc hasType_CNOT (.seq ha hasType_CNOT_up) hasType_CNOT_up
    have p3 := (seq_assoc (.seq ha (.seq hasType_CNOT_up hasType_CNOT)) hasType_CNOT_up hasType_CNOT).symm
    exact .trans (seq_right hasType_CNOT (.trans p2 (seq_right hasType_CNOT_up p1))) p3
  have s2 : QCEqv 2 (.seq (.seq .swap CNOT) (.seq a (.seq CNOT .swap)))
      (conj .swap (conj CNOT a)) := by
    have p1 := seq_assoc (.seq ha (.seq hasType_CNOT .swap)) hasType_CNOT .swap
    have p2 := (seq_assoc .swap hasType_CNOT ha).symm
    have p3 := (seq_assoc .swap (.seq ha hasType_CNOT) hasType_CNOT).symm
    exact .trans p1 (seq_right .swap (.trans (seq_right hasType_CNOT p2) p3))
  exact .trans s1 (.trans (.seq_cong (seq_right ha hsc) hcs) s2)

/-- Swap-conjugate of `conj_CNOT_CNOT_up`: `conj CNOT_up (conj CNOT a) = conj swap (conj CNOT_up a)`
and equivalently `conj CNOT_up (conj CNOT a) = conj CNOT (conj swap a)`! -/
private lemma conj_CNOT_up_CNOT {a : Circ} (ha : HasType a 2) :
    QCEqv 2 (conj CNOT_up (conj CNOT a)) (conj CNOT (conj .swap a)) := by
  have h1 : QCEqv 2 (.seq CNOT_up CNOT) (.seq CNOT .swap) :=
    (mul_invol_left_iff (.seq hasType_CNOT_up hasType_CNOT) .swap qc_CNOT_invol).mp
      qc_CNOT_CNOT_up_CNOT
  have h2 : QCEqv 2 (.seq CNOT CNOT_up) (.seq .swap CNOT) :=
    (mul_invol_right_iff (.seq hasType_CNOT hasType_CNOT_up) .swap qc_CNOT_invol).mp
      (.trans (seq_assoc hasType_CNOT hasType_CNOT_up hasType_CNOT) qc_CNOT_CNOT_up_CNOT)
  have s1 : QCEqv 2 (conj CNOT_up (conj CNOT a))
      (.seq (.seq CNOT_up CNOT) (.seq a (.seq CNOT CNOT_up))) := by
    have p1 := seq_assoc hasType_CNOT_up hasType_CNOT ha
    have p2 := seq_assoc hasType_CNOT_up (.seq ha hasType_CNOT) hasType_CNOT
    have p3 := (seq_assoc (.seq ha (.seq hasType_CNOT hasType_CNOT_up)) hasType_CNOT hasType_CNOT_up).symm
    exact .trans (seq_right hasType_CNOT_up (.trans p2 (seq_right hasType_CNOT p1))) p3
  have s2 : QCEqv 2 (.seq (.seq CNOT .swap) (.seq a (.seq .swap CNOT)))
      (conj CNOT (conj .swap a)) := by
    have p1 := seq_assoc (.seq ha (.seq .swap hasType_CNOT)) .swap hasType_CNOT
    have p2 := (seq_assoc hasType_CNOT .swap ha).symm
    have p3 := (seq_assoc hasType_CNOT (.seq ha .swap) .swap).symm
    exact .trans p1 (seq_right hasType_CNOT (.trans (seq_right .swap p2) p3))
  exact .trans s1 (.trans (.seq_cong (seq_right ha h2) h1) s2)

/-- Helper: `conj (I⊗X) (conj (X⊗I) a) = conj (X⊗I) (conj (I⊗X) a)` (since `I⊗X` commutes with `X⊗I`)! -/
private lemma conj_IX_XI {a : Circ} (ha : HasType a 2) :
    QCEqv 2 (conj (.par .id1 X) (conj (.par X .id1) a)) (conj (.par X .id1) (conj (.par .id1 X) a)) := by
  have h1 : QCEqv 2 (conj (.par .id1 X) (conj (.par X .id1) a)) (conj (.par X X) a) := by
    have s1 := (par_bot_top_eq_par hasType_X hasType_X).symm
    have s2 := (par_top_bot_eq_par hasType_X hasType_X).symm
    have p1 := AppendixB.seq_assoc (.seq ha (.seq (.par hasType_X .id1) (.par .id1 hasType_X))) (.par hasType_X .id1) (.par .id1 hasType_X)
    have p2 := (AppendixB.seq_assoc (.par .id1 hasType_X) (.par hasType_X .id1) ha).symm
    have p3 := (AppendixB.seq_assoc (.par .id1 hasType_X) (.seq ha (.par hasType_X .id1)) (.par hasType_X .id1)).symm
    exact (QCEqv.trans (.seq_cong (seq_right ha s2) s1)
      (.trans p1 (seq_right (.par .id1 hasType_X) (.trans (seq_right (.par hasType_X .id1) p2) p3)))).symm
  exact .trans h1 (conj_XX_eq ha)

/-- Helper: `conj swap (conj (I⊗X) a) = conj (X⊗I) (conj swap a)`. -/
private lemma conj_swap_IX {a : Circ} (ha : HasType a 2) :
    QCEqv 2 (conj .swap (conj (.par .id1 X) a)) (conj (.par X .id1) (conj .swap a)) := by
  have a1 := (conj_seq (.par .id1 hasType_X) (.seq ha (.par .id1 hasType_X)) qc_swap_invol).symm
  have a2 := (conj_seq ha (.par .id1 hasType_X) qc_swap_invol).symm
  exact .trans a1 (.trans (seq_right (hasType_conj .swap (.par .id1 hasType_X)) a2)
    (.seq_cong (.seq_cong (swap_conj_bot hasType_X) (.refl (hasType_conj .swap ha))) (swap_conj_bot hasType_X)))

/-- Helper: `conj swap (conj CNOT_up a) = conj CNOT (conj swap a)`. -/
private lemma conj_swap_CNOT_up {a : Circ} (ha : HasType a 2) :
    QCEqv 2 (conj .swap (conj CNOT_up a)) (conj CNOT (conj .swap a)) := by
  have a1 := (conj_seq hasType_CNOT_up (.seq ha hasType_CNOT_up) qc_swap_invol).symm
  have a2 := (conj_seq ha hasType_CNOT_up qc_swap_invol).symm
  exact .trans a1 (.trans (seq_right (hasType_conj .swap hasType_CNOT_up) a2)
    (.seq_cong (.seq_cong (conj_conj_self hasType_CNOT qc_swap_invol) (.refl (hasType_conj .swap ha)))
      (conj_conj_self hasType_CNOT qc_swap_invol)))

/-- Helper: `conj CNOT (conj (I⊗X) a) = conj (I⊗X) (conj CNOT a)`. -/
private lemma conj_CNOT_IX {a : Circ} (ha : HasType a 2) :
    QCEqv 2 (conj CNOT (conj (.par .id1 X) a)) (conj (.par .id1 X) (conj CNOT a)) := by
  have h1 := (conj_seq (.par .id1 hasType_X) (.seq ha (.par .id1 hasType_X)) qc_CNOT_invol).symm
  have h2 := (conj_seq ha (.par .id1 hasType_X) qc_CNOT_invol).symm
  have hc : QCEqv 2 (conj CNOT (.par .id1 X)) (.par .id1 X) :=
    conj_of_comm_invol qc_CNOT_invol qc_CNOT_comm_id_X.symm
  exact .trans h1 (.trans (seq_right (hasType_conj hasType_CNOT (.par .id1 hasType_X)) h2)
    (.seq_cong (.seq_cong hc (.refl (hasType_conj hasType_CNOT ha))) hc))

/-! #### 3A. Action of `swap`, `I⊗X`, `X⊗I`, `CNOT` on `D2Gen (.H u v)` -/

lemma conj_swap_D2H (u v : Fin 4) (huv : u ≠ v) :
    QCEqv 2 (conj .swap (D2Gen (.H u v huv)))
      (D2Gen (.H (pSwap u) (pSwap v) (fun h => huv (pSwap.injective h)))) := by
  have hH30 : QCEqv 2 (conj .swap (D2Gen (.H 3 0 (by decide)))) (D2Gen (.H 3 0 (by decide))) := by
    have s1 := conj_eq .swap D2Gen_H30_eq
    have s2 := conj_swap_CNOT_up (hasType_conj (.par .id1 hasType_X) hasType_CH_top_white)
    have s3 := conj_eq hasType_CNOT (conj_swap_IX hasType_CH_top_white)
    have s4 := conj_eq hasType_CNOT (conj_eq (.par hasType_X .id1) qc_swap_CH_top_white_swap)
    have s5 := conj_CNOT_X_id hasType_CH_up_bot_white
    have s6 := conj_eq (.par hasType_X hasType_X) qc_CNOT_conj_CH_up_bot_white
    have s7 := conj_XX_CNOT_up hasType_CH_top_white
    exact .trans s1 (.trans s2 (.trans s3 (.trans s4 (.trans s5 (.trans s6 (.trans s7 D2Gen_H30_eq.symm))))))
  fin_cases u <;> fin_cases v <;> try exact absurd rfl huv
  · -- (0, 1) -> (0, 2)
    exact qc_swap_CH_top_white_swap
  · -- (0, 2) -> (0, 1)
    exact qc_swap_CH_up_bot_white_swap
  · -- (0, 3) -> (0, 3)
    exact .trans (conj_swap_CNOT_up hasType_CH_top_white)
      (.trans (conj_eq hasType_CNOT qc_swap_CH_top_white_swap) qc_CNOT_conj_CH_up_bot_white)
  · -- (1, 0) -> (2, 0)
    exact .trans (conj_swap_IX hasType_CH_top_white) (conj_eq (.par hasType_X .id1) qc_swap_CH_top_white_swap)
  · -- (1, 2) -> (2, 1)
    exact conj_symm_invol qc_swap_invol (conj_swap_CNOT_up .CH)
  · -- (1, 3) -> (2, 3)
    exact conj_conj_self .CH qc_swap_invol
  · -- (2, 0) -> (1, 0)
    exact conj_symm_invol qc_swap_invol
      (.trans (conj_swap_IX hasType_CH_top_white) (conj_eq (.par hasType_X .id1) qc_swap_CH_top_white_swap))
  · -- (2, 1) -> (1, 2)
    exact conj_swap_CNOT_up .CH
  · -- (2, 3) -> (1, 3)
    exact .refl hasType_CH_up
  · -- (3, 0) -> (3, 0)
    exact hH30
  · -- (3, 1) -> (3, 2)
    exact conj_symm_invol qc_swap_invol (conj_swap_IX .CH)
  · -- (3, 2) -> (3, 1)
    exact conj_swap_IX .CH

lemma conj_IX_D2H (u v : Fin 4) (huv : u ≠ v) :
    QCEqv 2 (conj (.par .id1 X) (D2Gen (.H u v huv)))
      (D2Gen (.H (pIX u) (pIX v) (fun h => huv (pIX.injective h)))) := by
  -- Preprove the two nontrivial pairs: (0, 3) ↔ (1, 2) and (2, 1) ↔ (3, 0)!
  have h03 : QCEqv 2 (conj (.par .id1 X) (conj CNOT_up CH_top_white)) (conj CNOT CH_up) := by
    have t1 : QCEqv 2 (conj (.par .id1 X) (conj CNOT_up CH_top_white))
        (conj CNOT_up (conj (.par X X) CH_top_white)) := by
      have hcomm1 : QCEqv 2 (.seq (.par .id1 X) CNOT_up) (.seq CNOT_up (.par X X)) :=
        (mul_invol_left_iff (.seq (.par .id1 hasType_X) hasType_CNOT_up) (.par hasType_X hasType_X)
          qc_CNOT_up_invol).mp qc_CNOT_up_conj_id_X
      have hcomm2 : QCEqv 2 (.seq CNOT_up (.par .id1 X)) (.seq (.par X X) CNOT_up) :=
        (mul_invol_right_iff (.seq hasType_CNOT_up (.par .id1 hasType_X)) (.par hasType_X hasType_X)
          qc_CNOT_up_invol).mp (.trans (seq_assoc hasType_CNOT_up (.par .id1 hasType_X) hasType_CNOT_up) qc_CNOT_up_conj_id_X)
      have p1 := seq_assoc (.par .id1 hasType_X) hasType_CNOT_up hasType_CH_top_white
      have p2 := seq_assoc (.par .id1 hasType_X) (.seq hasType_CH_top_white hasType_CNOT_up) hasType_CNOT_up
      have p3 := (seq_assoc (.seq hasType_CH_top_white (.seq hasType_CNOT_up (.par .id1 hasType_X))) hasType_CNOT_up (.par .id1 hasType_X)).symm
      have q1 := seq_assoc (.seq hasType_CH_top_white (.seq (.par hasType_X hasType_X) hasType_CNOT_up)) (.par hasType_X hasType_X) hasType_CNOT_up
      have q2 := (seq_assoc hasType_CNOT_up (.par hasType_X hasType_X) hasType_CH_top_white).symm
      have q3 := (seq_assoc hasType_CNOT_up (.seq hasType_CH_top_white (.par hasType_X hasType_X)) (.par hasType_X hasType_X)).symm
      exact .trans (seq_right (.par .id1 hasType_X) (.trans p2 (seq_right hasType_CNOT_up p1)))
        (.trans p3 (.trans (.seq_cong (seq_right hasType_CH_top_white hcomm2) hcomm1)
          (.trans q1 (seq_right hasType_CNOT_up (.trans (seq_right (.par hasType_X hasType_X) q2) q3)))))
    have t2 : QCEqv 2 (conj (.par X X) CH_top_white) (conj (.par .id1 X) .CH) :=
      .trans (conj_XX_eq hasType_CH_top_white)
        (.trans (conj_IX_XI hasType_CH_top_white).symm
          (conj_eq (.par .id1 hasType_X) (conj_conj_self .CH qc_X_id_invol)))
    exact .trans t1 (.trans (conj_eq hasType_CNOT_up (.trans t2 qc_CNOT_conj_CH.symm))
      (conj_CNOT_up_CNOT .CH))
  have h21 : QCEqv 2 (conj (.par .id1 X) (conj CNOT_up .CH)) (D2Gen (.H 3 0 (by decide))) := by
    have hcomm1 : QCEqv 2 (.seq (.par .id1 X) CNOT_up) (.seq CNOT_up (.par X X)) :=
      (mul_invol_left_iff (.seq (.par .id1 hasType_X) hasType_CNOT_up) (.par hasType_X hasType_X)
        qc_CNOT_up_invol).mp qc_CNOT_up_conj_id_X
    have hcomm2 : QCEqv 2 (.seq CNOT_up (.par .id1 X)) (.seq (.par X X) CNOT_up) :=
      (mul_invol_right_iff (.seq hasType_CNOT_up (.par .id1 hasType_X)) (.par hasType_X hasType_X)
        qc_CNOT_up_invol).mp (.trans (seq_assoc hasType_CNOT_up (.par .id1 hasType_X) hasType_CNOT_up) qc_CNOT_up_conj_id_X)
    have p1 := seq_assoc (.par .id1 hasType_X) hasType_CNOT_up .CH
    have p2 := seq_assoc (.par .id1 hasType_X) (.seq .CH hasType_CNOT_up) hasType_CNOT_up
    have p3 := (seq_assoc (.seq .CH (.seq hasType_CNOT_up (.par .id1 hasType_X))) hasType_CNOT_up (.par .id1 hasType_X)).symm
    have q1 := seq_assoc (.seq .CH (.seq (.par hasType_X hasType_X) hasType_CNOT_up)) (.par hasType_X hasType_X) hasType_CNOT_up
    have q2 := (seq_assoc hasType_CNOT_up (.par hasType_X hasType_X) .CH).symm
    have q3 := (seq_assoc hasType_CNOT_up (.seq .CH (.par hasType_X hasType_X)) (.par hasType_X hasType_X)).symm
    have t1 : QCEqv 2 (conj (.par .id1 X) (conj CNOT_up .CH)) (conj CNOT_up (conj (.par X X) .CH)) :=
      .trans (seq_right (.par .id1 hasType_X) (.trans p2 (seq_right hasType_CNOT_up p1)))
        (.trans p3 (.trans (.seq_cong (seq_right .CH hcomm2) hcomm1)
          (.trans q1 (seq_right hasType_CNOT_up (.trans (seq_right (.par hasType_X hasType_X) q2) q3)))))
    have t2 : QCEqv 2 (conj (.par X X) .CH) (conj (.par .id1 X) CH_top_white) :=
      .trans (conj_XX_eq .CH) (conj_IX_XI .CH).symm
    exact .trans t1 (.trans (conj_eq hasType_CNOT_up t2) D2Gen_H30_eq.symm)
  fin_cases u <;> fin_cases v <;> try exact absurd rfl huv
  · -- (0, 1) -> (1, 0)
    exact .refl (hasType_conj (.par .id1 hasType_X) hasType_CH_top_white)
  · -- (0, 2) -> (1, 3)
    exact conj_conj_self hasType_CH_up qc_id_X_invol
  · -- (0, 3) -> (1, 2)
    exact h03
  · -- (1, 0) -> (0, 1)
    exact conj_conj_self hasType_CH_top_white qc_id_X_invol
  · -- (1, 2) -> (0, 3)
    exact conj_symm_invol qc_id_X_invol h03
  · -- (1, 3) -> (0, 2)
    exact .refl hasType_CH_up_bot_white
  · -- (2, 0) -> (3, 1)
    exact .trans (conj_IX_XI hasType_CH_up_bot_white)
      (conj_eq (.par hasType_X .id1) (conj_conj_self hasType_CH_up qc_id_X_invol))
  · -- (2, 1) -> (3, 0)
    exact h21
  · -- (2, 3) -> (3, 2)
    exact .refl (hasType_conj (.par .id1 hasType_X) .CH)
  · -- (3, 0) -> (2, 1)
    exact conj_symm_invol qc_id_X_invol h21
  · -- (3, 1) -> (2, 0)
    exact conj_IX_XI hasType_CH_up
  · -- (3, 2) -> (2, 3)
    exact conj_conj_self .CH qc_id_X_invol

/-- **ZERO-CASE-SPLIT** action of `X ⊗ I` on ALL 12 `D2Gen (.H u v)`, deduced from `swap` + `I ⊗ X`! -/
lemma conj_XI_D2H (u v : Fin 4) (huv : u ≠ v) :
    QCEqv 2 (conj (.par X .id1) (D2Gen (.H u v huv)))
      (D2Gen (.H (pXI u) (pXI v) (fun h => huv (pXI.injective h)))) := by
  have hconj : QCEqv 2 (.par X .id1) (conj .swap (.par .id1 X)) := (swap_conj_bot hasType_X).symm
  have h1 := conj_congr hconj (.refl (hasType_D2Gen (.H u v huv)))
  have h2 := conj_by_conj .swap (.par .id1 hasType_X) (hasType_D2Gen (.H u v huv))
  have h3 := conj_eq .swap (conj_eq (.par .id1 hasType_X) (conj_swap_D2H u v huv))
  have h1' : pSwap u ≠ pSwap v := fun h => huv (pSwap.injective h)
  have h2' : pIX (pSwap u) ≠ pIX (pSwap v) := fun h => h1' (pIX.injective h)
  have h4 := conj_eq .swap (conj_IX_D2H (pSwap u) (pSwap v) h1')
  have h5 := conj_swap_D2H (pIX (pSwap u)) (pIX (pSwap v)) h2'
  have hperm : ∀ x : Fin 4, pSwap (pIX (pSwap x)) = pXI x := by decide
  rw [D2Gen_H_congr (huv' := fun h => huv (pXI.injective h)) (hperm u) (hperm v)] at h5
  exact .trans h1 (.trans h2 (.trans h3 (.trans h4 h5)))

/-- Action of `CNOT` (`2 ↔ 3`) on ALL 12 `D2Gen (.H u v)`! -/
lemma conj_CNOT_D2H (u v : Fin 4) (huv : u ≠ v) :
    QCEqv 2 (conj CNOT (D2Gen (.H u v huv)))
      (D2Gen (.H (pCNOT u) (pCNOT v) (fun h => huv (pCNOT.injective h)))) := by
  have h21 : QCEqv 2 (conj CNOT (conj CNOT_up .CH)) (conj (.par X .id1) CH_up) :=
    .trans (conj_CNOT_CNOT_up .CH) (.trans (conj_eq .swap qc_CNOT_conj_CH) (conj_swap_IX .CH))
  have h20 : QCEqv 2 (conj CNOT (conj (.par X .id1) CH_up_bot_white)) (D2Gen (.H 3 0 (by decide))) :=
    .trans (conj_CNOT_X_id hasType_CH_up_bot_white)
      (.trans (conj_eq (.par hasType_X hasType_X) qc_CNOT_conj_CH_up_bot_white)
        (.trans (conj_XX_CNOT_up hasType_CH_top_white) D2Gen_H30_eq.symm))
  fin_cases u <;> fin_cases v <;> try exact absurd rfl huv
  · -- (0, 1) -> (0, 1)
    exact conj_of_comm_invol qc_CNOT_invol qc_CNOT_comm_CH_top_white.symm
  · -- (0, 2) -> (0, 3)
    exact qc_CNOT_conj_CH_up_bot_white
  · -- (0, 3) -> (0, 2)
    exact conj_symm_invol qc_CNOT_invol qc_CNOT_conj_CH_up_bot_white
  · -- (1, 0) -> (1, 0)
    exact .trans (conj_CNOT_IX hasType_CH_top_white)
      (conj_eq (.par .id1 hasType_X) (conj_of_comm_invol qc_CNOT_invol qc_CNOT_comm_CH_top_white.symm))
  · -- (1, 2) -> (1, 3)
    exact conj_conj_self hasType_CH_up qc_CNOT_invol
  · -- (1, 3) -> (1, 2)
    exact .refl (hasType_conj hasType_CNOT hasType_CH_up)
  · -- (2, 0) -> (3, 0)
    exact h20
  · -- (2, 1) -> (3, 1)
    exact h21
  · -- (2, 3) -> (3, 2)
    exact qc_CNOT_conj_CH
  · -- (3, 0) -> (2, 0)
    exact conj_symm_invol qc_CNOT_invol h20
  · -- (3, 1) -> (2, 1)
    exact conj_symm_invol qc_CNOT_invol h21
  · -- (3, 2) -> (2, 3)
    exact conj_symm_invol qc_CNOT_invol qc_CNOT_conj_CH

/-- **Master Theorem for ALL Transposition Conjugations of `D2Gen (.H u v)`**:
For EVERY `p ≠ q` and `u ≠ v` in `Fin 4`,
`conj (D2Gen (.X p q)) (D2Gen (.H u v)) = D2Gen (.H (swap p q u) (swap p q v))`! -/
theorem D2_conj_X_H (p q : Fin 4) (hpq : p ≠ q) (u v : Fin 4) (huv : u ≠ v) :
    QCEqv 2 (conj (D2Gen (.X p q hpq)) (D2Gen (.H u v huv)))
      (D2Gen (.H (Equiv.swap p q u) (Equiv.swap p q v) (fun h => huv ((Equiv.swap p q).injective h)))) := by
  -- Helper: lift conjugation along `D2Gen (.X p q) = conj G K`!
  have hlift : ∀ {G K : Circ} (hG : HasType G 2) (hK : HasType K 2)
      (πG πK : Equiv.Perm (Fin 4))
      (actG : ∀ a b (hab : a ≠ b), QCEqv 2 (conj G (D2Gen (.H a b hab)))
        (D2Gen (.H (πG a) (πG b) (fun h => hab (πG.injective h)))))
      (actK : ∀ a b (hab : a ≠ b), QCEqv 2 (conj K (D2Gen (.H a b hab)))
        (D2Gen (.H (πK a) (πK b) (fun h => hab (πK.injective h)))))
      (heq : QCEqv 2 (D2Gen (.X p q hpq)) (conj G K))
      (hperm : ∀ x : Fin 4, πG (πK (πG x)) = Equiv.swap p q x),
      QCEqv 2 (conj (D2Gen (.X p q hpq)) (D2Gen (.H u v huv)))
        (D2Gen (.H (Equiv.swap p q u) (Equiv.swap p q v) (fun h => huv ((Equiv.swap p q).injective h)))) := by
    intro G K hG hK πG πK actG actK heq hperm
    have s1 := conj_congr heq (.refl (hasType_D2Gen (.H u v huv)))
    have s2 := conj_by_conj hG hK (hasType_D2Gen (.H u v huv))
    have s3 := conj_eq hG (conj_eq hK (actG u v huv))
    have h1 : πG u ≠ πG v := fun h => huv (πG.injective h)
    have h2 : πK (πG u) ≠ πK (πG v) := fun h => h1 (πK.injective h)
    have s4 := conj_eq hG (actK (πG u) (πG v) h1)
    have s5 := actG (πK (πG u)) (πK (πG v)) h2
    rw [D2Gen_H_congr (huv' := fun h => huv ((Equiv.swap p q).injective h)) (hperm u) (hperm v)] at s5
    exact .trans s1 (.trans s2 (.trans s3 (.trans s4 s5)))
  -- Also derive action of CNOT_top_white = conj (X⊗I) CNOT and CNOT_up = conj swap CNOT!
  have act_ctw : ∀ a b (hab : a ≠ b), QCEqv 2 (conj CNOT_top_white (D2Gen (.H a b hab)))
      (D2Gen (.H (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) (fun h => hab ((Equiv.swap 0 1).injective h)))) := by
    intro a b hab
    have s1 := conj_by_conj (.par hasType_X .id1) hasType_CNOT (hasType_D2Gen (.H a b hab))
    have s2 := conj_eq (.par hasType_X .id1) (conj_eq hasType_CNOT (conj_XI_D2H a b hab))
    have h1 : pXI a ≠ pXI b := fun h => hab (pXI.injective h)
    have h2 : pCNOT (pXI a) ≠ pCNOT (pXI b) := fun h => h1 (pCNOT.injective h)
    have s3 := conj_eq (.par hasType_X .id1) (conj_CNOT_D2H (pXI a) (pXI b) h1)
    have s4 := conj_XI_D2H (pCNOT (pXI a)) (pCNOT (pXI b)) h2
    have hp : ∀ x : Fin 4, pXI (pCNOT (pXI x)) = Equiv.swap 0 1 x := by decide
    rw [D2Gen_H_congr (huv' := fun h => hab ((Equiv.swap 0 1).injective h)) (hp a) (hp b)] at s4
    exact .trans s1 (.trans s2 (.trans s3 s4))
  have act_cup : ∀ a b (hab : a ≠ b), QCEqv 2 (conj CNOT_up (D2Gen (.H a b hab)))
      (D2Gen (.H (Equiv.swap 1 3 a) (Equiv.swap 1 3 b) (fun h => hab ((Equiv.swap 1 3).injective h)))) := by
    intro a b hab
    have s1 := conj_by_conj .swap hasType_CNOT (hasType_D2Gen (.H a b hab))
    have s2 := conj_eq .swap (conj_eq hasType_CNOT (conj_swap_D2H a b hab))
    have h1 : pSwap a ≠ pSwap b := fun h => hab (pSwap.injective h)
    have h2 : pCNOT (pSwap a) ≠ pCNOT (pSwap b) := fun h => h1 (pCNOT.injective h)
    have s3 := conj_eq .swap (conj_CNOT_D2H (pSwap a) (pSwap b) h1)
    have s4 := conj_swap_D2H (pCNOT (pSwap a)) (pCNOT (pSwap b)) h2
    have hp : ∀ x : Fin 4, pSwap (pCNOT (pSwap x)) = Equiv.swap 1 3 x := by decide
    rw [D2Gen_H_congr (huv' := fun h => hab ((Equiv.swap 1 3).injective h)) (hp a) (hp b)] at s4
    exact .trans s1 (.trans s2 (.trans s3 s4))
  fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
  · -- (0, 1): CNOT_top_white
    exact act_ctw u v huv
  · -- (0, 2): CNOT_up_bot_white = conj (I⊗X) CNOT_up
    exact hlift (.par .id1 hasType_X) hasType_CNOT_up pIX (Equiv.swap 1 3)
      conj_IX_D2H act_cup (.refl hasType_CNOT_up_bot_white) (by decide)
  · -- (0, 3): (X⊗X) ∘ swap = conj CNOT_up CNOT_top_white
    exact hlift hasType_CNOT_up hasType_CNOT_top_white (Equiv.swap 1 3) (Equiv.swap 0 1)
      act_cup act_ctw qc_CNOT_up_conj_CNOT_top_white.symm (by decide)
  · -- (1, 0): CNOT_top_white
    have hp : ∀ x : Fin 4, Equiv.swap (0 : Fin 4) 1 x = Equiv.swap 1 0 x := by decide
    have h1 := act_ctw u v huv
    rw [D2Gen_H_congr (huv' := fun h => huv ((Equiv.swap 1 0).injective h)) (hp u) (hp v)] at h1
    exact h1
  · -- (1, 2): swap
    exact conj_swap_D2H u v huv
  · -- (1, 3): CNOT_up
    exact act_cup u v huv
  · -- (2, 0): CNOT_up_bot_white
    exact hlift (.par .id1 hasType_X) hasType_CNOT_up pIX (Equiv.swap 1 3)
      conj_IX_D2H act_cup (.refl hasType_CNOT_up_bot_white) (by decide)
  · -- (2, 1): swap
    have hp : ∀ x : Fin 4, pSwap x = Equiv.swap (2 : Fin 4) 1 x := by decide
    have h1 := conj_swap_D2H u v huv
    rw [D2Gen_H_congr (huv' := fun h => huv ((Equiv.swap 2 1).injective h)) (hp u) (hp v)] at h1
    exact h1
  · -- (2, 3): CNOT
    exact conj_CNOT_D2H u v huv
  · -- (3, 0): (X⊗X) ∘ swap
    exact hlift hasType_CNOT_up hasType_CNOT_top_white (Equiv.swap 1 3) (Equiv.swap 0 1)
      act_cup act_ctw qc_CNOT_up_conj_CNOT_top_white.symm (by decide)
  · -- (3, 1): CNOT_up
    have hp : ∀ x : Fin 4, Equiv.swap (1 : Fin 4) 3 x = Equiv.swap 3 1 x := by decide
    have h1 := act_cup u v huv
    rw [D2Gen_H_congr (huv' := fun h => huv ((Equiv.swap 3 1).injective h)) (hp u) (hp v)] at h1
    exact h1
  · -- (3, 2): CNOT
    have hp : ∀ x : Fin 4, pCNOT x = Equiv.swap (3 : Fin 4) 2 x := by decide
    have h1 := conj_CNOT_D2H u v huv
    rw [D2Gen_H_congr (huv' := fun h => huv ((Equiv.swap 3 2).injective h)) (hp u) (hp v)] at h1
    exact h1

/-- **ALL 24 cases of Figure 7 Axiom `(c5)`** in 3 lines from `D2_conj_X_H`! -/
lemma D2_c5 (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    QCEqv 2 (D2 [.H a c hac, .X b c hbc]) (D2 [.X b c hbc, .H a b hab]) := by
  have h1 := D2_conj_X_H b c hbc a c hac
  have hne : Equiv.swap b c a ≠ Equiv.swap b c c := fun h => hac ((Equiv.swap b c).injective h)
  have h2 : D2Gen (.H (Equiv.swap b c a) (Equiv.swap b c c) hne) = D2Gen (.H a b hab) :=
    D2Gen_H_congr (Equiv.swap_apply_of_ne_of_ne hab hac) (Equiv.swap_apply_right b c)
  rw [h2] at h1
  have h3 : QCEqv 2 (.seq (D2Gen (.H a c hac)) (D2Gen (.X b c hbc)))
      (.seq (D2Gen (.X b c hbc)) (D2Gen (.H a b hab))) :=
    (mul_invol_left_iff (.seq (hasType_D2Gen (.H a c hac)) (hasType_D2Gen (.X b c hbc)))
      (hasType_D2Gen (.H a b hab)) (D2Gen_X_invol b c hbc)).mp h1
  exact D2_of_eq_pair h3

/-- **ALL 12 cases of Figure 7 Axiom `(e2*)`** in 3 lines from `D2_conj_X_H`! -/
lemma D2_e2_star (a b : Fin 4) (hab : a ≠ b) :
    QCEqv 2 (D2 [.H b a hab.symm, .X a b hab]) (D2 [.X a b hab, .H a b hab]) := by
  have h1 := D2_conj_X_H a b hab b a hab.symm
  have hne : Equiv.swap a b b ≠ Equiv.swap a b a := fun h => hab.symm ((Equiv.swap a b).injective h)
  have h2 : D2Gen (.H (Equiv.swap a b b) (Equiv.swap a b a) hne) = D2Gen (.H a b hab) :=
    D2Gen_H_congr (Equiv.swap_apply_right a b) (Equiv.swap_apply_left a b)
  rw [h2] at h1
  have h3 : QCEqv 2 (.seq (D2Gen (.H b a hab.symm)) (D2Gen (.X a b hab)))
      (.seq (D2Gen (.X a b hab)) (D2Gen (.H a b hab))) :=
    (mul_invol_left_iff (.seq (hasType_D2Gen (.H b a hab.symm)) (hasType_D2Gen (.X a b hab)))
      (hasType_D2Gen (.H a b hab)) (D2Gen_X_invol a b hab)).mp h1
  exact D2_of_eq_pair h3

/-! #### 3B. Action of `X_{p,q}` on `D2Gen (.neg u)` and `D2Gen (.X u v)` → ALL `(c1)` and `(d2)`! -/

lemma conj_swap_D2neg (u : Fin 4) :
    QCEqv 2 (conj .swap (D2Gen (.neg u))) (D2Gen (.neg (pSwap u))) := by
  fin_cases u
  · exact qc_swap_CZ_both_white_swap
  · exact qc_swap_CZ_top_white_swap
  · exact qc_swap_CZ_bot_white_swap
  · exact qc_swap_CZ_swap

lemma conj_IX_D2neg (u : Fin 4) :
    QCEqv 2 (conj (.par .id1 X) (D2Gen (.neg u))) (D2Gen (.neg (pIX u))) := by
  fin_cases u
  · exact qc_id_X_CZ_both_white
  · exact qc_id_X_CZ_top_white
  · exact conj_conj_self .CZ qc_id_X_invol
  · exact .refl hasType_CZ_bot_white

lemma conj_XI_D2neg (u : Fin 4) :
    QCEqv 2 (conj (.par X .id1) (D2Gen (.neg u))) (D2Gen (.neg (pXI u))) := by
  fin_cases u
  · exact qc_X_id_CZ_both_white
  · exact conj_conj_self .CZ qc_X_id_invol
  · exact qc_X_id_CZ_bot_white
  · exact .refl hasType_CZ_top_white

lemma conj_CNOT_D2neg (u : Fin 4) :
    QCEqv 2 (conj CNOT (D2Gen (.neg u))) (D2Gen (.neg (pCNOT u))) := by
  fin_cases u
  · -- 0 -> 0: CZ_both_white = conj (I⊗X) CZ_top_white, and CNOT commutes with both!
    have h1 := conj_eq hasType_CNOT qc_id_X_CZ_top_white.symm
    have h2 := conj_CNOT_IX hasType_CZ_top_white
    have h3 := conj_eq (.par .id1 hasType_X) (conj_of_comm_invol qc_CNOT_invol qc_CNOT_comm_CZ_top_white.symm)
    exact .trans h1 (.trans h2 (.trans h3 qc_id_X_CZ_top_white))
  · -- 1 -> 1: CNOT commutes with CZ_top_white
    exact conj_of_comm_invol qc_CNOT_invol qc_CNOT_comm_CZ_top_white.symm
  · -- 2 -> 3
    exact conj_symm_invol qc_CNOT_invol qc_CNOT_conj_CZ
  · -- 3 -> 2
    exact qc_CNOT_conj_CZ

/-- **Master Theorem for ALL Transposition Conjugations of `D2Gen (.neg u)`**:
`conj (D2Gen (.X p q)) (D2Gen (.neg u)) = D2Gen (.neg (swap p q u))`! -/
theorem D2_conj_X_neg (p q : Fin 4) (hpq : p ≠ q) (u : Fin 4) :
    QCEqv 2 (conj (D2Gen (.X p q hpq)) (D2Gen (.neg u))) (D2Gen (.neg (Equiv.swap p q u))) := by
  have hlift : ∀ {G K : Circ} (hG : HasType G 2) (hK : HasType K 2)
      (πG πK : Equiv.Perm (Fin 4))
      (actG : ∀ a, QCEqv 2 (conj G (D2Gen (.neg a))) (D2Gen (.neg (πG a))))
      (actK : ∀ a, QCEqv 2 (conj K (D2Gen (.neg a))) (D2Gen (.neg (πK a))))
      (heq : QCEqv 2 (D2Gen (.X p q hpq)) (conj G K))
      (hperm : πG (πK (πG u)) = Equiv.swap p q u),
      QCEqv 2 (conj (D2Gen (.X p q hpq)) (D2Gen (.neg u))) (D2Gen (.neg (Equiv.swap p q u))) := by
    intro G K hG hK πG πK actG actK heq hperm
    exact .trans (conj_congr heq (.refl (hasType_D2Gen (.neg u))))
      (.trans (conj_by_conj hG hK (hasType_D2Gen (.neg u)))
        (.trans (conj_eq hG (conj_eq hK (actG u)))
          (.trans (conj_eq hG (actK (πG u))) (by simpa [hperm] using actG (πK (πG u))))))
  have act_ctw : ∀ a, QCEqv 2 (conj CNOT_top_white (D2Gen (.neg a))) (D2Gen (.neg (Equiv.swap 0 1 a))) := by
    intro a
    have hp : pXI (pCNOT (pXI a)) = Equiv.swap 0 1 a := by revert a; decide
    exact .trans (conj_by_conj (.par hasType_X .id1) hasType_CNOT (hasType_D2Gen (.neg a)))
      (.trans (conj_eq (.par hasType_X .id1) (conj_eq hasType_CNOT (conj_XI_D2neg a)))
        (.trans (conj_eq (.par hasType_X .id1) (conj_CNOT_D2neg (pXI a))) (by simpa [hp] using conj_XI_D2neg (pCNOT (pXI a)))))
  have act_cup : ∀ a, QCEqv 2 (conj CNOT_up (D2Gen (.neg a))) (D2Gen (.neg (Equiv.swap 1 3 a))) := by
    intro a
    have hp : pSwap (pCNOT (pSwap a)) = Equiv.swap 1 3 a := by revert a; decide
    exact .trans (conj_by_conj .swap hasType_CNOT (hasType_D2Gen (.neg a)))
      (.trans (conj_eq .swap (conj_eq hasType_CNOT (conj_swap_D2neg a)))
        (.trans (conj_eq .swap (conj_CNOT_D2neg (pSwap a))) (by simpa [hp] using conj_swap_D2neg (pCNOT (pSwap a)))))
  fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
  · exact act_ctw u
  · exact hlift (.par .id1 hasType_X) hasType_CNOT_up pIX (Equiv.swap 1 3)
      conj_IX_D2neg act_cup (.refl hasType_CNOT_up_bot_white) (by fin_cases u <;> decide)
  · exact hlift hasType_CNOT_up hasType_CNOT_top_white (Equiv.swap 1 3) (Equiv.swap 0 1)
      act_cup act_ctw qc_CNOT_up_conj_CNOT_top_white.symm (by fin_cases u <;> decide)
  · have hp : Equiv.swap (0 : Fin 4) 1 u = Equiv.swap 1 0 u := by fin_cases u <;> decide
    simpa [D2Gen, hp] using act_ctw u
  · exact conj_swap_D2neg u
  · exact act_cup u
  · exact hlift (.par .id1 hasType_X) hasType_CNOT_up pIX (Equiv.swap 1 3)
      conj_IX_D2neg act_cup (.refl hasType_CNOT_up_bot_white) (by fin_cases u <;> decide)
  · have hp : pSwap u = Equiv.swap (2 : Fin 4) 1 u := by fin_cases u <;> decide
    simpa [D2Gen, hp] using conj_swap_D2neg u
  · exact conj_CNOT_D2neg u
  · exact hlift hasType_CNOT_up hasType_CNOT_top_white (Equiv.swap 1 3) (Equiv.swap 0 1)
      act_cup act_ctw qc_CNOT_up_conj_CNOT_top_white.symm (by fin_cases u <;> decide)
  · have hp : Equiv.swap (1 : Fin 4) 3 u = Equiv.swap 3 1 u := by fin_cases u <;> decide
    simpa [D2Gen, hp] using act_cup u
  · have hp : pCNOT u = Equiv.swap (3 : Fin 4) 2 u := by fin_cases u <;> decide
    simpa [D2Gen, hp] using conj_CNOT_D2neg u

/-- **ALL 12 cases of Figure 7 Axiom `(c1)`** in 2 lines from `D2_conj_X_neg`! -/
lemma D2_c1 (a b : Fin 4) (hab : a ≠ b) :
    QCEqv 2 (D2 [.neg a, .X a b hab]) (D2 [.X a b hab, .neg b]) := by
  have h1 := D2_conj_X_neg a b hab a
  rw [Equiv.swap_apply_left] at h1
  have h2 : QCEqv 2 (.seq (D2Gen (.neg a)) (D2Gen (.X a b hab)))
      (.seq (D2Gen (.X a b hab)) (D2Gen (.neg b))) :=
    (mul_invol_left_iff (.seq (hasType_D2Gen (.neg a)) (hasType_D2Gen (.X a b hab)))
      (hasType_D2Gen (.neg b)) (D2Gen_X_invol a b hab)).mp h1
  exact D2_of_eq_pair h2

/-! #### 3C. ALL 12 Cases of Figure 7 Axiom `(d2)` (via Conjugation of `(2, 3)`)! -/

/-- Helper: conjugation of `D2Gen (.X u v)` by `swap`, `I⊗X`, `X⊗I`, `CNOT_up` (for lifting `d2`)! -/
private lemma conj_swap_X03 :
    QCEqv 2 (conj .swap (.seq (.par X X) .swap)) (.seq (.par X X) .swap) := by
  have h1 := (conj_seq (.par hasType_X hasType_X) .swap qc_swap_invol).symm
  have hsw : QCEqv 2 (conj .swap .swap) .swap :=
    conj_of_comm_invol qc_swap_invol (.refl (.seq .swap .swap))
  exact .trans h1 (.seq_cong hsw (swap_conj_both hasType_X hasType_X))

private lemma conj_XI_CNOT_up_bot_white :
    QCEqv 2 (conj (.par X .id1) CNOT_up_bot_white) CNOT_up_bot_white := by
  have h1 := (conj_seq (.par .id1 hasType_X) (.seq hasType_CNOT_up (.par .id1 hasType_X)) qc_X_id_invol).symm
  have h2 := (conj_seq hasType_CNOT_up (.par .id1 hasType_X) qc_X_id_invol).symm
  have hX : QCEqv 2 (conj (.par X .id1) (.par .id1 X)) (.par .id1 X) :=
    conj_of_comm_invol qc_X_id_invol (par_comm_11 hasType_X hasType_X).symm
  have hC : QCEqv 2 (conj (.par X .id1) CNOT_up) CNOT_up :=
    conj_of_comm_invol qc_X_id_invol qc_CNOT_up_comm_X_id
  exact .trans h1 (.trans (seq_right (hasType_conj (.par hasType_X .id1) (.par .id1 hasType_X)) h2)
    (.seq_cong (.seq_cong hX hC) hX))

private lemma conj_IX_CNOT_top_white :
    QCEqv 2 (conj (.par .id1 X) CNOT_top_white) CNOT_top_white := by
  have h1 := conj_eq .swap conj_XI_CNOT_up_bot_white
  have a1 := (conj_seq (.par hasType_X .id1) (.seq hasType_CNOT_up_bot_white (.par hasType_X .id1)) qc_swap_invol).symm
  have a2 := (conj_seq hasType_CNOT_up_bot_white (.par hasType_X .id1) qc_swap_invol).symm
  have hL : QCEqv 2 (conj .swap (conj (.par X .id1) CNOT_up_bot_white))
      (conj (.par .id1 X) CNOT_top_white) :=
    .trans a1 (.trans (seq_right (hasType_conj .swap (.par hasType_X .id1)) a2)
      (.seq_cong (.seq_cong (swap_conj_top hasType_X) qc_swap_CNOT_up_bot_white_swap) (swap_conj_top hasType_X)))
  exact .trans hL.symm (.trans h1 qc_swap_CNOT_up_bot_white_swap)

/-- Helper: conjugate `d2` relation `negB ∘ H = H ∘ X` by an involution `G`! -/
private lemma d2_conj {G neg1 H1 X1 neg2 H2 X2 : Circ}
    (hG : QCEqv 2 (.seq G G) (idN 2))
    (hd : QCEqv 2 (.seq neg1 H1) (.seq H1 X1))
    (hneg : QCEqv 2 (conj G neg1) neg2)
    (hH : QCEqv 2 (conj G H1) H2)
    (hX : QCEqv 2 (conj G X1) X2) :
    QCEqv 2 (.seq neg2 H2) (.seq H2 X2) := by
  have hG1 : HasType G 2 := hasType_seq_left hG.hasType_both.1
  have hn1 : HasType neg1 2 := hasType_seq_right hd.hasType_both.1
  have hH1 : HasType H1 2 := hasType_seq_left hd.hasType_both.1
  have hX1 : HasType X1 2 := hasType_seq_left hd.hasType_both.2
  exact .trans (.seq_cong hH.symm hneg.symm)
    (.trans (conj_seq hn1 hH1 hG)
      (.trans (conj_eq hG1 hd)
        (.trans (conj_seq hH1 hX1 hG).symm (.seq_cong hX hH))))

/-- **ALL 12 cases of Figure 7 Axiom `(d2)`**! -/
lemma D2_d2 (a b : Fin 4) (hab : a ≠ b) :
    QCEqv 2 (D2 [.neg b, .H a b hab]) (D2 [.H a b hab, .X a b hab]) := by
  -- Base (2, 3): CZ ∘ CH = CH ∘ CNOT
  have d23 : QCEqv 2 (.seq .CZ .CH) (.seq .CH CNOT) := qc_CZ_CH_eq_CH_CNOT
  -- (0, 1): conj (X⊗I) of (2, 3)
  have d01 : QCEqv 2 (.seq CZ_top_white CH_top_white) (.seq CH_top_white CNOT_top_white) :=
    d2_conj qc_X_id_invol d23 (.refl hasType_CZ_top_white) (.refl hasType_CH_top_white)
      (.refl hasType_CNOT_top_white)
  -- (1, 3): conj swap of (2, 3)
  have d13 : QCEqv 2 (.seq .CZ CH_up) (.seq CH_up CNOT_up) :=
    d2_conj qc_swap_invol d23 qc_swap_CZ_swap (.refl hasType_CH_up) (.refl hasType_CNOT_up)
  -- (0, 2): conj (I⊗X) of (1, 3)
  have d02 : QCEqv 2 (.seq CZ_bot_white CH_up_bot_white) (.seq CH_up_bot_white CNOT_up_bot_white) :=
    d2_conj qc_id_X_invol d13 (.refl hasType_CZ_bot_white) (.refl hasType_CH_up_bot_white)
      (.refl hasType_CNOT_up_bot_white)
  -- (3, 2): conj (I⊗X) of (2, 3)
  have d32 : QCEqv 2 (.seq CZ_bot_white (conj (.par .id1 X) .CH))
      (.seq (conj (.par .id1 X) .CH) CNOT) :=
    d2_conj qc_id_X_invol d23 (.refl hasType_CZ_bot_white)
      (.refl (hasType_conj (.par .id1 hasType_X) .CH))
      (conj_of_comm_invol qc_id_X_invol qc_CNOT_comm_id_X)
  -- (1, 0): conj (I⊗X) of (0, 1)
  have d10 : QCEqv 2 (.seq CZ_both_white (conj (.par .id1 X) CH_top_white))
      (.seq (conj (.par .id1 X) CH_top_white) CNOT_top_white) :=
    d2_conj qc_id_X_invol d01 qc_id_X_CZ_top_white
      (.refl (hasType_conj (.par .id1 hasType_X) hasType_CH_top_white)) conj_IX_CNOT_top_white
  -- (3, 1): conj (X⊗I) of (1, 3)
  have d31 : QCEqv 2 (.seq CZ_top_white (conj (.par X .id1) CH_up))
      (.seq (conj (.par X .id1) CH_up) CNOT_up) :=
    d2_conj qc_X_id_invol d13 (.refl hasType_CZ_top_white)
      (.refl (hasType_conj (.par hasType_X .id1) hasType_CH_up))
      (conj_of_comm_invol qc_X_id_invol qc_CNOT_up_comm_X_id)
  -- (2, 0): conj (X⊗I) of (0, 2)
  have d20 : QCEqv 2 (.seq CZ_both_white (conj (.par X .id1) CH_up_bot_white))
      (.seq (conj (.par X .id1) CH_up_bot_white) CNOT_up_bot_white) :=
    d2_conj qc_X_id_invol d02 qc_X_id_CZ_bot_white
      (.refl (hasType_conj (.par hasType_X .id1) hasType_CH_up_bot_white)) conj_XI_CNOT_up_bot_white
  -- (2, 1): conj CNOT_up of (2, 3)
  have d21 : QCEqv 2 (.seq CZ_top_white (conj CNOT_up .CH))
      (.seq (conj CNOT_up .CH) .swap) :=
    d2_conj qc_CNOT_up_invol d23 qc_CNOT_up_conj_CZ (.refl (hasType_conj hasType_CNOT_up .CH))
      qc_CNOT_up_CNOT_CNOT_up
  -- (1, 2): conj CNOT of (1, 3)
  have d12 : QCEqv 2 (.seq CZ_bot_white (conj CNOT CH_up))
      (.seq (conj CNOT CH_up) .swap) :=
    d2_conj qc_CNOT_invol d13 qc_CNOT_conj_CZ (.refl (hasType_conj hasType_CNOT hasType_CH_up))
      qc_CNOT_CNOT_up_CNOT
  -- (0, 3): conj CNOT_up of (0, 1)
  have d03 : QCEqv 2 (.seq .CZ (conj CNOT_up CH_top_white))
      (.seq (conj CNOT_up CH_top_white) (.seq (.par X X) .swap)) :=
    d2_conj qc_CNOT_up_invol d01 (conj_symm_invol qc_CNOT_up_invol qc_CNOT_up_conj_CZ)
      (.refl (hasType_conj hasType_CNOT_up hasType_CH_top_white)) qc_CNOT_up_conj_CNOT_top_white
  -- (3, 0): conj CNOT_up of (1, 0)
  have hcup_cbw : QCEqv 2 (conj CNOT_up CZ_both_white) CZ_both_white := by
    have h := D2_conj_X_neg 1 3 (by decide) 0
    have h0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
    simpa [D2Gen, h0] using h
  have d30 : QCEqv 2 (.seq CZ_both_white (D2Gen (.H 3 0 (by decide))))
      (.seq (D2Gen (.H 3 0 (by decide))) (.seq (.par X X) .swap)) :=
    d2_conj qc_CNOT_up_invol d10 hcup_cbw D2Gen_H30_eq.symm qc_CNOT_up_conj_CNOT_top_white
  apply D2_of_eq_pair
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  · exact d01
  · exact d02
  · exact d03
  · exact d10
  · exact d12
  · exact d13
  · exact d20
  · exact d21
  · exact d23
  · exact d30
  · exact d31
  · exact d32

/-! ### Step 4: Figure 7 Axiom `(d3*)` on `Fin 4` (from `qc_d3_star_2q` / Eq `(11)`) -/

lemma D2_d3_star :
    QCEqv 2 (D2 (GenG.d3StarLhs4.map (GenG.liftGen (le_refl 4))))
            (D2 (GenG.d3StarRhs4.map (GenG.liftGen (le_refl 4)))) := by
  -- Evaluate D2 on d3StarLhs4 = [H01, H02, H13, H01, neg0, neg1, H02, H13]
  -- and d3StarRhs4 = [H02, H13, H01, neg0, neg1, H02, H13, H01]!
  have hH0213 : QCEqv 2 (.seq CH_up_bot_white CH_up) (.par .H .id1) := qc_CH_up_bot_white_CH_up
  have hneg01 : QCEqv 2 (.seq CZ_both_white CZ_top_white) (.par Z_white .id1) :=
    qc_CZ_both_white_CZ_top_white
  have hL : QCEqv 2 (D2 (GenG.d3StarLhs4.map (GenG.liftGen (le_refl 4))))
      (.seq CH_top_white (.seq (.par .H .id1) (.seq CH_top_white (.seq (.par Z_white .id1) (.par .H .id1))))) := by
    simp only [GenG.d3StarLhs4, List.map, GenG.liftGen, D2, D2Gen]
    have h8 : QCEqv 2 (.seq CH_up_bot_white (.seq CH_up (idN 2))) (.par .H .id1) :=
      .trans (seq_right hasType_CH_up_bot_white (id_right hasType_CH_up)) hH0213
    have h67 : QCEqv 2 (.seq CZ_both_white (.seq CZ_top_white (.par .H .id1)))
        (.seq (.par Z_white .id1) (.par .H .id1)) :=
      .trans (seq_assoc (.par .H .id1) hasType_CZ_top_white hasType_CZ_both_white).symm
        (seq_left (.par .H .id1) hneg01)
    have h23 : QCEqv 2 (.seq CH_up_bot_white (.seq CH_up
        (.seq CH_top_white (.seq (.par Z_white .id1) (.par .H .id1)))))
        (.seq (.par .H .id1) (.seq CH_top_white (.seq (.par Z_white .id1) (.par .H .id1)))) :=
      .trans (seq_assoc (.seq hasType_CH_top_white (.seq (.par hasType_Z_white .id1) (.par .H .id1)))
        hasType_CH_up hasType_CH_up_bot_white).symm
        (seq_left (.seq hasType_CH_top_white (.seq (.par hasType_Z_white .id1) (.par .H .id1))) hH0213)
    exact seq_right hasType_CH_top_white
      (.trans (seq_right hasType_CH_up_bot_white (seq_right hasType_CH_up
        (seq_right hasType_CH_top_white (.trans (seq_right hasType_CZ_both_white
          (seq_right hasType_CZ_top_white h8)) h67)))) h23)
  have hR : QCEqv 2 (D2 (GenG.d3StarRhs4.map (GenG.liftGen (le_refl 4))))
      (.seq (.par .H .id1) (.seq CH_top_white (.seq (.par Z_white .id1) (.seq (.par .H .id1) CH_top_white)))) := by
    simp only [GenG.d3StarRhs4, List.map, GenG.liftGen, D2, D2Gen]
    have h8 : QCEqv 2 (.seq CH_top_white (idN 2)) CH_top_white := id_right hasType_CH_top_white
    have h67 : QCEqv 2 (.seq CH_up_bot_white (.seq CH_up CH_top_white))
        (.seq (.par .H .id1) CH_top_white) :=
      .trans (seq_assoc hasType_CH_top_white hasType_CH_up hasType_CH_up_bot_white).symm
        (seq_left hasType_CH_top_white hH0213)
    have h45 : QCEqv 2 (.seq CZ_both_white (.seq CZ_top_white (.seq (.par .H .id1) CH_top_white)))
        (.seq (.par Z_white .id1) (.seq (.par .H .id1) CH_top_white)) :=
      .trans (seq_assoc (.seq (.par .H .id1) hasType_CH_top_white) hasType_CZ_top_white hasType_CZ_both_white).symm
        (seq_left (.seq (.par .H .id1) hasType_CH_top_white) hneg01)
    have h12 : QCEqv 2 (.seq CH_up_bot_white (.seq CH_up
        (.seq CH_top_white (.seq (.par Z_white .id1) (.seq (.par .H .id1) CH_top_white)))))
        (.seq (.par .H .id1) (.seq CH_top_white (.seq (.par Z_white .id1) (.seq (.par .H .id1) CH_top_white)))) :=
      .trans (seq_assoc (.seq hasType_CH_top_white (.seq (.par hasType_Z_white .id1)
          (.seq (.par .H .id1) hasType_CH_top_white))) hasType_CH_up hasType_CH_up_bot_white).symm
        (seq_left (.seq hasType_CH_top_white (.seq (.par hasType_Z_white .id1)
          (.seq (.par .H .id1) hasType_CH_top_white))) hH0213)
    exact .trans (seq_right hasType_CH_up_bot_white (seq_right hasType_CH_up
      (seq_right hasType_CH_top_white (.trans (seq_right hasType_CZ_both_white
        (seq_right hasType_CZ_top_white (.trans (seq_right hasType_CH_up_bot_white
          (seq_right hasType_CH_up h8)) h67))) h45)))) h12
  exact .trans hL (.trans qc_d3_star_2q hR.symm)

/-! ### Step 5: Main Theorems — `D2_eqvFig7`, `lemma_7_5`, and Unconditional 2-Qubit Completeness! -/

/-- `D2` sends every Figure 7 equivalence on `Fin 4` to a `QCEqv 2` proof! -/
theorem D2_eqvFig7 {w1 w2 : WordG 4} (h : GenG.EqvFig7 w1 w2) : QCEqv 2 (D2 w1) (D2 w2) := by
  induction h with
  | refl w => exact .refl (hasType_D2 w)
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cong _ _ ih1 ih2 =>
    exact .trans (.prop (D2_append _ _)) (.trans (.seq_cong ih2 ih1) (.prop (D2_append _ _).symm))
  | a1_star _ => exact D2_a1_star
  | a2 a b hab => exact D2_a2 a b hab
  | a3 a b hab => exact D2_a3 a b hab
  | b1_star _ => exact D2_b1_star
  | b4_star _ => exact D2_b4_star
  | b6_star _ => exact D2_b6_star
  | c1 a b hab => exact D2_c1 a b hab
  | c5 a b c hab hac hbc => exact D2_c5 a b c hab hac hbc
  | d2 a b hab => exact D2_d2 a b hab
  | d3_star _ => exact D2_d3_star
  | d4_star h6 => exact absurd h6 (by omega)
  | e2_star a b hab => exact D2_e2_star a b hab

/-- **LEMMA 7.5 (Appendix C.2 — PROVED UNCONDITIONALLY WITH ZERO `sorry`s!)**:
For ALL words `w1, w2 ∈ 𝒢_4*`, if `w1 ≈ w2` in Figure 6 (`EqvFig6`), then `QC ⊢ D2(w1) = D2(w2)`! -/
theorem lemma_7_5 : Lemma7_5 := fun _ _ h =>
  D2_eqvFig7 (GenG.EqvFig7.lemma_A_1 h)

/-- **Two-Qubit Completeness (Lemma 7.6) Depending ONLY on External Theorem 4.4 of [17]!**
Zero internal hypotheses remaining on 2 qubits! -/
theorem two_qubit_completeness_from_fig6 (hComp4 : GenG.CompletenessFig6 4) : CompleteAt 2 :=
  lemma_7_6_two_qubit_completeness hComp4 lemma_7_5

end AppendixC2

end Circ

end RealCliffordCH

end
