module

public import RealCliffordCH.Algebraic.EquationalG
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic

@[expose] public section

/-!
# Appendix A.2: Complete Proof of Lemma A.1 & Proposition 4.8 (`EqvFig6 ↔ EqvFig7`)

This module gives a **complete, unconditional, zero-`sorry`** formalization of Appendix A.2
(Lemma A.1 and Proposition 4.8) of Clément (2026), proving that every relation of Figure 6
(`EqvFig6`, Fang–Heunen–Kaarsgaard [17]) is derivable from the simplified 12-axiom theory of
Figure 7 (`EqvFig7`) in every dimension `N : ℕ`:

1. **Disjoint commutation laws without any `b*` axioms**:
   - `derives_b2`: `(-1)_[a] X_[b,c] ≈ X_[b,c] (-1)_[a]`
   - `derives_b3`: `X_[a,b] X_[c,d] ≈ X_[c,d] X_[a,b]`
   - `derives_b5`: `X_[a,b] H_[c,d] ≈ H_[c,d] X_[a,b]`
2. **Symmetric-Group Permutation Invariance (`rename_perm`)**:
   For every permutation `σ : Equiv.Perm (Fin N)`, `EqvFig7 u v → EqvFig7 (renameWord σ u) (renameWord σ v)`.
3. **Lifted commutation & Hadamard-phase laws**:
   - `derives_b1`, `derives_b4`, `derives_b6` (via `rename_perm` from `b1_star`, `b4_star`, `b6_star`)
   - `derives_d1` (`(-1)_[a] (-1)_[b] H_[a,b] ≈ H_[a,b] (-1)_[a] (-1)_[b]`)
4. **Derivations of `(d3)` and `(d4)` from `(d3*)` and `(d4*)`**:
   - `derives_d3_0123` & `derives_d3` (for all distinct `a, b, c, d`)
   - `derives_d4_012345` & `derives_d4` (for all distinct `a, b, c, d, e, f`)
5. **Main Theorems**:
   - `lemma_A_1`: `EqvFig6 w1 w2 → EqvFig7 w1 w2` (unconditional, all `N : ℕ`)
   - `proposition_4_8`: `CompletenessFig6 N → (evalWord w1 = evalWord w2 ↔ EqvFig7 w1 w2)`.
-/

namespace RealCliffordCH

namespace GenG

namespace EqvFig7

namespace AppendixA2

/-! ### 1. Basic Conjugation Helpers in `EqvFig7` -/

lemma X_symm {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.X a b hab] [.X b a hab.symm] :=
  .symm (derives_e1 a b hab)

/-- `X_[a,b] (-1)_[b] X_[a,b] ≈ (-1)_[a]`. -/
lemma X_neg_X_eq_neg_left {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.X a b hab, .neg b, .X a b hab] [.neg a] := by
  have h1 : EqvFig7 [.X a b hab, .neg b, .X a b hab]
      [.X b a hab.symm, .neg b, .X b a hab.symm] :=
    .cong (.cong (X_symm a b hab) (.refl [.neg b])) (X_symm a b hab)
  exact .trans (by simpa using h1) (X_neg_X_eq_neg b a hab.symm)

/-- `X_[a,b] X_[b,c] X_[a,b] ≈ X_[a,c]`. -/
lemma X_conj_X_left {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.X a b hab, .X b c hbc, .X a b hab] [.X a c hac] := by
  have h1 := cong_left [.X a b hab] (derives_c2 a b c hab hac hbc)
  have h2 := cong_right (.a2 a b hab) [.X a c hac]
  exact .trans (by simpa using h1) (by simpa using h2)

/-- `X_[b,c] X_[a,c] X_[b,c] ≈ X_[a,b]`. -/
lemma X_conj_X_right {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.X b c hbc, .X a c hac, .X b c hbc] [.X a b hab] := by
  have h1 := cong_left [.X b c hbc] (derives_c3 a b c hab hac hbc)
  have h2 := cong_right (.a2 b c hbc) [.X a b hab]
  exact .trans (by simpa using h1) (by simpa using h2)

/-- `X_[a,b] H_[b,c] X_[a,b] ≈ H_[a,c]`. -/
lemma X_conj_H_left {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.X a b hab, .H b c hbc, .X a b hab] [.H a c hac] := by
  have h1 := cong_left [.X a b hab] (derives_c4 a b c hab hac hbc)
  have h2 := cong_right (.a2 a b hab) [.H a c hac]
  exact .trans (by simpa using h1) (by simpa using h2)

/-- `X_[b,c] H_[a,c] X_[b,c] ≈ H_[a,b]`. -/
lemma X_conj_H_right {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.X b c hbc, .H a c hac, .X b c hbc] [.H a b hab] := by
  have h1 := cong_left [.X b c hbc] (.c5 a b c hab hac hbc)
  have h2 := cong_right (.a2 b c hbc) [.H a b hab]
  exact .trans (by simpa using h1) (by simpa using h2)

/-- Helper: conjugating a 3-factor product `u ++ v ++ w` by an involution `x` (`x^2 ≈ ε`). -/
lemma conj_three_invol {N : ℕ} {x u v w : WordG N} (hx : EqvFig7 (x ++ x) []) :
    EqvFig7 (x ++ u ++ v ++ w ++ x)
      ((x ++ u ++ x) ++ (x ++ v ++ x) ++ (x ++ w ++ x)) := by
  have h1 : EqvFig7 ((x ++ u) ++ [] ++ (v ++ w ++ x))
      ((x ++ u) ++ (x ++ x) ++ (v ++ w ++ x)) :=
    cong_mid (x ++ u) (.symm hx) (v ++ w ++ x)
  have h2 : EqvFig7 ((x ++ u ++ x ++ x ++ v) ++ [] ++ (w ++ x))
      ((x ++ u ++ x ++ x ++ v) ++ (x ++ x) ++ (w ++ x)) :=
    cong_mid (x ++ u ++ x ++ x ++ v) (.symm hx) (w ++ x)
  exact .trans (by simpa [List.append_assoc] using h1) (by simpa [List.append_assoc] using h2)

/-- Helper: from `x ++ u ++ x ≈ u` and `x^2 ≈ ε`, deduce `u ++ x ≈ x ++ u`. -/
lemma comm_of_conj_invol {N : ℕ} {x u : WordG N}
    (hx : EqvFig7 (x ++ x) []) (hconj : EqvFig7 (x ++ u ++ x) u) :
    EqvFig7 (u ++ x) (x ++ u) := by
  have h1 : EqvFig7 (u ++ x) ((x ++ u ++ x) ++ x) := cong_right (.symm hconj) x
  have h2 : EqvFig7 ((x ++ u) ++ (x ++ x)) ((x ++ u) ++ []) := cong_left (x ++ u) hx
  exact .trans h1 (by simpa [List.append_assoc] using h2)

/-! ### 2. Disjoint Commutation Laws `(b2)`, `(b3)`, `(b5)` (Zero `b*` Axioms Needed!) -/

/-- Derivation of `(b2)`: `(-1)_[a] X_[b,c] ≈ X_[b,c] (-1)_[a]` for distinct `a, b, c`. -/
theorem derives_b2 {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.neg a, .X b c hbc] [.X b c hbc, .neg a] := by
  have hconj : EqvFig7 ([.X b c hbc] ++ [.neg a] ++ [.X b c hbc]) [.neg a] := by
    have s1 := cong_mid [.X b c hbc] (.symm (X_neg_X_eq_neg_left a b hab)) [.X b c hbc]
    have s2 := conj_three_invol (x := [.X b c hbc]) (u := [.X a b hab])
      (v := [.neg b]) (w := [.X a b hab]) (.a2 b c hbc)
    have hXab : EqvFig7 [.X b c hbc, .X a b hab, .X b c hbc] [.X a c hac] := by
      have h' : EqvFig7 [.X b c hbc, .X a b hab, .X b c hbc]
          [.X c b hbc.symm, .X b a hab.symm, .X c b hbc.symm] :=
        .cong (.cong (X_symm b c hbc) (X_symm a b hab)) (X_symm b c hbc)
      exact .trans (by simpa using h') (.trans (X_conj_X_left c b a hbc.symm hac.symm hab.symm)
        (derives_e1 a c hac))
    have hNeg := X_neg_X_eq_neg b c hbc
    have s3 : EqvFig7 (([.X b c hbc] ++ [.X a b hab] ++ [.X b c hbc]) ++
        ([.X b c hbc] ++ [.neg b] ++ [.X b c hbc]) ++
        ([.X b c hbc] ++ [.X a b hab] ++ [.X b c hbc]))
        ([.X a c hac] ++ [.neg c] ++ [.X a c hac]) :=
      .cong (.cong hXab hNeg) hXab
    have s4 := X_neg_X_eq_neg_left a c hac
    exact .trans (by simpa [List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2) (.trans s3 (by simpa using s4)))
  exact comm_of_conj_invol (.a2 b c hbc) hconj

/-- Derivation of `(b3)`: `X_[a,b] X_[c,d] ≈ X_[c,d] X_[a,b]` for distinct `a, b, c, d`. -/
theorem derives_b3 {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 [.X a b hab, .X c d hcd] [.X c d hcd, .X a b hab] := by
  have hconj : EqvFig7 ([.X a b hab] ++ [.X c d hcd] ++ [.X a b hab]) [.X c d hcd] := by
    have hcd_eq : EqvFig7 [.X c d hcd] [.X b c hbc, .X b d hbd, .X b c hbc] := by
      have h' := X_conj_X_left c b d hbc.symm hcd hbd
      have hs : EqvFig7 [.X b c hbc, .X b d hbd, .X b c hbc]
          [.X c b hbc.symm, .X b d hbd, .X c b hbc.symm] :=
        .cong (.cong (X_symm b c hbc) (.refl [.X b d hbd])) (X_symm b c hbc)
      exact .symm (.trans (by simpa using hs) h')
    have s1 := cong_mid [.X a b hab] hcd_eq [.X a b hab]
    have s2 := conj_three_invol (x := [.X a b hab]) (u := [.X b c hbc])
      (v := [.X b d hbd]) (w := [.X b c hbc]) (.a2 a b hab)
    have h1 := X_conj_X_left a b c hab hac hbc
    have h2 := X_conj_X_left a b d hab had hbd
    have s3 := EqvFig7.cong (.cong h1 h2) h1
    have s4 : EqvFig7 [.X a c hac, .X a d had, .X a c hac] [.X c d hcd] := by
      have hs : EqvFig7 [.X a c hac, .X a d had, .X a c hac]
          [.X c a hac.symm, .X a d had, .X c a hac.symm] :=
        .cong (.cong (X_symm a c hac) (.refl [.X a d had])) (X_symm a c hac)
      exact .trans (by simpa using hs) (X_conj_X_left c a d hac.symm hcd had)
    exact .trans (by simpa [List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2) (.trans s3 (by simpa using s4)))
  exact .symm (comm_of_conj_invol (.a2 a b hab) hconj)

/-- Derivation of `(b5)`: `X_[a,b] H_[c,d] ≈ H_[c,d] X_[a,b]` for distinct `a, b, c, d`. -/
theorem derives_b5 {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 [.X a b hab, .H c d hcd] [.H c d hcd, .X a b hab] := by
  have hconj : EqvFig7 ([.X a b hab] ++ [.H c d hcd] ++ [.X a b hab]) [.H c d hcd] := by
    have hcd_eq : EqvFig7 [.H c d hcd] [.X b c hbc, .H b d hbd, .X b c hbc] := by
      have hs : EqvFig7 [.X b c hbc, .H b d hbd, .X b c hbc]
          [.X c b hbc.symm, .H b d hbd, .X c b hbc.symm] :=
        .cong (.cong (X_symm b c hbc) (.refl [.H b d hbd])) (X_symm b c hbc)
      exact .symm (.trans (by simpa using hs) (X_conj_H_left c b d hbc.symm hcd hbd))
    have s1 := cong_mid [.X a b hab] hcd_eq [.X a b hab]
    have s2 := conj_three_invol (x := [.X a b hab]) (u := [.X b c hbc])
      (v := [.H b d hbd]) (w := [.X b c hbc]) (.a2 a b hab)
    have h1 := X_conj_X_left a b c hab hac hbc
    have h2 := X_conj_H_left a b d hab had hbd
    have s3 := EqvFig7.cong (.cong h1 h2) h1
    have s4 : EqvFig7 [.X a c hac, .H a d had, .X a c hac] [.H c d hcd] := by
      have hs : EqvFig7 [.X a c hac, .H a d had, .X a c hac]
          [.X c a hac.symm, .H a d had, .X c a hac.symm] :=
        .cong (.cong (X_symm a c hac) (.refl [.H a d had])) (X_symm a c hac)
      exact .trans (by simpa using hs) (X_conj_H_left c a d hac.symm hcd had)
    exact .trans (by simpa [List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2) (.trans s3 (by simpa using s4)))
  exact .symm (comm_of_conj_invol (.a2 a b hab) hconj)

/-! ### 3. Symmetric-Group Permutation Invariance of `EqvFig7` -/

/-- Rename all indices of a generator `g ∈ 𝒢_N` by a permutation `σ : Equiv.Perm (Fin N)`. -/
def renameGen {N : ℕ} (σ : Equiv.Perm (Fin N)) : GenG N → GenG N
  | .neg a => .neg (σ a)
  | .X a b hab => .X (σ a) (σ b) (fun h => hab (σ.injective h))
  | .H a b hab => .H (σ a) (σ b) (fun h => hab (σ.injective h))

/-- Rename all indices of a word `w ∈ 𝒢_N*` by `σ`. -/
def renameWord {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : WordG N) : WordG N :=
  w.map (renameGen σ)

lemma renameGen_one {N : ℕ} (g : GenG N) : renameGen 1 g = g := by
  cases g <;> rfl

lemma renameGen_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (g : GenG N) :
    renameGen (σ * τ) g = renameGen σ (renameGen τ g) := by
  cases g <;> rfl

lemma renameGen_X_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) {a b x y : Fin N}
    (hab : a ≠ b) (hxy : x ≠ y) (hx : σ a = x) (hy : σ b = y) :
    renameGen σ (.X a b hab) = .X x y hxy := by
  simp [renameGen, hx, hy]

lemma renameGen_H_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) {a b x y : Fin N}
    (hab : a ≠ b) (hxy : x ≠ y) (hx : σ a = x) (hy : σ b = y) :
    renameGen σ (.H a b hab) = .H x y hxy := by
  simp [renameGen, hx, hy]

lemma renameWord_one {N : ℕ} (w : WordG N) : renameWord 1 w = w := by
  unfold renameWord
  have hf : renameGen (1 : Equiv.Perm (Fin N)) = id := funext renameGen_one
  rw [hf, List.map_id]

lemma renameWord_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (w : WordG N) :
    renameWord (σ * τ) w = renameWord σ (renameWord τ w) := by
  simp [renameWord, List.map_map, Function.comp_def, renameGen_mul]

/-- Conjugating any generator `g` by a transposition `X_[p, q]` renames `g` by `Equiv.swap p q`! -/
lemma conj_swap_gen {N : ℕ} (p q : Fin N) (hpq : p ≠ q) (g : GenG N) :
    EqvFig7 [.X p q hpq, g, .X p q hpq] [renameGen (Equiv.swap p q) g] := by
  cases g with
  | neg a =>
    dsimp only [renameGen]
    by_cases hap : a = p
    · subst hap; simpa [Equiv.swap_apply_left] using X_neg_X_eq_neg a q hpq
    · by_cases haq : a = q
      · subst haq; simpa [Equiv.swap_apply_right] using X_neg_X_eq_neg_left p a hpq
      · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
        have h1 := cong_left [.X p q hpq] (derives_b2 a p q hap haq hpq)
        have h2 := cong_right (.a2 p q hpq) [.neg a]
        exact .trans (by simpa using h1) (by simpa using h2)
  | X a b hab =>
    by_cases hap : a = p
    · subst hap
      by_cases hbq : b = q
      · subst hbq
        rw [renameGen_X_eq (Equiv.swap a b) hab hab.symm (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)]
        have h1 := cong_right (.a2 a b hpq) [.X a b hpq]
        exact .trans (by simpa using h1) (X_symm a b hpq)
      · rw [renameGen_X_eq (Equiv.swap a q) hab (Ne.symm hbq) (Equiv.swap_apply_left _ _)
          (Equiv.swap_apply_of_ne_of_ne hab.symm hbq)]
        have hs : EqvFig7 [.X a q hpq, .X a b hab, .X a q hpq]
            [.X q a hpq.symm, .X a b hab, .X q a hpq.symm] :=
          .cong (.cong (X_symm a q hpq) (.refl [.X a b hab])) (X_symm a q hpq)
        exact .trans (by simpa using hs) (X_conj_X_left q a b hpq.symm (Ne.symm hbq) hab)
    · by_cases haq : a = q
      · subst haq
        by_cases hbp : b = p
        · subst hbp
          rw [renameGen_X_eq (Equiv.swap b a) hab hab.symm (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _)]
          have hs := cong_mid [.X b a hpq] (derives_e1 b a hpq) [.X b a hpq]
          have h1 := cong_right (.a2 b a hpq) [.X b a hpq]
          exact .trans (by simpa using hs) (by simpa using h1)
        · rw [renameGen_X_eq (Equiv.swap p a) hab (Ne.symm hbp) (Equiv.swap_apply_right _ _)
            (Equiv.swap_apply_of_ne_of_ne hbp hab.symm)]
          exact X_conj_X_left p a b hpq (Ne.symm hbp) hab
      · by_cases hbp : b = p
        · subst hbp
          rw [renameGen_X_eq (Equiv.swap b q) hab haq (Equiv.swap_apply_of_ne_of_ne hap haq)
            (Equiv.swap_apply_left _ _)]
          have hs : EqvFig7 [.X b q hpq, .X a b hab, .X b q hpq]
              [.X q b hpq.symm, .X a b hab, .X q b hpq.symm] :=
            .cong (.cong (X_symm b q hpq) (.refl [.X a b hab])) (X_symm b q hpq)
          exact .trans (by simpa using hs) (X_conj_X_right a q b haq hab hpq.symm)
        · by_cases hbq : b = q
          · subst hbq
            rw [renameGen_X_eq (Equiv.swap p b) hab hap (Equiv.swap_apply_of_ne_of_ne hap haq)
              (Equiv.swap_apply_right _ _)]
            exact X_conj_X_right a p b hap hab hpq
          · rw [renameGen_X_eq (Equiv.swap p q) hab hab (Equiv.swap_apply_of_ne_of_ne hap haq)
              (Equiv.swap_apply_of_ne_of_ne hbp hbq)]
            have h1 := cong_left [.X p q hpq]
              (derives_b3 a b p q hab hap haq hbp hbq hpq)
            have h2 := cong_right (.a2 p q hpq) [.X a b hab]
            exact .trans (by simpa using h1) (by simpa using h2)
  | H a b hab =>
    by_cases hap : a = p
    · subst hap
      by_cases hbq : b = q
      · subst hbq
        rw [renameGen_H_eq (Equiv.swap a b) hab hab.symm (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)]
        exact .symm (derives_e2 a b hpq)
      · rw [renameGen_H_eq (Equiv.swap a q) hab (Ne.symm hbq) (Equiv.swap_apply_left _ _)
          (Equiv.swap_apply_of_ne_of_ne hab.symm hbq)]
        have hs : EqvFig7 [.X a q hpq, .H a b hab, .X a q hpq]
            [.X q a hpq.symm, .H a b hab, .X q a hpq.symm] :=
          .cong (.cong (X_symm a q hpq) (.refl [.H a b hab])) (X_symm a q hpq)
        exact .trans (by simpa using hs) (X_conj_H_left q a b hpq.symm (Ne.symm hbq) hab)
    · by_cases haq : a = q
      · subst haq
        by_cases hbp : b = p
        · subst hbp
          rw [renameGen_H_eq (Equiv.swap b a) hab hab.symm (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _)]
          have s1 := cong_left [.X b a hpq] (.e2_star b a hpq)
          have s2 := cong_right (.a2 b a hpq) [.H b a hpq]
          exact .trans (by simpa using s1) (by simpa using s2)
        · rw [renameGen_H_eq (Equiv.swap p a) hab (Ne.symm hbp) (Equiv.swap_apply_right _ _)
            (Equiv.swap_apply_of_ne_of_ne hbp hab.symm)]
          exact X_conj_H_left p a b hpq (Ne.symm hbp) hab
      · by_cases hbp : b = p
        · subst hbp
          rw [renameGen_H_eq (Equiv.swap b q) hab haq (Equiv.swap_apply_of_ne_of_ne hap haq)
            (Equiv.swap_apply_left _ _)]
          have hs : EqvFig7 [.X b q hpq, .H a b hab, .X b q hpq]
              [.X q b hpq.symm, .H a b hab, .X q b hpq.symm] :=
            .cong (.cong (X_symm b q hpq) (.refl [.H a b hab])) (X_symm b q hpq)
          exact .trans (by simpa using hs) (X_conj_H_right a q b haq hab hpq.symm)
        · by_cases hbq : b = q
          · subst hbq
            rw [renameGen_H_eq (Equiv.swap p b) hab hap (Equiv.swap_apply_of_ne_of_ne hap haq)
              (Equiv.swap_apply_right _ _)]
            exact X_conj_H_right a p b hap hab hpq
          · rw [renameGen_H_eq (Equiv.swap p q) hab hab (Equiv.swap_apply_of_ne_of_ne hap haq)
              (Equiv.swap_apply_of_ne_of_ne hbp hbq)]
            have h1 := cong_left [.X p q hpq]
              (.symm (derives_b5 p q a b hpq (Ne.symm hap) (Ne.symm hbp) (Ne.symm haq) (Ne.symm hbq) hab))
            have h2 := cong_right (.a2 p q hpq) [.H a b hab]
            exact .trans (by simpa using h1) (by simpa using h2)

/-- Conjugating an entire word `w` by `X_[p, q]` renames `w` by `Equiv.swap p q`. -/
lemma conj_swap_word {N : ℕ} (p q : Fin N) (hpq : p ≠ q) (w : WordG N) :
    EqvFig7 ([.X p q hpq] ++ w ++ [.X p q hpq]) (renameWord (Equiv.swap p q) w) := by
  induction w with
  | nil => simpa [renameWord] using EqvFig7.a2 p q hpq
  | cons g ws ih =>
    have h1 : EqvFig7 (([.X p q hpq, g] ++ []) ++ (ws ++ [.X p q hpq]))
        (([.X p q hpq, g] ++ [.X p q hpq, .X p q hpq]) ++ (ws ++ [.X p q hpq])) :=
      cong_mid [.X p q hpq, g] (.symm (.a2 p q hpq)) (ws ++ [.X p q hpq])
    have h2 : EqvFig7 ([.X p q hpq, g, .X p q hpq] ++ ([.X p q hpq] ++ ws ++ [.X p q hpq]))
        ([renameGen (Equiv.swap p q) g] ++ renameWord (Equiv.swap p q) ws) :=
      .cong (conj_swap_gen p q hpq g) ih
    exact .trans (by simpa [List.append_assoc] using h1)
      (by simpa [renameWord, List.append_assoc] using h2)

/-- `EqvFig7` is invariant under renaming by any transposition `Equiv.swap p q`. -/
lemma rename_swap {N : ℕ} (p q : Fin N) {u v : WordG N} (h : EqvFig7 u v) :
    EqvFig7 (renameWord (Equiv.swap p q) u) (renameWord (Equiv.swap p q) v) := by
  by_cases hpq : p = q
  · subst hpq
    have hs : Equiv.swap p p = (1 : Equiv.Perm (Fin N)) := Equiv.swap_self p
    rw [hs, renameWord_one, renameWord_one]; exact h
  · exact .trans (.symm (conj_swap_word p q hpq u))
      (.trans (cong_mid [.X p q hpq] h [.X p q hpq]) (conj_swap_word p q hpq v))

/-- **Symmetric-Group Invariance Theorem for `EqvFig7`**:
For ANY permutation `σ : Equiv.Perm (Fin N)`, `EqvFig7` is preserved under index renaming by `σ`! -/
theorem rename_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) {u v : WordG N} (h : EqvFig7 u v) :
    EqvFig7 (renameWord σ u) (renameWord σ v) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simpa [renameWord_one] using h
  | swap_mul τ p q _ ih =>
    rw [renameWord_mul, renameWord_mul]
    exact rename_swap p q ih

/-! ### 4. Constructive Permutations Mapping `0, 1, 2, ...` to Arbitrary Distinct Tuples -/

/-- Single step extending a permutation `σ` so that `i ↦ y`, preserving all `j ≠ i` with `σ j ≠ y`. -/
private def permStep {N : ℕ} (σ : Equiv.Perm (Fin N)) (i y : Fin N) : Equiv.Perm (Fin N) :=
  Equiv.swap (σ i) y * σ

private lemma permStep_self {N : ℕ} (σ : Equiv.Perm (Fin N)) (i y : Fin N) :
    permStep σ i y i = y := by
  simp only [permStep, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private lemma permStep_other {N : ℕ} (σ : Equiv.Perm (Fin N)) {i j y : Fin N}
    (hji : j ≠ i) (hy : σ j ≠ y) : permStep σ i y j = σ j := by
  simp only [permStep, Equiv.Perm.mul_apply]
  have hne : σ j ≠ σ i := fun h => hji (σ.injective h)
  exact Equiv.swap_apply_of_ne_of_ne hne hy

private def perm1 {N : ℕ} (h : 0 < N) (a : Fin N) : Equiv.Perm (Fin N) :=
  permStep 1 ⟨0, h⟩ a

private lemma perm1_0 {N : ℕ} (h : 0 < N) (a : Fin N) : perm1 h a ⟨0, h⟩ = a :=
  permStep_self 1 ⟨0, h⟩ a

private def perm2 {N : ℕ} (h : 2 ≤ N) (a b : Fin N) : Equiv.Perm (Fin N) :=
  permStep (perm1 (by omega) a) ⟨1, by omega⟩ b

private lemma perm2_0 {N : ℕ} (h : 2 ≤ N) {a b : Fin N} (hab : a ≠ b) :
    perm2 h a b ⟨0, by omega⟩ = a := by
  rw [perm2, permStep_other _ (fin_ne_of_val_ne (by omega)) (by rw [perm1_0]; exact hab), perm1_0]

private lemma perm2_1 {N : ℕ} (h : 2 ≤ N) (a b : Fin N) :
    perm2 h a b ⟨1, by omega⟩ = b :=
  permStep_self _ _ _

private def perm3 {N : ℕ} (h : 3 ≤ N) (a b c : Fin N) : Equiv.Perm (Fin N) :=
  permStep (perm2 (by omega) a b) ⟨2, by omega⟩ c

private lemma perm3_0 {N : ℕ} (h : 3 ≤ N) {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) :
    perm3 h a b c ⟨0, by omega⟩ = a := by
  rw [perm3, permStep_other _ (fin_ne_of_val_ne (by omega)) (by rw [perm2_0 (by omega) hab]; exact hac),
    perm2_0 (by omega) hab]

private lemma perm3_1 {N : ℕ} (h : 3 ≤ N) {a b c : Fin N} (hbc : b ≠ c) :
    perm3 h a b c ⟨1, by omega⟩ = b := by
  rw [perm3, permStep_other _ (fin_ne_of_val_ne (by omega)) (by rw [perm2_1]; exact hbc), perm2_1]

private lemma perm3_2 {N : ℕ} (h : 3 ≤ N) (a b c : Fin N) :
    perm3 h a b c ⟨2, by omega⟩ = c :=
  permStep_self _ _ _

private def perm4 {N : ℕ} (h : 4 ≤ N) (a b c d : Fin N) : Equiv.Perm (Fin N) :=
  permStep (perm3 (by omega) a b c) ⟨3, by omega⟩ d

private lemma perm4_0 {N : ℕ} (h : 4 ≤ N) {a b c d : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) : perm4 h a b c d ⟨0, by omega⟩ = a := by
  rw [perm4, permStep_other _ (fin_ne_of_val_ne (by omega)) (by rw [perm3_0 (by omega) hab hac]; exact had),
    perm3_0 (by omega) hab hac]

private lemma perm4_1 {N : ℕ} (h : 4 ≤ N) {a b c d : Fin N}
    (hbc : b ≠ c) (hbd : b ≠ d) : perm4 h a b c d ⟨1, by omega⟩ = b := by
  rw [perm4, permStep_other _ (fin_ne_of_val_ne (by omega)) (by rw [perm3_1 (by omega) hbc]; exact hbd),
    perm3_1 (by omega) hbc]

private lemma perm4_2 {N : ℕ} (h : 4 ≤ N) {a b c d : Fin N}
    (hcd : c ≠ d) : perm4 h a b c d ⟨2, by omega⟩ = c := by
  rw [perm4, permStep_other _ (fin_ne_of_val_ne (by omega)) (by rw [perm3_2]; exact hcd), perm3_2]

private lemma perm4_3 {N : ℕ} (h : 4 ≤ N) (a b c d : Fin N) :
    perm4 h a b c d ⟨3, by omega⟩ = d :=
  permStep_self _ _ _

private def perm5 {N : ℕ} (h : 5 ≤ N) (a b c d e : Fin N) : Equiv.Perm (Fin N) :=
  permStep (perm4 (by omega) a b c d) ⟨4, by omega⟩ e

private lemma perm5_0 {N : ℕ} (h : 5 ≤ N) {a b c d e : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) :
    perm5 h a b c d e ⟨0, by omega⟩ = a := by
  rw [perm5, permStep_other _ (fin_ne_of_val_ne (by omega))
    (by rw [perm4_0 (by omega) hab hac had]; exact hae), perm4_0 (by omega) hab hac had]

private lemma perm5_1 {N : ℕ} (h : 5 ≤ N) {a b c d e : Fin N}
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) :
    perm5 h a b c d e ⟨1, by omega⟩ = b := by
  rw [perm5, permStep_other _ (fin_ne_of_val_ne (by omega))
    (by rw [perm4_1 (by omega) hbc hbd]; exact hbe), perm4_1 (by omega) hbc hbd]

private lemma perm5_2 {N : ℕ} (h : 5 ≤ N) {a b c d e : Fin N}
    (hcd : c ≠ d) (hce : c ≠ e) : perm5 h a b c d e ⟨2, by omega⟩ = c := by
  rw [perm5, permStep_other _ (fin_ne_of_val_ne (by omega))
    (by rw [perm4_2 (by omega) hcd]; exact hce), perm4_2 (by omega) hcd]

private lemma perm5_3 {N : ℕ} (h : 5 ≤ N) {a b c d e : Fin N}
    (hde : d ≠ e) : perm5 h a b c d e ⟨3, by omega⟩ = d := by
  rw [perm5, permStep_other _ (fin_ne_of_val_ne (by omega)) (by rw [perm4_3]; exact hde), perm4_3]

private lemma perm5_4 {N : ℕ} (h : 5 ≤ N) (a b c d e : Fin N) :
    perm5 h a b c d e ⟨4, by omega⟩ = e :=
  permStep_self _ _ _

private def perm6 {N : ℕ} (h : 6 ≤ N) (a b c d e f : Fin N) : Equiv.Perm (Fin N) :=
  permStep (perm5 (by omega) a b c d e) ⟨5, by omega⟩ f

private lemma perm6_0 {N : ℕ} (h : 6 ≤ N) {a b c d e f : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) :
    perm6 h a b c d e f ⟨0, by omega⟩ = a := by
  rw [perm6, permStep_other _ (fin_ne_of_val_ne (by omega))
    (by rw [perm5_0 (by omega) hab hac had hae]; exact haf), perm5_0 (by omega) hab hac had hae]

private lemma perm6_1 {N : ℕ} (h : 6 ≤ N) {a b c d e f : Fin N}
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) :
    perm6 h a b c d e f ⟨1, by omega⟩ = b := by
  rw [perm6, permStep_other _ (fin_ne_of_val_ne (by omega))
    (by rw [perm5_1 (by omega) hbc hbd hbe]; exact hbf), perm5_1 (by omega) hbc hbd hbe]

private lemma perm6_2 {N : ℕ} (h : 6 ≤ N) {a b c d e f : Fin N}
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) :
    perm6 h a b c d e f ⟨2, by omega⟩ = c := by
  rw [perm6, permStep_other _ (fin_ne_of_val_ne (by omega))
    (by rw [perm5_2 (by omega) hcd hce]; exact hcf), perm5_2 (by omega) hcd hce]

private lemma perm6_3 {N : ℕ} (h : 6 ≤ N) {a b c d e f : Fin N}
    (hde : d ≠ e) (hdf : d ≠ f) : perm6 h a b c d e f ⟨3, by omega⟩ = d := by
  rw [perm6, permStep_other _ (fin_ne_of_val_ne (by omega))
    (by rw [perm5_3 (by omega) hde]; exact hdf), perm5_3 (by omega) hde]

private lemma perm6_4 {N : ℕ} (h : 6 ≤ N) {a b c d e f : Fin N}
    (hef : e ≠ f) : perm6 h a b c d e f ⟨4, by omega⟩ = e := by
  rw [perm6, permStep_other _ (fin_ne_of_val_ne (by omega)) (by rw [perm5_4]; exact hef), perm5_4]

private lemma perm6_5 {N : ℕ} (h : 6 ≤ N) (a b c d e f : Fin N) :
    perm6 h a b c d e f ⟨5, by omega⟩ = f :=
  permStep_self _ _ _

/-! ### 5. Derivations of `(b1)`, `(b4)`, `(b6)`, `(d1)` -/

private lemma card_ge_of_ne2 {N : ℕ} {a b : Fin N} (hab : a ≠ b) : 2 ≤ N := by
  have ha := a.isLt; have hb := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  omega

private lemma card_ge_of_ne3 {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ N := by
  have h : ({a, b, c} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hle := Finset.card_le_univ ({a, b, c} : Finset (Fin N))
  simpa [h] using hle

private lemma card_ge_of_ne4 {N : ℕ} {a b c d : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ N := by
  have h : ({a, b, c, d} : Finset (Fin N)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  have hle := Finset.card_le_univ ({a, b, c, d} : Finset (Fin N))
  simpa [h] using hle

private lemma card_ge_of_ne6 {N : ℕ} {a b c d e f : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) : 6 ≤ N := by
  have h : ({a, b, c, d, e, f} : Finset (Fin N)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hef]
    · simp [hde, hdf]
    · simp [hcd, hce, hcf]
    · simp [hbc, hbd, hbe, hbf]
    · simp [hab, hac, had, hae, haf]
  have hle := Finset.card_le_univ ({a, b, c, d, e, f} : Finset (Fin N))
  simpa [h] using hle

/-- Derivation of `(b1)`: `(-1)_[a] (-1)_[b] ≈ (-1)_[b] (-1)_[a]`. -/
theorem derives_b1 {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.neg a, .neg b] [.neg b, .neg a] := by
  have h2 : 2 ≤ N := card_ge_of_ne2 hab
  have h := rename_perm (perm2 h2 a b) (.b1_star h2)
  simpa [renameWord, renameGen, perm2_0 h2 hab, perm2_1] using h

/-- Derivation of `(b4)`: `(-1)_[a] H_[b,c] ≈ H_[b,c] (-1)_[a]`. -/
theorem derives_b4 {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.neg a, .H b c hbc] [.H b c hbc, .neg a] := by
  have h3 : 3 ≤ N := card_ge_of_ne3 hab hac hbc
  have h := rename_perm (perm3 h3 b a c) (.b4_star h3)
  simpa [renameWord, renameGen, perm3_0 h3 hab.symm hbc, perm3_1 h3 hac, perm3_2] using h

/-- Derivation of `(b6)`: `H_[a,b] H_[c,d] ≈ H_[c,d] H_[a,b]`. -/
theorem derives_b6 {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 [.H a b hab, .H c d hcd] [.H c d hcd, .H a b hab] := by
  have h4 : 4 ≤ N := card_ge_of_ne4 hab hac had hbc hbd hcd
  have h := rename_perm (perm4 h4 a b c d) (.b6_star h4)
  simpa [renameWord, renameGen, perm4_0 h4 hab hac had, perm4_1 h4 hbc hbd,
    perm4_2 h4 hcd, perm4_3] using h

/-- Flipped `(d2)`: `X_[a,b] H_[a,b] ≈ H_[a,b] (-1)_[b]`. -/
lemma X_H_eq_H_neg {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.X a b hab, .H a b hab] [.H a b hab, .neg b] := by
  have h1 := cong_right (H_neg_H_eq_X a b hab).symm [.H a b hab]
  have h2 := cong_left [.H a b hab, .neg b] (.a3 a b hab)
  exact .trans (by simpa using h1) (by simpa using h2)

/-- Derivation of `(d1)`: `(-1)_[a] (-1)_[b] H_[a,b] ≈ H_[a,b] (-1)_[a] (-1)_[b]`. -/
theorem derives_d1 {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.neg a, .neg b, .H a b hab] [.H a b hab, .neg a, .neg b] := by
  -- Step 1: H_[a,b] (-1)_[a] H_[a,b] ≈ (-1)_[b] (-1)_[a] X_[a,b]
  have hconj : EqvFig7 [.H a b hab, .neg a, .H a b hab] [.neg b, .neg a, .X a b hab] := by
    have s1 := cong_mid [.H a b hab] (.symm (X_neg_X_eq_neg_left a b hab)) [.H a b hab]
    have s2 : EqvFig7 ([.H a b hab, .X a b hab] ++ [.neg b] ++ [.X a b hab, .H a b hab])
        ([.neg b, .H a b hab] ++ [.neg b] ++ [.H a b hab, .neg b]) :=
      .cong (.cong (.symm (.d2 a b hab)) (.refl _)) (X_H_eq_H_neg a b hab)
    have s3 := cong_mid [.neg b] (H_neg_H_eq_X a b hab) [.neg b]
    have hXnb : EqvFig7 [.X a b hab, .neg b] [.neg a, .X a b hab] := .symm (.c1 a b hab)
    exact .trans (by simpa [List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2)
        (.trans (by simpa [List.append_assoc] using s3)
          (by simpa [List.append_assoc] using cong_left [.neg b] hXnb)))
  -- Step 2: Multiply on the right by H_[a,b] (-1)_[b]
  have sA : EqvFig7 [.H a b hab, .neg a, .neg b]
      ([.H a b hab, .neg a] ++ [.H a b hab, .H a b hab] ++ [.neg b]) :=
    cong_mid [.H a b hab, .neg a] (.symm (.a3 a b hab)) [.neg b]
  have sB := cong_right hconj [.H a b hab, .neg b]
  have sC := cong_mid [.neg b, .neg a] (X_H_eq_H_neg a b hab) [.neg b]
  have sD := cong_left [.neg b, .neg a, .H a b hab] (derives_a1 b)
  have sE := cong_right (derives_b1 b a hab.symm) [.H a b hab]
  exact .symm (.trans (by simpa [List.append_assoc] using sA)
    (.trans (by simpa [List.append_assoc] using sB)
      (.trans (by simpa [List.append_assoc] using sC)
        (.trans (by simpa [List.append_assoc] using sD) (by simpa using sE)))))

/-! ### 6. Derivation of `(d3)` from `(d3*)` and `(d4)` from `(d4*)` -/

/-- Exact derivation of `(d3)` on any 4 distinct indices `a, b, c, d` from `(d3*)`! -/
theorem derives_d3 {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 (wordPow [.H c d hcd, .H a c hac, .H b d hbd] 4)
            [.H a b hab, .H c d hcd] := by
  have h4 : 4 ≤ N := card_ge_of_ne4 hab hac had hbc hbd hcd
  -- First lift (d3*) via perm4 to the exact indices a, b, c, d!
  set A : WordG N := [.H a c hac, .H b d hbd]
  set B : WordG N := [.H a b hab]
  set C : WordG N := [.H c d hcd]
  set Z0 : WordG N := [.neg a, .neg b]
  set S1 : WordG N := [.neg c, .neg d]
  set SW : WordG N := [.X a c hac, .X b d hbd]
  set U : WordG N := A ++ B ++ Z0 ++ A
  have hd3star : EqvFig7 (B ++ U) (U ++ B) := by
    have h := rename_perm (perm4 h4 a b c d) (.d3_star h4)
    have hc0 : Fin.castLE h4 (0 : Fin 4) = ⟨0, by omega⟩ := rfl
    have hc1 : Fin.castLE h4 (1 : Fin 4) = ⟨1, by omega⟩ := rfl
    have hc2 : Fin.castLE h4 (2 : Fin 4) = ⟨2, by omega⟩ := rfl
    have hc3 : Fin.castLE h4 (3 : Fin 4) = ⟨3, by omega⟩ := rfl
    simpa [d3StarLhs4, d3StarRhs4, liftGen, renameWord, renameGen, hc0, hc1, hc2, hc3,
      perm4_0 h4 hab hac had, perm4_1 h4 hbc hbd, perm4_2 h4 hcd, perm4_3,
      A, B, Z0, U, List.append_assoc] using h
  -- Basic involutions and commutations for A, B, C, Z0, S1, SW
  have hA2 : EqvFig7 (A ++ A) [] := by
    have s1 := cong_mid [.H a c hac] (derives_b6 b d a c hbd hab.symm hbc had.symm hcd.symm hac) [.H b d hbd]
    have s2 := cong_mid [] (.a3 a c hac) [.H b d hbd, .H b d hbd]
    exact .trans (by simpa [A, List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2) (.a3 b d hbd))
  have hZ02 : EqvFig7 (Z0 ++ Z0) [] := by
    have s1 := cong_mid [.neg a] (derives_b1 b a hab.symm) [.neg b]
    have s2 := cong_right (derives_a1 a) [.neg b, .neg b]
    exact .trans (by simpa [Z0] using s1) (.trans (by simpa using s2) (derives_a1 b))
  have hS12 : EqvFig7 (S1 ++ S1) [] := by
    have s1 := cong_mid [.neg c] (derives_b1 d c hcd.symm) [.neg d]
    have s2 := cong_right (derives_a1 c) [.neg d, .neg d]
    exact .trans (by simpa [S1] using s1) (.trans (by simpa using s2) (derives_a1 d))
  have hSW2 : EqvFig7 (SW ++ SW) [] := by
    have s1 := cong_mid [.X a c hac] (derives_b3 b d a c hbd hab.symm hbc had.symm hcd.symm hac) [.X b d hbd]
    have s2 := cong_right (.a2 a c hac) [.X b d hbd, .X b d hbd]
    exact .trans (by simpa [SW] using s1) (.trans (by simpa using s2) (.a2 b d hbd))
  -- Key Lemma 1: A ++ (Z0 ++ S1) ≈ (Z0 ++ S1) ++ A (global -I commutes with A via d1 + b4)
  have hA_global : EqvFig7 (A ++ (Z0 ++ S1)) ((Z0 ++ S1) ++ A) := by
    have hreord : EqvFig7 (Z0 ++ S1) ([.neg a, .neg c, .neg b, .neg d]) := by
      simpa [Z0, S1] using cong_mid [.neg a] (derives_b1 b c hbc) [.neg d]
    have h1 : EqvFig7 ([.H a c hac, .H b d hbd] ++ [.neg a, .neg c, .neg b, .neg d])
        ([.H a c hac] ++ [.neg a, .neg c] ++ [.H b d hbd, .neg b, .neg d]) := by
      have p1 := cong_mid [.H a c hac] (.symm (derives_b4 a b d hab had hbd)) [.neg c, .neg b, .neg d]
      have p2 := cong_mid [.H a c hac, .neg a] (.symm (derives_b4 c b d hbc.symm hcd hbd)) [.neg b, .neg d]
      exact .trans (by simpa [List.append_assoc] using p1) (by simpa [List.append_assoc] using p2)
    have h2 : EqvFig7 ([.H a c hac, .neg a, .neg c] ++ [.H b d hbd, .neg b, .neg d])
        ([.neg a, .neg c, .H a c hac] ++ [.neg b, .neg d, .H b d hbd]) :=
      .cong (.symm (derives_d1 a c hac)) (.symm (derives_d1 b d hbd))
    have h3 : EqvFig7 ([.neg a, .neg c] ++ [.H a c hac, .neg b, .neg d] ++ [.H b d hbd])
        ([.neg a, .neg c] ++ [.neg b, .neg d, .H a c hac] ++ [.H b d hbd]) := by
      have p1 := cong_mid [.neg a, .neg c] (.symm (derives_b4 b a c hab.symm hbc hac)) [.neg d, .H b d hbd]
      have p2 := cong_mid [.neg a, .neg c, .neg b] (.symm (derives_b4 d a c had.symm hcd.symm hac)) [.H b d hbd]
      exact .trans (by simpa [List.append_assoc] using p1) (by simpa [List.append_assoc] using p2)
    exact .trans (cong_left A hreord)
      (.trans (by simpa [A, List.append_assoc] using h1)
        (.trans (by simpa [List.append_assoc] using h2)
          (.trans (by simpa [List.append_assoc] using h3)
            (by simpa [A, List.append_assoc] using cong_right (.symm hreord) A))))
  -- Key Lemma 2: A ++ SW ≈ S1 ++ A (from d2 on (a,c) and (b,d) + b4, b5)
  have hA_SW : EqvFig7 (A ++ SW) (S1 ++ A) := by
    have p1 := cong_mid [.H a c hac] (.symm (derives_b5 a c b d hac hab had hbc.symm hcd hbd)) [.X b d hbd]
    have p2 : EqvFig7 ([.H a c hac, .X a c hac] ++ [.H b d hbd, .X b d hbd])
        ([.neg c, .H a c hac] ++ [.neg d, .H b d hbd]) :=
      .cong (.symm (.d2 a c hac)) (.symm (.d2 b d hbd))
    have p3 := cong_mid [.neg c] (.symm (derives_b4 d a c had.symm hcd.symm hac)) [.H b d hbd]
    exact .trans (by simpa [A, SW, List.append_assoc] using p1)
      (.trans (by simpa [List.append_assoc] using p2) (by simpa [S1, A, List.append_assoc] using p3))
  -- Key Lemma 3: U ++ (Z0 ++ S1 ++ SW) ≈ A ++ B ++ A
  have hU_eq : EqvFig7 (U ++ (Z0 ++ S1 ++ SW)) (A ++ B ++ A) := by
    have s1 := cong_mid (A ++ B ++ Z0) hA_global SW
    have s2 := cong_mid (A ++ B) hZ02 (S1 ++ A ++ SW)
    have s3 := cong_left (A ++ B ++ S1) hA_SW
    have s4 := cong_mid (A ++ B) hS12 A
    exact .trans (by simpa [U, List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2)
        (.trans (by simpa [List.append_assoc] using s3)
          (by simpa [List.append_assoc] using s4)))
  -- Key Lemma 4: (Z0 ++ S1 ++ SW) ++ B ≈ C ++ (Z0 ++ S1 ++ SW)
  have hM_B : EqvFig7 ((Z0 ++ S1 ++ SW) ++ B) (C ++ (Z0 ++ S1 ++ SW)) := by
    have hSW_B : EqvFig7 (SW ++ B) (C ++ SW) := by
      have p1' := cong_left [.X a c hac] (.symm (.c5 a b d hab had hbd))
      have p2' : EqvFig7 [.X a c hac, .H a d had] [.H c d hcd, .X a c hac] :=
        .symm (derives_c4 a c d hac had hcd)
      exact .trans (by simpa [SW, B, List.append_assoc] using p1')
        (by simpa [SW, C, List.append_assoc] using cong_right p2' [.X b d hbd])
    have hZS_C : EqvFig7 ((Z0 ++ S1) ++ C) (C ++ (Z0 ++ S1)) := by
      have p1 := cong_left Z0 (derives_d1 c d hcd)
      have p2 := cong_mid [.neg a] (derives_b4 b c d hbc hbd hcd) S1
      have p3 := cong_right (derives_b4 a c d hac had hcd) ([.neg b] ++ S1)
      exact .trans (by simpa [Z0, S1, C, List.append_assoc] using p1)
        (.trans (by simpa [Z0, S1, C, List.append_assoc] using p2)
          (by simpa [Z0, S1, C, List.append_assoc] using p3))
    exact .trans (by simpa [List.append_assoc] using cong_left (Z0 ++ S1) hSW_B)
      (by simpa [List.append_assoc] using cong_right hZS_C SW)
  -- Key Lemma 5: M := Z0 ++ S1 ++ SW is an involution (`M ++ M ≈ []`)
  have hM_invol : EqvFig7 ((Z0 ++ S1 ++ SW) ++ (Z0 ++ S1 ++ SW)) [] := by
    have hSW_ZS : EqvFig7 (SW ++ (Z0 ++ S1)) ((Z0 ++ S1) ++ SW) := by
      have hreord : EqvFig7 (Z0 ++ S1) ([.neg a, .neg c, .neg b, .neg d]) := by
        simpa [Z0, S1] using cong_mid [.neg a] (derives_b1 b c hbc) [.neg d]
      have hXac : EqvFig7 ([.X a c hac] ++ [.neg a, .neg c]) ([.neg a, .neg c] ++ [.X a c hac]) := by
        have p1 := cong_right (X_neg_eq_neg_X a c hac) [.neg c]
        have p2 := cong_left [.neg c] (.symm (.c1 a c hac))
        have p3 := cong_right (derives_b1 c a hac.symm) [.X a c hac]
        exact .trans (by simpa using p1) (.trans (by simpa using p2) (by simpa using p3))
      have hXbd : EqvFig7 ([.X b d hbd] ++ [.neg b, .neg d]) ([.neg b, .neg d] ++ [.X b d hbd]) := by
        have p1 := cong_right (X_neg_eq_neg_X b d hbd) [.neg d]
        have p2 := cong_left [.neg d] (.symm (.c1 b d hbd))
        have p3 := cong_right (derives_b1 d b hbd.symm) [.X b d hbd]
        exact .trans (by simpa using p1) (.trans (by simpa using p2) (by simpa using p3))
      have hXbd_ac : EqvFig7 ([.X b d hbd] ++ [.neg a, .neg c]) ([.neg a, .neg c] ++ [.X b d hbd]) := by
        have p1 := cong_right (.symm (derives_b2 a b d hab had hbd)) [.neg c]
        have p2 := cong_left [.neg a] (.symm (derives_b2 c b d hbc.symm hcd hbd))
        exact .trans (by simpa using p1) (by simpa using p2)
      have hXac_bd : EqvFig7 ([.X a c hac] ++ [.neg b, .neg d]) ([.neg b, .neg d] ++ [.X a c hac]) := by
        have p1 := cong_right (.symm (derives_b2 b a c hab.symm hbc hac)) [.neg d]
        have p2 := cong_left [.neg b] (.symm (derives_b2 d a c had.symm hcd.symm hac))
        exact .trans (by simpa using p1) (by simpa using p2)
      have hstep1 := cong_mid [.X a c hac] hXbd_ac [.neg b, .neg d]
      have hstep2 := cong_left [.X a c hac, .neg a, .neg c] hXbd
      have hstep3 := cong_right hXac [.neg b, .neg d, .X b d hbd]
      have hstep4 := cong_mid [.neg a, .neg c] hXac_bd [.X b d hbd]
      exact .trans (cong_left SW hreord)
        (.trans (by simpa [SW, List.append_assoc] using hstep1)
          (.trans (by simpa [List.append_assoc] using hstep2)
            (.trans (by simpa [List.append_assoc] using hstep3)
              (.trans (by simpa [List.append_assoc] using hstep4)
                (by simpa [SW, List.append_assoc] using cong_right (.symm hreord) SW)))))
    have hZS2 : EqvFig7 ((Z0 ++ S1) ++ (Z0 ++ S1)) [] := by
      have hS1_Z0 : EqvFig7 (S1 ++ Z0) (Z0 ++ S1) := by
        have p1 := cong_mid [.neg c] (derives_b1 d a had.symm) [.neg b]
        have p2 := cong_right (derives_b1 c a hac.symm) [.neg d, .neg b]
        have p3 := cong_left [.neg a, .neg c] (derives_b1 d b hbd.symm)
        have p4 := cong_mid [.neg a] (derives_b1 c b hbc.symm) [.neg d]
        exact .trans (by simpa [S1, Z0] using p1)
          (.trans (by simpa using p2) (.trans (by simpa using p3) (by simpa [S1, Z0] using p4)))
      have p1 := cong_mid Z0 hS1_Z0 S1
      have p2 := cong_right hZ02 (S1 ++ S1)
      exact .trans (by simpa [List.append_assoc] using p1)
        (.trans (by simpa [List.append_assoc] using p2) hS12)
    have s1 := cong_mid (Z0 ++ S1) hSW_ZS SW
    have s2 := cong_right hZS2 (SW ++ SW)
    exact .trans (by simpa [List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2) hSW2)
  -- Key Lemma 6: B ++ (A ++ B ++ A) ≈ (A ++ B ++ A) ++ C
  have hBABA : EqvFig7 (B ++ (A ++ B ++ A)) ((A ++ B ++ A) ++ C) := by
    set M : WordG N := Z0 ++ S1 ++ SW
    have s1 : EqvFig7 (B ++ (A ++ B ++ A)) (B ++ U ++ M) := by
      simpa [List.append_assoc] using cong_left B (.symm hU_eq)
    have s2 : EqvFig7 (B ++ U ++ M) (U ++ B ++ M) := cong_right hd3star M
    have s3 : EqvFig7 (U ++ B ++ M) (U ++ M ++ (M ++ B ++ M)) := by
      have hi := cong_mid U (.symm hM_invol) (B ++ M)
      simpa [List.append_assoc] using hi
    have s4 : EqvFig7 (U ++ M ++ (M ++ B ++ M)) ((A ++ B ++ A) ++ C) := by
      have hMBM : EqvFig7 (M ++ B ++ M) C := by
        have p1 := cong_right hM_B M
        have p2 := cong_left C hM_invol
        exact .trans (by simpa [M, List.append_assoc] using p1) (by simpa [M] using p2)
      exact .cong hU_eq hMBM
    exact .trans s1 (.trans s2 (.trans s3 s4))
  -- Key Lemma 7: C ++ (A ++ C ++ A) ≈ (A ++ C ++ A) ++ B
  have hCACA : EqvFig7 (C ++ (A ++ C ++ A)) ((A ++ C ++ A) ++ B) := by
    set τ : Equiv.Perm (Fin N) := Equiv.swap a c * Equiv.swap b d
    have hτa : τ a = c := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne hab had, Equiv.swap_apply_left]
    have hτb : τ b = d := by
      simp [τ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm]
    have hτc : τ c = a := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne hbc.symm hcd, Equiv.swap_apply_right]
    have hτd : τ d = b := by
      simp [τ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
    have hren := rename_perm τ hBABA
    have hHrev : ∀ (u v : Fin N) (huv : u ≠ v),
        EqvFig7 [.H v u huv.symm] [.neg v, .H u v huv, .neg u] := by
      intro u v huv
      have p1 := derives_e2 u v huv
      have p2 := cong_right (X_H_eq_H_neg u v huv) [.X u v huv]
      have p3 := cong_left [.H u v huv] (.symm (X_neg_eq_neg_X u v huv))
      have p4 := cong_right (.symm (.d2 u v huv)) [.neg u]
      exact .trans p1 (.trans (by simpa using p2)
        (.trans (by simpa using p3) (by simpa using p4)))
    have hτA : EqvFig7 (renameWord τ A) (S1 ++ A ++ Z0) := by
      have p0 : renameWord τ A = [.H c a hac.symm, .H d b hbd.symm] := by
        simp [renameWord, renameGen, A, hτa, hτb, hτc, hτd]
      rw [p0]
      have p1 : EqvFig7 ([.H c a hac.symm] ++ [.H d b hbd.symm])
          ([.neg c, .H a c hac, .neg a] ++ [.neg d, .H b d hbd, .neg b]) :=
        .cong (hHrev a c hac) (hHrev b d hbd)
      have p2 := cong_mid [.neg c, .H a c hac] (derives_b1 a d had) [.H b d hbd, .neg b]
      have p3 := cong_mid [.neg c] (.symm (derives_b4 d a c had.symm hcd.symm hac)) [.neg a, .H b d hbd, .neg b]
      have p4 := cong_mid [.neg c, .neg d, .H a c hac] (derives_b4 a b d hab had hbd) [.neg b]
      exact .trans p1 (.trans (by simpa [List.append_assoc] using p2)
        (.trans (by simpa [List.append_assoc] using p3)
          (by simpa [S1, A, Z0, List.append_assoc] using p4)))
    have hB' : renameWord τ B = C := by simp [renameWord, renameGen, B, C, hτa, hτb]
    have hC' : renameWord τ C = B := by simp [renameWord, renameGen, B, C, hτc, hτd]
    have hτABA : EqvFig7 (renameWord τ (A ++ B ++ A)) (Z0 ++ (A ++ C ++ A) ++ Z0) := by
      have h0 : renameWord τ (A ++ B ++ A) = renameWord τ A ++ C ++ renameWord τ A := by
        simp only [renameWord, List.map_append]
        exact congrArg (fun x => _ ++ x ++ _) hB'
      rw [h0]
      have s1 : EqvFig7 (renameWord τ A ++ C ++ renameWord τ A)
          ((S1 ++ A ++ Z0) ++ C ++ (S1 ++ A ++ Z0)) :=
        .cong (.cong hτA (.refl C)) hτA
      have hC_S1 : EqvFig7 (C ++ S1) (S1 ++ C) := .symm (derives_d1 c d hcd)
      have hZ0_S1_comm : EqvFig7 (Z0 ++ S1) (S1 ++ Z0) := by
        have q1 := cong_mid [.neg a] (derives_b1 b c hbc) [.neg d]
        have q2 := cong_right (derives_b1 a c hac) [.neg b, .neg d]
        have q3 := cong_left [.neg c, .neg a] (derives_b1 b d hbd)
        have q4 := cong_mid [.neg c] (derives_b1 a d had) [.neg b]
        exact .trans (by simpa [Z0, S1] using q1)
          (.trans (by simpa using q2) (.trans (by simpa using q3) (by simpa [Z0, S1] using q4)))
      have t2 := cong_mid (S1 ++ A ++ Z0) hC_S1 (A ++ Z0)
      have t3 := cong_mid S1 hA_global (C ++ A ++ Z0)
      have t4 := cong_mid S1 hZ0_S1_comm (A ++ C ++ A ++ Z0)
      have t5 := cong_right hS12 (Z0 ++ A ++ C ++ A ++ Z0)
      exact .trans s1 (.trans (by simpa [List.append_assoc] using t2)
        (.trans (by simpa [List.append_assoc] using t3)
          (.trans (by simpa [List.append_assoc] using t4)
            (by simpa [List.append_assoc] using t5))))
    have hren' : EqvFig7 (C ++ renameWord τ (A ++ B ++ A)) (renameWord τ (A ++ B ++ A) ++ B) := by
      have hL : renameWord τ (B ++ (A ++ B ++ A)) = C ++ renameWord τ (A ++ B ++ A) := by
        simp only [renameWord, List.map_append]; exact congrArg (· ++ _) hB'
      have hR : renameWord τ ((A ++ B ++ A) ++ C) = renameWord τ (A ++ B ++ A) ++ B := by
        simp only [renameWord, List.map_append]; exact congrArg (_ ++ ·) hC'
      rwa [hL, hR] at hren
    have hZ0_C : EqvFig7 (Z0 ++ C) (C ++ Z0) := by
      have q1 := cong_left [.neg a] (derives_b4 b c d hbc hbd hcd)
      have q2 := cong_right (derives_b4 a c d hac had hcd) [.neg b]
      exact .trans (by simpa [Z0, C] using q1) (by simpa [Z0, C] using q2)
    have hZ0_B : EqvFig7 (Z0 ++ B) (B ++ Z0) := derives_d1 a b hab
    have hmid : EqvFig7 (Z0 ++ C ++ (A ++ C ++ A) ++ Z0) (Z0 ++ (A ++ C ++ A) ++ B ++ Z0) :=
      .trans (by simpa [List.append_assoc] using cong_right hZ0_C ((A ++ C ++ A) ++ Z0))
        (.trans (cong_left C (.symm hτABA))
          (.trans hren'
            (.trans (cong_right hτABA B)
              (by simpa [List.append_assoc] using cong_left (Z0 ++ (A ++ C ++ A)) hZ0_B))))
    have hcancelL : EqvFig7 (C ++ (A ++ C ++ A) ++ Z0) ((A ++ C ++ A) ++ B ++ Z0) := by
      have p1 := cong_right (.symm hZ02) (C ++ (A ++ C ++ A) ++ Z0)
      have p2 := cong_left Z0 hmid
      have p3 := cong_right hZ02 ((A ++ C ++ A) ++ B ++ Z0)
      exact .trans (by simpa [List.append_assoc] using p1)
        (.trans (by simpa [List.append_assoc] using p2) (by simpa [List.append_assoc] using p3))
    have p1 := cong_left (C ++ (A ++ C ++ A)) (.symm hZ02)
    have p2 := cong_right hcancelL Z0
    have p3 := cong_left ((A ++ C ++ A) ++ B) hZ02
    exact .trans (by simpa [List.append_assoc] using p1)
      (.trans (by simpa [List.append_assoc] using p2) (by simpa [List.append_assoc] using p3))
  -- Finale: (C ++ A)^4 = C ++ (A ++ C ++ A) ++ (C ++ (A ++ C ++ A)) ≈ B ++ C!
  have hACA2 : EqvFig7 ((A ++ C ++ A) ++ (A ++ C ++ A)) [] := by
    have p1 := cong_mid (A ++ C) hA2 (C ++ A)
    have p2 := cong_mid A (.a3 c d hcd) A
    exact .trans (by simpa [List.append_assoc] using p1)
      (.trans (by simpa [C, List.append_assoc] using p2) hA2)
  have hpow : wordPow [.H c d hcd, .H a c hac, .H b d hbd] 4 =
      C ++ (A ++ C ++ A) ++ (C ++ (A ++ C ++ A)) := by
    simp [wordPow, A, C]
  rw [hpow]
  have f1 := cong_left (C ++ (A ++ C ++ A)) hCACA
  have f2 := cong_mid C hACA2 B
  have f3 := derives_b6 c d a b hcd hac.symm hbc.symm had.symm hbd.symm hab
  exact .trans f1 (.trans (by simpa [List.append_assoc] using f2) (by simpa [B, C] using f3))

/-- Exact derivation of `(d4)` on any 6 distinct indices `a, b, c, d, e, f` from `(d4*)`! -/
theorem derives_d4 {N : ℕ} (a b c d e f : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    EqvFig7
      (wordPow [.H a c hac, .H b d hbd, .H a b hab, .H a c hac, .H b d hbd, .X c e hce, .X d f hdf] 3)
      [.H c e hce, .H d f hdf, .H e f hef, .H c e hce, .H d f hdf, .X c e hce, .X d f hdf] := by
  have h6 : 6 ≤ N := card_ge_of_ne6 hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  set A  : WordG N := [.H a c hac, .H b d hbd]
  set A' : WordG N := [.H a e hae, .H b f hbf]
  set B  : WordG N := [.H a b hab]
  set D  : WordG N := [.H e f hef]
  set P  : WordG N := [.H c e hce, .H d f hdf]
  set Q  : WordG N := [.X c e hce, .X d f hdf]
  set Z0 : WordG N := [.neg a, .neg b]
  set S1 : WordG N := [.neg c, .neg d]
  set S2 : WordG N := [.neg e, .neg f]
  set SW2 : WordG N := [.X a e hae, .X b f hbf]
  set V : WordG N := A ++ A' ++ B ++ Z0 ++ A' ++ A
  -- Lift (d4*) via perm6 to (a, b, c, d, e, f)
  have hd4star : EqvFig7 (B ++ V) (V ++ B) := by
    have h := rename_perm (perm6 h6 a b c d e f) (.d4_star h6)
    have hc0 : Fin.castLE h6 (0 : Fin 6) = ⟨0, by omega⟩ := rfl
    have hc1 : Fin.castLE h6 (1 : Fin 6) = ⟨1, by omega⟩ := rfl
    have hc2 : Fin.castLE h6 (2 : Fin 6) = ⟨2, by omega⟩ := rfl
    have hc3 : Fin.castLE h6 (3 : Fin 6) = ⟨3, by omega⟩ := rfl
    have hc4 : Fin.castLE h6 (4 : Fin 6) = ⟨4, by omega⟩ := rfl
    have hc5 : Fin.castLE h6 (5 : Fin 6) = ⟨5, by omega⟩ := rfl
    simpa [d4StarLhs6, d4StarRhs6, liftGen, renameWord, renameGen, hc0, hc1, hc2, hc3, hc4, hc5,
      perm6_0 h6 hab hac had hae haf, perm6_1 h6 hbc hbd hbe hbf,
      perm6_2 h6 hcd hce hcf, perm6_3 h6 hde hdf, perm6_4 h6 hef, perm6_5,
      A, A', B, Z0, V, List.append_assoc] using h
  -- Involutions for A, A', P, Q, Z0, S1, S2, SW2
  have hA2 : EqvFig7 (A ++ A) [] := by
    have s1 := cong_mid [.H a c hac] (derives_b6 b d a c hbd hab.symm hbc had.symm hcd.symm hac) [.H b d hbd]
    exact .trans (by simpa [A, List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using cong_right (.a3 a c hac) [.H b d hbd, .H b d hbd]) (.a3 b d hbd))
  have hA'2 : EqvFig7 (A' ++ A') [] := by
    have s1 := cong_mid [.H a e hae] (derives_b6 b f a e hbf hab.symm hbe haf.symm hef.symm hae) [.H b f hbf]
    exact .trans (by simpa [A', List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using cong_right (.a3 a e hae) [.H b f hbf, .H b f hbf]) (.a3 b f hbf))
  have hP2 : EqvFig7 (P ++ P) [] := by
    have s1 := cong_mid [.H c e hce] (derives_b6 d f c e hdf hcd.symm hde hcf.symm hef.symm hce) [.H d f hdf]
    exact .trans (by simpa [P, List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using cong_right (.a3 c e hce) [.H d f hdf, .H d f hdf]) (.a3 d f hdf))
  have hQ2 : EqvFig7 (Q ++ Q) [] := by
    have s1 := cong_mid [.X c e hce] (derives_b3 d f c e hdf hcd.symm hde hcf.symm hef.symm hce) [.X d f hdf]
    exact .trans (by simpa [Q, List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using cong_right (.a2 c e hce) [.X d f hdf, .X d f hdf]) (.a2 d f hdf))
  have hZ02 : EqvFig7 (Z0 ++ Z0) [] := by
    have s1 := cong_mid [.neg a] (derives_b1 b a hab.symm) [.neg b]
    exact .trans (by simpa [Z0] using s1)
      (.trans (by simpa using cong_right (derives_a1 a) [.neg b, .neg b]) (derives_a1 b))
  have hS12 : EqvFig7 (S1 ++ S1) [] := by
    have s1 := cong_mid [.neg c] (derives_b1 d c hcd.symm) [.neg d]
    exact .trans (by simpa [S1] using s1)
      (.trans (by simpa using cong_right (derives_a1 c) [.neg d, .neg d]) (derives_a1 d))
  have hS22 : EqvFig7 (S2 ++ S2) [] := by
    have s1 := cong_mid [.neg e] (derives_b1 f e hef.symm) [.neg f]
    exact .trans (by simpa [S2] using s1)
      (.trans (by simpa using cong_right (derives_a1 e) [.neg f, .neg f]) (derives_a1 f))
  have hSW22 : EqvFig7 (SW2 ++ SW2) [] := by
    have s1 := cong_mid [.X a e hae] (derives_b3 b f a e hbf hab.symm hbe haf.symm hef.symm hae) [.X b f hbf]
    exact .trans (by simpa [SW2] using s1)
      (.trans (by simpa using cong_right (.a2 a e hae) [.X b f hbf, .X b f hbf]) (.a2 b f hbf))
  -- Step 1: A' ++ B ++ Z0 ++ A' ≈ (A' ++ B ++ A') ++ (Z0 ++ S2 ++ SW2)
  have hA'_global : EqvFig7 (A' ++ (Z0 ++ S2)) ((Z0 ++ S2) ++ A') := by
    have hreord : EqvFig7 (Z0 ++ S2) ([.neg a, .neg e, .neg b, .neg f]) := by
      simpa [Z0, S2] using cong_mid [.neg a] (derives_b1 b e hbe) [.neg f]
    have h1 : EqvFig7 ([.H a e hae, .H b f hbf] ++ [.neg a, .neg e, .neg b, .neg f])
        ([.H a e hae, .neg a, .neg e] ++ [.H b f hbf, .neg b, .neg f]) := by
      have p1 := cong_mid [.H a e hae] (.symm (derives_b4 a b f hab haf hbf)) [.neg e, .neg b, .neg f]
      have p2 := cong_mid [.H a e hae, .neg a] (.symm (derives_b4 e b f hbe.symm hef hbf)) [.neg b, .neg f]
      exact .trans (by simpa [List.append_assoc] using p1) (by simpa [List.append_assoc] using p2)
    have h2 : EqvFig7 ([.H a e hae, .neg a, .neg e] ++ [.H b f hbf, .neg b, .neg f])
        ([.neg a, .neg e, .H a e hae] ++ [.neg b, .neg f, .H b f hbf]) :=
      .cong (.symm (derives_d1 a e hae)) (.symm (derives_d1 b f hbf))
    have h3 : EqvFig7 ([.neg a, .neg e] ++ [.H a e hae, .neg b, .neg f] ++ [.H b f hbf])
        ([.neg a, .neg e] ++ [.neg b, .neg f, .H a e hae] ++ [.H b f hbf]) := by
      have p1 := cong_mid [.neg a, .neg e] (.symm (derives_b4 b a e hab.symm hbe hae)) [.neg f, .H b f hbf]
      have p2 := cong_mid [.neg a, .neg e, .neg b] (.symm (derives_b4 f a e haf.symm hef.symm hae)) [.H b f hbf]
      exact .trans (by simpa [List.append_assoc] using p1) (by simpa [List.append_assoc] using p2)
    exact .trans (cong_left A' hreord)
      (.trans (by simpa [A', List.append_assoc] using h1)
        (.trans (by simpa [List.append_assoc] using h2)
          (.trans (by simpa [List.append_assoc] using h3)
            (by simpa [A', List.append_assoc] using cong_right (.symm hreord) A'))))
  have hA'_SW2 : EqvFig7 (A' ++ SW2) (S2 ++ A') := by
    have p1 := cong_mid [.H a e hae] (.symm (derives_b5 a e b f hae hab haf hbe.symm hef hbf)) [.X b f hbf]
    have p2 : EqvFig7 ([.H a e hae, .X a e hae] ++ [.H b f hbf, .X b f hbf])
        ([.neg e, .H a e hae] ++ [.neg f, .H b f hbf]) :=
      .cong (.symm (.d2 a e hae)) (.symm (.d2 b f hbf))
    have p3 := cong_mid [.neg e] (.symm (derives_b4 f a e haf.symm hef.symm hae)) [.H b f hbf]
    exact .trans (by simpa [A', SW2, List.append_assoc] using p1)
      (.trans (by simpa [List.append_assoc] using p2) (by simpa [S2, A', List.append_assoc] using p3))
  have hU'_eq : EqvFig7 (A' ++ B ++ Z0 ++ A') ((A' ++ B ++ A') ++ (Z0 ++ S2 ++ SW2)) := by
    have s1 := cong_mid (A' ++ B ++ Z0) (.symm hS22) A'
    have s2 := cong_left (A' ++ B ++ Z0 ++ S2) (.symm hA'_SW2)
    have s3 := cong_mid (A' ++ B) (.symm hA'_global) SW2
    exact .trans (by simpa [List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2)
        (by simpa [List.append_assoc] using s3))
  -- Step 2: Global -I on {a,b,c,d,e,f}: G := Z0 ++ S1 ++ S2 commutes with A, A', B!
  have hcomm_neg2 : ∀ (u1 u2 v1 v2 : Fin N),
      u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 →
      EqvFig7 ([.neg u1, .neg u2, .neg v1, .neg v2]) ([.neg v1, .neg v2, .neg u1, .neg u2]) := by
    intro u1 u2 v1 v2 h11 h12 h21 h22
    have p1 := cong_mid [.neg u1] (derives_b1 u2 v1 h21) [.neg v2]
    have p2 := cong_right (derives_b1 u1 v1 h11) [.neg u2, .neg v2]
    have p3 := cong_left [.neg v1, .neg u1] (derives_b1 u2 v2 h22)
    have p4 := cong_mid [.neg v1] (derives_b1 u1 v2 h12) [.neg u2]
    exact .trans (by simpa using p1) (.trans (by simpa using p2)
      (.trans (by simpa using p3) (by simpa using p4)))
  have hcomm_neg2_H : ∀ (u1 u2 v1 v2 : Fin N) (hv : v1 ≠ v2),
      u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 →
      EqvFig7 ([.neg u1, .neg u2, .H v1 v2 hv]) ([.H v1 v2 hv, .neg u1, .neg u2]) := by
    intro u1 u2 v1 v2 hv h11 h12 h21 h22
    have p1 := cong_left [.neg u1] (derives_b4 u2 v1 v2 h21 h22 hv)
    have p2 := cong_right (derives_b4 u1 v1 v2 h11 h12 hv) [.neg u2]
    exact .trans (by simpa using p1) (by simpa using p2)
  set G : WordG N := Z0 ++ S1 ++ S2
  have hG_B : EqvFig7 (G ++ B) (B ++ G) := by
    have p1 := cong_left (Z0 ++ S1) (hcomm_neg2_H e f a b hab hae.symm hbe.symm haf.symm hbf.symm)
    have p2 := cong_mid Z0 (hcomm_neg2_H c d a b hab hac.symm hbc.symm had.symm hbd.symm) S2
    have p3 := cong_right (derives_d1 a b hab) (S1 ++ S2)
    exact .trans (by simpa [G, Z0, S1, S2, B, List.append_assoc] using p1)
      (.trans (by simpa [G, Z0, S1, S2, B, List.append_assoc] using p2)
        (by simpa [G, Z0, S1, S2, B, List.append_assoc] using p3))
  have hG_A : EqvFig7 (G ++ A) (A ++ G) := by
    have hZS1_A : EqvFig7 ((Z0 ++ S1) ++ A) (A ++ (Z0 ++ S1)) := by
      have hreord : EqvFig7 (Z0 ++ S1) ([.neg a, .neg c, .neg b, .neg d]) := by
        simpa [Z0, S1] using cong_mid [.neg a] (derives_b1 b c hbc) [.neg d]
      have q1 := cong_mid [.neg a, .neg c] (hcomm_neg2_H b d a c hac hab.symm hbc had.symm hcd.symm) [.H b d hbd]
      have q2 := cong_right (derives_d1 a c hac) ([.neg b, .neg d, .H b d hbd])
      have q4 := cong_left [.H a c hac, .neg a, .neg c] (derives_d1 b d hbd)
      exact .trans (cong_right hreord A)
        (.trans (by simpa [A, List.append_assoc] using q1)
          (.trans (by simpa [List.append_assoc] using q2)
            (.trans (by simpa [List.append_assoc] using q4)
              (.trans (by simpa [List.append_assoc] using cong_mid [.H a c hac] (hcomm_neg2_H a c b d hbd hab had hbc.symm hcd) [.neg b, .neg d])
                (by simpa [A, List.append_assoc] using cong_left A (.symm hreord))))))
    have hS2_A : EqvFig7 (S2 ++ A) (A ++ S2) := by
      have q1 := cong_right (hcomm_neg2_H e f a c hac hae.symm hce.symm haf.symm hcf.symm) [.H b d hbd]
      have q2 := cong_left [.H a c hac] (hcomm_neg2_H e f b d hbd hbe.symm hde.symm hbf.symm hdf.symm)
      exact .trans (by simpa [S2, A, List.append_assoc] using q1)
        (by simpa [S2, A, List.append_assoc] using q2)
    exact .trans (by simpa [G, List.append_assoc] using cong_left (Z0 ++ S1) hS2_A)
      (by simpa [G, List.append_assoc] using cong_right hZS1_A S2)
  have hG_A' : EqvFig7 (G ++ A') (A' ++ G) := by
    have hG_reord : EqvFig7 G (S1 ++ (Z0 ++ S2)) := by
      simpa [G, Z0, S1, S2, List.append_assoc] using
        cong_right (hcomm_neg2 a b c d hac had hbc hbd) S2
    have hS1_A' : EqvFig7 (S1 ++ A') (A' ++ S1) := by
      have q1 := cong_right (hcomm_neg2_H c d a e hae hac.symm hce had.symm hde) [.H b f hbf]
      have q2 := cong_left [.H a e hae] (hcomm_neg2_H c d b f hbf hbc.symm hcf hbd.symm hdf)
      exact .trans (by simpa [S1, A', List.append_assoc] using q1)
        (by simpa [S1, A', List.append_assoc] using q2)
    exact .trans (cong_right hG_reord A')
      (.trans (by simpa [List.append_assoc] using cong_left S1 (.symm hA'_global))
        (.trans (by simpa [List.append_assoc] using cong_right hS1_A' (Z0 ++ S2))
          (by simpa [List.append_assoc] using cong_left A' (.symm hG_reord))))
  have hG2 : EqvFig7 (G ++ G) [] := by
    have h1 := hcomm_neg2 e f a b hae.symm hbe.symm haf.symm hbf.symm
    have h2 := hcomm_neg2 e f c d hce.symm hde.symm hcf.symm hdf.symm
    have h3 := hcomm_neg2 c d a b hac.symm hbc.symm had.symm hbd.symm
    have p1 := cong_mid (Z0 ++ S1) h1 (S1 ++ S2)
    have p2 := cong_mid Z0 h3 (S2 ++ S1 ++ S2)
    have p3 := cong_right hZ02 (S1 ++ S2 ++ S1 ++ S2)
    have p4 := cong_mid S1 h2 S2
    have p5 := cong_right hS12 (S2 ++ S2)
    exact .trans (by simpa [G, Z0, S1, S2, List.append_assoc] using p1)
      (.trans (by simpa [Z0, S1, S2, List.append_assoc] using p2)
        (.trans (by simpa [Z0, S1, S2, List.append_assoc] using p3)
          (.trans (by simpa [S1, S2, List.append_assoc] using p4)
            (.trans (by simpa [S1, S2, List.append_assoc] using p5) hS22))))
  -- Step 3: S1 ++ SW2 ++ A ≈ Q ++ P ++ SW2
  have hS1_SW2_A : EqvFig7 (S1 ++ SW2 ++ A) (Q ++ P ++ SW2) := by
    have hSW2_A : EqvFig7 (SW2 ++ A) ([.H e c hce.symm, .H f d hdf.symm] ++ SW2) := by
      have p1 := cong_mid [.X a e hae] (derives_b5 b f a c hbf hab.symm hbc haf.symm hcf.symm hac) [.H b d hbd]
      have p2 : EqvFig7 [.X a e hae, .H a c hac] [.H e c hce.symm, .X a e hae] :=
        .symm (derives_c4 a e c hae hac hce.symm)
      have p3 : EqvFig7 [.X b f hbf, .H b d hbd] [.H f d hdf.symm, .X b f hbf] :=
        .symm (derives_c4 b f d hbf hbd hdf.symm)
      have p4 := cong_mid [.H e c hce.symm]
        (derives_b5 a e f d hae haf had hef hde.symm hdf.symm) [.X b f hbf]
      exact .trans (by simpa [SW2, A, List.append_assoc] using p1)
        (.trans (by simpa [List.append_assoc] using EqvFig7.cong p2 p3)
          (by simpa [SW2, List.append_assoc] using p4))
    have hNegH_XH : ∀ (u v : Fin N) (huv : u ≠ v),
        EqvFig7 [.neg u, .H v u huv.symm] [.X u v huv, .H u v huv] := by
      intro u v huv
      exact .trans (.d2 v u huv.symm)
        (.trans (cong_left [.H v u huv.symm] (derives_e1 u v huv)) (.e2_star u v huv))
    have hS1_Hef : EqvFig7 (S1 ++ [.H e c hce.symm, .H f d hdf.symm]) (Q ++ P) := by
      have q1 := cong_mid [.neg c] (derives_b4 d e c hde hcd.symm hce.symm) [.H f d hdf.symm]
      have q2 := EqvFig7.cong (hNegH_XH c e hce) (hNegH_XH d f hdf)
      have q3 := cong_mid [.X c e hce] (.symm (derives_b5 d f c e hdf hcd.symm hde hcf.symm hef.symm hce)) [.H d f hdf]
      exact .trans (by simpa [S1, List.append_assoc] using q1)
        (.trans (by simpa [List.append_assoc] using q2)
          (by simpa [Q, P, List.append_assoc] using q3))
    exact .trans (by simpa [List.append_assoc] using cong_left S1 hSW2_A)
      (by simpa [List.append_assoc] using cong_right hS1_Hef SW2)
  -- Step 4: V ≈ G ++ A ++ (A' ++ B ++ A') ++ Q ++ P ++ SW2
  have hV_eq : EqvFig7 V (G ++ A ++ (A' ++ B ++ A') ++ Q ++ P ++ SW2) := by
    have s1 := cong_mid A hU'_eq A
    have s2 := cong_mid (A ++ (A' ++ B ++ A') ++ Z0 ++ S2) (.symm hS12) (SW2 ++ A)
    have hreord : EqvFig7 (Z0 ++ S2 ++ S1) G := by
      simpa [G, Z0, S1, S2, List.append_assoc] using
        cong_left Z0 (hcomm_neg2 e f c d hce.symm hde.symm hcf.symm hdf.symm)
    have s3 := cong_mid (A ++ (A' ++ B ++ A')) hreord (S1 ++ SW2 ++ A)
    have hG_A'BA' : EqvFig7 ((A' ++ B ++ A') ++ G) (G ++ (A' ++ B ++ A')) := by
      have p1 := cong_left (A' ++ B) (.symm hG_A')
      have p2 := cong_mid A' (.symm hG_B) A'
      have p3 := cong_right (.symm hG_A') (B ++ A')
      exact .trans (by simpa [List.append_assoc] using p1)
        (.trans (by simpa [List.append_assoc] using p2) (by simpa [List.append_assoc] using p3))
    have s4 := cong_mid A hG_A'BA' (S1 ++ SW2 ++ A)
    have s5 := cong_right (.symm hG_A) ((A' ++ B ++ A') ++ (S1 ++ SW2 ++ A))
    have s6 := cong_left (G ++ A ++ (A' ++ B ++ A')) hS1_SW2_A
    exact .trans (by simpa [V, List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2)
        (.trans (by simpa [List.append_assoc] using s3)
          (.trans (by simpa [List.append_assoc] using s4)
            (.trans (by simpa [List.append_assoc] using s5)
              (by simpa [List.append_assoc] using s6)))))
  -- Step 5: SW2 ++ B ≈ D ++ SW2
  have hSW2_B : EqvFig7 (SW2 ++ B) (D ++ SW2) := by
    have p1 := cong_left [.X a e hae] (.symm (.c5 a b f hab haf hbf))
    have p2 : EqvFig7 [.X a e hae, .H a f haf] [.H e f hef, .X a e hae] :=
      .symm (derives_c4 a e f hae haf hef)
    exact .trans (by simpa [SW2, B, List.append_assoc] using p1)
      (by simpa [SW2, D, List.append_assoc] using cong_right p2 [.X b f hbf])
  -- Step 6: Cancel G on left and SW2 on right of (B ++ V ≈ V ++ B)
  have hcore : EqvFig7 (B ++ A ++ (A' ++ B ++ A') ++ Q ++ P)
      (A ++ (A' ++ B ++ A') ++ Q ++ P ++ D) := by
    set R : WordG N := A ++ (A' ++ B ++ A') ++ Q ++ P
    have h1 : EqvFig7 (G ++ B ++ R ++ SW2) (G ++ R ++ D ++ SW2) := by
      have p1 := cong_right hG_B (R ++ SW2)
      have p2 := cong_left B (.symm hV_eq)
      have p3 := cong_right hV_eq B
      have p4 := cong_left (G ++ R) hSW2_B
      exact .trans (by simpa [R, List.append_assoc] using p1)
        (.trans (by simpa [R, List.append_assoc] using p2)
          (.trans hd4star
            (.trans (by simpa [R, List.append_assoc] using p3)
              (by simpa [R, List.append_assoc] using p4))))
    have h2 : EqvFig7 (B ++ R ++ SW2) (R ++ D ++ SW2) := by
      have q1 := cong_right (.symm hG2) (B ++ R ++ SW2)
      have q2 := cong_left G h1
      have q3 := cong_right hG2 (R ++ D ++ SW2)
      exact .trans (by simpa [List.append_assoc] using q1)
        (.trans (by simpa [List.append_assoc] using q2) (by simpa [List.append_assoc] using q3))
    have q1 := cong_left (B ++ R) (.symm hSW22)
    have q2 := cong_right h2 SW2
    have q3 := cong_left (R ++ D) hSW22
    exact .trans (by simpa [R, List.append_assoc] using q1)
      (.trans (by simpa [R, List.append_assoc] using q2) (by simpa [R, List.append_assoc] using q3))
  -- Step 7: (A' ++ B ++ A') ++ (A ++ B ++ A) ++ (A' ++ B ++ A') ≈ Q ++ (P ++ D ++ P) ++ Q
  have hA'BA'2 : EqvFig7 ((A' ++ B ++ A') ++ (A' ++ B ++ A')) [] := by
    have p1 := cong_mid (A' ++ B) hA'2 (B ++ A')
    have p2 := cong_mid A' (.a3 a b hab) A'
    exact .trans (by simpa [List.append_assoc] using p1)
      (.trans (by simpa [B, List.append_assoc] using p2) hA'2)
  have hbraid_Q : EqvFig7 ((A' ++ B ++ A') ++ (A ++ B ++ A) ++ (A' ++ B ++ A'))
      (Q ++ (P ++ D ++ P) ++ Q) := by
    have hstep1 : EqvFig7 ((A ++ B ++ A) ++ (A' ++ B ++ A') ++ Q ++ P)
        ((A' ++ B ++ A') ++ Q ++ P ++ D) := by
      have p1 := cong_left A hcore
      have p2 := cong_right hA2 ((A' ++ B ++ A') ++ Q ++ P ++ D)
      exact .trans (by simpa [List.append_assoc] using p1) (by simpa [List.append_assoc] using p2)
    have hstep2 : EqvFig7 ((A' ++ B ++ A') ++ (A ++ B ++ A) ++ (A' ++ B ++ A') ++ Q)
        (Q ++ (P ++ D ++ P)) := by
      have p1 := cong_mid ((A' ++ B ++ A') ++ (A ++ B ++ A) ++ (A' ++ B ++ A') ++ Q) (.symm hP2) []
      have p2 := cong_mid (A' ++ B ++ A') hstep1 P
      have p3 := cong_right hA'BA'2 (Q ++ P ++ D ++ P)
      exact .trans (by simpa [List.append_assoc] using p1)
        (.trans (by simpa [List.append_assoc] using p2) (by simpa [List.append_assoc] using p3))
    have p1 := cong_left ((A' ++ B ++ A') ++ (A ++ B ++ A) ++ (A' ++ B ++ A')) (.symm hQ2)
    have p2 := cong_right hstep2 Q
    exact .trans (by simpa [List.append_assoc] using p1) (by simpa [List.append_assoc] using p2)
  -- Step 8: Conjugate hbraid_Q by Q
  have hQ_A' : EqvFig7 (Q ++ A' ++ Q) A := by
    have hc1 := conj_swap_word c e hce A'
    have hc2 := conj_swap_word d f hdf (renameWord (Equiv.swap c e) A')
    have heq : renameWord (Equiv.swap d f) (renameWord (Equiv.swap c e) A') = A := by
      simp [renameWord, renameGen, A', A,
        Equiv.swap_apply_of_ne_of_ne hac hae, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hbc hbe, Equiv.swap_apply_of_ne_of_ne hcf.symm hef.symm,
        Equiv.swap_apply_of_ne_of_ne had haf, Equiv.swap_apply_of_ne_of_ne hcd hcf,
        Equiv.swap_apply_of_ne_of_ne hbd hbf]
    rw [heq] at hc2
    have hsw : EqvFig7 Q ([.X d f hdf, .X c e hce]) :=
      derives_b3 c e d f hce hcd hcf hde.symm hef hdf
    have s1 := cong_right hsw (A' ++ Q)
    have s2 := cong_mid [.X d f hdf] hc1 [.X d f hdf]
    exact .trans (by simpa [Q, List.append_assoc] using s1)
      (.trans (by simpa [Q, List.append_assoc] using s2) (by simpa [List.append_assoc] using hc2))
  have hQ_A : EqvFig7 (Q ++ A ++ Q) A' := by
    have s1 := cong_mid Q (.symm hQ_A') Q
    have s2 := cong_right hQ2 (A' ++ Q ++ Q)
    have s3 := cong_left A' hQ2
    exact .trans (by simpa [List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2) (by simpa [List.append_assoc] using s3))
  have hQ_B : EqvFig7 (Q ++ B ++ Q) B := by
    have p1 := cong_left [.X c e hce] (derives_b5 d f a b hdf had.symm hbd.symm haf.symm hbf.symm hab)
    have p2 := cong_right (derives_b5 c e a b hce hac.symm hbc.symm hae.symm hbe.symm hab) [.X d f hdf]
    have hQB : EqvFig7 (Q ++ B) (B ++ Q) :=
      .trans (by simpa [Q, B, List.append_assoc] using p1) (by simpa [Q, B, List.append_assoc] using p2)
    exact .trans (cong_right hQB Q) (by simpa using cong_left B hQ2)
  have hQ_A'BA' : EqvFig7 (Q ++ (A' ++ B ++ A') ++ Q) (A ++ B ++ A) := by
    have s1 := conj_three_invol (x := Q) (u := A') (v := B) (w := A') hQ2
    have s2 := EqvFig7.cong (.cong hQ_A' hQ_B) hQ_A'
    exact .trans (by simpa [List.append_assoc] using s1) (by simpa [List.append_assoc] using s2)
  have hQ_ABA : EqvFig7 (Q ++ (A ++ B ++ A) ++ Q) (A' ++ B ++ A') := by
    have s1 := conj_three_invol (x := Q) (u := A) (v := B) (w := A) hQ2
    have s2 := EqvFig7.cong (.cong hQ_A hQ_B) hQ_A
    exact .trans (by simpa [List.append_assoc] using s1) (by simpa [List.append_assoc] using s2)
  have hbraid : EqvFig7 ((A ++ B ++ A) ++ (A' ++ B ++ A') ++ (A ++ B ++ A)) (P ++ D ++ P) := by
    have s1 := conj_three_invol (x := Q) (u := A' ++ B ++ A') (v := A ++ B ++ A) (w := A' ++ B ++ A') hQ2
    have s2 := EqvFig7.cong (.cong hQ_A'BA' hQ_ABA) hQ_A'BA'
    have s3 := cong_mid Q hbraid_Q Q
    have s4 := cong_right hQ2 ((P ++ D ++ P) ++ Q ++ Q)
    have s5 := cong_left (P ++ D ++ P) hQ2
    exact .trans (.symm s2)
      (.trans (by simpa [List.append_assoc] using (.symm s1))
        (.trans (by simpa [List.append_assoc] using s3)
          (.trans (by simpa [List.append_assoc] using s4) (by simpa [List.append_assoc] using s5))))
  -- Finale: wordPow (A ++ B ++ A ++ Q) 3 ≈ P ++ D ++ P ++ Q!
  have hpow : wordPow [.H a c hac, .H b d hbd, .H a b hab, .H a c hac, .H b d hbd, .X c e hce, .X d f hdf] 3 =
      (A ++ B ++ A) ++ (Q ++ (A ++ B ++ A) ++ Q) ++ (A ++ B ++ A) ++ Q := by
    simp [wordPow, A, B, Q]
  rw [hpow]
  have f1 := cong_mid (A ++ B ++ A) hQ_ABA ((A ++ B ++ A) ++ Q)
  have f2 := cong_right hbraid Q
  exact .trans (by simpa [List.append_assoc] using f1)
    (by simpa [P, D, Q, List.append_assoc] using f2)

/-! ### 7. Main Theorems: Lemma A.1 & Complete Proposition 4.8 -/

/-- **Lemma A.1 (Appendix A.2 — PROVED UNCONDITIONALLY WITH ZERO `sorry`s)**:
Every relation of Figure 6 (`EqvFig6`, Fang–Heunen–Kaarsgaard [17]) is derivable from
the simplified 12-axiom theory of Figure 7 (`EqvFig7`) in every dimension `N : ℕ`! -/
theorem lemma_A_1 {N : ℕ} {w1 w2 : WordG N} (h : EqvFig6 w1 w2) : EqvFig7 w1 w2 := by
  induction h with
  | refl w => exact .refl w
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cong _ _ ih1 ih2 => exact .cong ih1 ih2
  | a1 a => exact derives_a1 a
  | a2 a b hab => exact .a2 a b hab
  | a3 a b hab => exact .a3 a b hab
  | b1 a b hab => exact derives_b1 a b hab
  | b2 a b c hab hac hbc => exact derives_b2 a b c hab hac hbc
  | b3 a b c d hab hac had hbc hbd hcd => exact derives_b3 a b c d hab hac had hbc hbd hcd
  | b4 a b c hab hac hbc => exact derives_b4 a b c hab hac hbc
  | b5 a b c d hab hac had hbc hbd hcd => exact derives_b5 a b c d hab hac had hbc hbd hcd
  | b6 a b c d hab hac had hbc hbd hcd => exact derives_b6 a b c d hab hac had hbc hbd hcd
  | c1 a b hab => exact .c1 a b hab
  | c2 a b c hab hac hbc => exact derives_c2 a b c hab hac hbc
  | c3 a b c hab hac hbc => exact derives_c3 a b c hab hac hbc
  | c4 a b c hab hac hbc => exact derives_c4 a b c hab hac hbc
  | c5 a b c hab hac hbc => exact .c5 a b c hab hac hbc
  | d1 a b hab => exact derives_d1 a b hab
  | d2 a b hab => exact .d2 a b hab
  | d3 a b c d hab hac had hbc hbd hcd => exact derives_d3 a b c d hab hac had hbc hbd hcd
  | d4 a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef =>
    exact derives_d4 a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  | e1 b c hbc => exact derives_e1 b c hbc
  | e2 b c hbc => exact derives_e2 b c hbc

/-- **Proposition 4.8 (Complete Equivalence of Figures 6 and 7, Appendix A.2)**:
Given Theorem 4.4 (`CompletenessFig6 N`), Figure 7 (`EqvFig7`) is BOTH sound AND complete
for `𝒢_N*` representing `U_N(ℤ[1/√2])`, and coincides with `EqvFig6`! -/
theorem proposition_4_8_iff_fig6 {N : ℕ} (hComp : CompletenessFig6 N) (w1 w2 : WordG N) :
    EqvFig6 w1 w2 ↔ EqvFig7 w1 w2 :=
  ⟨lemma_A_1, proposition_4_8_sound hComp⟩

theorem proposition_4_8 {N : ℕ} (hComp : CompletenessFig6 N) (w1 w2 : WordG N) :
    evalWord w1 = evalWord w2 ↔ EqvFig7 w1 w2 :=
  (hComp w1 w2).trans (proposition_4_8_iff_fig6 hComp w1 w2)

end AppendixA2

end EqvFig7

end GenG

end RealCliffordCH

end
