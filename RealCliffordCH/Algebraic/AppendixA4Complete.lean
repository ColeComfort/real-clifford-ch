module

public import RealCliffordCH.Algebraic.AppendixA4
public import Mathlib.Tactic

@[expose] public section

/-!
# Appendix A.4.2 (Part 3): Schreier Crossed-Product Construction and Theorem 4.10

This module completes the unconditional proof of **Theorem 4.10** (Completeness of Figure 8
`EqvFig8` for `𝒫_{2^n}*`, given Theorem 4.4 `CompletenessFig6 (2^n)`) for ALL `n ≥ 3`:

1. **Quotient Group `Q hn` (`WordP (2^n) / EqvFig8 hn (canonM n hn)`)**:
   - Full `Group` structure (`word_mul_inv`, `word_inv_mul`).
   - Universal `HH` cancellation (`qHH_mul_cancel`), universal `ZX`/permutation conjugation
     (`qHH_conj_ZX`, `qHH_conj_perm`), universal Eq (40) conjugation (`qHH_conj_neg_first`,
     `qHH_conj_neg_second`), universal `HH` flips (`qHH_flip_right`, `qHH_flip_left`),
     and universal disjoint commutation (`qHH_comm_gen_disjoint`).
2. **Involutive Automorphisms `αZ, αH : Q hn →* Q hn`**:
   - Conjugation by `(-1)_[0]` (`αZ`) and by `H_[0,1]` (`αH`), proved independent of auxiliary
     indices/pairs and respecting all 27 axioms `(20)–(46)` of Figure 8.
   - Crossed-product commutation laws (`αZ c = c⁻¹`, `αH c = c⁻¹`, `αH (αZ q) = c * αZ (αH q) * c⁻¹`)
     for `c := ⟦[.negX 0 0 1]⟧`.
3. **Schreier Crossed-Product Extension `GExt hn = Q hn × Bool × Bool` and Theorem 4.10**:
   - Group extension `GExt hn` and homomorphism `φ : WordG (2^n) → GExt hn` satisfying
     `φ (GenP.embed w) = (⟦w⟧, false, false)` and respecting all 12 axioms of Figure 7 (`EqvFig7`).
   - **`theorem_4_10_completeness_fig8`**: `GenG.CompletenessFig6 (2^n) → GenP.CompletenessFig8 hn (canonFig8Macros n hn)`.
-/

namespace RealCliffordCH

namespace GenP

namespace AppendixA4

open GenG Matrix EqvFig8

/-! ### Section 1: Quotient Group `Q hn` and Universal `HH` Algebra -/

section QuotientGroup

variable {n : ℕ} {hn : 3 ≤ n}

/-- Every word in `𝒫_{2^n}*` cancels its formal inverse `wordInv w` in `EqvFig8`! -/
theorem word_mul_inv (w : WordP (2 ^ n)) :
    EqvFig8 hn (canonM n hn) (w ++ wordInv w) [] := by
  induction w with
  | nil => exact .refl []
  | cons g ws ih =>
    have hcons : (g :: ws) ++ wordInv (g :: ws) = [g] ++ (ws ++ wordInv ws) ++ [genInv g] := by
      simp [wordInv, List.append_assoc]
    rw [hcons]
    have hmid : EqvFig8 hn (canonM n hn) ([g] ++ (ws ++ wordInv ws) ++ [genInv g])
        ([g] ++ [] ++ [genInv g]) := cong_mid [g] ih [genInv g]
    have hsingle : EqvFig8 hn (canonM n hn) [g, genInv g] [] := by
      cases g with
      | negNeg a b => exact zx_mul_inv (w := [.negNeg a b]) (by intro x hx; simp at hx; subst hx; trivial)
      | negX c a b hab => exact zx_mul_inv (w := [.negX c a b hab]) (by intro x hx; simp at hx; subst hx; trivial)
      | XX a b c d hab hcd => exact zx_mul_inv (w := [.XX a b c d hab hcd]) (by intro x hx; simp at hx; subst hx; trivial)
      | HH a b c d hab hcd => exact HH_inv_all (hn := hn) a b c d hab hcd
    exact .trans hmid (by simpa using hsingle)

theorem word_inv_mul (w : WordP (2 ^ n)) :
    EqvFig8 hn (canonM n hn) (wordInv w ++ w) [] := by
  induction w with
  | nil => exact .refl []
  | cons g ws ih =>
    have hcons : wordInv (g :: ws) ++ (g :: ws) = wordInv ws ++ ([genInv g, g] ++ ws) := by
      simp [wordInv, List.append_assoc]
    rw [hcons]
    have hsingle : EqvFig8 hn (canonM n hn) [genInv g, g] [] := by
      cases g with
      | negNeg a b => exact zx_inv_mul (w := [.negNeg a b]) (by intro x hx; simp at hx; subst hx; trivial)
      | negX c a b hab => exact zx_inv_mul (w := [.negX c a b hab]) (by intro x hx; simp at hx; subst hx; trivial)
      | XX a b c d hab hcd => exact zx_inv_mul (w := [.XX a b c d hab hcd]) (by intro x hx; simp at hx; subst hx; trivial)
      | HH a b c d hab hcd => exact HH_inv_all (hn := hn) c d a b hcd hab
    have hmid : EqvFig8 hn (canonM n hn) (wordInv ws ++ ([genInv g, g] ++ ws))
        (wordInv ws ++ ([] ++ ws)) := cong_left (wordInv ws) (cong_right hsingle ws)
    exact .trans hmid (by simpa using ih)

/-- Setoid on `WordP (2 ^ n)` induced by `EqvFig8 hn (canonM n hn)`. -/
def fig8Setoid (hn : 3 ≤ n) : Setoid (WordP (2 ^ n)) where
  r := EqvFig8 hn (canonM n hn)
  iseqv := ⟨EqvFig8.refl, fun h => EqvFig8.symm h, fun h1 h2 => EqvFig8.trans h1 h2⟩

/-- The quotient group `Q hn := WordP (2 ^ n) / EqvFig8 hn (canonM n hn)`. -/
def Q (hn : 3 ≤ n) := Quotient (fig8Setoid hn)

/-- Canonical projection `WordP (2 ^ n) → Q hn`. -/
def qWord (hn : 3 ≤ n) (w : WordP (2 ^ n)) : Q hn := Quotient.mk (fig8Setoid hn) w

lemma qWord_eq_iff {w1 w2 : WordP (2 ^ n)} :
    qWord hn w1 = qWord hn w2 ↔ EqvFig8 hn (canonM n hn) w1 w2 :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma qWord_sound {w1 w2 : WordP (2 ^ n)} (h : EqvFig8 hn (canonM n hn) w1 w2) :
    qWord hn w1 = qWord hn w2 :=
  Quotient.sound h

/-- Word inversion preserves `EqvFig8` (since it computes group inverses!). -/
lemma eqv_wordInv {u v : WordP (2 ^ n)} (h : EqvFig8 hn (canonM n hn) u v) :
    EqvFig8 hn (canonM n hn) (wordInv u) (wordInv v) := by
  have h1 : EqvFig8 hn (canonM n hn) (wordInv u) (wordInv u ++ (v ++ wordInv v)) := by
    simpa using cong_left (wordInv u) (.symm (word_mul_inv (hn := hn) v))
  have h2 : EqvFig8 hn (canonM n hn) (wordInv u ++ (v ++ wordInv v))
      ((wordInv u ++ u) ++ wordInv v) := by
    simpa [List.append_assoc] using cong_mid (wordInv u) (.symm h) (wordInv v)
  have h3 : EqvFig8 hn (canonM n hn) ((wordInv u ++ u) ++ wordInv v) (wordInv v) := by
    simpa using cong_right (word_inv_mul (hn := hn) u) (wordInv v)
  exact .trans h1 (.trans h2 h3)

instance : One (Q hn) := ⟨qWord hn []⟩

instance : Mul (Q hn) :=
  ⟨Quotient.lift₂ (fun u v => qWord hn (u ++ v))
    (fun _ _ _ _ h1 h2 => Quotient.sound (.cong h1 h2))⟩

instance : Inv (Q hn) :=
  ⟨Quotient.lift (fun u => qWord hn (wordInv u))
    (fun _ _ h => Quotient.sound (eqv_wordInv h))⟩

lemma qWord_nil : qWord hn [] = 1 := rfl
lemma qWord_append (u v : WordP (2 ^ n)) : qWord hn (u ++ v) = qWord hn u * qWord hn v := rfl
lemma qWord_wordInv (u : WordP (2 ^ n)) : qWord hn (wordInv u) = (qWord hn u)⁻¹ := rfl

instance : Group (Q hn) where
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun u v w => ?_)
    exact Quotient.sound (by rw [List.append_assoc])
  one_mul a := by
    refine Quotient.inductionOn a (fun u => ?_)
    exact Quotient.sound (by simp)
  mul_one a := by
    refine Quotient.inductionOn a (fun u => ?_)
    exact Quotient.sound (by simp)
  inv_mul_cancel a := by
    refine Quotient.inductionOn a (fun u => ?_)
    exact Quotient.sound (word_inv_mul (hn := hn) u)

/-- Shorthand constructors in `Q hn`. -/
def qGen (hn : 3 ≤ n) (g : GenP (2 ^ n)) : Q hn := qWord hn [g]
def qNN (hn : 3 ≤ n) (a b : Fin (2 ^ n)) : Q hn := qGen hn (.negNeg a b)
def qNX (hn : 3 ≤ n) (c a b : Fin (2 ^ n)) (hab : a ≠ b) : Q hn := qGen hn (.negX c a b hab)
def qXX (hn : 3 ≤ n) (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) : Q hn :=
  qGen hn (.XX a b c d hab hcd)
def qHH (hn : 3 ≤ n) (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) : Q hn :=
  qGen hn (.HH a b c d hab hcd)
def qH0132 (hn : 3 ≤ n) : Q hn := qGen hn (genH0132 hn)

lemma qWord_cons (g : GenP (2 ^ n)) (w : WordP (2 ^ n)) :
    qWord hn (g :: w) = qGen hn g * qWord hn w := rfl

/-- Canonical indices `0..7 : Fin (2^n)` for `n ≥ 3`. -/
def f0 (hn : 3 ≤ n) : Fin (2 ^ n) := ⟨0, by have := eight_le_two_pow hn; omega⟩
def f1 (hn : 3 ≤ n) : Fin (2 ^ n) := ⟨1, by have := eight_le_two_pow hn; omega⟩
def f2 (hn : 3 ≤ n) : Fin (2 ^ n) := ⟨2, by have := eight_le_two_pow hn; omega⟩
def f3 (hn : 3 ≤ n) : Fin (2 ^ n) := ⟨3, by have := eight_le_two_pow hn; omega⟩
def f4 (hn : 3 ≤ n) : Fin (2 ^ n) := ⟨4, by have := eight_le_two_pow hn; omega⟩
def f5 (hn : 3 ≤ n) : Fin (2 ^ n) := ⟨5, by have := eight_le_two_pow hn; omega⟩
def f6 (hn : 3 ≤ n) : Fin (2 ^ n) := ⟨6, by have := eight_le_two_pow hn; omega⟩
def f7 (hn : 3 ≤ n) : Fin (2 ^ n) := ⟨7, by have := eight_le_two_pow hn; omega⟩

lemma f0_val : (f0 hn).val = 0 := rfl
lemma f1_val : (f1 hn).val = 1 := rfl
lemma f2_val : (f2 hn).val = 2 := rfl
lemma f3_val : (f3 hn).val = 3 := rfl
lemma f4_val : (f4 hn).val = 4 := rfl
lemma f5_val : (f5 hn).val = 5 := rfl
lemma f6_val : (f6 hn).val = 6 := rfl
lemma f7_val : (f7 hn).val = 7 := rfl

/-- Preserves `a ≠ b` type without unfolding `f0..f7` into `Fin.mk`! -/
lemma f_ne_f {a b : Fin (2 ^ n)} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

lemma qNN_self (a : Fin (2 ^ n)) : qNN hn a a = 1 :=
  qWord_sound (.eq20 a)

lemma qNN_symm (a b : Fin (2 ^ n)) : qNN hn a b = qNN hn b a :=
  qWord_sound (.eq21 a b)

lemma qNN_mul (a b c : Fin (2 ^ n)) : qNN hn a b * qNN hn b c = qNN hn a c :=
  qWord_sound (.eq22 a b c)

lemma qNN_inv (a b : Fin (2 ^ n)) : (qNN hn a b)⁻¹ = qNN hn a b := rfl

lemma qNN_sq (a b : Fin (2 ^ n)) : qNN hn a b * qNN hn a b = 1 :=
  calc qNN hn a b * qNN hn a b = qNN hn a b * (qNN hn a b)⁻¹ := rfl
    _ = 1 := mul_inv_cancel _

lemma qHH_inv (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
    (qHH hn a b c d hab hcd)⁻¹ = qHH hn c d a b hcd hab := rfl

lemma qHH_symm_distinct (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    qHH hn a b c d hab hcd = qHH hn c d a b hcd hab :=
  qWord_sound (HH_symm_distinct (hn := hn) a b c d hab hac had hbc hbd hcd)

lemma qHH_sq_distinct (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    qHH hn a b c d hab hcd * qHH hn a b c d hab hcd = 1 :=
  qWord_sound (HH_sq_distinct (hn := hn) a b c d hab hac had hbc hbd hcd)

lemma qHH_self (a b : Fin (2 ^ n)) (hab : a ≠ b) :
    qHH hn a b a b hab hab = 1 := by
  obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn [a, b] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
  have hm := qWord_sound (HH_merge_all (hn := hn) a b a b e f hab hab hef
    he.1 he.2 he.1 he.2 hf.1 hf.2 hf.1 hf.2)
  have hinv := qWord_sound (HH_inv_all (hn := hn) a b e f hab hef)
  exact hm.symm.trans hinv

/-- **Universal `HH` Cancellation (ZERO disjointness hypotheses!)**:
`qHH a b p q * qHH p q c d = qHH a b c d` for ALL `a ≠ b, c ≠ d, p ≠ q`! -/
theorem qHH_mul_cancel (a b c d p q : Fin (2 ^ n))
    (hab : a ≠ b) (hcd : c ≠ d) (hpq : p ≠ q) :
    qHH hn a b p q hab hpq * qHH hn p q c d hpq hcd = qHH hn a b c d hab hcd := by
  obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn [a, b, c, d, p, q] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
  have m1 : qHH hn a b e f hab hef * qHH hn e f p q hef hpq = qHH hn a b p q hab hpq :=
    qWord_sound (HH_merge_all (hn := hn) a b p q e f hab hpq hef
      he.1 he.2.1 he.2.2.2.2.1 he.2.2.2.2.2 hf.1 hf.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2)
  have m2 : qHH hn p q e f hpq hef * qHH hn e f c d hef hcd = qHH hn p q c d hpq hcd :=
    qWord_sound (HH_merge_all (hn := hn) p q c d e f hpq hcd hef
      he.2.2.2.2.1 he.2.2.2.2.2 he.2.2.1 he.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2 hf.2.2.1 hf.2.2.2.1)
  have m3 : qHH hn a b e f hab hef * qHH hn e f c d hef hcd = qHH hn a b c d hab hcd :=
    qWord_sound (HH_merge_all (hn := hn) a b c d e f hab hcd hef
      he.1 he.2.1 he.2.2.1 he.2.2.2.1 hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1)
  have hinv : qHH hn e f p q hef hpq * qHH hn p q e f hpq hef = 1 :=
    qWord_sound (HH_inv_all (hn := hn) e f p q hef hpq)
  calc qHH hn a b p q hab hpq * qHH hn p q c d hpq hcd
      = (qHH hn a b e f hab hef * qHH hn e f p q hef hpq) *
        (qHH hn p q e f hpq hef * qHH hn e f c d hef hcd) := by rw [← m1, ← m2]
    _ = qHH hn a b e f hab hef * (qHH hn e f p q hef hpq * qHH hn p q e f hpq hef) *
        qHH hn e f c d hef hcd := by group
    _ = qHH hn a b e f hab hef * qHH hn e f c d hef hcd := by rw [hinv, mul_one]
    _ = qHH hn a b c d hab hcd := m3

/-- **General `ZX` Conjugation of Any Distinct `HH`** in `Q hn`. -/
theorem qHH_conj_ZX {u : WordP (2 ^ n)} (hu : hasNoHH u)
    (a b c d a' b' c' d' : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d') (hbc' : b' ≠ c') (hbd' : b' ≠ d') (hcd' : c' ≠ d')
    (heval : evalWordP (u ++ [.HH a b c d hab hcd] ++ wordInv u) =
             evalWordP [.HH a' b' c' d' hab' hcd']) :
    qWord hn u * qHH hn a b c d hab hcd * (qWord hn u)⁻¹ = qHH hn a' b' c' d' hab' hcd' := by
  have hσ_eq : qHH hn a b c d hab hcd =
      qWord hn (canonSigma hn a b c d) * qH0132 hn * qWord hn (canonSigma' hn a b c d) :=
    qWord_sound (HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd)
  have hσ_inv : qWord hn (canonSigma' hn a b c d) = (qWord hn (canonSigma hn a b c d))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply qWord_sound
    apply zx_complete (hasNoHH_append (canonSigma'_hasNoHH hn a b c d) (canonSigma_hasNoHH hn a b c d))
      (by intro g hg; cases hg)
    have hev := evenTransp4_length_even hn a b c d
    have hrev_ev : (evenTransp4 hn a b c d).reverse.length % 2 = 0 := by simpa using hev
    rw [evalWordP_append, canonSigma, canonSigma', evalWordP_pairTransps _ hrev_ev,
        evalWordP_pairTransps _ hev, transpPerm_reverse, ← permMat_mul]
    simp [permMat_one, evalWordP, GenP.evalWord]
  set v := u ++ canonSigma hn a b c d
  have hv : hasNoHH v := hasNoHH_append hu (canonSigma_hasNoHH hn a b c d)
  have h1 : qWord hn u * qHH hn a b c d hab hcd * (qWord hn u)⁻¹ =
      qWord hn (v ++ [genH0132 hn] ++ wordInv v) := by
    rw [hσ_eq, hσ_inv]
    simp only [v, qWord_append, qWord_wordInv, _root_.mul_inv_rev, qH0132, qGen, mul_assoc]
  rw [h1]
  apply qWord_sound
  apply ZX_conj_H0132 (hn := hn) hv a' b' c' d' hab' hac' had' hbc' hbd' hcd'
  have hsound : evalWordP (v ++ [genH0132 hn] ++ wordInv v) =
      evalWordP (u ++ [.HH a b c d hab hcd] ++ wordInv u) := by
    have hq : EqvFig8 hn (canonM n hn) (v ++ [genH0132 hn] ++ wordInv v)
        (u ++ [.HH a b c d hab hcd] ++ wordInv u) := by
      rw [← qWord_eq_iff, qWord_append, qWord_append, qWord_wordInv,
          qWord_append, qWord_append, qWord_wordInv]
      exact h1.symm
    exact hq.sound
  exact hsound.trans heval

/-- **Universal Permutation Conjugation of Arbitrary `HH`** (even overlapping `{a,b}` and `{c,d}`!):
If `hu : hasNoHH u` and `evalWordP u = permMat π`, then
`qWord u * qHH a b c d * (qWord u)⁻¹ = qHH (π a) (π b) (π c) (π d)`. -/
theorem qHH_conj_perm {u : WordP (2 ^ n)} (hu : hasNoHH u) {π : Equiv.Perm (Fin (2 ^ n))}
    (hπ : evalWordP u = permMat π)
    (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
    qWord hn u * qHH hn a b c d hab hcd * (qWord hn u)⁻¹ =
      qHH hn (π a) (π b) (π c) (π d) (fun h => hab (π.injective h)) (fun h => hcd (π.injective h)) := by
  have hinv_mat : evalWordP (wordInv u) = permMat π⁻¹ := by
    have hL := (evalWordP_wordInv_mul u).2
    have hR : permMat π * permMat π⁻¹ = 1 := by rw [← permMat_mul]; simp [permMat_one]
    calc evalWordP (wordInv u) = evalWordP (wordInv u) * (permMat π * permMat π⁻¹) := by rw [hR, Matrix.mul_one]
      _ = (evalWordP (wordInv u) * evalWordP u) * permMat π⁻¹ := by rw [hπ, Matrix.mul_assoc]
      _ = permMat π⁻¹ := by rw [hL, Matrix.one_mul]
  have hdist : ∀ (p q r s : Fin (2 ^ n)) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
      (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s),
      qWord hn u * qHH hn p q r s hpq hrs * (qWord hn u)⁻¹ =
      qHH hn (π p) (π q) (π r) (π s) (fun h => hpq (π.injective h)) (fun h => hrs (π.injective h)) := by
    intro p q r s hpq hpr hps hqr hqs hrs
    apply qHH_conj_ZX hu p q r s (π p) (π q) (π r) (π s) hpq hpr hps hqr hqs hrs
      (fun h => hpq (π.injective h)) (fun h => hpr (π.injective h)) (fun h => hps (π.injective h))
      (fun h => hqr (π.injective h)) (fun h => hqs (π.injective h)) (fun h => hrs (π.injective h))
    rw [evalWordP_append, evalWordP_append, hπ, hinv_mat]
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    have hinv_c : permMat π⁻¹ * permMat π = 1 := by rw [← permMat_mul]; simp [permMat_one]
    calc permMat π * ((GenG.H p q hpq).toMat * (GenG.H r s hrs).toMat) * permMat π⁻¹
        = (permMat π * (GenG.H p q hpq).toMat * permMat π⁻¹) *
          (permMat π * (GenG.H r s hrs).toMat * permMat π⁻¹) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (permMat π⁻¹) (permMat π), hinv_c, Matrix.one_mul]
      _ = (GenG.H (π p) (π q) _).toMat * (GenG.H (π r) (π s) _).toMat := by
          rw [permMat_conj_H π p q hpq, permMat_conj_H π r s hrs]
  obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn [a, b, c, d] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
  have hsplit : qHH hn a b c d hab hcd = qHH hn a b e f hab hef * qHH hn e f c d hef hcd :=
    (qHH_mul_cancel a b c d e f hab hcd hef).symm
  rw [hsplit]
  calc qWord hn u * (qHH hn a b e f hab hef * qHH hn e f c d hef hcd) * (qWord hn u)⁻¹
      = (qWord hn u * qHH hn a b e f hab hef * (qWord hn u)⁻¹) *
        (qWord hn u * qHH hn e f c d hef hcd * (qWord hn u)⁻¹) := by group
    _ = qHH hn (π a) (π b) (π e) (π f) _ _ * qHH hn (π e) (π f) (π c) (π d) _ _ := by
        rw [hdist a b e f hab (Ne.symm he.1) (Ne.symm hf.1) (Ne.symm he.2.1) (Ne.symm hf.2.1) hef,
            hdist e f c d hef he.2.2.1 he.2.2.2 hf.2.2.1 hf.2.2.2 hcd]
    _ = qHH hn (π a) (π b) (π c) (π d) _ _ := qHH_mul_cancel _ _ _ _ _ _ _ _ _

/-- Clean `O(1)` formula for conjugating any matrix `A` by `permMat π`! -/
lemma permMat_conj_apply (π : Equiv.Perm (Fin (2 ^ n))) (A : NMat (2 ^ n)) (i j : Fin (2 ^ n)) :
    (permMat π * A * permMat π⁻¹) i j = A (π⁻¹ i) (π⁻¹ j) := by
  have hL : ∀ k, (permMat π * A) i k = A (π⁻¹ i) k := by
    intro k
    rw [Matrix.mul_apply]
    have ht : ∀ m : Fin (2 ^ n), permMat π i m * A m k =
        if m = π⁻¹ i then A (π⁻¹ i) k else 0 := by
      intro m
      simp only [permMat, Matrix.of_apply]
      by_cases hm : m = π.symm i
      · subst hm; simp
      · have hne : i ≠ π m := fun h => hm (by rw [h]; simp)
        simp [hm, hne]
    simp_rw [ht]
    rw [Finset.sum_ite_eq']
    simp
  rw [Matrix.mul_apply]
  have ht2 : ∀ k : Fin (2 ^ n), (permMat π * A) i k * permMat π⁻¹ k j =
      if k = π.symm j then A (π⁻¹ i) (π⁻¹ j) else 0 := by
    intro k
    rw [hL k]
    simp only [permMat, Matrix.of_apply]
    by_cases hk : k = π.symm j
    · subst hk; simp
    · simp [hk]
  simp_rw [ht2]
  rw [Finset.sum_ite_eq']
  simp

/-- Helper: permutation conjugation of `qNN` and `qNX` (using `permMat_conj_apply` + `zx_complete`). -/
lemma qNN_conj_perm {u : WordP (2 ^ n)} (hu : hasNoHH u) {π : Equiv.Perm (Fin (2 ^ n))}
    (hπ : evalWordP u = permMat π) (a b : Fin (2 ^ n)) :
    qWord hn u * qNN hn a b * (qWord hn u)⁻¹ = qNN hn (π a) (π b) := by
  have hinv_mat : evalWordP (wordInv u) = permMat π⁻¹ := by
    have hL := (evalWordP_wordInv_mul u).2
    have hR : permMat π * permMat π⁻¹ = 1 := by rw [← permMat_mul]; simp [permMat_one]
    calc evalWordP (wordInv u) = evalWordP (wordInv u) * (permMat π * permMat π⁻¹) := by rw [hR, Matrix.mul_one]
      _ = (evalWordP (wordInv u) * evalWordP u) * permMat π⁻¹ := by rw [hπ, Matrix.mul_assoc]
      _ = permMat π⁻¹ := by rw [hL, Matrix.one_mul]
  change qWord hn (u ++ [.negNeg a b] ++ wordInv u) = qWord hn [.negNeg (π a) (π b)]
  apply qWord_sound
  apply zx_complete (hasNoHH_append (hasNoHH_append hu (by intro g hg; simp at hg; subst hg; trivial))
    (hasNoHH_wordInv hu)) (by intro g hg; simp at hg; subst hg; trivial)
  apply Matrix.ext; intro i j
  rw [evalWordP_append, evalWordP_append, hπ, hinv_mat, permMat_conj_apply]
  simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, GenG.evalWord, Matrix.mul_one, matNeg_mul_apply, toMat_neg_apply]
  have ha : π⁻¹ i = a ↔ i = π a := ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  have hb : π⁻¹ i = b ↔ i = π b := ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  have hij : π⁻¹ i = π⁻¹ j ↔ i = j := EmbeddingLike.apply_eq_iff_eq π⁻¹
  simp only [ha, hb, hij]

lemma qNX_conj_perm {u : WordP (2 ^ n)} (hu : hasNoHH u) {π : Equiv.Perm (Fin (2 ^ n))}
    (hπ : evalWordP u = permMat π) (c a b : Fin (2 ^ n)) (hab : a ≠ b) :
    qWord hn u * qNX hn c a b hab * (qWord hn u)⁻¹ =
      qNX hn (π c) (π a) (π b) (fun h => hab (π.injective h)) := by
  have hinv_mat : evalWordP (wordInv u) = permMat π⁻¹ := by
    have hL := (evalWordP_wordInv_mul u).2
    have hR : permMat π * permMat π⁻¹ = 1 := by rw [← permMat_mul]; simp [permMat_one]
    calc evalWordP (wordInv u) = evalWordP (wordInv u) * (permMat π * permMat π⁻¹) := by rw [hR, Matrix.mul_one]
      _ = (evalWordP (wordInv u) * evalWordP u) * permMat π⁻¹ := by rw [hπ, Matrix.mul_assoc]
      _ = permMat π⁻¹ := by rw [hL, Matrix.one_mul]
  change qWord hn (u ++ [.negX c a b hab] ++ wordInv u) = qWord hn [.negX (π c) (π a) (π b) _]
  apply qWord_sound
  apply zx_complete (hasNoHH_append (hasNoHH_append hu (by intro g hg; simp at hg; subst hg; trivial))
    (hasNoHH_wordInv hu)) (by intro g hg; simp at hg; subst hg; trivial)
  apply Matrix.ext; intro i j
  rw [evalWordP_append, evalWordP_append, hπ, hinv_mat, permMat_conj_apply]
  simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, GenG.evalWord, Matrix.mul_one, matNeg_mul_apply, toMat_X_apply]
  have hc : π⁻¹ i = c ↔ i = π c := ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  have hsw : Equiv.swap a b (π⁻¹ i) = π⁻¹ j ↔ Equiv.swap (π a) (π b) i = j := by
    rw [← π.apply_eq_iff_eq]
    have hπj : π (π⁻¹ j) = j := Equiv.apply_symm_apply π j
    rw [hπj]
    have hconj : π (Equiv.swap a b (π⁻¹ i)) = Equiv.swap (π a) (π b) i := by
      by_cases h1 : i = π a
      · subst h1; simp [Equiv.swap_apply_left]
      · by_cases h2 : i = π b
        · subst h2; simp [Equiv.swap_apply_right]
        · have h1' : π⁻¹ i ≠ a := fun h => h1 (by rw [← h]; simp)
          have h2' : π⁻¹ i ≠ b := fun h => h2 (by rw [← h]; simp)
          rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp
    rw [hconj]
  simp only [hc, hsw]

/-- **General Eq (40) Conjugation**: For ANY 5 pairwise distinct `a, b, c, d, e`,
`qNN c e * qHH a b c d * qNN c e = qHH a b c d * qNX c c d = qNX d c d * qHH a b c d`! -/
theorem qHH_conj_neg_first (a b c d e : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    qNN hn c e * qHH hn a b c d hab hcd * qNN hn c e =
      qHH hn a b c d hab hcd * qNX hn c c d hcd ∧
    qNN hn c e * qHH hn a b c d hab hcd * qNN hn c e =
      qNX hn d c d hcd * qHH hn a b c d hab hcd := by
  have h01 : f0 hn ≠ f1 hn := f_ne_f (by simp [f0_val, f1_val])
  have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
  have h24 : f2 hn ≠ f4 hn := f_ne_f (by simp [f2_val, f4_val])
  have h34 : f3 hn ≠ f4 hn := f_ne_f (by simp [f3_val, f4_val])
  -- Step 1: base case on (f0, f1, f3, f2, f4) directly from Eq (40)!
  have hbase : qNN hn (f3 hn) (f4 hn) * qHH hn (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm *
      qNN hn (f3 hn) (f4 hn) =
      qHH hn (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm *
      qNX hn (f3 hn) (f3 hn) (f2 hn) h23.symm := by
    have h40 : qNN hn (f3 hn) (f4 hn) * qHH hn (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm =
        qHH hn (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm *
        qNN hn (f3 hn) (f4 hn) * qNX hn (f2 hn) (f2 hn) (f3 hn) h23 := by
      have e40 := qWord_sound (EqvFig8.eq40 (hn := hn) (M := canonM n hn))
      change qWord hn [.negNeg (f3 hn) (f4 hn), .HH (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm] =
        qWord hn [.HH (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm,
          .negNeg (f3 hn) (f4 hn), .negX (f2 hn) (f2 hn) (f3 hn) h23] at e40
      simp only [qWord_cons, qWord_nil, mul_one] at e40
      simpa only [qNN, qHH, qNX, mul_assoc] using e40
    have hzx : qNN hn (f3 hn) (f4 hn) * qNX hn (f2 hn) (f2 hn) (f3 hn) h23 * qNN hn (f3 hn) (f4 hn) =
        qNX hn (f3 hn) (f3 hn) (f2 hn) h23.symm := by
      change qWord hn [.negNeg (f3 hn) (f4 hn), .negX (f2 hn) (f2 hn) (f3 hn) h23, .negNeg (f3 hn) (f4 hn)] =
        qWord hn [.negX (f3 hn) (f3 hn) (f2 hn) h23.symm]
      apply qWord_sound
      apply zx_complete (by intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> trivial)
        (by intro g hg; simp at hg; subst hg; trivial)
      apply Matrix.ext; intro i j
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
        matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
      by_cases hi2 : i = f2 hn
      · subst hi2; simp [h23, h24, h34, Equiv.swap_apply_right]
      · by_cases hi3 : i = f3 hn
        · subst hi3; simp [h23, h23.symm, h24, h34, Equiv.swap_apply_left]
        · by_cases hi4 : i = f4 hn
          · subst hi4; simp [h24.symm, h34.symm, Equiv.swap_apply_of_ne_of_ne h34.symm h24.symm]
            split_ifs <;> simp
          · simp [hi2, hi3, hi4, Equiv.swap_apply_of_ne_of_ne hi3 hi2]
    rw [h40, mul_assoc, mul_assoc, ← mul_assoc (qNN hn (f3 hn) (f4 hn)), hzx]
  -- Step 2: conjugate by an even permutation mapping (0, 1, 3, 2, 4, 5) ↦ (a, b, c, d, e, g)!
  obtain ⟨g, _, _, hg, _⟩ := exists_pair_outside_6 hn [a, b, c, d, e] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  obtain ⟨u, hu, π, hπ, h0, h1, h3, h2, h4, _⟩ := exists_even_perm_6 (hn := hn) a b c d e g
    hab hac had hae (Ne.symm hg.1) hbc hbd hbe (Ne.symm hg.2.1)
    hcd hce (Ne.symm hg.2.2.1) hde (Ne.symm hg.2.2.2.1) (Ne.symm hg.2.2.2.2)
  have h1' : qNN hn c e * qHH hn a b c d hab hcd * qNN hn c e =
      qHH hn a b c d hab hcd * qNX hn c c d hcd := by
    have hconj := congrArg (fun x => qWord hn u * x * (qWord hn u)⁻¹) hbase
    have hL : qWord hn u * (qNN hn (f3 hn) (f4 hn) * qHH hn (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm *
        qNN hn (f3 hn) (f4 hn)) * (qWord hn u)⁻¹ =
        (qWord hn u * qNN hn (f3 hn) (f4 hn) * (qWord hn u)⁻¹) *
        (qWord hn u * qHH hn (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm * (qWord hn u)⁻¹) *
        (qWord hn u * qNN hn (f3 hn) (f4 hn) * (qWord hn u)⁻¹) := by group
    have hR : qWord hn u * (qHH hn (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm *
        qNX hn (f3 hn) (f3 hn) (f2 hn) h23.symm) * (qWord hn u)⁻¹ =
        (qWord hn u * qHH hn (f0 hn) (f1 hn) (f3 hn) (f2 hn) h01 h23.symm * (qWord hn u)⁻¹) *
        (qWord hn u * qNX hn (f3 hn) (f3 hn) (f2 hn) h23.symm * (qWord hn u)⁻¹) := by group
    rw [hL, hR, qNN_conj_perm hu hπ, qHH_conj_perm hu hπ, qNX_conj_perm hu hπ] at hconj
    have hf0 : π (f0 hn) = a := h0
    have hf1 : π (f1 hn) = b := h1
    have hf2 : π (f2 hn) = d := h2
    have hf3 : π (f3 hn) = c := h3
    have hf4 : π (f4 hn) = e := h4
    simpa only [hf0, hf1, hf2, hf3, hf4] using hconj
  refine ⟨h1', ?_⟩
  -- Take inverses of h1'!
  have hinv_hh : (qHH hn a b c d hab hcd)⁻¹ = qHH hn a b c d hab hcd :=
    (qHH_symm_distinct a b c d hab hac had hbc hbd hcd).symm
  have hinv_nx : (qNX hn c c d hcd)⁻¹ = qNX hn d c d hcd := by
    change qWord hn [genInv (.negX c c d hcd)] = qWord hn [.negX d c d hcd]
    simp [genInv, Equiv.swap_apply_left]
  have h2' := congrArg (·⁻¹) h1'
  simp only [_root_.mul_inv_rev, qNN_inv, hinv_hh, hinv_nx, mul_assoc] at h2'
  exact h2'

/-- **General Eq (40) on the second index** (`d`):
Since `(-1)_c (-1)_d` commutes with `H_{c,d}`, conjugating by `(-1)_d` equals conjugating by `(-1)_c`:
for ANY 5 pairwise distinct `a, b, c, d, e`,
`qNN d e * qHH a b c d * qNN d e = qHH a b c d * qNX c c d = qNX d c d * qHH a b c d`. -/
theorem qHH_conj_neg_second (a b c d e : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    qNN hn d e * qHH hn a b c d hab hcd * qNN hn d e =
      qHH hn a b c d hab hcd * qNX hn c c d hcd ∧
    qNN hn d e * qHH hn a b c d hab hcd * qNN hn d e =
      qNX hn d c d hcd * qHH hn a b c d hab hcd := by
  have hcomm_cd : qNN hn c d * qHH hn a b c d hab hcd = qHH hn a b c d hab hcd * qNN hn c d := by
    apply qWord_sound
    apply HH_comm_ZX_of_eval_comm (hn := hn) (by intro g hg; simp at hg; subst hg; trivial)
      a b c d hab hac had hbc hbd hcd
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    have hc_ab := toMat_neg_comm_H c a b hab hac.symm hbc.symm
    have hd_ab := toMat_neg_comm_H d a b hab had.symm hbd.symm
    have hcd_cd : (GenG.neg c).toMat * (GenG.neg d).toMat * (GenG.H c d hcd).toMat =
        (GenG.H c d hcd).toMat * ((GenG.neg c).toMat * (GenG.neg d).toMat) := by
      apply Matrix.ext; intro i j
      have hH_ap : ∀ u v, (GenG.H c d hcd).toMat u v =
          if u = c then QSqrt2.invSqrt2 * ((if c = v then 1 else 0) + (if d = v then 1 else 0))
          else if u = d then QSqrt2.invSqrt2 * ((if c = v then 1 else 0) - (if d = v then 1 else 0))
          else if u = v then 1 else 0 := fun u v => by
        rw [← Matrix.mul_one (GenG.H c d hcd).toMat, matH_mul_apply, Matrix.one_apply,
            Matrix.one_apply, Matrix.one_apply]
      rw [Matrix.mul_assoc, matNeg_mul_apply, matNeg_mul_apply, hH_ap,
          matH_mul_apply, matNeg_mul_apply, matNeg_mul_apply, matNeg_mul_apply,
          toMat_neg_apply, toMat_neg_apply, toMat_neg_apply]
      by_cases hic : i = c
      · subst hic; simp [hcd, hcd.symm]; split_ifs <;> ring
      · by_cases hid : i = d
        · subst hid; simp [hcd, hcd.symm]; split_ifs <;> ring
        · simp [hic, hid]
    calc (GenG.neg c).toMat * (GenG.neg d).toMat * ((GenG.H a b hab).toMat * (GenG.H c d hcd).toMat)
        = (GenG.neg c).toMat * ((GenG.neg d).toMat * (GenG.H a b hab).toMat) * (GenG.H c d hcd).toMat := by
          simp only [Matrix.mul_assoc]
      _ = (GenG.neg c).toMat * ((GenG.H a b hab).toMat * (GenG.neg d).toMat) * (GenG.H c d hcd).toMat := by
          rw [hd_ab]
      _ = ((GenG.neg c).toMat * (GenG.H a b hab).toMat) * ((GenG.neg d).toMat * (GenG.H c d hcd).toMat) := by
          simp only [Matrix.mul_assoc]
      _ = ((GenG.H a b hab).toMat * (GenG.neg c).toMat) * ((GenG.neg d).toMat * (GenG.H c d hcd).toMat) := by
          rw [hc_ab]
      _ = (GenG.H a b hab).toMat * (((GenG.neg c).toMat * (GenG.neg d).toMat) * (GenG.H c d hcd).toMat) := by
          simp only [Matrix.mul_assoc]
      _ = (GenG.H a b hab).toMat * ((GenG.H c d hcd).toMat * ((GenG.neg c).toMat * (GenG.neg d).toMat)) := by
          rw [hcd_cd]
      _ = (GenG.H a b hab).toMat * (GenG.H c d hcd).toMat * ((GenG.neg c).toMat * (GenG.neg d).toMat) := by
          simp only [Matrix.mul_assoc]
  have h1 := qHH_conj_neg_first (hn := hn) a b c d e hab hac had hae hbc hbd hbe hcd hce hde
  have hde_eq : qNN hn d e = qNN hn c d * qNN hn c e := by rw [qNN_symm c d, qNN_mul]
  have hcomm_nn : qNN hn c d * qNN hn c e = qNN hn c e * qNN hn c d := by
    rw [qNN_symm c d, qNN_mul, qNN_symm d e, ← qNN_mul e c d, qNN_symm e c, qNN_symm c d]
  have hde_eq' : qNN hn d e = qNN hn c e * qNN hn c d := hde_eq.trans hcomm_nn
  have hsame : qNN hn d e * qHH hn a b c d hab hcd * qNN hn d e =
      qNN hn c e * qHH hn a b c d hab hcd * qNN hn c e := by
    calc qNN hn d e * qHH hn a b c d hab hcd * qNN hn d e
        = (qNN hn c e * qNN hn c d) * qHH hn a b c d hab hcd * (qNN hn c d * qNN hn c e) := by
          rw [← hde_eq', ← hde_eq]
      _ = qNN hn c e * (qNN hn c d * qHH hn a b c d hab hcd) * qNN hn c d * qNN hn c e := by group
      _ = qNN hn c e * (qHH hn a b c d hab hcd * qNN hn c d) * qNN hn c d * qNN hn c e := by
          rw [hcomm_cd]
      _ = qNN hn c e * qHH hn a b c d hab hcd * (qNN hn c d * qNN hn c d) * qNN hn c e := by group
      _ = qNN hn c e * qHH hn a b c d hab hcd * qNN hn c e := by rw [qNN_sq, mul_one]
  exact ⟨hsame.trans h1.1, hsame.trans h1.2⟩

/-- **Universal Right Flip Law** (ALL `a ≠ b, c ≠ d`, even overlapping!!):
`qHH a b d c = qHH a b c d * qNX d c d`! -/
theorem qHH_flip_right (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
    qHH hn a b d c hab hcd.symm = qHH hn a b c d hab hcd * qNX hn d c d hcd := by
  -- First prove for pairwise distinct a, b, c, d!
  have hdist : ∀ (p q r s : Fin (2 ^ n)) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
      (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s),
      qHH hn p q s r hpq hrs.symm = qHH hn p q r s hpq hrs * qNX hn s r s hrs := by
    intro p q r s hpq hpr hps hqr hqs hrs
    obtain ⟨e, _, _, he, _⟩ := exists_pair_outside_6 hn [p, q, r, s] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
    -- Step 1: qNX e r s conjugates qHH p q r s to qHH p q s r!
    have hconj : qNX hn e r s hrs * qHH hn p q r s hpq hrs * (qNX hn e r s hrs)⁻¹ =
        qHH hn p q s r hpq hrs.symm := by
      apply qHH_conj_ZX (by intro g hg; simp at hg; subst hg; trivial)
        p q r s p q s r hpq hpr hps hqr hqs hrs hpq hps hpr hqs hqr hrs.symm
      have hinv_nx : evalWordP (wordInv [.negX e r s hrs]) = evalWordP [.negX e r s hrs] := by
        simp [wordInv, genInv, Equiv.swap_apply_of_ne_of_ne he.2.2.1 he.2.2.2]
      rw [evalWordP_append, evalWordP_append, hinv_nx]
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, GenG.evalWord, Matrix.mul_one]
      have he_pq := toMat_neg_comm_H e p q hpq he.1 he.2.1
      have he_rs := toMat_neg_comm_H e r s hrs he.2.2.1 he.2.2.2
      have hne_sq : (GenG.neg e).toMat * (GenG.neg e).toMat = 1 := by
        simpa [GenG.evalWord] using (EqvFig7.derives_a1 e).sound
      have hX_pq : (GenG.X r s hrs).toMat * (GenG.H p q hpq).toMat =
          (GenG.H p q hpq).toMat * (GenG.X r s hrs).toMat := by
        have h := permMat_conj_H (Equiv.swap r s) p q hpq
        simp only [Equiv.swap_apply_of_ne_of_ne hpr hps,
            Equiv.swap_apply_of_ne_of_ne hqr hqs,
            Equiv.swap_inv, ← matX_eq_permMat r s hrs] at h
        have hX2 : (GenG.X r s hrs).toMat * (GenG.X r s hrs).toMat = 1 := by
          simpa [GenG.evalWord] using (EqvFig7.a2 r s hrs).sound
        calc (GenG.X r s hrs).toMat * (GenG.H p q hpq).toMat
            = ((GenG.X r s hrs).toMat * (GenG.H p q hpq).toMat * (GenG.X r s hrs).toMat) *
              (GenG.X r s hrs).toMat := by rw [Matrix.mul_assoc, hX2, Matrix.mul_one]
          _ = (GenG.H p q hpq).toMat * (GenG.X r s hrs).toMat := by rw [h]
      have hX_rs : (GenG.X r s hrs).toMat * (GenG.H r s hrs).toMat * (GenG.X r s hrs).toMat =
          (GenG.H s r hrs.symm).toMat := by
        have h := permMat_conj_H (Equiv.swap r s) r s hrs
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_inv,
            ← matX_eq_permMat r s hrs] at h
        exact h
      calc (GenG.neg e).toMat * (GenG.X r s hrs).toMat *
            ((GenG.H p q hpq).toMat * (GenG.H r s hrs).toMat) *
            ((GenG.neg e).toMat * (GenG.X r s hrs).toMat)
          = (GenG.neg e).toMat * ((GenG.X r s hrs).toMat * (GenG.H p q hpq).toMat) *
            (GenG.H r s hrs).toMat * (GenG.neg e).toMat * (GenG.X r s hrs).toMat := by
            simp only [Matrix.mul_assoc]
        _ = (GenG.neg e).toMat * ((GenG.H p q hpq).toMat * (GenG.X r s hrs).toMat) *
            (GenG.H r s hrs).toMat * (GenG.neg e).toMat * (GenG.X r s hrs).toMat := by rw [hX_pq]
        _ = ((GenG.neg e).toMat * (GenG.H p q hpq).toMat) *
            (GenG.X r s hrs).toMat * ((GenG.H r s hrs).toMat * (GenG.neg e).toMat) *
            (GenG.X r s hrs).toMat := by simp only [Matrix.mul_assoc]
        _ = ((GenG.H p q hpq).toMat * (GenG.neg e).toMat) *
            (GenG.X r s hrs).toMat * ((GenG.neg e).toMat * (GenG.H r s hrs).toMat) *
            (GenG.X r s hrs).toMat := by rw [he_pq, ← he_rs]
        _ = (GenG.H p q hpq).toMat * (GenG.neg e).toMat *
            ((GenG.X r s hrs).toMat * (GenG.neg e).toMat) *
            (GenG.H r s hrs).toMat * (GenG.X r s hrs).toMat := by simp only [Matrix.mul_assoc]
        _ = (GenG.H p q hpq).toMat * ((GenG.neg e).toMat * (GenG.neg e).toMat) *
            ((GenG.X r s hrs).toMat * (GenG.H r s hrs).toMat * (GenG.X r s hrs).toMat) := by
            rw [toMat_X_mul_neg r s e hrs, Equiv.swap_apply_of_ne_of_ne he.2.2.1 he.2.2.2]
            simp only [Matrix.mul_assoc]
        _ = (GenG.H p q hpq).toMat * (GenG.H s r hrs.symm).toMat := by
            rw [hne_sq, Matrix.mul_one, hX_rs]
    -- Step 2: factor qNX e r s = qNN e s * qNX s r s = qNX r r s * qNN e s!
    have hfacL : qNX hn e r s hrs = qNN hn e s * qNX hn s r s hrs := by
      change qWord hn [.negX e r s hrs] = qWord hn [.negNeg e s, .negX s r s hrs]
      apply qWord_sound
      apply zx_complete (by intro g hg; simp at hg; subst hg; trivial)
        (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial)
      apply Matrix.ext; intro i j
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
        matNeg_mul_apply, toMat_X_apply]
      split_ifs <;> simp
    have hfacR : (qNX hn e r s hrs)⁻¹ = qNX hn r r s hrs * qNN hn e s := by
      have hi : (qNX hn e r s hrs)⁻¹ = qNX hn e r s hrs := by
        change qWord hn [genInv (.negX e r s hrs)] = qWord hn [.negX e r s hrs]
        simp [genInv, Equiv.swap_apply_of_ne_of_ne he.2.2.1 he.2.2.2]
      rw [hi]
      change qWord hn [.negX e r s hrs] = qWord hn [.negX r r s hrs, .negNeg e s]
      apply qWord_sound
      apply zx_complete (by intro g hg; simp at hg; subst hg; trivial)
        (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial)
      apply Matrix.ext; intro i j
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
        matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
      by_cases hir : i = r
      · subst hir; simp [Ne.symm he.2.2.1, Ne.symm he.2.2.2, Equiv.swap_apply_left]; split_ifs <;> simp
      · by_cases his : i = s
        · subst his; simp [hrs, hrs.symm, Ne.symm he.2.2.2, Ne.symm he.2.2.1, Equiv.swap_apply_right]
        · by_cases hie : i = e
          · subst hie; simp [he.2.2.1, he.2.2.2, Equiv.swap_apply_of_ne_of_ne]
          · simp [hir, his, hie, Equiv.swap_apply_of_ne_of_ne]
    -- Step 3: from qHH_conj_neg_first, qNX s r s * qHH p q r s = qHH p q r s * qNX r r s!
    have h40 := qHH_conj_neg_first (hn := hn) p q r s e hpq hpr hps (Ne.symm he.1)
      hqr hqs (Ne.symm he.2.1) hrs (Ne.symm he.2.2.1) (Ne.symm he.2.2.2)
    have hpush : qNX hn s r s hrs * qHH hn p q r s hpq hrs =
        qHH hn p q r s hpq hrs * qNX hn r r s hrs := h40.2.symm.trans h40.1
    have hnx_sq : qNX hn r r s hrs * qNX hn r r s hrs = qNN hn r s := by
      change qWord hn [.negX r r s hrs, .negX r r s hrs] = qWord hn [.negNeg r s]
      apply qWord_sound
      apply zx_complete (by intro g hg; simp at hg; subst hg; trivial)
        (by intro g hg; simp at hg; subst hg; trivial)
      apply Matrix.ext; intro i j
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
        matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
      by_cases hir : i = r
      · subst hir; simp [hrs, hrs.symm, Equiv.swap_apply_right]
      · by_cases his : i = s
        · subst his; simp [hrs.symm, Equiv.swap_apply_left]; split_ifs <;> simp
        · simp [hir, his, Equiv.swap_apply_of_ne_of_ne]
    have h40_s := (qHH_conj_neg_second (hn := hn) p q r s e hpq hpr hps (Ne.symm he.1)
      hqr hqs (Ne.symm he.2.1) hrs (Ne.symm he.2.2.1) (Ne.symm he.2.2.2)).1
    have hzx_fin : qNN hn s e * qNN hn r s * qNN hn s e = qNN hn r s := by
      change qWord hn [.negNeg s e, .negNeg r s, .negNeg s e] = qWord hn [.negNeg r s]
      apply qWord_sound
      apply zx_complete (by intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> trivial)
        (by intro g hg; simp at hg; subst hg; trivial)
      apply Matrix.ext; intro i j
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
        matNeg_mul_apply, toMat_neg_apply]
      split_ifs <;> simp
    have hzx_fin2 : qNX hn s r s hrs * qNN hn r s = qNX hn r r s hrs := by
      change qWord hn [.negX s r s hrs, .negNeg r s] = qWord hn [.negX r r s hrs]
      apply qWord_sound
      apply zx_complete (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial)
        (by intro g hg; simp at hg; subst hg; trivial)
      apply Matrix.ext; intro i j
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
        matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
      by_cases hir : i = r
      · subst hir; simp [hrs, hrs.symm, Equiv.swap_apply_left]; split_ifs <;> simp
      · by_cases his : i = s
        · subst his; simp [hrs, hrs.symm, Equiv.swap_apply_right]
        · simp [hir, his, Equiv.swap_apply_of_ne_of_ne]
    rw [← hconj, hfacR, hfacL]
    calc qNN hn e s * qNX hn s r s hrs * qHH hn p q r s hpq hrs * (qNX hn r r s hrs * qNN hn e s)
        = qNN hn s e * (qNX hn s r s hrs * qHH hn p q r s hpq hrs) * qNX hn r r s hrs * qNN hn s e := by
          rw [qNN_symm e s]; group
      _ = qNN hn s e * qHH hn p q r s hpq hrs * (qNX hn r r s hrs * qNX hn r r s hrs) * qNN hn s e := by
          rw [hpush]; group
      _ = (qNN hn s e * qHH hn p q r s hpq hrs * qNN hn s e) * (qNN hn s e * qNN hn r s * qNN hn s e) := by
          rw [hnx_sq]
          calc qNN hn s e * qHH hn p q r s hpq hrs * qNN hn r s * qNN hn s e
              = qNN hn s e * qHH hn p q r s hpq hrs * 1 * qNN hn r s * qNN hn s e := by rw [mul_one]
            _ = qNN hn s e * qHH hn p q r s hpq hrs * (qNN hn s e * qNN hn s e) * qNN hn r s * qNN hn s e := by
                rw [qNN_sq]
            _ = (qNN hn s e * qHH hn p q r s hpq hrs * qNN hn s e) * (qNN hn s e * qNN hn r s * qNN hn s e) := by
                group
      _ = qHH hn p q r s hpq hrs * qNX hn r r s hrs * qNN hn r s := by
          rw [h40_s, hzx_fin]
      _ = qHH hn p q r s hpq hrs * qNX hn s r s hrs := by
          rw [mul_assoc]
          have hfin : qNX hn r r s hrs * qNN hn r s = qNX hn s r s hrs := by
            rw [← hzx_fin2, mul_assoc, qNN_sq, mul_one]
          rw [hfin]
  -- Now generalize to arbitrary a≠b, c≠d (possibly overlapping) via qHH_mul_cancel!
  obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn [a, b, c, d] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
  calc qHH hn a b d c hab hcd.symm
      = qHH hn a b e f hab hef * qHH hn e f d c hef hcd.symm :=
        (qHH_mul_cancel a b d c e f hab hcd.symm hef).symm
    _ = qHH hn a b e f hab hef * (qHH hn e f c d hef hcd * qNX hn d c d hcd) := by
        rw [hdist e f c d hef he.2.2.1 he.2.2.2 hf.2.2.1 hf.2.2.2 hcd]
    _ = (qHH hn a b e f hab hef * qHH hn e f c d hef hcd) * qNX hn d c d hcd := by group
    _ = qHH hn a b c d hab hcd * qNX hn d c d hcd := by rw [qHH_mul_cancel]

/-- **Universal Left Flip Law** (ALL `a ≠ b, c ≠ d`, even overlapping!!):
`qHH b a c d = qNX a a b * qHH a b c d`! -/
theorem qHH_flip_left (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
    qHH hn b a c d hab.symm hcd = qNX hn a a b hab * qHH hn a b c d hab hcd := by
  have h1 := congrArg (·⁻¹) (qHH_flip_right (hn := hn) c d a b hcd hab)
  have hinv_nx : (qNX hn b a b hab)⁻¹ = qNX hn a a b hab := by
    change qWord hn [genInv (.negX b a b hab)] = qWord hn [.negX a a b hab]
    simp [genInv, Equiv.swap_apply_right]
  simp only [_root_.mul_inv_rev, qHH_inv, hinv_nx] at h1
  exact h1

/-- Support list of a `GenP (2 ^ n)` generator (always of length ≤ 4!). -/
def genSupp {N : ℕ} : GenP N → List (Fin N)
  | .negNeg a b => [a, b]
  | .negX c a b _ => [c, a, b]
  | .XX a b c d _ _ => [a, b, c, d]
  | .HH a b c d _ _ => [a, b, c, d]

lemma genSupp_length_le_4 {N : ℕ} (g : GenP N) : (genSupp g).length ≤ 4 := by
  cases g <;> simp [genSupp]

/-- Helper: any `qNN x y` disjoint from `genSupp g` commutes with `qGen g` in `Q hn`! -/
theorem qNN_comm_gen_disjoint (x y : Fin (2 ^ n)) (g : GenP (2 ^ n))
    (hx : x ∉ genSupp g) (hy : y ∉ genSupp g) :
    qNN hn x y * qGen hn g = qGen hn g * qNN hn x y := by
  cases g with
  | negNeg a b =>
    change qWord hn [.negNeg x y, .negNeg a b] = qWord hn [.negNeg a b, .negNeg x y]
    apply qWord_sound
    apply zx_complete (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
      (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
      matNeg_mul_apply, toMat_neg_apply]
    split_ifs <;> simp
  | negX c a b hab =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
    change qWord hn [.negNeg x y, .negX c a b hab] = qWord hn [.negX c a b hab, .negNeg x y]
    apply qWord_sound
    apply zx_complete (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
      (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
      matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
    by_cases hia : i = a
    · subst hia; simp [Ne.symm hx.2.1, Ne.symm hx.2.2, Ne.symm hy.2.1, Ne.symm hy.2.2, Equiv.swap_apply_left]
    · by_cases hib : i = b
      · subst hib; simp [hab.symm, Ne.symm hx.2.1, Ne.symm hx.2.2, Ne.symm hy.2.1, Ne.symm hy.2.2, Equiv.swap_apply_right]
      · simp [hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]; split_ifs <;> simp
  | XX a b c d hab hcd =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
    change qWord hn [.negNeg x y, .XX a b c d hab hcd] = qWord hn [.XX a b c d hab hcd, .negNeg x y]
    apply qWord_sound
    apply zx_complete (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
      (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
    have hX : ∀ (p q : Fin (2 ^ n)) (hpq : p ≠ q) (z : Fin (2 ^ n)), z ≠ p → z ≠ q →
        (GenG.neg z).toMat * (GenG.X p q hpq).toMat = (GenG.X p q hpq).toMat * (GenG.neg z).toMat := by
      intro p q hpq z hzp hzq
      rw [toMat_X_mul_neg p q z hpq, Equiv.swap_apply_of_ne_of_ne hzp hzq]
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one]
    calc (GenG.neg x).toMat * ((GenG.neg y).toMat * ((GenG.X a b hab).toMat * (GenG.X c d hcd).toMat))
        = (GenG.neg x).toMat * (((GenG.neg y).toMat * (GenG.X a b hab).toMat) * (GenG.X c d hcd).toMat) := by
          simp only [Matrix.mul_assoc]
      _ = (GenG.neg x).toMat * ((GenG.X a b hab).toMat * ((GenG.neg y).toMat * (GenG.X c d hcd).toMat)) := by
          rw [hX a b hab y hy.1 hy.2.1]; simp only [Matrix.mul_assoc]
      _ = ((GenG.neg x).toMat * (GenG.X a b hab).toMat) * ((GenG.X c d hcd).toMat * (GenG.neg y).toMat) := by
          rw [hX c d hcd y hy.2.2.1 hy.2.2.2]; simp only [Matrix.mul_assoc]
      _ = (GenG.X a b hab).toMat * (((GenG.neg x).toMat * (GenG.X c d hcd).toMat) * (GenG.neg y).toMat) := by
          rw [hX a b hab x hx.1 hx.2.1]; simp only [Matrix.mul_assoc]
      _ = (GenG.X a b hab).toMat * ((GenG.X c d hcd).toMat * ((GenG.neg x).toMat * (GenG.neg y).toMat)) := by
          rw [hX c d hcd x hx.2.2.1 hx.2.2.2]; simp only [Matrix.mul_assoc]
  | HH a b c d hab hcd =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
    exact qWord_sound (HH_comm_negNeg_disjoint (hn := hn) x y a b c d hab hcd
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hy.1 hy.2.1 hy.2.2.1 hy.2.2.2)

/-- Helper: `qHH p q r s` with 4 distinct indices commutes with ANY `HH`-free generator `g`
disjoint from `{p, q, r, s}`! -/
lemma qHH_distinct_comm_zx_disjoint (p q r s : Fin (2 ^ n))
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (g : GenP (2 ^ n)) (hg : hasNoHH [g])
    (hp : p ∉ genSupp g) (hq : q ∉ genSupp g) (hr : r ∉ genSupp g) (hs : s ∉ genSupp g) :
    qHH hn p q r s hpq hrs * qGen hn g = qGen hn g * qHH hn p q r s hpq hrs := by
  symm
  apply qWord_sound
  apply HH_comm_ZX_of_eval_comm (hn := hn) hg p q r s hpq hpr hps hqr hqs hrs
  have hX_comm_H : ∀ (a b u v : Fin (2 ^ n)) (hab : a ≠ b) (huv : u ≠ v),
      u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      (GenG.X a b hab).toMat * (GenG.H u v huv).toMat =
      (GenG.H u v huv).toMat * (GenG.X a b hab).toMat := by
    intro a b u v hab huv hua hub hva hvb
    have h := permMat_conj_H (Equiv.swap a b) u v huv
    simp only [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_of_ne_of_ne hva hvb,
        Equiv.swap_inv, ← matX_eq_permMat a b hab] at h
    have hX2 : (GenG.X a b hab).toMat * (GenG.X a b hab).toMat = 1 := by
      simpa [GenG.evalWord] using (EqvFig7.a2 a b hab).sound
    calc (GenG.X a b hab).toMat * (GenG.H u v huv).toMat
        = ((GenG.X a b hab).toMat * (GenG.H u v huv).toMat * (GenG.X a b hab).toMat) *
          (GenG.X a b hab).toMat := by rw [Matrix.mul_assoc, hX2, Matrix.mul_one]
      _ = (GenG.H u v huv).toMat * (GenG.X a b hab).toMat := by rw [h]
  cases g with
  | negNeg a b =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp hq hr hs
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    have h1 := toMat_neg_comm_H a p q hpq (Ne.symm hp.1) (Ne.symm hq.1)
    have h2 := toMat_neg_comm_H a r s hrs (Ne.symm hr.1) (Ne.symm hs.1)
    have h3 := toMat_neg_comm_H b p q hpq (Ne.symm hp.2) (Ne.symm hq.2)
    have h4 := toMat_neg_comm_H b r s hrs (Ne.symm hr.2) (Ne.symm hs.2)
    calc (GenG.neg a).toMat * (GenG.neg b).toMat * ((GenG.H p q hpq).toMat * (GenG.H r s hrs).toMat)
        = (GenG.neg a).toMat * ((GenG.neg b).toMat * (GenG.H p q hpq).toMat) * (GenG.H r s hrs).toMat := by
          simp only [Matrix.mul_assoc]
      _ = ((GenG.neg a).toMat * (GenG.H p q hpq).toMat) * ((GenG.neg b).toMat * (GenG.H r s hrs).toMat) := by
          rw [h3]; simp only [Matrix.mul_assoc]
      _ = (GenG.H p q hpq).toMat * ((GenG.neg a).toMat * (GenG.H r s hrs).toMat) * (GenG.neg b).toMat := by
          rw [h1, h4]; simp only [Matrix.mul_assoc]
      _ = (GenG.H p q hpq).toMat * (GenG.H r s hrs).toMat * ((GenG.neg a).toMat * (GenG.neg b).toMat) := by
          rw [h2]; simp only [Matrix.mul_assoc]
  | negX c a b hab =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp hq hr hs
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    have h1 := toMat_neg_comm_H c p q hpq (Ne.symm hp.1) (Ne.symm hq.1)
    have h2 := toMat_neg_comm_H c r s hrs (Ne.symm hr.1) (Ne.symm hs.1)
    have h3 := hX_comm_H a b p q hab hpq hp.2.1 hp.2.2 hq.2.1 hq.2.2
    have h4 := hX_comm_H a b r s hab hrs hr.2.1 hr.2.2 hs.2.1 hs.2.2
    calc (GenG.neg c).toMat * (GenG.X a b hab).toMat * ((GenG.H p q hpq).toMat * (GenG.H r s hrs).toMat)
        = (GenG.neg c).toMat * ((GenG.X a b hab).toMat * (GenG.H p q hpq).toMat) * (GenG.H r s hrs).toMat := by
          simp only [Matrix.mul_assoc]
      _ = ((GenG.neg c).toMat * (GenG.H p q hpq).toMat) * ((GenG.X a b hab).toMat * (GenG.H r s hrs).toMat) := by
          rw [h3]; simp only [Matrix.mul_assoc]
      _ = (GenG.H p q hpq).toMat * ((GenG.neg c).toMat * (GenG.H r s hrs).toMat) * (GenG.X a b hab).toMat := by
          rw [h1, h4]; simp only [Matrix.mul_assoc]
      _ = (GenG.H p q hpq).toMat * (GenG.H r s hrs).toMat * ((GenG.neg c).toMat * (GenG.X a b hab).toMat) := by
          rw [h2]; simp only [Matrix.mul_assoc]
  | XX a b c d hab hcd =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp hq hr hs
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    have h1 := hX_comm_H a b p q hab hpq hp.1 hp.2.1 hq.1 hq.2.1
    have h2 := hX_comm_H a b r s hab hrs hr.1 hr.2.1 hs.1 hs.2.1
    have h3 := hX_comm_H c d p q hcd hpq hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2
    have h4 := hX_comm_H c d r s hcd hrs hr.2.2.1 hr.2.2.2 hs.2.2.1 hs.2.2.2
    calc (GenG.X a b hab).toMat * (GenG.X c d hcd).toMat * ((GenG.H p q hpq).toMat * (GenG.H r s hrs).toMat)
        = (GenG.X a b hab).toMat * ((GenG.X c d hcd).toMat * (GenG.H p q hpq).toMat) * (GenG.H r s hrs).toMat := by
          simp only [Matrix.mul_assoc]
      _ = ((GenG.X a b hab).toMat * (GenG.H p q hpq).toMat) * ((GenG.X c d hcd).toMat * (GenG.H r s hrs).toMat) := by
          rw [h3]; simp only [Matrix.mul_assoc]
      _ = (GenG.H p q hpq).toMat * ((GenG.X a b hab).toMat * (GenG.H r s hrs).toMat) * (GenG.X c d hcd).toMat := by
          rw [h1, h4]; simp only [Matrix.mul_assoc]
      _ = (GenG.H p q hpq).toMat * (GenG.H r s hrs).toMat * ((GenG.X a b hab).toMat * (GenG.X c d hcd).toMat) := by
          rw [h2]; simp only [Matrix.mul_assoc]
  | HH a b c d hab hcd => exact False.elim (hg (.HH a b c d hab hcd) (by simp))

/-- **Universal Disjoint `HH` Commutation** (EVEN when `{u, v}` overlaps `{x, y}` AND `g` is ANY generator!):
Whenever `u, v, x, y ∉ genSupp g`, `qHH u v x y * qGen g = qGen g * qHH u v x y`! -/
theorem qHH_comm_gen_disjoint (u v x y : Fin (2 ^ n)) (huv : u ≠ v) (hxy : x ≠ y)
    (g : GenP (2 ^ n))
    (hu : u ∉ genSupp g) (hv : v ∉ genSupp g) (hx : x ∉ genSupp g) (hy : y ∉ genSupp g) :
    qHH hn u v x y huv hxy * qGen hn g = qGen hn g * qHH hn u v x y huv hxy := by
  by_cases hdist : u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y
  · -- (u, v, x, y) are 4 distinct indices!
    cases g with
    | HH a b c d hab hcd =>
      simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu hv hx hy
      exact (qWord_sound (HH_comm_HH_disjoint (hn := hn) a b c d u v x y hab hcd
        huv hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2 hxy
        hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
        hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hy.1 hy.2.1 hy.2.2.1 hy.2.2.2)).symm
    | negNeg a b =>
      exact qHH_distinct_comm_zx_disjoint u v x y huv hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2 hxy
        (.negNeg a b) (by intro z hz; simp at hz; subst hz; trivial) hu hv hx hy
    | negX c a b hab =>
      exact qHH_distinct_comm_zx_disjoint u v x y huv hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2 hxy
        (.negX c a b hab) (by intro z hz; simp at hz; subst hz; trivial) hu hv hx hy
    | XX a b c d hab hcd =>
      exact qHH_distinct_comm_zx_disjoint u v x y huv hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2 hxy
        (.XX a b c d hab hcd) (by intro z hz; simp at hz; subst hz; trivial) hu hv hx hy
  · -- |{u, v, x, y}| ≤ 3! Build a list `l_uvxy` of length ≤ 3 containing u, v, x, y!
    have hdup : u = x ∨ u = y ∨ v = x ∨ v = y := by
      by_cases h1 : u = x; · exact Or.inl h1
      by_cases h2 : u = y; · exact Or.inr (Or.inl h2)
      by_cases h3 : v = x; · exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : v = y; · exact Or.inr (Or.inr (Or.inr h4))
      exact absurd ⟨h1, h2, h3, h4⟩ hdist
    have hl_uvxy : ∃ l : List (Fin (2 ^ n)), l.length ≤ 3 ∧ u ∈ l ∧ v ∈ l ∧ x ∈ l ∧ y ∈ l := by
      rcases hdup with rfl | rfl | rfl | rfl
      · exact ⟨[u, v, y], by simp, by simp, by simp, by simp, by simp⟩
      · exact ⟨[u, v, x], by simp, by simp, by simp, by simp, by simp⟩
      · exact ⟨[u, v, y], by simp, by simp, by simp, by simp, by simp⟩
      · exact ⟨[u, v, x], by simp, by simp, by simp, by simp, by simp⟩
    obtain ⟨l0, hl0, hu0, hv0, hx0, hy0⟩ := hl_uvxy
    -- Helper: if g has support list `lg` of length ≤ 3 disjoint from `{u, v, x, y}`, split via `r, s ∉ l0 ++ lg`!
    have hsmall : ∀ (g0 : GenP (2 ^ n)) (lg : List (Fin (2 ^ n))),
        lg.length ≤ 3 → (∀ z ∈ genSupp g0, z ∈ lg) →
        u ∉ genSupp g0 → v ∉ genSupp g0 → x ∉ genSupp g0 → y ∉ genSupp g0 →
        qHH hn u v x y huv hxy * qGen hn g0 = qGen hn g0 * qHH hn u v x y huv hxy := by
      intro g0 lg hlg hsub hu' hv' hx' hy'
      obtain ⟨r, s, hrs, hr_not, hs_not⟩ := exists_pair_outside_6 hn (l0 ++ lg) (by simp; omega)
      simp only [List.mem_append, not_or] at hr_not hs_not
      have hru : r ≠ u := fun h => hr_not.1 (h ▸ hu0)
      have hrv : r ≠ v := fun h => hr_not.1 (h ▸ hv0)
      have hrx : r ≠ x := fun h => hr_not.1 (h ▸ hx0)
      have hry : r ≠ y := fun h => hr_not.1 (h ▸ hy0)
      have hsu : s ≠ u := fun h => hs_not.1 (h ▸ hu0)
      have hsv : s ≠ v := fun h => hs_not.1 (h ▸ hv0)
      have hsx : s ≠ x := fun h => hs_not.1 (h ▸ hx0)
      have hsy : s ≠ y := fun h => hs_not.1 (h ▸ hy0)
      have hr_g : r ∉ genSupp g0 := fun h => hr_not.2 (hsub r h)
      have hs_g : s ∉ genSupp g0 := fun h => hs_not.2 (hsub s h)
      have hsplit : qHH hn u v x y huv hxy = qHH hn u v r s huv hrs * qHH hn r s x y hrs hxy :=
        (qHH_mul_cancel u v x y r s huv hxy hrs).symm
      -- Both (u, v, r, s) and (r, s, x, y) are 4 distinct indices!
      have hc1 : qHH hn u v r s huv hrs * qGen hn g0 = qGen hn g0 * qHH hn u v r s huv hrs := by
        cases g0 with
        | HH a b c d hab hcd =>
          simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu' hv' hr_g hs_g
          exact (qWord_sound (HH_comm_HH_disjoint (hn := hn) a b c d u v r s hab hcd
            huv hru.symm hsu.symm hrv.symm hsv.symm hrs
            hu'.1 hu'.2.1 hu'.2.2.1 hu'.2.2.2 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2
            hr_g.1 hr_g.2.1 hr_g.2.2.1 hr_g.2.2.2 hs_g.1 hs_g.2.1 hs_g.2.2.1 hs_g.2.2.2)).symm
        | negNeg a b =>
          exact qHH_distinct_comm_zx_disjoint u v r s huv hru.symm hsu.symm hrv.symm hsv.symm hrs
            (.negNeg a b) (by intro z hz; simp at hz; subst hz; trivial) hu' hv' hr_g hs_g
        | negX c a b hab =>
          exact qHH_distinct_comm_zx_disjoint u v r s huv hru.symm hsu.symm hrv.symm hsv.symm hrs
            (.negX c a b hab) (by intro z hz; simp at hz; subst hz; trivial) hu' hv' hr_g hs_g
        | XX a b c d hab hcd =>
          exact qHH_distinct_comm_zx_disjoint u v r s huv hru.symm hsu.symm hrv.symm hsv.symm hrs
            (.XX a b c d hab hcd) (by intro z hz; simp at hz; subst hz; trivial) hu' hv' hr_g hs_g
      have hc2 : qHH hn r s x y hrs hxy * qGen hn g0 = qGen hn g0 * qHH hn r s x y hrs hxy := by
        cases g0 with
        | HH a b c d hab hcd =>
          simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr_g hs_g hx' hy'
          exact (qWord_sound (HH_comm_HH_disjoint (hn := hn) a b c d r s x y hab hcd
            hrs hrx hry hsx hsy hxy
            hr_g.1 hr_g.2.1 hr_g.2.2.1 hr_g.2.2.2 hs_g.1 hs_g.2.1 hs_g.2.2.1 hs_g.2.2.2
            hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2 hy'.1 hy'.2.1 hy'.2.2.1 hy'.2.2.2)).symm
        | negNeg a b =>
          exact qHH_distinct_comm_zx_disjoint r s x y hrs hrx hry hsx hsy hxy
            (.negNeg a b) (by intro z hz; simp at hz; subst hz; trivial) hr_g hs_g hx' hy'
        | negX c a b hab =>
          exact qHH_distinct_comm_zx_disjoint r s x y hrs hrx hry hsx hsy hxy
            (.negX c a b hab) (by intro z hz; simp at hz; subst hz; trivial) hr_g hs_g hx' hy'
        | XX a b c d hab hcd =>
          exact qHH_distinct_comm_zx_disjoint r s x y hrs hrx hry hsx hsy hxy
            (.XX a b c d hab hcd) (by intro z hz; simp at hz; subst hz; trivial) hr_g hs_g hx' hy'
      rw [hsplit, mul_assoc, hc2, ← mul_assoc, hc1, mul_assoc]
    cases g with
    | negNeg a b => exact hsmall (.negNeg a b) [a, b] (by simp) (fun _ h => h) hu hv hx hy
    | negX c a b hab => exact hsmall (.negX c a b hab) [c, a, b] (by simp) (fun _ h => h) hu hv hx hy
    | XX a b c d hab hcd =>
      -- Factor .XX a b c d = .negX a a b * .negX b c d (eq34), each with support size ≤ 3!
      simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu hv hx hy
      have hfac : qXX hn a b c d hab hcd = qNX hn a a b hab * qNX hn b c d hcd :=
        qWord_sound (.eq34 a b c d hab hcd)
      have hc1 : qHH hn u v x y huv hxy * qNX hn a a b hab = qNX hn a a b hab * qHH hn u v x y huv hxy :=
        hsmall (.negX a a b hab) [a, b] (by simp) (by intro z hz; simp [genSupp] at hz ⊢; tauto)
          (by simp [genSupp, hu.1, hu.2.1]) (by simp [genSupp, hv.1, hv.2.1])
          (by simp [genSupp, hx.1, hx.2.1]) (by simp [genSupp, hy.1, hy.2.1])
      have hc2 : qHH hn u v x y huv hxy * qNX hn b c d hcd = qNX hn b c d hcd * qHH hn u v x y huv hxy :=
        hsmall (.negX b c d hcd) [b, c, d] (by simp) (fun _ h => h)
          (by simp [genSupp, hu.2.1, hu.2.2.1, hu.2.2.2]) (by simp [genSupp, hv.2.1, hv.2.2.1, hv.2.2.2])
          (by simp [genSupp, hx.2.1, hx.2.2.1, hx.2.2.2]) (by simp [genSupp, hy.2.1, hy.2.2.1, hy.2.2.2])
      change qHH hn u v x y huv hxy * qXX hn a b c d hab hcd =
        qXX hn a b c d hab hcd * qHH hn u v x y huv hxy
      rw [hfac, ← mul_assoc, hc1, mul_assoc, hc2, ← mul_assoc]
    | HH a b c d hab hcd =>
      by_cases hdist_g : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
      · -- (a, b, c, d) are 4 distinct indices! Put (u, v, x, y) FIRST in HH_comm_HH_disjoint!
        simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu hv hx hy
        exact qWord_sound (HH_comm_HH_disjoint (hn := hn) u v x y a b c d huv hxy
          hab hdist_g.1 hdist_g.2.1 hdist_g.2.2.1 hdist_g.2.2.2 hcd
          (Ne.symm hu.1) (Ne.symm hv.1) (Ne.symm hx.1) (Ne.symm hy.1)
          (Ne.symm hu.2.1) (Ne.symm hv.2.1) (Ne.symm hx.2.1) (Ne.symm hy.2.1)
          (Ne.symm hu.2.2.1) (Ne.symm hv.2.2.1) (Ne.symm hx.2.2.1) (Ne.symm hy.2.2.1)
          (Ne.symm hu.2.2.2) (Ne.symm hv.2.2.2) (Ne.symm hx.2.2.2) (Ne.symm hy.2.2.2))
      · -- |{a, b, c, d}| ≤ 3! Use `hsmall`!
        have hdup_g : a = c ∨ a = d ∨ b = c ∨ b = d := by
          by_cases h1 : a = c; · exact Or.inl h1
          by_cases h2 : a = d; · exact Or.inr (Or.inl h2)
          by_cases h3 : b = c; · exact Or.inr (Or.inr (Or.inl h3))
          by_cases h4 : b = d; · exact Or.inr (Or.inr (Or.inr h4))
          exact absurd ⟨h1, h2, h3, h4⟩ hdist_g
        rcases hdup_g with rfl | rfl | rfl | rfl
        · exact hsmall (.HH a b a d hab hcd) [a, b, d] (by simp)
            (by intro z hz; simp [genSupp] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp) hu hv hx hy
        · exact hsmall (.HH a b c a hab hcd) [a, b, c] (by simp)
            (by intro z hz; simp [genSupp] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp) hu hv hx hy
        · exact hsmall (.HH a b b d hab hcd) [a, b, d] (by simp)
            (by intro z hz; simp [genSupp] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp) hu hv hx hy
        · exact hsmall (.HH a b c b hab hcd) [a, b, c] (by simp)
            (by intro z hz; simp [genSupp] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp) hu hv hx hy

end QuotientGroup

/-! ### Section 2: Involutive Automorphism `αZ : Q hn →* Q hn` (Conjugation by `(-1)_[0]`) -/

section AutZ

variable {n : ℕ} {hn : 3 ≤ n}

/-- Auxiliary lemma: `twoSmallestOutside` covers both `0` and `1` (combined with `{a, b, c, d}`),
so `|{a, b, c, d, e, f} ∪ {0, 1}| = |{a, b, c, d, e, f}| ≤ 5` whenever `|{a, b, c, d}| ≤ 3`! -/
lemma twoSmallestOutside_covers_01 (hn : 3 ≤ n) (a b c d e f : Fin (2 ^ n))
    (hef_eq : (e, f) = twoSmallestOutside n hn a b c d) :
    f0 hn ∈ [a, b, c, d, e, f] ∧ f1 hn ∈ [a, b, c, d, e, f] := by
  let avail := (List.finRange (2 ^ n)).filter fun x =>
    x != a && x != b && x != c && x != d
  have h8 : 8 ≤ 2 ^ n := eight_le_two_pow hn
  have hlen : 2 ≤ avail.length := by
    have hcompl : ((List.finRange (2 ^ n)).filter fun x =>
        !(x != a && x != b && x != c && x != d)).length ≤ 4 := by
      have hsub : ∀ x ∈ (List.finRange (2 ^ n)).filter (fun x =>
          !(x != a && x != b && x != c && x != d)), x ∈ [a, b, c, d] := by
        intro x hx; simp at hx ⊢
        rcases hx with ((rfl | rfl) | rfl) | rfl <;> simp
      exact le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange (2 ^ n)).filter _) hsub) (by simp)
    have hsum : ∀ (l : List (Fin (2 ^ n))) (p : Fin (2 ^ n) → Bool),
        (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
      intro l p; induction l with
      | nil => rfl
      | cons y ys ih => cases hp : p y <;> simp [hp] <;> omega
    have hs := hsum (List.finRange (2 ^ n)) (fun x => x != a && x != b && x != c && x != d)
    rw [List.length_finRange] at hs
    change avail.length + _ = 2 ^ n at hs
    omega
  have hpw : avail.Pairwise (· < ·) := (List.pairwise_lt_finRange (2 ^ n)).filter _
  match hav : avail with
  | [] => simp at hlen
  | [_] => simp at hlen
  | e' :: f' :: rest =>
    have hpair : (e, f) = (e', f') := by
      rw [hef_eq]; unfold twoSmallestOutside; dsimp only
      simp only [show List.filter (fun x => x != a && x != b && x != c && x != d)
        (List.finRange (2 ^ n)) = e' :: f' :: rest from hav]
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rw [List.pairwise_cons] at hpw
    have hlt_ef : e < f := hpw.1 f (by simp)
    have hpw2 := List.pairwise_cons.mp hpw.2
    have hlt_rest : ∀ z ∈ rest, f < z := hpw2.1
    have hmem_avail : ∀ x : Fin (2 ^ n), x ∉ [a, b, c, d] → x ∈ e :: f :: rest := by
      intro x hx
      rw [← hav]
      simp only [avail, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      exact ⟨⟨⟨hx.1, hx.2.1⟩, hx.2.2.1⟩, hx.2.2.2⟩
    constructor
    · by_cases h0 : f0 hn ∈ [a, b, c, d]
      · simp at h0 ⊢; rcases h0 with h | h | h | h <;> simp [h]
      · have hm := hmem_avail (f0 hn) h0
        simp only [List.mem_cons] at hm
        rcases hm with h | h | h
        · simp [h]
        · exfalso; rw [← h] at hlt_ef; exact absurd hlt_ef (by simp [Fin.lt_def, f0_val])
        · exfalso; have := hlt_rest (f0 hn) h; exact absurd this (by simp [Fin.lt_def, f0_val])
    · by_cases h1 : f1 hn ∈ [a, b, c, d]
      · simp at h1 ⊢; rcases h1 with h | h | h | h <;> simp [h]
      · have hm := hmem_avail (f1 hn) h1
        simp only [List.mem_cons] at hm
        rcases hm with h | h | h
        · simp [h]
        · simp [h]
        · exfalso
          have hlt2 := hlt_rest (f1 hn) h
          have : e.val < f.val := hlt_ef
          have : f.val < (f1 hn).val := hlt2
          rw [f1_val] at this; omega

/-- Helper: extract a single index outside any list of length ≤ 6. -/
lemma exists_idx_outside_6 (hn : 3 ≤ n) (xs : List (Fin (2 ^ n))) (hxs : xs.length ≤ 6) :
    ∃ e : Fin (2 ^ n), e ∉ xs := by
  obtain ⟨e, _, _, he, _⟩ := exists_pair_outside_6 hn xs hxs
  exact ⟨e, he⟩

/-- Action of `αZ` (conjugation by `(-1)_[0]`) on a single generator `g : GenP (2 ^ n)`. -/
noncomputable def αZ_gen (hn : 3 ≤ n) (g : GenP (2 ^ n)) : Q hn :=
  let e := Classical.choose (exists_idx_outside_6 hn (f0 hn :: genSupp g) (by
    have := genSupp_length_le_4 g; simp; omega))
  qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e

/-- **Auxiliary-Index Independence of `αZ_gen`**: ANY `e ∉ f0 :: genSupp g` computes `αZ_gen g`! -/
lemma αZ_gen_eq (g : GenP (2 ^ n)) (e : Fin (2 ^ n)) (_he0 : e ≠ f0 hn) (heg : e ∉ genSupp g) :
    αZ_gen hn g = qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e := by
  unfold αZ_gen
  generalize_proofs hp
  set e0 := Classical.choose hp
  have he0_spec : e0 ∉ f0 hn :: genSupp g := Classical.choose_spec hp
  simp only [List.mem_cons, not_or] at he0_spec
  have hcomm : qNN hn e e0 * qGen hn g = qGen hn g * qNN hn e e0 :=
    qNN_comm_gen_disjoint e e0 g heg he0_spec.2
  have hsplit : qNN hn (f0 hn) e0 = qNN hn (f0 hn) e * qNN hn e e0 := (qNN_mul (f0 hn) e e0).symm
  have hsplit' : qNN hn (f0 hn) e0 = qNN hn e e0 * qNN hn (f0 hn) e := by
    rw [qNN_symm e e0, qNN_symm (f0 hn) e, qNN_mul, qNN_symm]
  calc qNN hn (f0 hn) e0 * qGen hn g * qNN hn (f0 hn) e0
      = (qNN hn (f0 hn) e * qNN hn e e0) * qGen hn g * (qNN hn e e0 * qNN hn (f0 hn) e) := by
        rw [← hsplit, ← hsplit']
    _ = qNN hn (f0 hn) e * (qNN hn e e0 * qGen hn g) * qNN hn e e0 * qNN hn (f0 hn) e := by group
    _ = qNN hn (f0 hn) e * (qGen hn g * qNN hn e e0) * qNN hn e e0 * qNN hn (f0 hn) e := by rw [hcomm]
    _ = qNN hn (f0 hn) e * qGen hn g * (qNN hn e e0 * qNN hn e e0) * qNN hn (f0 hn) e := by group
    _ = qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e := by rw [qNN_sq, mul_one]

/-- Extend `αZ_gen` homomorphically to words `WordP (2 ^ n) → Q hn`. -/
noncomputable def αZ_word (hn : 3 ≤ n) : WordP (2 ^ n) → Q hn
  | [] => 1
  | g :: ws => αZ_gen hn g * αZ_word hn ws

lemma αZ_word_nil : αZ_word hn [] = 1 := rfl
lemma αZ_word_cons (g : GenP (2 ^ n)) (w : WordP (2 ^ n)) :
    αZ_word hn (g :: w) = αZ_gen hn g * αZ_word hn w := rfl

lemma αZ_word_append (u v : WordP (2 ^ n)) :
    αZ_word hn (u ++ v) = αZ_word hn u * αZ_word hn v := by
  induction u with
  | nil => simp [αZ_word]
  | cons g us ih => simp [αZ_word, ih, mul_assoc]

/-- Shared-auxiliary lemma: if `e ≠ f0` avoids every generator in `w`, then
`αZ_word w = qNN f0 e * qWord w * qNN f0 e`! -/
lemma αZ_word_eq_conj (w : WordP (2 ^ n)) (e : Fin (2 ^ n)) (he0 : e ≠ f0 hn)
    (hw : ∀ g ∈ w, e ∉ genSupp g) :
    αZ_word hn w = qNN hn (f0 hn) e * qWord hn w * qNN hn (f0 hn) e := by
  induction w with
  | nil => rw [αZ_word_nil, qWord_nil, mul_one, qNN_sq]
  | cons g ws ih =>
    rw [αZ_word_cons, qWord_cons,
        αZ_gen_eq g e he0 (hw g (by simp)),
        ih (fun x hx => hw x (by simp [hx]))]
    calc (qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e) *
          (qNN hn (f0 hn) e * qWord hn ws * qNN hn (f0 hn) e)
        = qNN hn (f0 hn) e * qGen hn g * (qNN hn (f0 hn) e * qNN hn (f0 hn) e) *
          qWord hn ws * qNN hn (f0 hn) e := by group
      _ = qNN hn (f0 hn) e * (qGen hn g * qWord hn ws) * qNN hn (f0 hn) e := by
          rw [qNN_sq, mul_one]; group

/-- Every `HH`-free word `w` has `αZ_word w` represented by an `HH`-free word with exact matrix
`(-1)_[0] * evalWordP w * (-1)_[0]`! -/
lemma αZ_word_hasNoHH (w : WordP (2 ^ n)) (hw : hasNoHH w) :
    ∃ w' : WordP (2 ^ n), hasNoHH w' ∧ qWord hn w' = αZ_word hn w ∧
      evalWordP w' = (GenG.neg (f0 hn)).toMat * evalWordP w * (GenG.neg (f0 hn)).toMat := by
  have hneg_sq : ∀ x : Fin (2 ^ n), (GenG.neg x).toMat * (GenG.neg x).toMat = 1 := fun x => by
    simpa [GenG.evalWord] using (EqvFig7.derives_a1 x).sound
  induction w with
  | nil =>
    refine ⟨[], fun _ h => False.elim (by cases h), rfl, ?_⟩
    simp [evalWordP, GenP.evalWord, hneg_sq]
  | cons g ws ih =>
    obtain ⟨ws', hws', hq_ws, hev_ws⟩ := ih (fun x hx => hw x (by simp [hx]))
    obtain ⟨e, he⟩ := exists_idx_outside_6 hn (f0 hn :: genSupp g) (by
      have := genSupp_length_le_4 g; simp; omega)
    simp only [List.mem_cons, not_or] at he
    have hg_noHH : hasNoHH [g] := fun x hx => by simp at hx; rw [hx]; exact hw g (by simp)
    have hg_eq : αZ_gen hn g = qWord hn [.negNeg (f0 hn) e, g, .negNeg (f0 hn) e] := by
      rw [αZ_gen_eq (hn := hn) g e he.1 he.2]
      simp only [qWord_cons, qWord_nil, mul_one, mul_assoc]
      rfl
    have he_comm : (GenG.neg e).toMat * evalWordP [g] = evalWordP [g] * (GenG.neg e).toMat := by
      have hX_e : ∀ (a b : Fin (2 ^ n)) (hab : a ≠ b), e ≠ a → e ≠ b →
          (GenG.neg e).toMat * (GenG.X a b hab).toMat = (GenG.X a b hab).toMat * (GenG.neg e).toMat := by
        intro a b hab hea heb
        rw [toMat_X_mul_neg a b e hab, Equiv.swap_apply_of_ne_of_ne hea heb]
      cases g with
      | negNeg a b =>
        simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one]
        rw [← Matrix.mul_assoc, toMat_neg_comm_neg e a, Matrix.mul_assoc, toMat_neg_comm_neg e b, ← Matrix.mul_assoc]
      | negX c a b hab =>
        simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at he
        simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one]
        rw [← Matrix.mul_assoc, toMat_neg_comm_neg e c, Matrix.mul_assoc,
            hX_e a b hab he.2.2.1 he.2.2.2, ← Matrix.mul_assoc]
      | XX a b c d hab hcd =>
        simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at he
        simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one]
        rw [← Matrix.mul_assoc, hX_e a b hab he.2.1 he.2.2.1, Matrix.mul_assoc,
            hX_e c d hcd he.2.2.2.1 he.2.2.2.2, ← Matrix.mul_assoc]
      | HH a b c d hab hcd => exact False.elim (hw (.HH a b c d hab hcd) (by simp))
    have hg_mat : evalWordP [.negNeg (f0 hn) e, g, .negNeg (f0 hn) e] =
        (GenG.neg (f0 hn)).toMat * evalWordP [g] * (GenG.neg (f0 hn)).toMat := by
      have hsplit : [.negNeg (f0 hn) e, g, .negNeg (f0 hn) e] =
          [.negNeg (f0 hn) e] ++ [g] ++ [.negNeg (f0 hn) e] := rfl
      rw [hsplit, evalWordP_append, evalWordP_append]
      have hnn : evalWordP [.negNeg (f0 hn) e] = (GenG.neg (f0 hn)).toMat * (GenG.neg e).toMat := by
        simp [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, GenG.evalWord]
      rw [hnn]
      have h0e := toMat_neg_comm_neg (f0 hn) e
      calc (GenG.neg (f0 hn)).toMat * (GenG.neg e).toMat * evalWordP [g] *
            ((GenG.neg (f0 hn)).toMat * (GenG.neg e).toMat)
          = (GenG.neg (f0 hn)).toMat * ((GenG.neg e).toMat * evalWordP [g]) *
            ((GenG.neg e).toMat * (GenG.neg (f0 hn)).toMat) := by
            rw [← Matrix.mul_assoc ((GenG.neg (f0 hn)).toMat * _),
                Matrix.mul_assoc (GenG.neg (f0 hn)).toMat (GenG.neg e).toMat, h0e]
            simp only [Matrix.mul_assoc]
        _ = (GenG.neg (f0 hn)).toMat * (evalWordP [g] * (GenG.neg e).toMat) *
            ((GenG.neg e).toMat * (GenG.neg (f0 hn)).toMat) := by rw [he_comm]
        _ = (GenG.neg (f0 hn)).toMat * evalWordP [g] *
            ((GenG.neg e).toMat * (GenG.neg e).toMat) * (GenG.neg (f0 hn)).toMat := by
            simp only [Matrix.mul_assoc]
        _ = (GenG.neg (f0 hn)).toMat * evalWordP [g] * (GenG.neg (f0 hn)).toMat := by
            rw [hneg_sq e, Matrix.mul_one]
    refine ⟨[.negNeg (f0 hn) e, g, .negNeg (f0 hn) e] ++ ws', ?_, ?_, ?_⟩
    · apply hasNoHH_append _ hws'
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
      · trivial
      · exact hw x (by simp)
      · trivial
    · rw [qWord_append, hq_ws, ← hg_eq, αZ_word_cons]
    · rw [evalWordP_append, hg_mat, hev_ws]
      have hcons : evalWordP (g :: ws) = evalWordP [g] * evalWordP ws := by
        rw [← List.singleton_append, evalWordP_append]
      rw [hcons]
      calc (GenG.neg (f0 hn)).toMat * evalWordP [g] * (GenG.neg (f0 hn)).toMat *
            ((GenG.neg (f0 hn)).toMat * evalWordP ws * (GenG.neg (f0 hn)).toMat)
          = (GenG.neg (f0 hn)).toMat * evalWordP [g] *
            ((GenG.neg (f0 hn)).toMat * (GenG.neg (f0 hn)).toMat) *
            evalWordP ws * (GenG.neg (f0 hn)).toMat := by simp only [Matrix.mul_assoc]
        _ = (GenG.neg (f0 hn)).toMat * (evalWordP [g] * evalWordP ws) * (GenG.neg (f0 hn)).toMat := by
            rw [hneg_sq (f0 hn), Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **1-line corollary**: `αZ_word` preserves ALL `HH`-free sound equations (`eq20..eq34`!)! -/
lemma αZ_of_hasNoHH {u v : WordP (2 ^ n)} (hu : hasNoHH u) (hv : hasNoHH v)
    (heval : evalWordP u = evalWordP v) : αZ_word hn u = αZ_word hn v := by
  obtain ⟨u', hu', hqu, hevu⟩ := αZ_word_hasNoHH u hu
  obtain ⟨v', hv', hqv, hevv⟩ := αZ_word_hasNoHH v hv
  rw [← hqu, ← hqv]
  apply qWord_sound
  apply zx_complete hu' hv'
  rw [hevu, hevv, heval]

/-- Helper: `αZ_word` preserves any permutation conjugation of `genH0132`! -/
lemma αZ_HH_eq_perm_aux (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hcd : c ≠ d)
    (σ σ' : WordP (2 ^ n)) (π : Equiv.Perm (Fin (2 ^ n)))
    (hσ_noHH : hasNoHH σ) (hσ'_noHH : hasNoHH σ')
    (hσ_mat : evalWordP σ = permMat π) (hσ'_mat : evalWordP σ' = permMat π⁻¹)
    (hπ0 : π (f0 hn) = a) (hπ1 : π (f1 hn) = b) (hπ3 : π (f3 hn) = c) (hπ2 : π (f2 hn) = d)
    (hHH_eqv : EqvFig8 hn (canonM n hn) [.HH a b c d hab hcd] (σ ++ [genH0132 hn] ++ σ')) :
    αZ_word hn [.HH a b c d hab hcd] = αZ_word hn (σ ++ [genH0132 hn] ++ σ') := by
  set k := π⁻¹ (f0 hn)
  obtain ⟨r, hr⟩ := exists_idx_outside_6 hn [f0 hn, f1 hn, f2 hn, f3 hn, k] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  set e := π r
  have he_ne_f0 : e ≠ f0 hn := fun h => hr.2.2.2.2 (π.injective (by simp [e, k, h]))
  have he_ne_a : e ≠ a := fun h => hr.1 (π.injective (by rw [hπ0]; exact h))
  have he_ne_b : e ≠ b := fun h => hr.2.1 (π.injective (by rw [hπ1]; exact h))
  have he_ne_c : e ≠ c := fun h => hr.2.2.2.1 (π.injective (by rw [hπ3]; exact h))
  have he_ne_d : e ≠ d := fun h => hr.2.2.1 (π.injective (by rw [hπ2]; exact h))
  have hαZ_σ : αZ_word hn σ = qWord hn σ * qNN hn k (f0 hn) := by
    obtain ⟨w', hw', hqw, hevw⟩ := αZ_word_hasNoHH σ hσ_noHH
    rw [← hqw]
    change qWord hn w' = qWord hn (σ ++ [.negNeg k (f0 hn)])
    apply qWord_sound
    apply zx_complete hw' (hasNoHH_append hσ_noHH (by intro g hg; simp at hg; subst hg; trivial))
    rw [hevw, evalWordP_append, hσ_mat]
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    rw [← Matrix.mul_assoc (permMat π), mul_matNeg_apply, mul_matNeg_apply,
        mul_matNeg_apply, matNeg_mul_apply]
    simp only [permMat, Matrix.of_apply]
    have hk : π k = f0 hn := by simp [k]
    by_cases hij : i = π j
    · subst hij
      have hjk : j = k ↔ π j = f0 hn := by rw [← hk, EmbeddingLike.apply_eq_iff_eq]
      simp [hjk]
    · simp [hij]
  have hσ'_inv : qWord hn σ' = (qWord hn σ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply qWord_sound
    apply zx_complete (hasNoHH_append hσ'_noHH hσ_noHH) (by intro g hg; cases hg)
    rw [evalWordP_append, hσ'_mat, hσ_mat, ← permMat_mul]
    simp [permMat_one, evalWordP, GenP.evalWord]
  have hαZ_σ' : αZ_word hn σ' = qNN hn k (f0 hn) * qWord hn σ' := by
    obtain ⟨w', hw', hqw, hevw⟩ := αZ_word_hasNoHH σ' hσ'_noHH
    rw [← hqw]
    change qWord hn w' = qWord hn ([.negNeg k (f0 hn)] ++ σ')
    apply qWord_sound
    apply zx_complete hw' (hasNoHH_append (by intro g hg; simp at hg; subst hg; trivial) hσ'_noHH)
    rw [hevw, evalWordP_append, hσ'_mat]
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    rw [mul_matNeg_apply, matNeg_mul_apply, Matrix.mul_assoc, matNeg_mul_apply, matNeg_mul_apply]
    simp only [permMat, Matrix.of_apply]
    have hk : π.symm (f0 hn) = k := rfl
    by_cases hij : i = π.symm j
    · subst hij
      have hik : π.symm j = k ↔ j = f0 hn := by rw [← hk, EmbeddingLike.apply_eq_iff_eq]
      simp [hik]
    · simp [hij]
  have hL : αZ_word hn [.HH a b c d hab hcd] =
      qNN hn (f0 hn) e * qHH hn a b c d hab hcd * qNN hn (f0 hn) e := by
    rw [αZ_word_cons, αZ_word_nil, mul_one]
    exact αZ_gen_eq (.HH a b c d hab hcd) e he_ne_f0 (by simp [genSupp, he_ne_a, he_ne_b, he_ne_c, he_ne_d])
  have hM : αZ_word hn [genH0132 hn] = qNN hn (f0 hn) r * qH0132 hn * qNN hn (f0 hn) r := by
    rw [αZ_word_cons, αZ_word_nil, mul_one]
    exact αZ_gen_eq (genH0132 hn) r hr.1 (by
      simp [genH0132, liftGenP, genSupp]
      exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.1⟩)
  have hconj_nn : qWord hn σ * qNN hn k r * qWord hn σ' = qNN hn (f0 hn) e := by
    rw [hσ'_inv, qNN_conj_perm hσ_noHH hσ_mat]
    simp [k, e]
  have hHH_eq : qHH hn a b c d hab hcd = qWord hn σ * qH0132 hn * qWord hn σ' := by
    change qWord hn [.HH a b c d hab hcd] = qWord hn σ * qWord hn [genH0132 hn] * qWord hn σ'
    rw [← qWord_append, ← qWord_append]
    exact qWord_sound hHH_eqv
  rw [αZ_word_append, αZ_word_append, hL, hαZ_σ, hM, hαZ_σ', hHH_eq]
  calc qNN hn (f0 hn) e * (qWord hn σ * qH0132 hn * qWord hn σ') * qNN hn (f0 hn) e
      = (qWord hn σ * qNN hn k r * qWord hn σ') * (qWord hn σ * qH0132 hn * qWord hn σ') *
        (qWord hn σ * qNN hn k r * qWord hn σ') := by rw [hconj_nn]
    _ = qWord hn σ * qNN hn k r * (qWord hn σ' * qWord hn σ) * qH0132 hn *
        (qWord hn σ' * qWord hn σ) * qNN hn k r * qWord hn σ' := by group
    _ = qWord hn σ * qNN hn k r * qH0132 hn * qNN hn k r * qWord hn σ' := by
        rw [hσ'_inv, inv_mul_cancel, mul_one, mul_one]
    _ = qWord hn σ * (qNN hn k (f0 hn) * qNN hn (f0 hn) r) * qH0132 hn *
        (qNN hn (f0 hn) r * qNN hn k (f0 hn)) * qWord hn σ' := by
        rw [qNN_mul k (f0 hn) r, qNN_symm (f0 hn) r, qNN_symm k (f0 hn), qNN_mul, qNN_symm r k]
    _ = qWord hn σ * qNN hn k (f0 hn) * (qNN hn (f0 hn) r * qH0132 hn * qNN hn (f0 hn) r) *
        (qNN hn k (f0 hn) * qWord hn σ') := by group

/-- Helper: `αZ_word` preserves `canonSigma` conjugation (`eq35`, `eq36`, `eq37`)! -/
lemma αZ_HH_eq_sigma (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    αZ_word hn [.HH a b c d hab hcd] =
      αZ_word hn (canonSigma hn a b c d ++ [genH0132 hn] ++ canonSigma' hn a b c d) := by
  have hev := evenTransp4_length_even hn a b c d
  have hrev_ev : (evenTransp4 hn a b c d).reverse.length % 2 = 0 := by simpa using hev
  have h1 : evalWordP (canonSigma hn a b c d) = permMat (transpPerm (evenTransp4 hn a b c d)) :=
    evalWordP_pairTransps _ hev
  have h2 : evalWordP (canonSigma' hn a b c d) = permMat (transpPerm (evenTransp4 hn a b c d))⁻¹ := by
    rw [canonSigma', evalWordP_pairTransps _ hrev_ev, transpPerm_reverse]
  obtain ⟨hπ0, hπ1, hπ3, hπ2⟩ := evenTransp4_perm_0132 hn hab hac had hbc hbd hcd
  generalize transpPerm (evenTransp4 hn a b c d) = π at h1 h2 hπ0 hπ1 hπ3 hπ2
  exact αZ_HH_eq_perm_aux a b c d hab hcd
    (canonSigma hn a b c d) (canonSigma' hn a b c d) π
    (canonSigma_hasNoHH hn a b c d) (canonSigma'_hasNoHH hn a b c d) h1 h2
    hπ0 hπ1 hπ3 hπ2
    (HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd)

/-- Helper: `αZ_word` preserves Eq (46) (using `z07 = qNN f0 f7` + `qHH_conj_neg_first`!). -/
lemma αZ_eq46 :
    αZ_word hn (eq46Lhs8.map (liftGenP (eight_le_two_pow hn))) =
    αZ_word hn (eq46Rhs8.map (liftGenP (eight_le_two_pow hn))) := by
  have h01 : f0 hn ≠ f1 hn := f_ne_f (by simp [f0_val, f1_val])
  have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
  have h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
  have h04 : f0 hn ≠ f4 hn := f_ne_f (by simp [f0_val, f4_val])
  have h05 : f0 hn ≠ f5 hn := f_ne_f (by simp [f0_val, f5_val])
  have h06 : f0 hn ≠ f6 hn := f_ne_f (by simp [f0_val, f6_val])
  have h07 : f0 hn ≠ f7 hn := f_ne_f (by simp [f0_val, f7_val])
  have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
  have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
  have h14 : f1 hn ≠ f4 hn := f_ne_f (by simp [f1_val, f4_val])
  have h16 : f1 hn ≠ f6 hn := f_ne_f (by simp [f1_val, f6_val])
  have h17 : f1 hn ≠ f7 hn := f_ne_f (by simp [f1_val, f7_val])
  have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
  have h24 : f2 hn ≠ f4 hn := f_ne_f (by simp [f2_val, f4_val])
  have h25 : f2 hn ≠ f5 hn := f_ne_f (by simp [f2_val, f5_val])
  have h26 : f2 hn ≠ f6 hn := f_ne_f (by simp [f2_val, f6_val])
  have h27 : f2 hn ≠ f7 hn := f_ne_f (by simp [f2_val, f7_val])
  have h34 : f3 hn ≠ f4 hn := f_ne_f (by simp [f3_val, f4_val])
  have h35 : f3 hn ≠ f5 hn := f_ne_f (by simp [f3_val, f5_val])
  have h36 : f3 hn ≠ f6 hn := f_ne_f (by simp [f3_val, f6_val])
  have h37 : f3 hn ≠ f7 hn := f_ne_f (by simp [f3_val, f7_val])
  have h45 : f4 hn ≠ f5 hn := f_ne_f (by simp [f4_val, f5_val])
  have h46 : f4 hn ≠ f6 hn := f_ne_f (by simp [f4_val, f6_val])
  have h47 : f4 hn ≠ f7 hn := f_ne_f (by simp [f4_val, f7_val])
  have h56 : f5 hn ≠ f6 hn := f_ne_f (by simp [f5_val, f6_val])
  have h57 : f5 hn ≠ f7 hn := f_ne_f (by simp [f5_val, f7_val])
  have h67 : f6 hn ≠ f7 hn := f_ne_f (by simp [f6_val, f7_val])
  set z07 := qNN hn (f0 hn) (f7 hn)
  set g1 := qHH hn (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm
  set g2 := qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12
  set g3 := qHH hn (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25
  set g4 := qHH hn (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45
  set g5 := qHH hn (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45
  set g6 := qNN hn (f2 hn) (f3 hn)
  set nx7 := qNX hn (f7 hn) (f7 hn) (f6 hn) h67.symm
  set nx6 := qNX hn (f6 hn) (f7 hn) (f6 hn) h67.symm
  have h46_eq : g1 * g2 * g3 * g4 * g5 * g6 * g3 * g2 = g2 * g3 * g6 * g5 * g4 * g3 * g2 * g1 := by
    have e46 := qWord_sound (EqvFig8.eq46 (hn := hn) (M := canonM n hn))
    change qWord hn [.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm,
      .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
      .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
      .HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45,
      .HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45,
      .negNeg (f2 hn) (f3 hn),
      .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
      .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12] =
      qWord hn [.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
      .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
      .negNeg (f2 hn) (f3 hn),
      .HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45,
      .HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45,
      .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
      .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
      .HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm] at e46
    simp only [qWord_cons, qWord_nil, mul_one] at e46
    simpa only [g1, g2, g3, g4, g5, g6, qHH, qNN, mul_assoc] using e46
  -- Exact αZ_gen values on g1..g6:
  have hα_g2 : αZ_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12) = z07 * g2 * z07 :=
    αZ_gen_eq _ (f7 hn) h07.symm (by simp [genSupp, h07.symm, h37.symm, h17.symm, h27.symm])
  have hα_g3 : αZ_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) = z07 * g3 * z07 :=
    αZ_gen_eq _ (f7 hn) h07.symm (by simp [genSupp, h37.symm, h47.symm, h27.symm, h57.symm])
  have hα_g4 : αZ_gen hn (.HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45) = z07 * g4 * z07 :=
    αZ_gen_eq _ (f7 hn) h07.symm (by simp [genSupp, h37.symm, h27.symm, h47.symm, h57.symm])
  have hα_g6 : αZ_gen hn (.negNeg (f2 hn) (f3 hn)) = z07 * g6 * z07 :=
    αZ_gen_eq _ (f7 hn) h07.symm (by simp [genSupp, h27.symm, h37.symm])
  -- For g5 = HH 7 6 4 5: disjoint from 0 and 2, so αZ(g5) = g5!
  have hα_g5 : αZ_gen hn (.HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45) = g5 := by
    rw [αZ_gen_eq _ (f2 hn) h02.symm (by simp [genSupp, h27, h26, h24, h25])]
    have hc : qNN hn (f0 hn) (f2 hn) * g5 = g5 * qNN hn (f0 hn) (f2 hn) :=
      qNN_comm_gen_disjoint (hn := hn) (f0 hn) (f2 hn)
        (.HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45)
        (by simp [genSupp, h07, h06, h04, h05]) (by simp [genSupp, h27, h26, h24, h25])
    change qNN hn (f0 hn) (f2 hn) * g5 * qNN hn (f0 hn) (f2 hn) = g5
    rw [hc, mul_assoc, qNN_sq, mul_one]
  -- Conjugating g5 by z07 gives nx6 * g5 = g5 * nx7!
  have hz07_g5 : z07 * g5 * z07 = nx6 * g5 ∧ z07 * g5 * z07 = g5 * nx7 := by
    have hsym := qHH_symm_distinct (hn := hn) (f4 hn) (f5 hn) (f7 hn) (f6 hn)
      h45 h47 h46 h57 h56 h67.symm
    have h1 := qHH_conj_neg_first (hn := hn) (f4 hn) (f5 hn) (f7 hn) (f6 hn) (f0 hn)
      h45 h47 h46 h04.symm h57 h56 h05.symm h67.symm h07.symm h06.symm
    rw [hsym, qNN_symm (f7 hn) (f0 hn)] at h1
    exact ⟨h1.2, h1.1⟩
  -- For g1 = HH 0 1 7 6: αZ(g1) = z04 * g1 * z04 = z07 * (z74 * g1 * z74) * z07 = z07 * g1 * nx7 * z07 = z07 * nx6 * g1 * z07!
  have hα_g1 : αZ_gen hn (.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm) = z07 * (g1 * nx7) * z07 ∧
      αZ_gen hn (.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm) = z07 * (nx6 * g1) * z07 := by
    have h4 := αZ_gen_eq (.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm)
      (f4 hn) h04.symm (by simp [genSupp, h04.symm, h14.symm, h47, h46])
    have h74 := qHH_conj_neg_first (hn := hn) (f0 hn) (f1 hn) (f7 hn) (f6 hn) (f4 hn)
      h01 h07 h06 h04 h17 h16 h14 h67.symm h47.symm h46.symm
    have hfac : qNN hn (f0 hn) (f4 hn) = z07 * qNN hn (f7 hn) (f4 hn) := (qNN_mul (f0 hn) (f7 hn) (f4 hn)).symm
    have hfac' : qNN hn (f0 hn) (f4 hn) = qNN hn (f7 hn) (f4 hn) * z07 := by
      change qNN hn (f0 hn) (f4 hn) = qNN hn (f7 hn) (f4 hn) * qNN hn (f0 hn) (f7 hn)
      rw [qNN_symm (f7 hn) (f4 hn), qNN_symm (f0 hn) (f7 hn), qNN_mul, qNN_symm]
    have hstep : αZ_gen hn (.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm) =
        z07 * (qNN hn (f7 hn) (f4 hn) * g1 * qNN hn (f7 hn) (f4 hn)) * z07 := by
      rw [h4]; change qNN hn (f0 hn) (f4 hn) * g1 * qNN hn (f0 hn) (f4 hn) = _
      calc qNN hn (f0 hn) (f4 hn) * g1 * qNN hn (f0 hn) (f4 hn)
          = (z07 * qNN hn (f7 hn) (f4 hn)) * g1 * (qNN hn (f7 hn) (f4 hn) * z07) := by
            rw [← hfac, ← hfac']
        _ = z07 * (qNN hn (f7 hn) (f4 hn) * g1 * qNN hn (f7 hn) (f4 hn)) * z07 := by group
    exact ⟨by rw [hstep, h74.1], by rw [hstep, h74.2]⟩
  -- nx7 commutes with g2, g3, g4 (supported on 0..5!) and nx7 * nx6 = 1!
  have hnx7_nx6 : nx7 * nx6 = 1 := by
    have : nx6 = nx7⁻¹ := by
      change qWord hn [.negX (f6 hn) (f7 hn) (f6 hn) h67.symm] =
        qWord hn [genInv (.negX (f7 hn) (f7 hn) (f6 hn) h67.symm)]
      simp [genInv, Equiv.swap_apply_left]
    rw [this, mul_inv_cancel]
  have hcomm_nx7 : ∀ (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d),
      a ≠ f7 hn → b ≠ f7 hn → c ≠ f7 hn → d ≠ f7 hn →
      a ≠ f6 hn → b ≠ f6 hn → c ≠ f6 hn → d ≠ f6 hn →
      nx7 * qHH hn a b c d hab hcd = qHH hn a b c d hab hcd * nx7 := by
    intro a b c d hab hac had hbc hbd hcd ha7 hb7 hc7 hd7 ha6 hb6 hc6 hd6
    exact (qHH_distinct_comm_zx_disjoint a b c d hab hac had hbc hbd hcd
      (.negX (f7 hn) (f7 hn) (f6 hn) h67.symm) (by intro z hz; simp at hz; subst hz; trivial)
      (by simp [genSupp, ha7, ha6]) (by simp [genSupp, hb7, hb6])
      (by simp [genSupp, hc7, hc6]) (by simp [genSupp, hd7, hd6])).symm
  have hc_g2 : nx7 * g2 = g2 * nx7 := hcomm_nx7 (f0 hn) (f3 hn) (f1 hn) (f2 hn)
    h03 h01 h02 h13.symm h23.symm h12 h07 h37 h17 h27 h06 h36 h16 h26
  have hc_g3 : nx7 * g3 = g3 * nx7 := hcomm_nx7 (f3 hn) (f4 hn) (f2 hn) (f5 hn)
    h34 h23.symm h35 h24.symm h45 h25 h37 h47 h27 h57 h36 h46 h26 h56
  have hc_g4 : nx7 * g4 = g4 * nx7 := hcomm_nx7 (f3 hn) (f2 hn) (f4 hn) (f5 hn)
    h23.symm h34 h35 h24 h25 h45 h37 h27 h47 h57 h36 h26 h46 h56
  have hzsq : z07 * z07 = 1 := qNN_sq (f0 hn) (f7 hn)
  -- Compute LHS = z07 * (g1 * g2 * g3 * g4 * g5 * g6 * g3 * g2) * z07 and RHS = z07 * (...) * z07!
  have hLHS : αZ_word hn (eq46Lhs8.map (liftGenP (eight_le_two_pow hn))) =
      z07 * (g1 * g2 * g3 * g4 * g5 * g6 * g3 * g2) * z07 := by
    simp only [eq46Lhs8, List.map_cons, List.map_nil, liftGenP, Fin.castLE, αZ_word_cons, αZ_word_nil,
      mul_one]
    change αZ_gen hn (.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm) *
      (αZ_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12) *
      (αZ_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) *
      (αZ_gen hn (.HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45) *
      (αZ_gen hn (.HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45) *
      (αZ_gen hn (.negNeg (f2 hn) (f3 hn)) *
      (αZ_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) *
      αZ_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12))))))) = _
    rw [hα_g1.1, hα_g2, hα_g3, hα_g4, hα_g5, hα_g6]
    have hclean : z07 * (g1 * nx7) * z07 * (z07 * g2 * z07 * (z07 * g3 * z07 *
        (z07 * g4 * z07 * (g5 * (z07 * g6 * z07 * (z07 * g3 * z07 * (z07 * g2 * z07))))))) =
        z07 * g1 * (nx7 * g2) * g3 * g4 * (z07 * g5 * z07) * g6 * g3 * g2 * z07 := by
      simp only [mul_assoc]
      have hz : ∀ x : Q hn, z07 * (z07 * x) = x := fun x => by rw [← mul_assoc, hzsq, one_mul]
      simp only [hz]
    rw [hclean, hc_g2, hz07_g5.1]
    calc z07 * g1 * (g2 * nx7) * g3 * g4 * (nx6 * g5) * g6 * g3 * g2 * z07
        = z07 * g1 * g2 * (nx7 * g3) * g4 * nx6 * g5 * g6 * g3 * g2 * z07 := by group
      _ = z07 * g1 * g2 * g3 * (nx7 * g4) * nx6 * g5 * g6 * g3 * g2 * z07 := by rw [hc_g3]; group
      _ = z07 * g1 * g2 * g3 * g4 * (nx7 * nx6) * g5 * g6 * g3 * g2 * z07 := by rw [hc_g4]; group
      _ = z07 * (g1 * g2 * g3 * g4 * g5 * g6 * g3 * g2) * z07 := by rw [hnx7_nx6]; group
  have hRHS : αZ_word hn (eq46Rhs8.map (liftGenP (eight_le_two_pow hn))) =
      z07 * (g2 * g3 * g6 * g5 * g4 * g3 * g2 * g1) * z07 := by
    simp only [eq46Rhs8, List.map_cons, List.map_nil, liftGenP, Fin.castLE, αZ_word_cons, αZ_word_nil,
      mul_one]
    change αZ_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12) *
      (αZ_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) *
      (αZ_gen hn (.negNeg (f2 hn) (f3 hn)) *
      (αZ_gen hn (.HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45) *
      (αZ_gen hn (.HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45) *
      (αZ_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) *
      (αZ_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12) *
      αZ_gen hn (.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm))))))) = _
    rw [hα_g1.2, hα_g2, hα_g3, hα_g4, hα_g5, hα_g6]
    have hclean : z07 * g2 * z07 * (z07 * g3 * z07 * (z07 * g6 * z07 *
        (g5 * (z07 * g4 * z07 * (z07 * g3 * z07 * (z07 * g2 * z07 * (z07 * (nx6 * g1) * z07))))))) =
        z07 * g2 * g3 * g6 * (z07 * g5 * z07) * g4 * g3 * g2 * nx6 * g1 * z07 := by
      simp only [mul_assoc]
      have hz : ∀ x : Q hn, z07 * (z07 * x) = x := fun x => by rw [← mul_assoc, hzsq, one_mul]
      simp only [hz]
    rw [hclean, hz07_g5.2]
    calc z07 * g2 * g3 * g6 * (g5 * nx7) * g4 * g3 * g2 * nx6 * g1 * z07
        = z07 * g2 * g3 * g6 * g5 * (nx7 * g4) * g3 * g2 * nx6 * g1 * z07 := by group
      _ = z07 * g2 * g3 * g6 * g5 * g4 * (nx7 * g3) * g2 * nx6 * g1 * z07 := by rw [hc_g4]; group
      _ = z07 * g2 * g3 * g6 * g5 * g4 * g3 * (nx7 * g2) * nx6 * g1 * z07 := by rw [hc_g3]; group
      _ = z07 * g2 * g3 * g6 * g5 * g4 * g3 * g2 * (nx7 * nx6) * g1 * z07 := by rw [hc_g2]; group
      _ = z07 * (g2 * g3 * g6 * g5 * g4 * g3 * g2 * g1) * z07 := by rw [hnx7_nx6]; group
  rw [hLHS, hRHS, h46_eq]

/-- `αZ_word` respects ALL 27 axioms `(20)–(46)` of Figure 8! -/
theorem αZ_eqv {u v : WordP (2 ^ n)} (h : EqvFig8 hn (canonM n hn) u v) :
    αZ_word hn u = αZ_word hn v := by
  have hzx : ∀ {w1 w2 : WordP (2 ^ n)}, hasNoHH w1 → hasNoHH w2 →
      EqvFig8 hn (canonM n hn) w1 w2 → αZ_word hn w1 = αZ_word hn w2 :=
    fun h1 h2 h12 => αZ_of_hasNoHH h1 h2 h12.sound
  have hshared : ∀ (w1 w2 : WordP (2 ^ n)), EqvFig8 hn (canonM n hn) w1 w2 →
      ∀ e : Fin (2 ^ n), e ≠ f0 hn → (∀ g ∈ w1, e ∉ genSupp g) → (∀ g ∈ w2, e ∉ genSupp g) →
      αZ_word hn w1 = αZ_word hn w2 := by
    intro w1 w2 h12 e he0 hw1 hw2
    rw [αZ_word_eq_conj w1 e he0 hw1, αZ_word_eq_conj w2 e he0 hw2, qWord_sound h12]
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => rw [αZ_word_append, αZ_word_append, ih1, ih2]
  | eq20 a => exact hzx (by intro g hg; simp at hg; subst hg; trivial) (by intro g hg; cases hg) (.eq20 a)
  | eq21 a b => exact hzx (by intro g hg; simp at hg; subst hg; trivial) (by intro g hg; simp at hg; subst hg; trivial) (.eq21 a b)
  | eq22 a b c => exact hzx (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial) (by intro g hg; simp at hg; subst hg; trivial) (.eq22 a b c)
  | eq23 a ha => exact hzx (by intro g hg; simp [mkNegNeg] at hg; subst hg; trivial) (by intro g hg; simp [mkNegX] at hg; subst hg; trivial) (.eq23 a ha)
  | eq24 a ha => exact hzx (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;> trivial) (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;> trivial) (.eq24 a ha)
  | eq25 a c hc hlt hodd => exact hzx (by intro g hg; simp [mkNegX] at hg; subst hg; trivial) (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;> trivial) (.eq25 a c hc hlt hodd)
  | eq26 a c hc hlt hodd => exact hzx (by intro g hg; simp [mkNegX] at hg; subst hg; trivial) (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;> trivial) (.eq26 a c hc hlt hodd)
  | eq27 a c hc hlt heven => exact hzx (by intro g hg; simp [mkNegX] at hg; subst hg; trivial) (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;> trivial) (.eq27 a c hc hlt heven)
  | eq28 a c hc hlt heven => exact hzx (by intro g hg; simp [mkNegX] at hg; subst hg; trivial) (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;> trivial) (.eq28 a c hc hlt heven)
  | eq29 a ha => exact hzx (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl <;> trivial) (by intro g hg; cases hg) (.eq29 a ha)
  | eq30 a b c hab hca hcb => exact hzx (by intro g hg; simp at hg; subst hg; trivial) (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial) (.eq30 a b c hab hca hcb)
  | eq31 a ha c hca hca1 => exact hzx (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl <;> trivial) (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl <;> trivial) (.eq31 a ha c hca hca1)
  | eq32 a b hb hlt => exact hzx (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl <;> trivial) (by intro g hg; simp [mkNegX] at hg; rcases hg with rfl | rfl <;> trivial) (.eq32 a b hb hlt)
  | eq33 a b hab => exact hzx (by intro g hg; simp at hg; subst hg; trivial) (by intro g hg; simp at hg; subst hg; trivial) (.eq33 a b hab)
  | eq34 a b c d hab hcd => exact hzx (by intro g hg; simp at hg; subst hg; trivial) (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial) (.eq34 a b c d hab hcd)
  | eq35 a b c d hab hac had hbc hbd hcd _ _ =>
    exact αZ_HH_eq_sigma a b c d hab hac had hbc hbd hcd
  | eq36 a b c d hab hcd hgb1 =>
    cases h1 : findGrayBox1 n a b c d with
    | none => simp [h1] at hgb1
    | some p =>
      obtain ⟨hj1, hj2, _, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, _⟩ := findGrayBox1_spec h1
      have hac : a ≠ c := fun h => by rw [h] at ha2; rw [ha2] at hc2; cases hc2
      have had : a ≠ d := fun h => by rw [h] at ha1; rw [ha1] at hd1; cases hd1
      have hbc : b ≠ c := fun h => by rw [h] at hb1; rw [hb1] at hc1; cases hc1
      have hbd : b ≠ d := fun h => by rw [h] at hb2; rw [hb2] at hd2; cases hd2
      have hdist : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := ⟨hac, had, hbc, hbd⟩
      simpa [canonM, canonFig8Macros, canonW1, hdist] using αZ_HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd
  | eq37 a b c d hab hcd hgb2 =>
    cases h2 : findGrayBox2 n a b c d with
    | none => simp [h2] at hgb2
    | some p =>
      obtain ⟨hj1, hj2, _, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, _⟩ := findGrayBox2_spec h2
      have hac : a ≠ c := fun h => by rw [h] at ha1; rw [ha1] at hc1; cases hc1
      have had : a ≠ d := fun h => by rw [h] at ha1; rw [ha1] at hd1; cases hd1
      have hbc : b ≠ c := fun h => by rw [h] at hb1; rw [hb1] at hc1; cases hc1
      have hbd : b ≠ d := fun h => by rw [h] at hb1; rw [hb1] at hd1; cases hd1
      have hdist : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := ⟨hac, had, hbc, hbd⟩
      simpa [canonM, canonFig8Macros, canonW2, canonW1, hdist] using αZ_HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd
  | eq38 a ha4 ha =>
    obtain ⟨e, he⟩ := exists_idx_outside_6 hn [f0 hn, f1 hn, f2 hn, f3 hn, ⟨a, by omega⟩, ⟨a + 1, ha⟩] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
    apply hshared _ _ (.eq38 a ha4 ha) e he.1
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp [mkNegX, genSupp, he.2.2.2.2.1, he.2.2.2.2.2]
      · simp [genH0132, liftGenP, genSupp, f0, f1, f2, f3] at *
        exact ⟨he.1, he.2.1, he.2.2.2.1, he.2.2.1⟩
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp [genH0132, liftGenP, genSupp, f0, f1, f2, f3] at *
        exact ⟨he.1, he.2.1, he.2.2.2.1, he.2.2.1⟩
      · simp [mkNegX, genSupp, he.2.2.2.2.1, he.2.2.2.2.2]
  | eq39 =>
    apply hshared _ _ .eq39 (f5 hn) (f_ne_f (by simp [f5_val, f0_val])) <;>
    · intro g hg; simp [eq39Lhs8, eq39Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl <;> simp [genSupp, Fin.ext_iff, f5_val]
  | eq40 =>
    apply hshared _ _ .eq40 (f5 hn) (f_ne_f (by simp [f5_val, f0_val])) <;>
    · intro g hg; simp [eq40Lhs8, eq40Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl | rfl <;> simp [genSupp, Fin.ext_iff, f5_val]
  | eq41 =>
    apply hshared _ _ .eq41 (f5 hn) (f_ne_f (by simp [f5_val, f0_val]))
    · intro g hg; simp [eq41Lhs8, liftGenP, Fin.castLE] at hg; subst hg; simp [genSupp, Fin.ext_iff, f5_val]
    · intro g hg; cases hg
  | eq42 a b c d e f hab hcd hef hndist hef_eq =>
    have hcov := (twoSmallestOutside_covers_01 hn a b c d e f hef_eq).1
    have hdup : a = c ∨ a = d ∨ b = c ∨ b = d := by
      by_cases h1 : a = c; · exact Or.inl h1
      by_cases h2 : a = d; · exact Or.inr (Or.inl h2)
      by_cases h3 : b = c; · exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : b = d; · exact Or.inr (Or.inr (Or.inr h4))
      exact absurd ⟨h1, h2, h3, h4⟩ hndist
    have hxs : ∃ xs : List (Fin (2 ^ n)), xs.length ≤ 5 ∧
        a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ e ∈ xs ∧ f ∈ xs ∧ f0 hn ∈ xs := by
      rcases hdup with rfl | rfl | rfl | rfl
      · refine ⟨[a, b, d, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
        simp at hcov ⊢; rcases hcov with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
      · refine ⟨[a, b, c, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
        simp at hcov ⊢; rcases hcov with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
      · refine ⟨[a, b, d, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
        simp at hcov ⊢; rcases hcov with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
      · refine ⟨[a, b, c, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
        simp at hcov ⊢; rcases hcov with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
    obtain ⟨xs, hlen, hax, hbx, hcx, hdx, hex, hfx, h0x⟩ := hxs
    obtain ⟨r, hr⟩ := exists_idx_outside_6 hn xs (by omega)
    have hr0 : r ≠ f0 hn := fun h => hr (h ▸ h0x)
    have hra : r ≠ a := fun h => hr (h ▸ hax)
    have hrb : r ≠ b := fun h => hr (h ▸ hbx)
    have hrc : r ≠ c := fun h => hr (h ▸ hcx)
    have hrd : r ≠ d := fun h => hr (h ▸ hdx)
    have hre : r ≠ e := fun h => hr (h ▸ hex)
    have hrf : r ≠ f := fun h => hr (h ▸ hfx)
    apply hshared _ _ (.eq42 a b c d e f hab hcd hef hndist hef_eq) r hr0
    · intro g hg; simp at hg; rcases hg with rfl | rfl <;> simp [genSupp, hra, hrb, hrc, hrd, hre, hrf]
    · intro g hg; simp at hg; subst hg; simp [genSupp, hra, hrb, hrc, hrd]
  | eq43 =>
    apply hshared _ _ .eq43 (f6 hn) (f_ne_f (by simp [f6_val, f0_val])) <;>
    · intro g hg; simp [eq43Lhs8, eq43Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl | rfl <;> simp [genSupp, Fin.ext_iff, f6_val]
  | eq44 =>
    apply hshared _ _ .eq44 (f5 hn) (f_ne_f (by simp [f5_val, f0_val])) <;>
    · intro g hg; simp [eq44Lhs8, eq44Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl <;> simp [genSupp, Fin.ext_iff, f5_val]
  | eq45 =>
    apply hshared _ _ .eq45 (f4 hn) (f_ne_f (by simp [f4_val, f0_val])) <;>
    · intro g hg; simp [eq45Lhs8, eq45Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [genSupp, Fin.ext_iff, f4_val]
  | eq46 => exact αZ_eq46

/-- **Group Homomorphism `αZ : Q hn →* Q hn`** (conjugation by `(-1)_[0]`). -/
noncomputable def αZ (hn : 3 ≤ n) : Q hn →* Q hn where
  toFun := Quotient.lift (αZ_word hn) (fun _ _ h => αZ_eqv h)
  map_one' := rfl
  map_mul' x y := Quotient.inductionOn₂ x y (fun u v => αZ_word_append u v)

lemma αZ_qWord (w : WordP (2 ^ n)) : αZ hn (qWord hn w) = αZ_word hn w := rfl
lemma αZ_qGen (g : GenP (2 ^ n)) : αZ hn (qGen hn g) = αZ_gen hn g := by
  change αZ_gen hn g * 1 = αZ_gen hn g; exact mul_one _

lemma αZ_qNN (a b : Fin (2 ^ n)) : αZ hn (qNN hn a b) = qNN hn a b := by
  change αZ_word hn [.negNeg a b] = qWord hn [.negNeg a b]
  obtain ⟨e, he⟩ := exists_idx_outside_6 hn [f0 hn, a, b] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
  rw [αZ_word_cons, αZ_word_nil, mul_one,
      αZ_gen_eq (.negNeg a b) e he.1 (by simp [genSupp, he.2.1, he.2.2])]
  change qWord hn [.negNeg (f0 hn) e, .negNeg a b, .negNeg (f0 hn) e] = qWord hn [.negNeg a b]
  apply qWord_sound
  apply zx_complete (by intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> trivial)
    (by intro g hg; simp at hg; subst hg; trivial)
  apply Matrix.ext; intro i j
  simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
    matNeg_mul_apply, toMat_neg_apply]
  split_ifs <;> simp

/-- `αZ` is an involution (`αZ (αZ q) = q`)! -/
theorem αZ_invol (q : Q hn) : αZ hn (αZ hn q) = q := by
  refine Quotient.inductionOn q (fun w => ?_)
  change αZ hn (αZ hn (qWord hn w)) = qWord hn w
  induction w with
  | nil => simp [qWord_nil]
  | cons g ws ih =>
    rw [qWord_cons, map_mul, map_mul, ih]
    congr 1
    obtain ⟨e, he⟩ := exists_idx_outside_6 hn (f0 hn :: genSupp g) (by
      have := genSupp_length_le_4 g; simp; omega)
    simp only [List.mem_cons, not_or] at he
    rw [αZ_qGen, αZ_gen_eq g e he.1 he.2, map_mul, map_mul, αZ_qNN, αZ_qGen,
        αZ_gen_eq g e he.1 he.2]
    calc qNN hn (f0 hn) e * (qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e) * qNN hn (f0 hn) e
        = (qNN hn (f0 hn) e * qNN hn (f0 hn) e) * qGen hn g *
          (qNN hn (f0 hn) e * qNN hn (f0 hn) e) := by group
      _ = qGen hn g := by rw [qNN_sq, one_mul, mul_one]

end AutZ

/-! ### Section 3: Involutive Automorphism `αH : Q hn →* Q hn` and Crossed-Product Laws -/

section AutH

variable {n : ℕ} {hn : 3 ≤ n}

lemma f01_ne (hn : 3 ≤ n) : f0 hn ≠ f1 hn := f_ne_f (by simp [f0_val, f1_val])

lemma αH_gen_aux_ex (hn : 3 ≤ n) (g : GenP (2 ^ n)) :
    ∃ p : Fin (2 ^ n) × Fin (2 ^ n),
      p.1 ≠ p.2 ∧ p.1 ∉ f0 hn :: f1 hn :: genSupp g ∧ p.2 ∉ f0 hn :: f1 hn :: genSupp g := by
  obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn (f0 hn :: f1 hn :: genSupp g) (by
    have := genSupp_length_le_4 g; simp; omega)
  exact ⟨(e, f), hef, he, hf⟩

/-- Action of `αH` (conjugation by `H_[0,1]`) on a single generator `g : GenP (2 ^ n)`. -/
noncomputable def αH_gen (hn : 3 ≤ n) (g : GenP (2 ^ n)) : Q hn :=
  let p := Classical.choose (αH_gen_aux_ex hn g)
  let hef : p.1 ≠ p.2 := (Classical.choose_spec (αH_gen_aux_ex hn g)).1
  qHH hn (f0 hn) (f1 hn) p.1 p.2 (f01_ne hn) hef * qGen hn g *
    qHH hn (f0 hn) (f1 hn) p.1 p.2 (f01_ne hn) hef

/-- **Auxiliary-Pair Independence of `αH_gen`**: ANY distinct `(e, f)` outside `f0 :: f1 :: genSupp g`
computes `αH_gen g` (even when `{e, f}` overlaps the internally chosen pair)! -/
lemma αH_gen_eq (g : GenP (2 ^ n)) (e f : Fin (2 ^ n)) (hef : e ≠ f)
    (he0 : e ≠ f0 hn) (he1 : e ≠ f1 hn) (hf0 : f ≠ f0 hn) (hf1 : f ≠ f1 hn)
    (heg : e ∉ genSupp g) (hfg : f ∉ genSupp g) :
    αH_gen hn g = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qGen hn g *
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by
  unfold αH_gen
  set p := Classical.choose (αH_gen_aux_ex hn g)
  have hspec : p.1 ≠ p.2 ∧ p.1 ∉ f0 hn :: f1 hn :: genSupp g ∧ p.2 ∉ f0 hn :: f1 hn :: genSupp g :=
    Classical.choose_spec (αH_gen_aux_ex hn g)
  have he0f0 : p.1 ≠ p.2 := hspec.1
  have he0_not := hspec.2.1
  have hf0_not := hspec.2.2
  simp only [List.mem_cons, not_or] at he0_not hf0_not
  have hL : qHH hn (f0 hn) (f1 hn) p.1 p.2 (f01_ne hn) he0f0 =
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qHH hn e f p.1 p.2 hef he0f0 :=
    (qHH_mul_cancel (f0 hn) (f1 hn) p.1 p.2 e f (f01_ne hn) he0f0 hef).symm
  have hR : qHH hn (f0 hn) (f1 hn) p.1 p.2 (f01_ne hn) he0f0 =
      qHH hn p.1 p.2 e f he0f0 hef * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by
    rw [qHH_symm_distinct (f0 hn) (f1 hn) p.1 p.2 (f01_ne hn) (Ne.symm he0_not.1) (Ne.symm hf0_not.1)
          (Ne.symm he0_not.2.1) (Ne.symm hf0_not.2.1) he0f0,
        qHH_symm_distinct (f0 hn) (f1 hn) e f (f01_ne hn) he0.symm hf0.symm he1.symm hf1.symm hef]
    exact (qHH_mul_cancel p.1 p.2 (f0 hn) (f1 hn) e f he0f0 (f01_ne hn) hef).symm
  have hcomm : qHH hn e f p.1 p.2 hef he0f0 * qGen hn g =
      qGen hn g * qHH hn e f p.1 p.2 hef he0f0 :=
    qHH_comm_gen_disjoint e f p.1 p.2 hef he0f0 g heg hfg he0_not.2.2 hf0_not.2.2
  have hinv : qHH hn e f p.1 p.2 hef he0f0 * qHH hn p.1 p.2 e f he0f0 hef = 1 :=
    qWord_sound (HH_inv_all (hn := hn) e f p.1 p.2 hef he0f0)
  calc qHH hn (f0 hn) (f1 hn) p.1 p.2 (f01_ne hn) he0f0 * qGen hn g *
        qHH hn (f0 hn) (f1 hn) p.1 p.2 (f01_ne hn) he0f0
      = (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qHH hn e f p.1 p.2 hef he0f0) * qGen hn g *
        (qHH hn p.1 p.2 e f he0f0 hef * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef) := by
        rw [← hL, ← hR]
    _ = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * (qHH hn e f p.1 p.2 hef he0f0 * qGen hn g) *
        qHH hn p.1 p.2 e f he0f0 hef * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by group
    _ = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * (qGen hn g * qHH hn e f p.1 p.2 hef he0f0) *
        qHH hn p.1 p.2 e f he0f0 hef * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by rw [hcomm]
    _ = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qGen hn g *
        (qHH hn e f p.1 p.2 hef he0f0 * qHH hn p.1 p.2 e f he0f0 hef) *
        qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by group
    _ = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qGen hn g *
        qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by rw [hinv, mul_one]

/-- Extend `αH_gen` homomorphically to words `WordP (2 ^ n) → Q hn`. -/
noncomputable def αH_word (hn : 3 ≤ n) : WordP (2 ^ n) → Q hn
  | [] => 1
  | g :: ws => αH_gen hn g * αH_word hn ws

lemma αH_word_nil : αH_word hn [] = 1 := rfl
lemma αH_word_cons (g : GenP (2 ^ n)) (w : WordP (2 ^ n)) :
    αH_word hn (g :: w) = αH_gen hn g * αH_word hn w := rfl

lemma αH_word_append (u v : WordP (2 ^ n)) :
    αH_word hn (u ++ v) = αH_word hn u * αH_word hn v := by
  induction u with
  | nil => simp [αH_word]
  | cons g us ih => simp [αH_word, ih, mul_assoc]

/-- Shared-auxiliary lemma for `αH_word`: if `(e, f)` avoids `f0, f1` and every generator in `w`,
then `αH_word w = qHH f0 f1 e f * qWord w * qHH f0 f1 e f`! -/
lemma αH_word_eq_conj (w : WordP (2 ^ n)) (e f : Fin (2 ^ n)) (hef : e ≠ f)
    (he0 : e ≠ f0 hn) (he1 : e ≠ f1 hn) (hf0 : f ≠ f0 hn) (hf1 : f ≠ f1 hn)
    (hw : ∀ g ∈ w, e ∉ genSupp g ∧ f ∉ genSupp g) :
    αH_word hn w = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qWord hn w *
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by
  have hsq : qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef *
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef = 1 :=
    qHH_sq_distinct (f0 hn) (f1 hn) e f (f01_ne hn) he0.symm hf0.symm he1.symm hf1.symm hef
  induction w with
  | nil => rw [αH_word_nil, qWord_nil, mul_one, hsq]
  | cons g ws ih =>
    have hg := hw g (by simp)
    rw [αH_word_cons, qWord_cons,
        αH_gen_eq g e f hef he0 he1 hf0 hf1 hg.1 hg.2,
        ih (fun x hx => hw x (by simp [hx]))]
    calc (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qGen hn g *
          qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef) *
          (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qWord hn ws *
          qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef)
        = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qGen hn g *
          (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef) *
          qWord hn ws * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by group
      _ = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * (qGen hn g * qWord hn ws) *
          qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by rw [hsq, mul_one]; group

/-- Predicate: word consists solely of `.XX` generators (e.g. `pairTransps`, `canonSigma`, `canonSigma'`). -/
def isXXOnly {N : ℕ} (w : WordP N) : Prop :=
  ∀ g ∈ w, ∃ a b c d hab hcd, g = .XX a b c d hab hcd

lemma isXXOnly_hasNoHH {N : ℕ} {w : WordP N} (hw : isXXOnly w) : hasNoHH w := by
  intro g hg
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hw g hg
  trivial

lemma pairTransps_isXXOnly {N : ℕ} : ∀ l : List (Transp N), isXXOnly (pairTransps l)
  | [] => fun _ h => by cases h
  | [_] => fun _ h => by simp [pairTransps] at h
  | t1 :: t2 :: rest => by
    intro g hg
    simp only [pairTransps, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · exact ⟨t1.1.1, t1.1.2, t2.1.1, t2.1.2, t1.2, t2.2, rfl⟩
    · exact pairTransps_isXXOnly rest g hmem

lemma permMat_inj {N : ℕ} {π1 π2 : Equiv.Perm (Fin N)} (h : permMat π1 = permMat π2) :
    π1 = π2 := by
  refine Equiv.ext fun i => ?_
  have h1 := congrFun (congrFun h (π1 i)) i
  simp only [permMat, Matrix.of_apply, ↓reduceIte] at h1
  by_contra hne
  simp [hne] at h1

lemma evalWordP_XX_eq_permMat (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
    evalWordP [.XX a b c d hab hcd] = permMat (Equiv.swap a b * Equiv.swap c d) := by
  rw [permMat_mul, ← matX_eq_permMat a b hab, ← matX_eq_permMat c d hcd]
  simp [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, GenG.evalWord]

/-- **Universal `αH_gen` formula on a single `.XX` gate** (ZERO disjointness on `(r, s)`!):
`αH_gen (.XX a b c d) = qHH f0 f1 (τ r) (τ s) * qXX a b c d * qHH r s f0 f1`
where `τ = swap a b * swap c d`! -/
lemma αH_XX_single (a b c d r s : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) (hrs : r ≠ s) :
    let τ : Equiv.Perm (Fin (2 ^ n)) := Equiv.swap a b * Equiv.swap c d
    αH_gen hn (.XX a b c d hab hcd) =
      qHH hn (f0 hn) (f1 hn) (τ r) (τ s) (f01_ne hn) (fun h => hrs (τ.injective h)) *
      qXX hn a b c d hab hcd *
      qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn) := by
  intro τ
  obtain ⟨u1, v1, huv, hu1, hv1⟩ := exists_pair_outside_6 hn [f0 hn, f1 hn, a, b, c, d] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu1 hv1
  have hτ_u1 : τ u1 = u1 := by
    simp only [τ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hu1.2.2.2.2.1 hu1.2.2.2.2.2,
      Equiv.swap_apply_of_ne_of_ne hu1.2.2.1 hu1.2.2.2.1]
  have hτ_v1 : τ v1 = v1 := by
    simp only [τ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hv1.2.2.2.2.1 hv1.2.2.2.2.2,
      Equiv.swap_apply_of_ne_of_ne hv1.2.2.1 hv1.2.2.2.1]
  have hα := αH_gen_eq (hn := hn) (.XX a b c d hab hcd) u1 v1 huv hu1.1 hu1.2.1 hv1.1 hv1.2.1
    (by simp [genSupp, hu1.2.2.1, hu1.2.2.2.1, hu1.2.2.2.2.1, hu1.2.2.2.2.2])
    (by simp [genSupp, hv1.2.2.1, hv1.2.2.2.1, hv1.2.2.2.2.1, hv1.2.2.2.2.2])
  have hsplitL : qHH hn (f0 hn) (f1 hn) u1 v1 (f01_ne hn) huv =
      qHH hn (f0 hn) (f1 hn) (τ r) (τ s) (f01_ne hn) (fun h => hrs (τ.injective h)) *
      qHH hn (τ r) (τ s) u1 v1 (fun h => hrs (τ.injective h)) huv :=
    (qHH_mul_cancel (f0 hn) (f1 hn) u1 v1 (τ r) (τ s) (f01_ne hn) huv (fun h => hrs (τ.injective h))).symm
  have hconj : qXX hn a b c d hab hcd * qHH hn r s u1 v1 hrs huv * (qXX hn a b c d hab hcd)⁻¹ =
      qHH hn (τ r) (τ s) u1 v1 (fun h => hrs (τ.injective h)) huv := by
    have h := qHH_conj_perm (hn := hn) (u := [.XX a b c d hab hcd])
      (by intro g hg; simp at hg; subst hg; trivial)
      (evalWordP_XX_eq_permMat a b c d hab hcd) r s u1 v1 hrs huv
    change qXX hn a b c d hab hcd * qHH hn r s u1 v1 hrs huv * (qXX hn a b c d hab hcd)⁻¹ =
      qHH hn (τ r) (τ s) (τ u1) (τ v1) (fun h => hrs (τ.injective h)) (fun h => huv (τ.injective h)) at h
    simpa only [hτ_u1, hτ_v1] using h
  have hpush : qHH hn (τ r) (τ s) u1 v1 (fun h => hrs (τ.injective h)) huv * qXX hn a b c d hab hcd =
      qXX hn a b c d hab hcd * qHH hn r s u1 v1 hrs huv := by
    rw [← hconj, mul_assoc, inv_mul_cancel, mul_one]
  have hsymR : qHH hn (f0 hn) (f1 hn) u1 v1 (f01_ne hn) huv =
      qHH hn u1 v1 (f0 hn) (f1 hn) huv (f01_ne hn) :=
    qHH_symm_distinct (f0 hn) (f1 hn) u1 v1 (f01_ne hn)
      (Ne.symm hu1.1) (Ne.symm hv1.1) (Ne.symm hu1.2.1) (Ne.symm hv1.2.1) huv
  have hτ_rs : τ r ≠ τ s := fun h => hrs (τ.injective h)
  rw [hα]
  change qHH hn (f0 hn) (f1 hn) u1 v1 (f01_ne hn) huv * qXX hn a b c d hab hcd *
    qHH hn (f0 hn) (f1 hn) u1 v1 (f01_ne hn) huv = _
  calc qHH hn (f0 hn) (f1 hn) u1 v1 (f01_ne hn) huv * qXX hn a b c d hab hcd *
        qHH hn (f0 hn) (f1 hn) u1 v1 (f01_ne hn) huv
      = (qHH hn (f0 hn) (f1 hn) (τ r) (τ s) (f01_ne hn) hτ_rs * qHH hn (τ r) (τ s) u1 v1 hτ_rs huv) *
        qXX hn a b c d hab hcd * qHH hn u1 v1 (f0 hn) (f1 hn) huv (f01_ne hn) := by
        rw [← hsplitL, ← hsymR]
    _ = qHH hn (f0 hn) (f1 hn) (τ r) (τ s) (f01_ne hn) hτ_rs *
        (qHH hn (τ r) (τ s) u1 v1 hτ_rs huv * qXX hn a b c d hab hcd) *
        qHH hn u1 v1 (f0 hn) (f1 hn) huv (f01_ne hn) := by group
    _ = qHH hn (f0 hn) (f1 hn) (τ r) (τ s) (f01_ne hn) hτ_rs * qXX hn a b c d hab hcd *
        (qHH hn r s u1 v1 hrs huv * qHH hn u1 v1 (f0 hn) (f1 hn) huv (f01_ne hn)) := by
        rw [hpush]; group
    _ = qHH hn (f0 hn) (f1 hn) (τ r) (τ s) (f01_ne hn) hτ_rs * qXX hn a b c d hab hcd *
        qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn) := by rw [qHH_mul_cancel]

/-- **Universal `αH_word` formula for ANY `.XX`-only permutation word** (ZERO disjointness on `(r, s)`!):
If `hu : isXXOnly u` and `evalWordP u = permMat π`, then
`αH_word u = qHH f0 f1 (π r) (π s) * qWord u * qHH r s f0 f1`! -/
theorem αH_XX_word {u : WordP (2 ^ n)} (hu : isXXOnly u) {π : Equiv.Perm (Fin (2 ^ n))}
    (hπ : evalWordP u = permMat π) (r s : Fin (2 ^ n)) (hrs : r ≠ s) :
    αH_word hn u =
      qHH hn (f0 hn) (f1 hn) (π r) (π s) (f01_ne hn) (fun h => hrs (π.injective h)) *
      qWord hn u *
      qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn) := by
  induction u generalizing π with
  | nil =>
    have hπ1 : π = 1 := permMat_inj (by
      rw [← hπ, permMat_one]; simp [evalWordP, GenP.evalWord])
    subst hπ1
    simp only [αH_word_nil, qWord_nil, mul_one, Equiv.Perm.coe_one, id_eq]
    exact (qWord_sound (HH_inv_all (hn := hn) (f0 hn) (f1 hn) r s (f01_ne hn) hrs)).symm
  | cons g us ih =>
    obtain ⟨a, b, c, d, hab, hcd, rfl⟩ := hu g (by simp)
    set τ : Equiv.Perm (Fin (2 ^ n)) := Equiv.swap a b * Equiv.swap c d
    set σ : Equiv.Perm (Fin (2 ^ n)) := τ⁻¹ * π
    have hcons_eval : evalWordP (.XX a b c d hab hcd :: us) = permMat τ * evalWordP us := by
      rw [← List.singleton_append, evalWordP_append, evalWordP_XX_eq_permMat]
    have hus_eval : evalWordP us = permMat σ := by
      have h1 : permMat τ * evalWordP us = permMat π := hcons_eval.symm.trans hπ
      have hL : permMat τ⁻¹ * permMat τ = 1 := by rw [← permMat_mul]; simp [permMat_one]
      calc evalWordP us = (permMat τ⁻¹ * permMat τ) * evalWordP us := by rw [hL, Matrix.one_mul]
        _ = permMat τ⁻¹ * (permMat τ * evalWordP us) := by rw [Matrix.mul_assoc]
        _ = permMat τ⁻¹ * permMat π := by rw [h1]
        _ = permMat σ := by rw [← permMat_mul]
    have hτσ_r : τ (σ r) = π r := by simp [σ]
    have hτσ_s : τ (σ s) = π s := by simp [σ]
    have hσ_rs : σ r ≠ σ s := fun h => hrs (σ.injective h)
    have hhead := αH_XX_single (hn := hn) a b c d (σ r) (σ s) hab hcd hσ_rs
    have htail := ih (fun x hx => hu x (by simp [hx])) hus_eval
    have hcancel : qHH hn (σ r) (σ s) (f0 hn) (f1 hn) hσ_rs (f01_ne hn) *
        qHH hn (f0 hn) (f1 hn) (σ r) (σ s) (f01_ne hn) hσ_rs = 1 :=
      qWord_sound (HH_inv_all (hn := hn) (σ r) (σ s) (f0 hn) (f1 hn) hσ_rs (f01_ne hn))
    rw [αH_word_cons, qWord_cons, hhead, htail]
    have hπ_rs : π r ≠ π s := fun h => hrs (π.injective h)
    have hq_eq : qHH hn (f0 hn) (f1 hn) (τ (σ r)) (τ (σ s)) (f01_ne hn)
        (fun h => hσ_rs (τ.injective h)) =
        qHH hn (f0 hn) (f1 hn) (π r) (π s) (f01_ne hn) hπ_rs := by
      simp only [hτσ_r, hτσ_s]
    rw [hq_eq]
    change (qHH hn (f0 hn) (f1 hn) (π r) (π s) (f01_ne hn) hπ_rs * qGen hn (.XX a b c d hab hcd) *
        qHH hn (σ r) (σ s) (f0 hn) (f1 hn) hσ_rs (f01_ne hn)) *
      (qHH hn (f0 hn) (f1 hn) (σ r) (σ s) (f01_ne hn) hσ_rs * qWord hn us *
        qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn)) = _
    calc (qHH hn (f0 hn) (f1 hn) (π r) (π s) (f01_ne hn) hπ_rs * qGen hn (.XX a b c d hab hcd) *
          qHH hn (σ r) (σ s) (f0 hn) (f1 hn) hσ_rs (f01_ne hn)) *
        (qHH hn (f0 hn) (f1 hn) (σ r) (σ s) (f01_ne hn) hσ_rs * qWord hn us *
          qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn))
        = qHH hn (f0 hn) (f1 hn) (π r) (π s) (f01_ne hn) hπ_rs * qGen hn (.XX a b c d hab hcd) *
          (qHH hn (σ r) (σ s) (f0 hn) (f1 hn) hσ_rs (f01_ne hn) *
           qHH hn (f0 hn) (f1 hn) (σ r) (σ s) (f01_ne hn) hσ_rs) *
          qWord hn us * qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn) := by group
      _ = qHH hn (f0 hn) (f1 hn) (π r) (π s) (f01_ne hn) hπ_rs *
          (qGen hn (.XX a b c d hab hcd) * qWord hn us) *
          qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn) := by rw [hcancel, mul_one]; group

/-- Abstract helper: `αH_word` preserves any `.XX`-only permutation conjugation of `genH0132`! -/
lemma αH_HH_eq_perm_aux (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d)
    (σ σ' : WordP (2 ^ n)) (π : Equiv.Perm (Fin (2 ^ n)))
    (hσ_XX : isXXOnly σ) (hσ'_XX : isXXOnly σ')
    (hσ_mat : evalWordP σ = permMat π) (hσ'_mat : evalWordP σ' = permMat π⁻¹)
    (hπ0 : π (f0 hn) = a) (hπ1 : π (f1 hn) = b) (hπ3 : π (f3 hn) = c) (hπ2 : π (f2 hn) = d)
    (hHH_eqv : EqvFig8 hn (canonM n hn) [.HH a b c d hab hcd] (σ ++ [genH0132 hn] ++ σ')) :
    αH_word hn [.HH a b c d hab hcd] = αH_word hn (σ ++ [genH0132 hn] ++ σ') := by
  obtain ⟨r, s, hrs, hr, hs⟩ := exists_pair_outside_6 hn
    [f0 hn, f1 hn, f2 hn, f3 hn, π⁻¹ (f0 hn), π⁻¹ (f1 hn)] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr hs
  set e := π r
  set f := π s
  have hef : e ≠ f := fun h => hrs (π.injective h)
  have he0 : e ≠ f0 hn := fun h => hr.2.2.2.2.1 (π.injective (by simp [e, h]))
  have he1 : e ≠ f1 hn := fun h => hr.2.2.2.2.2 (π.injective (by simp [e, h]))
  have hf0 : f ≠ f0 hn := fun h => hs.2.2.2.2.1 (π.injective (by simp [f, h]))
  have hf1 : f ≠ f1 hn := fun h => hs.2.2.2.2.2 (π.injective (by simp [f, h]))
  have he_a : e ≠ a := fun h => hr.1 (π.injective (by rw [hπ0]; exact h))
  have he_b : e ≠ b := fun h => hr.2.1 (π.injective (by rw [hπ1]; exact h))
  have he_c : e ≠ c := fun h => hr.2.2.2.1 (π.injective (by rw [hπ3]; exact h))
  have he_d : e ≠ d := fun h => hr.2.2.1 (π.injective (by rw [hπ2]; exact h))
  have hf_a : f ≠ a := fun h => hs.1 (π.injective (by rw [hπ0]; exact h))
  have hf_b : f ≠ b := fun h => hs.2.1 (π.injective (by rw [hπ1]; exact h))
  have hf_c : f ≠ c := fun h => hs.2.2.2.1 (π.injective (by rw [hπ3]; exact h))
  have hf_d : f ≠ d := fun h => hs.2.2.1 (π.injective (by rw [hπ2]; exact h))
  have hL : αH_word hn [.HH a b c d hab hcd] =
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qHH hn a b c d hab hcd *
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by
    rw [αH_word_cons, αH_word_nil, mul_one]
    exact αH_gen_eq (.HH a b c d hab hcd) e f hef he0 he1 hf0 hf1
      (by simp [genSupp, he_a, he_b, he_c, he_d]) (by simp [genSupp, hf_a, hf_b, hf_c, hf_d])
  have hM : αH_word hn [genH0132 hn] =
      qHH hn (f0 hn) (f1 hn) r s (f01_ne hn) hrs * qH0132 hn *
      qHH hn (f0 hn) (f1 hn) r s (f01_ne hn) hrs := by
    rw [αH_word_cons, αH_word_nil, mul_one]
    exact αH_gen_eq (genH0132 hn) r s hrs hr.1 hr.2.1 hs.1 hs.2.1
      (by simp [genH0132, liftGenP, genSupp]; exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.1⟩)
      (by simp [genH0132, liftGenP, genSupp]; exact ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.1⟩)
  have hσ : αH_word hn σ =
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qWord hn σ *
      qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn) :=
    αH_XX_word (hn := hn) hσ_XX hσ_mat r s hrs
  have hσ' : αH_word hn σ' =
      qHH hn (f0 hn) (f1 hn) r s (f01_ne hn) hrs * qWord hn σ' *
      qHH hn e f (f0 hn) (f1 hn) hef (f01_ne hn) := by
    have h := αH_XX_word (hn := hn) hσ'_XX hσ'_mat e f hef
    have h1 : π⁻¹ e = r := by simp [e]
    have h2 : π⁻¹ f = s := by simp [f]
    simpa only [h1, h2] using h
  have hHH_eq : qHH hn a b c d hab hcd = qWord hn σ * qH0132 hn * qWord hn σ' := by
    change qWord hn [.HH a b c d hab hcd] = qWord hn σ * qWord hn [genH0132 hn] * qWord hn σ'
    rw [← qWord_append, ← qWord_append]
    exact qWord_sound hHH_eqv
  have hinv_rs : qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn) *
      qHH hn (f0 hn) (f1 hn) r s (f01_ne hn) hrs = 1 :=
    qWord_sound (HH_inv_all (hn := hn) r s (f0 hn) (f1 hn) hrs (f01_ne hn))
  have hsq_rs : qHH hn (f0 hn) (f1 hn) r s (f01_ne hn) hrs *
      qHH hn (f0 hn) (f1 hn) r s (f01_ne hn) hrs = 1 :=
    qHH_sq_distinct (f0 hn) (f1 hn) r s (f01_ne hn)
      (Ne.symm hr.1) (Ne.symm hs.1) (Ne.symm hr.2.1) (Ne.symm hs.2.1) hrs
  have hsym_ef : qHH hn e f (f0 hn) (f1 hn) hef (f01_ne hn) =
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef :=
    (qHH_symm_distinct (f0 hn) (f1 hn) e f (f01_ne hn) he0.symm hf0.symm he1.symm hf1.symm hef).symm
  rw [αH_word_append, αH_word_append, hL, hσ, hM, hσ', hHH_eq, hsym_ef]
  calc qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef *
        (qWord hn σ * qH0132 hn * qWord hn σ') * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef
      = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qWord hn σ * 1 * qH0132 hn * 1 *
        qWord hn σ' * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by group
    _ = qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qWord hn σ *
        (qHH hn r s (f0 hn) (f1 hn) hrs (f01_ne hn) * qHH hn (f0 hn) (f1 hn) r s (f01_ne hn) hrs) *
        qH0132 hn *
        (qHH hn (f0 hn) (f1 hn) r s (f01_ne hn) hrs * qHH hn (f0 hn) (f1 hn) r s (f01_ne hn) hrs) *
        qWord hn σ' * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by rw [hinv_rs, hsq_rs]
    _ = _ := by group

lemma αH_HH_eq_sigma (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    αH_word hn [.HH a b c d hab hcd] =
      αH_word hn (canonSigma hn a b c d ++ [genH0132 hn] ++ canonSigma' hn a b c d) := by
  have hev := evenTransp4_length_even hn a b c d
  have hrev_ev : (evenTransp4 hn a b c d).reverse.length % 2 = 0 := by simpa using hev
  have h1 : evalWordP (canonSigma hn a b c d) = permMat (transpPerm (evenTransp4 hn a b c d)) :=
    evalWordP_pairTransps _ hev
  have h2 : evalWordP (canonSigma' hn a b c d) = permMat (transpPerm (evenTransp4 hn a b c d))⁻¹ := by
    rw [canonSigma', evalWordP_pairTransps _ hrev_ev, transpPerm_reverse]
  obtain ⟨hπ0, hπ1, hπ3, hπ2⟩ := evenTransp4_perm_0132 hn hab hac had hbc hbd hcd
  generalize transpPerm (evenTransp4 hn a b c d) = π at h1 h2 hπ0 hπ1 hπ3 hπ2
  exact αH_HH_eq_perm_aux a b c d hab hcd
    (canonSigma hn a b c d) (canonSigma' hn a b c d) π
    (pairTransps_isXXOnly _) (pairTransps_isXXOnly _) h1 h2 hπ0 hπ1 hπ3 hπ2
    (HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd)

/-- Helper: `αH_word` preserves Eq (46) — ALL 6 generators conjugate uniformly by `h0176 = qHH 0 1 7 6`! -/
lemma αH_eq46 :
    αH_word hn (eq46Lhs8.map (liftGenP (eight_le_two_pow hn))) =
    αH_word hn (eq46Rhs8.map (liftGenP (eight_le_two_pow hn))) := by
  have h01 : f0 hn ≠ f1 hn := f01_ne hn
  have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
  have h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
  have h04 : f0 hn ≠ f4 hn := f_ne_f (by simp [f0_val, f4_val])
  have h05 : f0 hn ≠ f5 hn := f_ne_f (by simp [f0_val, f5_val])
  have h06 : f0 hn ≠ f6 hn := f_ne_f (by simp [f0_val, f6_val])
  have h07 : f0 hn ≠ f7 hn := f_ne_f (by simp [f0_val, f7_val])
  have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
  have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
  have h14 : f1 hn ≠ f4 hn := f_ne_f (by simp [f1_val, f4_val])
  have h15 : f1 hn ≠ f5 hn := f_ne_f (by simp [f1_val, f5_val])
  have h16 : f1 hn ≠ f6 hn := f_ne_f (by simp [f1_val, f6_val])
  have h17 : f1 hn ≠ f7 hn := f_ne_f (by simp [f1_val, f7_val])
  have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
  have h24 : f2 hn ≠ f4 hn := f_ne_f (by simp [f2_val, f4_val])
  have h25 : f2 hn ≠ f5 hn := f_ne_f (by simp [f2_val, f5_val])
  have h26 : f2 hn ≠ f6 hn := f_ne_f (by simp [f2_val, f6_val])
  have h27 : f2 hn ≠ f7 hn := f_ne_f (by simp [f2_val, f7_val])
  have h34 : f3 hn ≠ f4 hn := f_ne_f (by simp [f3_val, f4_val])
  have h35 : f3 hn ≠ f5 hn := f_ne_f (by simp [f3_val, f5_val])
  have h36 : f3 hn ≠ f6 hn := f_ne_f (by simp [f3_val, f6_val])
  have h37 : f3 hn ≠ f7 hn := f_ne_f (by simp [f3_val, f7_val])
  have h45 : f4 hn ≠ f5 hn := f_ne_f (by simp [f4_val, f5_val])
  have h46 : f4 hn ≠ f6 hn := f_ne_f (by simp [f4_val, f6_val])
  have h47 : f4 hn ≠ f7 hn := f_ne_f (by simp [f4_val, f7_val])
  have h56 : f5 hn ≠ f6 hn := f_ne_f (by simp [f5_val, f6_val])
  have h57 : f5 hn ≠ f7 hn := f_ne_f (by simp [f5_val, f7_val])
  have h67 : f6 hn ≠ f7 hn := f_ne_f (by simp [f6_val, f7_val])
  set g1 := qHH hn (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm
  set g2 := qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12
  set g3 := qHH hn (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25
  set g4 := qHH hn (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45
  set g5 := qHH hn (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45
  set g6 := qNN hn (f2 hn) (f3 hn)
  have hg1_sq : g1 * g1 = 1 := qHH_sq_distinct (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h07 h06 h17 h16 h67.symm
  have h46_eq : g1 * g2 * g3 * g4 * g5 * g6 * g3 * g2 = g2 * g3 * g6 * g5 * g4 * g3 * g2 * g1 := by
    have e46 := qWord_sound (EqvFig8.eq46 (hn := hn) (M := canonM n hn))
    change qWord hn [.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm,
      .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
      .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
      .HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45,
      .HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45,
      .negNeg (f2 hn) (f3 hn),
      .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
      .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12] =
      qWord hn [.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
      .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
      .negNeg (f2 hn) (f3 hn),
      .HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45,
      .HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45,
      .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
      .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
      .HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm] at e46
    simp only [qWord_cons, qWord_nil, mul_one] at e46
    simpa only [g1, g2, g3, g4, g5, g6, qHH, qNN, mul_assoc] using e46
  have hα_g2 : αH_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12) = g1 * g2 * g1 :=
    αH_gen_eq _ (f7 hn) (f6 hn) h67.symm h07.symm h17.symm h06.symm h16.symm
      (by simp [genSupp, h07.symm, h37.symm, h17.symm, h27.symm])
      (by simp [genSupp, h06.symm, h36.symm, h16.symm, h26.symm])
  have hα_g3 : αH_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) = g1 * g3 * g1 :=
    αH_gen_eq _ (f7 hn) (f6 hn) h67.symm h07.symm h17.symm h06.symm h16.symm
      (by simp [genSupp, h37.symm, h47.symm, h27.symm, h57.symm])
      (by simp [genSupp, h36.symm, h46.symm, h26.symm, h56.symm])
  have hα_g4 : αH_gen hn (.HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45) = g1 * g4 * g1 :=
    αH_gen_eq _ (f7 hn) (f6 hn) h67.symm h07.symm h17.symm h06.symm h16.symm
      (by simp [genSupp, h37.symm, h27.symm, h47.symm, h57.symm])
      (by simp [genSupp, h36.symm, h26.symm, h46.symm, h56.symm])
  have hα_g6 : αH_gen hn (.negNeg (f2 hn) (f3 hn)) = g1 * g6 * g1 :=
    αH_gen_eq _ (f7 hn) (f6 hn) h67.symm h07.symm h17.symm h06.symm h16.symm
      (by simp [genSupp, h27.symm, h37.symm])
      (by simp [genSupp, h26.symm, h36.symm])
  have hα_g1 : αH_gen hn (.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm) = g1 * g1 * g1 := by
    rw [αH_gen_eq _ (f2 hn) (f3 hn) h23 h02.symm h12.symm h03.symm h13.symm
      (by simp [genSupp, h02.symm, h12.symm, h27, h26])
      (by simp [genSupp, h03.symm, h13.symm, h37, h36])]
    change qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 * g1 *
      qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 = g1 * g1 * g1
    rw [hg1_sq, one_mul]
    have hs1 := qHH_symm_distinct (hn := hn) (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h02 h03 h12 h13 h23
    have hs2 := qHH_symm_distinct (hn := hn) (f2 hn) (f3 hn) (f7 hn) (f6 hn) h23 h27 h26 h37 h36 h67.symm
    have hs3 := qHH_symm_distinct (hn := hn) (f7 hn) (f6 hn) (f0 hn) (f1 hn) h67.symm h07.symm h17.symm h06.symm h16.symm h01
    calc qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 * g1 *
          qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23
        = qHH hn (f2 hn) (f3 hn) (f0 hn) (f1 hn) h23 h01 *
          qHH hn (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm *
          qHH hn (f2 hn) (f3 hn) (f0 hn) (f1 hn) h23 h01 := by rw [← hs1]
      _ = qHH hn (f2 hn) (f3 hn) (f7 hn) (f6 hn) h23 h67.symm *
          qHH hn (f2 hn) (f3 hn) (f0 hn) (f1 hn) h23 h01 := by rw [qHH_mul_cancel]
      _ = qHH hn (f7 hn) (f6 hn) (f2 hn) (f3 hn) h67.symm h23 *
          qHH hn (f2 hn) (f3 hn) (f0 hn) (f1 hn) h23 h01 := by rw [hs2]
      _ = qHH hn (f7 hn) (f6 hn) (f0 hn) (f1 hn) h67.symm h01 := qHH_mul_cancel _ _ _ _ _ _ _ _ _
      _ = g1 := hs3
  have hα_g5 : αH_gen hn (.HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45) = g1 * g5 * g1 := by
    rw [αH_gen_eq _ (f2 hn) (f3 hn) h23 h02.symm h12.symm h03.symm h13.symm
      (by simp [genSupp, h27, h26, h24, h25]) (by simp [genSupp, h37, h36, h34, h35])]
    have hcomm : qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 * g5 =
        g5 * qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 :=
      qHH_comm_gen_disjoint (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23
        (.HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45)
        (by simp [genSupp, h07, h06, h04, h05]) (by simp [genSupp, h17, h16, h14, h15])
        (by simp [genSupp, h27, h26, h24, h25]) (by simp [genSupp, h37, h36, h34, h35])
    have hsq23 : qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 *
        qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 = 1 :=
      qHH_sq_distinct (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h02 h03 h12 h13 h23
    have hconj_g5 : g1 * g5 * g1 = g5 := by
      have hs1 := qHH_symm_distinct (hn := hn) (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h04 h05 h14 h15 h45
      have hs2 := qHH_symm_distinct (hn := hn) (f4 hn) (f5 hn) (f7 hn) (f6 hn) h45 h47 h46 h57 h56 h67.symm
      calc g1 * g5 * g1
          = (qHH hn (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm *
             qHH hn (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45) * g1 := rfl
        _ = qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 * g1 := by rw [qHH_mul_cancel]
        _ = qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01 *
            qHH hn (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm := by rw [hs1]
        _ = qHH hn (f4 hn) (f5 hn) (f7 hn) (f6 hn) h45 h67.symm := qHH_mul_cancel _ _ _ _ _ _ _ _ _
        _ = g5 := hs2
    change qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 * g5 *
      qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 = g1 * g5 * g1
    rw [hcomm, mul_assoc, hsq23, mul_one, hconj_g5]
  have hg1_cancel : ∀ x : Q hn, g1 * (g1 * x) = x := fun x => by rw [← mul_assoc, hg1_sq, one_mul]
  have hLHS : αH_word hn (eq46Lhs8.map (liftGenP (eight_le_two_pow hn))) =
      g1 * (g1 * g2 * g3 * g4 * g5 * g6 * g3 * g2) * g1 := by
    simp only [eq46Lhs8, List.map_cons, List.map_nil, liftGenP, Fin.castLE, αH_word_cons, αH_word_nil,
      mul_one]
    change αH_gen hn (.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm) *
      (αH_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12) *
      (αH_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) *
      (αH_gen hn (.HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45) *
      (αH_gen hn (.HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45) *
      (αH_gen hn (.negNeg (f2 hn) (f3 hn)) *
      (αH_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) *
      αH_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12))))))) = _
    rw [hα_g1, hα_g2, hα_g3, hα_g4, hα_g5, hα_g6]
    simp only [mul_assoc, hg1_cancel]
  have hRHS : αH_word hn (eq46Rhs8.map (liftGenP (eight_le_two_pow hn))) =
      g1 * (g2 * g3 * g6 * g5 * g4 * g3 * g2 * g1) * g1 := by
    simp only [eq46Rhs8, List.map_cons, List.map_nil, liftGenP, Fin.castLE, αH_word_cons, αH_word_nil,
      mul_one]
    change αH_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12) *
      (αH_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) *
      (αH_gen hn (.negNeg (f2 hn) (f3 hn)) *
      (αH_gen hn (.HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45) *
      (αH_gen hn (.HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45) *
      (αH_gen hn (.HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25) *
      (αH_gen hn (.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12) *
      αH_gen hn (.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm))))))) = _
    rw [hα_g1, hα_g2, hα_g3, hα_g4, hα_g5, hα_g6]
    simp only [mul_assoc, hg1_cancel]
  rw [hLHS, hRHS, h46_eq]

/-- `αH_word` respects ALL 27 axioms `(20)–(46)` of Figure 8! -/
theorem αH_eqv {u v : WordP (2 ^ n)} (h : EqvFig8 hn (canonM n hn) u v) :
    αH_word hn u = αH_word hn v := by
  have hshared : ∀ (w1 w2 : WordP (2 ^ n)), EqvFig8 hn (canonM n hn) w1 w2 →
      ∀ (e f : Fin (2 ^ n)) (hef : e ≠ f),
        e ≠ f0 hn → e ≠ f1 hn → f ≠ f0 hn → f ≠ f1 hn →
        (∀ g ∈ w1, e ∉ genSupp g ∧ f ∉ genSupp g) →
        (∀ g ∈ w2, e ∉ genSupp g ∧ f ∉ genSupp g) →
        αH_word hn w1 = αH_word hn w2 := by
    intro w1 w2 h12 e f hef he0 he1 hf0 hf1 hw1 hw2
    rw [αH_word_eq_conj w1 e f hef he0 he1 hf0 hf1 hw1,
        αH_word_eq_conj w2 e f hef he0 he1 hf0 hf1 hw2, qWord_sound h12]
  have hlist : ∀ (w1 w2 : WordP (2 ^ n)), EqvFig8 hn (canonM n hn) w1 w2 →
      ∀ (xs : List (Fin (2 ^ n))), xs.length ≤ 6 →
        f0 hn ∈ xs → f1 hn ∈ xs →
        (∀ g ∈ w1, ∀ z ∈ genSupp g, z ∈ xs) →
        (∀ g ∈ w2, ∀ z ∈ genSupp g, z ∈ xs) →
        αH_word hn w1 = αH_word hn w2 := by
    intro w1 w2 h12 xs hlen h0x h1x hw1 hw2
    obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn xs hlen
    exact hshared w1 w2 h12 e f hef
      (fun h => he (h ▸ h0x)) (fun h => he (h ▸ h1x))
      (fun h => hf (h ▸ h0x)) (fun h => hf (h ▸ h1x))
      (fun g hg => ⟨fun h => he (hw1 g hg e h), fun h => hf (hw1 g hg f h)⟩)
      (fun g hg => ⟨fun h => he (hw2 g hg e h), fun h => hf (hw2 g hg f h)⟩)
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => rw [αH_word_append, αH_word_append, ih1, ih2]
  | eq20 a =>
    apply hlist _ _ (.eq20 a) [f0 hn, f1 hn, a] (by simp) (by simp) (by simp)
    · intro g hg z hz; simp at hg; subst hg; simp [genSupp] at hz; simp [hz]
    · intro g hg; cases hg
  | eq21 a b =>
    apply hlist _ _ (.eq21 a b) [f0 hn, f1 hn, a, b] (by simp) (by simp) (by simp) <;>
    · intro g hg z hz; simp at hg; subst hg; simp [genSupp] at hz; rcases hz with rfl | rfl <;> simp
  | eq22 a b c =>
    apply hlist _ _ (.eq22 a b c) [f0 hn, f1 hn, a, b, c] (by simp) (by simp) (by simp)
    · intro g hg z hz; simp at hg; rcases hg with rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl <;> simp
    · intro g hg z hz; simp at hg; subst hg; simp [genSupp] at hz; rcases hz with rfl | rfl <;> simp
  | eq23 a ha =>
    apply hlist _ _ (.eq23 a ha) [f0 hn, f1 hn, ⟨a, by omega⟩, ⟨a + 1, ha⟩] (by simp) (by simp) (by simp) <;>
    · intro g hg z hz; simp [mkNegNeg, mkNegX] at hg; subst hg
      simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq24 a ha =>
    apply hlist _ _ (.eq24 a ha)
      [f0 hn, f1 hn, ⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨a + 2, ha⟩] (by simp) (by simp) (by simp) <;>
    · intro g hg z hz; simp [mkNegX] at hg
      rcases hg with rfl | rfl | rfl <;> (simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp)
  | eq25 a c hc hlt hodd =>
    apply hlist _ _ (.eq25 a c hc hlt hodd)
      [f0 hn, f1 hn, ⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨c, hc⟩] (by simp) (by simp) (by simp)
    · intro g hg z hz; simp [mkNegX] at hg; subst hg; simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · intro g hg z hz; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq26 a c hc hlt hodd =>
    apply hlist _ _ (.eq26 a c hc hlt hodd)
      [f0 hn, f1 hn, ⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨c, hc⟩] (by simp) (by simp) (by simp)
    · intro g hg z hz; simp [mkNegX] at hg; subst hg; simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · intro g hg z hz; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq27 a c hc hlt heven =>
    apply hlist _ _ (.eq27 a c hc hlt heven)
      [f0 hn, f1 hn, ⟨a, by omega⟩, ⟨c - 1, by omega⟩, ⟨c, hc⟩] (by simp) (by simp) (by simp)
    · intro g hg z hz; simp [mkNegX] at hg; subst hg; simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · intro g hg z hz; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq28 a c hc hlt heven =>
    apply hlist _ _ (.eq28 a c hc hlt heven)
      [f0 hn, f1 hn, ⟨a, by omega⟩, ⟨c - 1, by omega⟩, ⟨c, hc⟩] (by simp) (by simp) (by simp)
    · intro g hg z hz; simp [mkNegX] at hg; subst hg; simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · intro g hg z hz; simp [mkNegX] at hg; rcases hg with rfl | rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq29 a ha =>
    apply hlist _ _ (.eq29 a ha) [f0 hn, f1 hn, ⟨a, by omega⟩, ⟨a + 1, ha⟩] (by simp) (by simp) (by simp)
    · intro g hg z hz; simp [mkNegX] at hg; rcases hg with rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · intro g hg; cases hg
  | eq30 a b c hab hca hcb =>
    apply hlist _ _ (.eq30 a b c hab hca hcb) [f0 hn, f1 hn, a, b, c] (by simp) (by simp) (by simp)
    · intro g hg z hz; simp at hg; subst hg; simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · intro g hg z hz; simp at hg; rcases hg with rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq31 a ha c hca hca1 =>
    apply hlist _ _ (.eq31 a ha c hca hca1) [f0 hn, f1 hn, ⟨a, by omega⟩, ⟨a + 1, ha⟩, c] (by simp) (by simp) (by simp) <;>
    · intro g hg z hz; simp [mkNegX] at hg; rcases hg with rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq32 a b hb hlt =>
    apply hlist _ _ (.eq32 a b hb hlt)
      [f0 hn, f1 hn, ⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨b, by omega⟩, ⟨b + 1, hb⟩] (by simp) (by simp) (by simp) <;>
    · intro g hg z hz; simp [mkNegX] at hg; rcases hg with rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq33 a b hab =>
    apply hlist _ _ (.eq33 a b hab) [f0 hn, f1 hn, a, b] (by simp) (by simp) (by simp) <;>
    · intro g hg z hz; simp at hg; subst hg; simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq34 a b c d hab hcd =>
    apply hlist _ _ (.eq34 a b c d hab hcd) [f0 hn, f1 hn, a, b, c, d] (by simp) (by simp) (by simp)
    · intro g hg z hz; simp at hg; subst hg; simp [genSupp] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp
    · intro g hg z hz; simp at hg; rcases hg with rfl | rfl <;>
      · simp [genSupp] at hz; rcases hz with rfl | rfl | rfl <;> simp
  | eq35 a b c d hab hac had hbc hbd hcd _ _ =>
    exact αH_HH_eq_sigma a b c d hab hac had hbc hbd hcd
  | eq36 a b c d hab hcd hgb1 =>
    cases h1 : findGrayBox1 n a b c d with
    | none => simp [h1] at hgb1
    | some p =>
      obtain ⟨hj1, hj2, _, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, _⟩ := findGrayBox1_spec h1
      have hac : a ≠ c := fun h => by rw [h] at ha2; rw [ha2] at hc2; cases hc2
      have had : a ≠ d := fun h => by rw [h] at ha1; rw [ha1] at hd1; cases hd1
      have hbc : b ≠ c := fun h => by rw [h] at hb1; rw [hb1] at hc1; cases hc1
      have hbd : b ≠ d := fun h => by rw [h] at hb2; rw [hb2] at hd2; cases hd2
      have hdist : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := ⟨hac, had, hbc, hbd⟩
      simpa [canonM, canonFig8Macros, canonW1, hdist] using αH_HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd
  | eq37 a b c d hab hcd hgb2 =>
    cases h2 : findGrayBox2 n a b c d with
    | none => simp [h2] at hgb2
    | some p =>
      obtain ⟨hj1, hj2, _, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, _⟩ := findGrayBox2_spec h2
      have hac : a ≠ c := fun h => by rw [h] at ha1; rw [ha1] at hc1; cases hc1
      have had : a ≠ d := fun h => by rw [h] at ha1; rw [ha1] at hd1; cases hd1
      have hbc : b ≠ c := fun h => by rw [h] at hb1; rw [hb1] at hc1; cases hc1
      have hbd : b ≠ d := fun h => by rw [h] at hb1; rw [hb1] at hd1; cases hd1
      have hdist : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := ⟨hac, had, hbc, hbd⟩
      simpa [canonM, canonFig8Macros, canonW2, canonW1, hdist] using αH_HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd
  | eq38 a ha4 ha =>
    apply hlist _ _ (.eq38 a ha4 ha) [f0 hn, f1 hn, f2 hn, f3 hn, ⟨a, by omega⟩, ⟨a + 1, ha⟩]
      (by simp) (by simp) (by simp)
    · intro g hg z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp [mkNegX, genSupp] at hz; rcases hz with rfl | rfl <;> simp
      · simp [genH0132, liftGenP, genSupp] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp [Fin.ext_iff, f0_val, f1_val, f2_val, f3_val]
    · intro g hg z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp [genH0132, liftGenP, genSupp] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp [Fin.ext_iff, f0_val, f1_val, f2_val, f3_val]
      · simp [mkNegX, genSupp] at hz; rcases hz with rfl | rfl <;> simp
  | eq39 =>
    apply hshared _ _ .eq39 (f5 hn) (f6 hn) (f_ne_f (by simp [f5_val, f6_val]))
      (f_ne_f (by simp [f5_val, f0_val])) (f_ne_f (by simp [f5_val, f1_val]))
      (f_ne_f (by simp [f6_val, f0_val])) (f_ne_f (by simp [f6_val, f1_val])) <;>
    · intro g hg; simp [eq39Lhs8, eq39Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl <;> constructor <;> simp [genSupp, Fin.ext_iff, f5_val, f6_val]
  | eq40 =>
    apply hshared _ _ .eq40 (f5 hn) (f6 hn) (f_ne_f (by simp [f5_val, f6_val]))
      (f_ne_f (by simp [f5_val, f0_val])) (f_ne_f (by simp [f5_val, f1_val]))
      (f_ne_f (by simp [f6_val, f0_val])) (f_ne_f (by simp [f6_val, f1_val])) <;>
    · intro g hg; simp [eq40Lhs8, eq40Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl | rfl <;> constructor <;> simp [genSupp, Fin.ext_iff, f5_val, f6_val]
  | eq41 =>
    apply hshared _ _ .eq41 (f5 hn) (f6 hn) (f_ne_f (by simp [f5_val, f6_val]))
      (f_ne_f (by simp [f5_val, f0_val])) (f_ne_f (by simp [f5_val, f1_val]))
      (f_ne_f (by simp [f6_val, f0_val])) (f_ne_f (by simp [f6_val, f1_val]))
    · intro g hg; simp [eq41Lhs8, liftGenP, Fin.castLE] at hg; subst hg
      constructor <;> simp [genSupp, Fin.ext_iff, f5_val, f6_val]
    · intro g hg; cases hg
  | eq42 a b c d e f hab hcd hef hndist hef_eq =>
    have hcov := twoSmallestOutside_covers_01 hn a b c d e f hef_eq
    have hdup : a = c ∨ a = d ∨ b = c ∨ b = d := by
      by_cases h1 : a = c; · exact Or.inl h1
      by_cases h2 : a = d; · exact Or.inr (Or.inl h2)
      by_cases h3 : b = c; · exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : b = d; · exact Or.inr (Or.inr (Or.inr h4))
      exact absurd ⟨h1, h2, h3, h4⟩ hndist
    have hxs : ∃ xs : List (Fin (2 ^ n)), xs.length ≤ 5 ∧
        a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ e ∈ xs ∧ f ∈ xs ∧ f0 hn ∈ xs ∧ f1 hn ∈ xs := by
      rcases hcov with ⟨hcov0, hcov1⟩
      rcases hdup with rfl | rfl | rfl | rfl
      · refine ⟨[a, b, d, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
        · simp at hcov0 ⊢; rcases hcov0 with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
        · simp at hcov1 ⊢; rcases hcov1 with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
      · refine ⟨[a, b, c, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
        · simp at hcov0 ⊢; rcases hcov0 with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
        · simp at hcov1 ⊢; rcases hcov1 with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
      · refine ⟨[a, b, d, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
        · simp at hcov0 ⊢; rcases hcov0 with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
        · simp at hcov1 ⊢; rcases hcov1 with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
      · refine ⟨[a, b, c, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
        · simp at hcov0 ⊢; rcases hcov0 with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
        · simp at hcov1 ⊢; rcases hcov1 with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
    obtain ⟨xs, hlen, hax, hbx, hcx, hdx, hex, hfx, h0x, h1x⟩ := hxs
    apply hlist _ _ (.eq42 a b c d e f hab hcd hef hndist hef_eq) xs (by omega) h0x h1x
    · intro g hg z hz; simp at hg
      rcases hg with rfl | rfl <;> (simp [genSupp] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
    · intro g hg z hz; simp at hg; subst hg
      simp [genSupp] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  | eq43 =>
    apply hshared _ _ .eq43 (f6 hn) (f7 hn) (f_ne_f (by simp [f6_val, f7_val]))
      (f_ne_f (by simp [f6_val, f0_val])) (f_ne_f (by simp [f6_val, f1_val]))
      (f_ne_f (by simp [f7_val, f0_val])) (f_ne_f (by simp [f7_val, f1_val])) <;>
    · intro g hg; simp [eq43Lhs8, eq43Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl | rfl <;> constructor <;> simp [genSupp, Fin.ext_iff, f6_val, f7_val]
  | eq44 =>
    apply hshared _ _ .eq44 (f5 hn) (f6 hn) (f_ne_f (by simp [f5_val, f6_val]))
      (f_ne_f (by simp [f5_val, f0_val])) (f_ne_f (by simp [f5_val, f1_val]))
      (f_ne_f (by simp [f6_val, f0_val])) (f_ne_f (by simp [f6_val, f1_val])) <;>
    · intro g hg; simp [eq44Lhs8, eq44Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl <;> constructor <;> simp [genSupp, Fin.ext_iff, f5_val, f6_val]
  | eq45 =>
    apply hshared _ _ .eq45 (f4 hn) (f5 hn) (f_ne_f (by simp [f4_val, f5_val]))
      (f_ne_f (by simp [f4_val, f0_val])) (f_ne_f (by simp [f4_val, f1_val]))
      (f_ne_f (by simp [f5_val, f0_val])) (f_ne_f (by simp [f5_val, f1_val])) <;>
    · intro g hg; simp [eq45Lhs8, eq45Rhs8, liftGenP, Fin.castLE] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> constructor <;> simp [genSupp, Fin.ext_iff, f4_val, f5_val]
  | eq46 => exact αH_eq46

/-- **Group Homomorphism `αH : Q hn →* Q hn`** (conjugation by `H_[0,1]`). -/
noncomputable def αH (hn : 3 ≤ n) : Q hn →* Q hn where
  toFun := Quotient.lift (αH_word hn) (fun _ _ h => αH_eqv h)
  map_one' := rfl
  map_mul' x y := Quotient.inductionOn₂ x y (fun u v => αH_word_append u v)

lemma αH_qWord (w : WordP (2 ^ n)) : αH hn (qWord hn w) = αH_word hn w := rfl
lemma αH_qGen (g : GenP (2 ^ n)) : αH hn (qGen hn g) = αH_gen hn g := by
  change αH_gen hn g * 1 = αH_gen hn g; exact mul_one _
lemma αH_qNN_gen (a b : Fin (2 ^ n)) : αH hn (qNN hn a b) = αH_gen hn (.negNeg a b) := αH_qGen _
lemma αH_qNX_gen (c a b : Fin (2 ^ n)) (hab : a ≠ b) :
    αH hn (qNX hn c a b hab) = αH_gen hn (.negX c a b hab) := αH_qGen _
lemma αH_qHH_gen (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
    αH hn (qHH hn a b c d hab hcd) = αH_gen hn (.HH a b c d hab hcd) := αH_qGen _
lemma αZ_qNX_gen (c a b : Fin (2 ^ n)) (hab : a ≠ b) :
    αZ hn (qNX hn c a b hab) = αZ_gen hn (.negX c a b hab) := αZ_qGen _
lemma αZ_qHH_gen (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
    αZ hn (qHH hn a b c d hab hcd) = αZ_gen hn (.HH a b c d hab hcd) := αZ_qGen _

/-- Universal action of `αH` on `qHH a b f0 f1` (even when `{a, b}` overlaps `{f0, f1}`!):
`αH (qHH a b f0 f1) = qHH f0 f1 a b`! -/
lemma αH_qHH_01 (a b : Fin (2 ^ n)) (hab : a ≠ b) :
    αH hn (qHH hn a b (f0 hn) (f1 hn) hab (f01_ne hn)) =
      qHH hn (f0 hn) (f1 hn) a b (f01_ne hn) hab := by
  obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn [f0 hn, f1 hn, a, b] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
  rw [αH_qHH_gen, αH_gen_eq (.HH a b (f0 hn) (f1 hn) hab (f01_ne hn)) e f hef he.1 he.2.1 hf.1 hf.2.1
    (by simp [genSupp, he.1, he.2.1, he.2.2.1, he.2.2.2])
    (by simp [genSupp, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2])]
  change qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef *
    qHH hn a b (f0 hn) (f1 hn) hab (f01_ne hn) *
    qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef = _
  rw [mul_assoc, qHH_mul_cancel a b e f (f0 hn) (f1 hn) hab hef (f01_ne hn),
      qHH_symm_distinct a b e f hab (Ne.symm he.2.2.1) (Ne.symm hf.2.2.1)
        (Ne.symm he.2.2.2) (Ne.symm hf.2.2.2) hef,
      qHH_mul_cancel (f0 hn) (f1 hn) a b e f (f01_ne hn) hab hef]

lemma αH_qHH_01_left (e f : Fin (2 ^ n)) (hef : e ≠ f)
    (he0 : e ≠ f0 hn) (he1 : e ≠ f1 hn) (hf0 : f ≠ f0 hn) (hf1 : f ≠ f1 hn) :
    αH hn (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef) =
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by
  conv_lhs => rw [qHH_symm_distinct (f0 hn) (f1 hn) e f (f01_ne hn) he0.symm hf0.symm he1.symm hf1.symm hef]
  exact αH_qHH_01 e f hef

/-- `αH` is an involution (`αH (αH q) = q`)! -/
theorem αH_invol (q : Q hn) : αH hn (αH hn q) = q := by
  refine Quotient.inductionOn q (fun w => ?_)
  change αH hn (αH hn (qWord hn w)) = qWord hn w
  induction w with
  | nil => simp [qWord_nil]
  | cons g ws ih =>
    rw [qWord_cons, map_mul, map_mul, ih]
    congr 1
    obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn (f0 hn :: f1 hn :: genSupp g) (by
      have := genSupp_length_le_4 g; simp; omega)
    simp only [List.mem_cons, not_or] at he hf
    have hsq := qHH_sq_distinct (hn := hn) (f0 hn) (f1 hn) e f (f01_ne hn)
      (Ne.symm he.1) (Ne.symm hf.1) (Ne.symm he.2.1) (Ne.symm hf.2.1) hef
    rw [αH_qGen, αH_gen_eq g e f hef he.1 he.2.1 hf.1 hf.2.1 he.2.2 hf.2.2,
        map_mul, map_mul, αH_qHH_01_left e f hef he.1 he.2.1 hf.1 hf.2.1,
        αH_qGen, αH_gen_eq g e f hef he.1 he.2.1 hf.1 hf.2.1 he.2.2 hf.2.2]
    calc qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef *
          (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qGen hn g *
           qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef) *
          qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef
        = (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef) *
          qGen hn g *
          (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef) := by
          group
      _ = qGen hn g := by rw [hsq, one_mul, mul_one]

/-! #### Crossed-Product Element `c := ⟦[(-1)_[0] X_[0,1]]⟧` and Commutation Laws -/

/-- The crossed-product cocycle element `c := (-1)_[0] X_[0,1] ∈ Q hn`. -/
def c_elem (hn : 3 ≤ n) : Q hn := qNX hn (f0 hn) (f0 hn) (f1 hn) (f01_ne hn)

lemma c_elem_inv : (c_elem hn)⁻¹ = qNX hn (f1 hn) (f0 hn) (f1 hn) (f01_ne hn) := by
  change qWord hn [genInv (.negX (f0 hn) (f0 hn) (f1 hn) (f01_ne hn))] =
    qWord hn [.negX (f1 hn) (f0 hn) (f1 hn) (f01_ne hn)]
  simp [genInv, Equiv.swap_apply_left]

lemma c_elem_sq : c_elem hn * c_elem hn = qNN hn (f0 hn) (f1 hn) := by
  change qWord hn [.negX (f0 hn) (f0 hn) (f1 hn) (f01_ne hn),
    .negX (f0 hn) (f0 hn) (f1 hn) (f01_ne hn)] = qWord hn [.negNeg (f0 hn) (f1 hn)]
  apply qWord_sound
  apply zx_complete (by intro g hg; simp at hg; subst hg; trivial)
    (by intro g hg; simp at hg; subst hg; trivial)
  apply Matrix.ext; intro i j
  have h01 := f01_ne hn
  simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
    matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
  by_cases hi0 : i = f0 hn
  · subst hi0; simp [h01, h01.symm, Equiv.swap_apply_right]
  · by_cases hi1 : i = f1 hn
    · subst hi1; simp [h01.symm, Equiv.swap_apply_left]; split_ifs <;> simp
    · simp [hi0, hi1, Equiv.swap_apply_of_ne_of_ne]

lemma αZ_c : αZ hn (c_elem hn) = (c_elem hn)⁻¹ := by
  rw [c_elem_inv]
  have h01 := f01_ne hn
  have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
  have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
  rw [c_elem, αZ_qNX_gen, αZ_gen_eq (.negX (f0 hn) (f0 hn) (f1 hn) h01) (f2 hn) h02.symm
    (by simp [genSupp, h02.symm, h12.symm])]
  change qWord hn [.negNeg (f0 hn) (f2 hn), .negX (f0 hn) (f0 hn) (f1 hn) h01, .negNeg (f0 hn) (f2 hn)] =
    qWord hn [.negX (f1 hn) (f0 hn) (f1 hn) h01]
  apply qWord_sound
  apply zx_complete (by intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> trivial)
    (by intro g hg; simp at hg; subst hg; trivial)
  apply Matrix.ext; intro i j
  simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
    matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
  by_cases hi0 : i = f0 hn
  · subst hi0; simp [h01, h01.symm, h02, h12, Equiv.swap_apply_left]
  · by_cases hi1 : i = f1 hn
    · subst hi1; simp [h01.symm, h02, h12, Equiv.swap_apply_right]
    · by_cases hi2 : i = f2 hn
      · subst hi2; simp [h02.symm, h12.symm, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
        split_ifs <;> simp
      · simp [hi0, hi1, hi2, Equiv.swap_apply_of_ne_of_ne]

lemma αH_c : αH hn (c_elem hn) = (c_elem hn)⁻¹ := by
  rw [c_elem_inv]
  have h01 := f01_ne hn
  have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
  have h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
  have h04 : f0 hn ≠ f4 hn := f_ne_f (by simp [f0_val, f4_val])
  have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
  have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
  have h14 : f1 hn ≠ f4 hn := f_ne_f (by simp [f1_val, f4_val])
  have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
  have h24 : f2 hn ≠ f4 hn := f_ne_f (by simp [f2_val, f4_val])
  have h34 : f3 hn ≠ f4 hn := f_ne_f (by simp [f3_val, f4_val])
  rw [c_elem, αH_qNX_gen, αH_gen_eq (.negX (f0 hn) (f0 hn) (f1 hn) h01) (f2 hn) (f3 hn) h23
    h02.symm h12.symm h03.symm h13.symm
    (by simp [genSupp, h02.symm, h12.symm]) (by simp [genSupp, h03.symm, h13.symm])]
  have h40 := qHH_conj_neg_first (hn := hn) (f2 hn) (f3 hn) (f0 hn) (f1 hn) (f4 hn)
    h23 h02.symm h12.symm h24 h03.symm h13.symm h34 h01 h04 h14
  have hsym := qHH_symm_distinct (hn := hn) (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h02 h03 h12 h13 h23
  have hsq := qHH_sq_distinct (hn := hn) (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h02 h03 h12 h13 h23
  have hpush : qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 * qNX hn (f0 hn) (f0 hn) (f1 hn) h01 =
      qNX hn (f1 hn) (f0 hn) (f1 hn) h01 * qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 := by
    rw [hsym]; exact h40.1.symm.trans h40.2
  change qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 * qNX hn (f0 hn) (f0 hn) (f1 hn) h01 *
    qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 = _
  rw [hpush, mul_assoc, hsq, mul_one]

/-- Helper: `qNN c d` commutes with `qHH a b c d` for any 4 distinct `a, b, c, d`. -/
lemma qNN_comm_qHH_same (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    qNN hn c d * qHH hn a b c d hab hcd = qHH hn a b c d hab hcd * qNN hn c d := by
  apply qWord_sound
  apply HH_comm_ZX_of_eval_comm (hn := hn) (by intro g hg; simp at hg; subst hg; trivial)
    a b c d hab hac had hbc hbd hcd
  simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, GenG.evalWord, Matrix.mul_one]
  have hc_ab := toMat_neg_comm_H c a b hab hac.symm hbc.symm
  have hd_ab := toMat_neg_comm_H d a b hab had.symm hbd.symm
  have hcd_cd : (GenG.neg c).toMat * (GenG.neg d).toMat * (GenG.H c d hcd).toMat =
      (GenG.H c d hcd).toMat * ((GenG.neg c).toMat * (GenG.neg d).toMat) := by
    apply Matrix.ext; intro i j
    have hH_ap : ∀ u v, (GenG.H c d hcd).toMat u v =
        if u = c then QSqrt2.invSqrt2 * ((if c = v then 1 else 0) + (if d = v then 1 else 0))
        else if u = d then QSqrt2.invSqrt2 * ((if c = v then 1 else 0) - (if d = v then 1 else 0))
        else if u = v then 1 else 0 := fun u v => by
      rw [← Matrix.mul_one (GenG.H c d hcd).toMat, matH_mul_apply, Matrix.one_apply,
          Matrix.one_apply, Matrix.one_apply]
    rw [Matrix.mul_assoc, matNeg_mul_apply, matNeg_mul_apply, hH_ap,
        matH_mul_apply, matNeg_mul_apply, matNeg_mul_apply, matNeg_mul_apply,
        toMat_neg_apply, toMat_neg_apply, toMat_neg_apply]
    by_cases hic : i = c
    · subst hic; simp [hcd, hcd.symm]; split_ifs <;> ring
    · by_cases hid : i = d
      · subst hid; simp [hcd, hcd.symm]; split_ifs <;> ring
      · simp [hic, hid]
  calc (GenG.neg c).toMat * (GenG.neg d).toMat * ((GenG.H a b hab).toMat * (GenG.H c d hcd).toMat)
      = (GenG.neg c).toMat * ((GenG.neg d).toMat * (GenG.H a b hab).toMat) * (GenG.H c d hcd).toMat := by
        simp only [Matrix.mul_assoc]
    _ = ((GenG.neg c).toMat * (GenG.H a b hab).toMat) * ((GenG.neg d).toMat * (GenG.H c d hcd).toMat) := by
        rw [hd_ab]; simp only [Matrix.mul_assoc]
    _ = (GenG.H a b hab).toMat * (((GenG.neg c).toMat * (GenG.neg d).toMat) * (GenG.H c d hcd).toMat) := by
        rw [hc_ab]; simp only [Matrix.mul_assoc]
    _ = (GenG.H a b hab).toMat * (GenG.H c d hcd).toMat * ((GenG.neg c).toMat * (GenG.neg d).toMat) := by
        rw [hcd_cd]; simp only [Matrix.mul_assoc]

lemma αH_qNN_01 : αH hn (qNN hn (f0 hn) (f1 hn)) = qNN hn (f0 hn) (f1 hn) := by
  have h01 := f01_ne hn
  have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
  have h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
  have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
  have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
  have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
  rw [αH_qNN_gen, αH_gen_eq (.negNeg (f0 hn) (f1 hn)) (f2 hn) (f3 hn) h23
    h02.symm h12.symm h03.symm h13.symm
    (by simp [genSupp, h02.symm, h12.symm]) (by simp [genSupp, h03.symm, h13.symm])]
  have hsym := qHH_symm_distinct (hn := hn) (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h02 h03 h12 h13 h23
  have hcomm := qNN_comm_qHH_same (hn := hn) (f2 hn) (f3 hn) (f0 hn) (f1 hn)
    h23 h02.symm h12.symm h03.symm h13.symm h01
  have hsq := qHH_sq_distinct (hn := hn) (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h02 h03 h12 h13 h23
  rw [← hsym] at hcomm
  change qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 * qNN hn (f0 hn) (f1 hn) *
    qHH hn (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23 = _
  rw [← hcomm, mul_assoc, hsq, mul_one]

lemma αH_qNN_0e (e : Fin (2 ^ n)) (he0 : e ≠ f0 hn) (he1 : e ≠ f1 hn) :
    αH hn (qNN hn (f0 hn) e) = c_elem hn * qNN hn (f0 hn) e ∧
    αH hn (qNN hn (f0 hn) e) = qNN hn (f0 hn) e * (c_elem hn)⁻¹ := by
  obtain ⟨r, s, hrs, hr, hs⟩ := exists_pair_outside_6 hn [f0 hn, f1 hn, e] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr hs
  have h01 := f01_ne hn
  have hα : αH hn (qNN hn (f0 hn) e) =
      qHH hn (f0 hn) (f1 hn) r s h01 hrs * qNN hn (f0 hn) e * qHH hn (f0 hn) (f1 hn) r s h01 hrs := by
    rw [αH_qNN_gen]
    exact αH_gen_eq (.negNeg (f0 hn) e) r s hrs hr.1 hr.2.1 hs.1 hs.2.1
      (by simp [genSupp, hr.1, hr.2.2]) (by simp [genSupp, hs.1, hs.2.2])
  have hsym := qHH_symm_distinct (hn := hn) (f0 hn) (f1 hn) r s h01
    (Ne.symm hr.1) (Ne.symm hs.1) (Ne.symm hr.2.1) (Ne.symm hs.2.1) hrs
  have hsq := qHH_sq_distinct (hn := hn) (f0 hn) (f1 hn) r s h01
    (Ne.symm hr.1) (Ne.symm hs.1) (Ne.symm hr.2.1) (Ne.symm hs.2.1) hrs
  have h40 := qHH_conj_neg_first (hn := hn) r s (f0 hn) (f1 hn) e hrs
    hr.1 hr.2.1 hr.2.2 hs.1 hs.2.1 hs.2.2 h01 he0.symm he1.symm
  rw [← hsym] at h40
  have h1 : αH hn (qNN hn (f0 hn) e) = c_elem hn * qNN hn (f0 hn) e := by
    have h40_2 : qNN hn (f0 hn) e * qHH hn (f0 hn) (f1 hn) r s h01 hrs * qNN hn (f0 hn) e =
        (c_elem hn)⁻¹ * qHH hn (f0 hn) (f1 hn) r s h01 hrs := by rw [c_elem_inv]; exact h40.2
    have hpush : c_elem hn * qNN hn (f0 hn) e * qHH hn (f0 hn) (f1 hn) r s h01 hrs =
        qHH hn (f0 hn) (f1 hn) r s h01 hrs * qNN hn (f0 hn) e := by
      calc c_elem hn * qNN hn (f0 hn) e * qHH hn (f0 hn) (f1 hn) r s h01 hrs
          = c_elem hn * qNN hn (f0 hn) e * qHH hn (f0 hn) (f1 hn) r s h01 hrs *
            (qNN hn (f0 hn) e * qNN hn (f0 hn) e) := by rw [qNN_sq, mul_one]
        _ = c_elem hn * (qNN hn (f0 hn) e * qHH hn (f0 hn) (f1 hn) r s h01 hrs *
            qNN hn (f0 hn) e) * qNN hn (f0 hn) e := by group
        _ = c_elem hn * ((c_elem hn)⁻¹ * qHH hn (f0 hn) (f1 hn) r s h01 hrs) * qNN hn (f0 hn) e := by
            rw [h40_2]
        _ = qHH hn (f0 hn) (f1 hn) r s h01 hrs * qNN hn (f0 hn) e := by
            rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [hα, ← hpush, mul_assoc, hsq, mul_one]
  refine ⟨h1, h1.trans ?_⟩
  rw [c_elem_inv, c_elem]
  change qWord hn [.negX (f0 hn) (f0 hn) (f1 hn) h01, .negNeg (f0 hn) e] =
    qWord hn [.negNeg (f0 hn) e, .negX (f1 hn) (f0 hn) (f1 hn) h01]
  apply qWord_sound
  apply zx_complete (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial)
    (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial)
  apply Matrix.ext; intro i j
  simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
    matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
  by_cases hi0 : i = f0 hn
  · subst hi0; simp [h01, h01.symm, he0.symm, he1.symm, Equiv.swap_apply_left]
  · by_cases hi1 : i = f1 hn
    · subst hi1; simp [h01.symm, he0.symm, he1.symm, Equiv.swap_apply_right]
    · by_cases hie : i = e
      · subst hie; simp [he0, he1, Equiv.swap_apply_of_ne_of_ne he0 he1]; split_ifs <;> simp
      · simp [hi0, hi1, hie, Equiv.swap_apply_of_ne_of_ne]

lemma αZ_qHH_01ef (e f : Fin (2 ^ n)) (hef : e ≠ f)
    (he0 : e ≠ f0 hn) (he1 : e ≠ f1 hn) (hf0 : f ≠ f0 hn) (hf1 : f ≠ f1 hn) :
    αZ hn (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef) =
      qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef * c_elem hn ∧
    αZ hn (qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef) =
      (c_elem hn)⁻¹ * qHH hn (f0 hn) (f1 hn) e f (f01_ne hn) hef := by
  obtain ⟨r, hr⟩ := exists_idx_outside_6 hn [f0 hn, f1 hn, e, f] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  have h01 := f01_ne hn
  rw [αZ_qHH_gen, αZ_gen_eq (.HH (f0 hn) (f1 hn) e f h01 hef) r hr.1
    (by simp [genSupp, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]), c_elem_inv, c_elem]
  have hsym := qHH_symm_distinct (hn := hn) (f0 hn) (f1 hn) e f h01 he0.symm hf0.symm he1.symm hf1.symm hef
  have h40 := qHH_conj_neg_first (hn := hn) e f (f0 hn) (f1 hn) r hef
    he0 he1 (Ne.symm hr.2.2.1) hf0 hf1 (Ne.symm hr.2.2.2) h01 (Ne.symm hr.1) (Ne.symm hr.2.1)
  rw [← hsym] at h40
  exact h40

/-- Helper: `qNX e e f` commutes with ANY generator `g` whose support avoids `e, f`! -/
lemma qNX_comm_gen_disjoint (e f : Fin (2 ^ n)) (hef : e ≠ f) (g : GenP (2 ^ n))
    (he : e ∉ genSupp g) (hf : f ∉ genSupp g) :
    qNX hn e e f hef * qGen hn g = qGen hn g * qNX hn e e f hef := by
  have hnegX : ∀ (c a b : Fin (2 ^ n)) (hab : a ≠ b),
      e ≠ c → e ≠ a → e ≠ b → f ≠ c → f ≠ a → f ≠ b →
      qNX hn e e f hef * qNX hn c a b hab = qNX hn c a b hab * qNX hn e e f hef := by
    intro c a b hab hec hea heb hfc hfa hfb
    change qWord hn [.negX e e f hef, .negX c a b hab] = qWord hn [.negX c a b hab, .negX e e f hef]
    apply qWord_sound
    apply zx_complete (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
      (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
      matNeg_mul_apply, matX_mul_apply, toMat_X_apply]
    by_cases hie : i = e
    · subst hie
      simp [hec, hea, heb, hfc, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hfa hfb]
    · by_cases hif : i = f
      · subst hif
        simp [hef.symm, hec, hfc, hfa, hfb, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hea heb]
      · by_cases hia : i = a
        · subst hia
          simp [hea.symm, hfa.symm, heb.symm, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne heb.symm hfb.symm]
        · by_cases hib : i = b
          · subst hib
            simp [hab.symm, hea.symm, heb.symm, hfb.symm, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hea.symm hfa.symm]
          · simp [hie, hif, hia, hib, Equiv.swap_apply_of_ne_of_ne hie hif,
                  Equiv.swap_apply_of_ne_of_ne hia hib]
  cases g with
  | HH a b c d hab hcd =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
    by_cases hdist : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
    · exact (qHH_distinct_comm_zx_disjoint a b c d hab hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2 hcd
        (.negX e e f hef) (by intro z hz; simp at hz; subst hz; trivial)
        (by simp [genSupp, Ne.symm he.1, Ne.symm hf.1])
        (by simp [genSupp, Ne.symm he.2.1, Ne.symm hf.2.1])
        (by simp [genSupp, Ne.symm he.2.2.1, Ne.symm hf.2.2.1])
        (by simp [genSupp, Ne.symm he.2.2.2, Ne.symm hf.2.2.2])).symm
    · have hdup : a = c ∨ a = d ∨ b = c ∨ b = d := by
        by_cases h1 : a = c; · exact Or.inl h1
        by_cases h2 : a = d; · exact Or.inr (Or.inl h2)
        by_cases h3 : b = c; · exact Or.inr (Or.inr (Or.inl h3))
        by_cases h4 : b = d; · exact Or.inr (Or.inr (Or.inr h4))
        exact absurd ⟨h1, h2, h3, h4⟩ hdist
      have hl : ∃ xs : List (Fin (2 ^ n)), xs.length ≤ 5 ∧
          a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ e ∈ xs ∧ f ∈ xs := by
        rcases hdup with rfl | rfl | rfl | rfl
        · exact ⟨[a, b, d, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
        · exact ⟨[a, b, c, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
        · exact ⟨[a, b, d, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
        · exact ⟨[a, b, c, e, f], by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
      obtain ⟨xs, hlen, hax, hbx, hcx, hdx, hex, hfx⟩ := hl
      obtain ⟨u, v, huv, hu, hv⟩ := exists_pair_outside_6 hn xs (by omega)
      have hue : u ≠ e := fun h => hu (h ▸ hex)
      have huf : u ≠ f := fun h => hu (h ▸ hfx)
      have hve : v ≠ e := fun h => hv (h ▸ hex)
      have hvf : v ≠ f := fun h => hv (h ▸ hfx)
      have hc1 : qNX hn e e f hef * qHH hn a b u v hab huv =
          qHH hn a b u v hab huv * qNX hn e e f hef :=
        (qHH_distinct_comm_zx_disjoint (hn := hn) a b u v hab
          (fun h => hu (h ▸ hax)) (fun h => hv (h ▸ hax))
          (fun h => hu (h ▸ hbx)) (fun h => hv (h ▸ hbx)) huv
          (.negX e e f hef) (by intro z hz; simp at hz; subst hz; trivial)
          (by simp [genSupp, Ne.symm he.1, Ne.symm hf.1])
          (by simp [genSupp, Ne.symm he.2.1, Ne.symm hf.2.1])
          (by simp [genSupp, hue, huf])
          (by simp [genSupp, hve, hvf])).symm
      have hc2 : qNX hn e e f hef * qHH hn u v c d huv hcd =
          qHH hn u v c d huv hcd * qNX hn e e f hef :=
        (qHH_distinct_comm_zx_disjoint (hn := hn) u v c d huv
          (fun h => hu (h.symm ▸ hcx)) (fun h => hu (h.symm ▸ hdx))
          (fun h => hv (h.symm ▸ hcx)) (fun h => hv (h.symm ▸ hdx)) hcd
          (.negX e e f hef) (by intro z hz; simp at hz; subst hz; trivial)
          (by simp [genSupp, hue, huf])
          (by simp [genSupp, hve, hvf])
          (by simp [genSupp, Ne.symm he.2.2.1, Ne.symm hf.2.2.1])
          (by simp [genSupp, Ne.symm he.2.2.2, Ne.symm hf.2.2.2])).symm
      change qNX hn e e f hef * qHH hn a b c d hab hcd = qHH hn a b c d hab hcd * qNX hn e e f hef
      rw [← qHH_mul_cancel a b c d u v hab hcd huv, ← mul_assoc, hc1, mul_assoc, hc2, ← mul_assoc]
  | negNeg a b =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
    change qWord hn [.negX e e f hef, .negNeg a b] = qWord hn [.negNeg a b, .negX e e f hef]
    apply qWord_sound
    apply zx_complete (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
      (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> trivial)
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
      matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
    by_cases hie : i = e
    · subst hie; simp [he.1, he.2, hf.1, hf.2, Equiv.swap_apply_left]
    · by_cases hif : i = f
      · subst hif; simp [hef.symm, he.1, he.2, hf.1, hf.2, Equiv.swap_apply_right]
      · simp [hie, hif, Equiv.swap_apply_of_ne_of_ne hie hif]; split_ifs <;> simp
  | negX c a b hab =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
    exact hnegX c a b hab he.1 he.2.1 he.2.2 hf.1 hf.2.1 hf.2.2
  | XX a b c d hab hcd =>
    simp only [genSupp, List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
    have hfac : qXX hn a b c d hab hcd = qNX hn a a b hab * qNX hn b c d hcd :=
      qWord_sound (.eq34 a b c d hab hcd)
    have h1 := hnegX a a b hab he.1 he.1 he.2.1 hf.1 hf.1 hf.2.1
    have h2 := hnegX b c d hcd he.2.1 he.2.2.1 he.2.2.2 hf.2.1 hf.2.2.1 hf.2.2.2
    change qNX hn e e f hef * qXX hn a b c d hab hcd = qXX hn a b c d hab hcd * qNX hn e e f hef
    rw [hfac, ← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]

/-- **Master Crossed-Product Commutation Law**:
`∀ q : Q hn, αH hn (αZ hn q) = c_elem hn * αZ hn (αH hn q) * (c_elem hn)⁻¹`! -/
theorem αH_αZ_comm (q : Q hn) :
    αH hn (αZ hn q) = c_elem hn * αZ hn (αH hn q) * (c_elem hn)⁻¹ := by
  refine Quotient.inductionOn q (fun w => ?_)
  change αH hn (αZ hn (qWord hn w)) = c_elem hn * αZ hn (αH hn (qWord hn w)) * (c_elem hn)⁻¹
  induction w with
  | nil => simp [qWord_nil]
  | cons g ws ih =>
    rw [qWord_cons, map_mul, map_mul, map_mul, map_mul, ih]
    suffices hg : αH hn (αZ hn (qGen hn g)) =
        c_elem hn * αZ hn (αH hn (qGen hn g)) * (c_elem hn)⁻¹ by
      rw [hg]; group
    obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn (f0 hn :: f1 hn :: genSupp g) (by
      have := genSupp_length_le_4 g; simp; omega)
    simp only [List.mem_cons, not_or] at he hf
    have h01 := f01_ne hn
    set H := qHH hn (f0 hn) (f1 hn) e f h01 hef
    have hH_sq : H * H = 1 :=
      qHH_sq_distinct (hn := hn) (f0 hn) (f1 hn) e f h01
        (Ne.symm he.1) (Ne.symm hf.1) (Ne.symm he.2.1) (Ne.symm hf.2.1) hef
    have hH_inv : H⁻¹ = H := (eq_inv_of_mul_eq_one_left hH_sq).symm
    have hαZ_H := αZ_qHH_01ef (hn := hn) e f hef he.1 he.2.1 hf.1 hf.2.1
    have hαH_z0e := αH_qNN_0e (hn := hn) e he.1 he.2.1
    -- Step 1: c * αZ (αH g) * c⁻¹ = H * αZ g * H!
    have hRHS_eq : c_elem hn * αZ hn (αH hn (qGen hn g)) * (c_elem hn)⁻¹ =
        H * (qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e) * H := by
      rw [αH_qGen, αH_gen_eq g e f hef he.1 he.2.1 hf.1 hf.2.1 he.2.2 hf.2.2,
          map_mul, map_mul, αZ_qGen, αZ_gen_eq g e he.1 he.2.2]
      calc c_elem hn * (αZ hn H * (qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e) * αZ hn H) * (c_elem hn)⁻¹
          = c_elem hn * (((c_elem hn)⁻¹ * H) * (qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e) *
            (H * c_elem hn)) * (c_elem hn)⁻¹ := by
            rw [← hαZ_H.2, ← hαZ_H.1]
        _ = H * (qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e) * H := by group
    -- Step 2: H * qNN f0 e = (c * qNN f0 e) * H * qNX e e f!
    have hpush_L : H * qNN hn (f0 hn) e = (c_elem hn * qNN hn (f0 hn) e) * H * qNX hn e e f hef := by
      obtain ⟨r, hr⟩ := exists_idx_outside_6 hn [f0 hn, f1 hn, e, f] (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      have hsplit : qNN hn (f0 hn) e = qNN hn (f0 hn) r * qNN hn e r := by
        rw [qNN_symm e r, qNN_mul]
      have hH_0r : H * qNN hn (f0 hn) r = c_elem hn * qNN hn (f0 hn) r * H := by
        have h40 := (qHH_conj_neg_first (hn := hn) e f (f0 hn) (f1 hn) r hef
          he.1 he.2.1 (Ne.symm hr.2.2.1) hf.1 hf.2.1 (Ne.symm hr.2.2.2) h01
          (Ne.symm hr.1) (Ne.symm hr.2.1)).2
        have hsym := qHH_symm_distinct (hn := hn) (f0 hn) (f1 hn) e f h01
          (Ne.symm he.1) (Ne.symm hf.1) (Ne.symm he.2.1) (Ne.symm hf.2.1) hef
        rw [← hsym, ← c_elem_inv] at h40
        calc H * qNN hn (f0 hn) r
            = c_elem hn * ((c_elem hn)⁻¹ * H) * qNN hn (f0 hn) r := by
              rw [← mul_assoc, mul_inv_cancel, one_mul]
          _ = c_elem hn * (qNN hn (f0 hn) r * H * qNN hn (f0 hn) r) * qNN hn (f0 hn) r := by
              rw [h40]
          _ = c_elem hn * qNN hn (f0 hn) r * H * (qNN hn (f0 hn) r * qNN hn (f0 hn) r) := by group
          _ = c_elem hn * qNN hn (f0 hn) r * H := by rw [qNN_sq, mul_one]
      have hH_er : H * qNN hn e r = qNN hn e r * H * qNX hn e e f hef := by
        have h40 := (qHH_conj_neg_first (hn := hn) (f0 hn) (f1 hn) e f r h01
          (Ne.symm he.1) (Ne.symm hf.1) (Ne.symm hr.1)
          (Ne.symm he.2.1) (Ne.symm hf.2.1) (Ne.symm hr.2.1) hef
          (Ne.symm hr.2.2.1) (Ne.symm hr.2.2.2)).1
        calc H * qNN hn e r
            = (qNN hn e r * qNN hn e r) * H * qNN hn e r := by rw [qNN_sq, one_mul]
          _ = qNN hn e r * (qNN hn e r * H * qNN hn e r) := by group
          _ = qNN hn e r * (H * qNX hn e e f hef) := by rw [h40]
          _ = qNN hn e r * H * qNX hn e e f hef := by group
      rw [hsplit, ← mul_assoc, hH_0r, mul_assoc (c_elem hn * qNN hn (f0 hn) r), hH_er]
      group
    -- Step 3: take inverses of hpush_L to get qNN f0 e * H = qNX f e f * H * (qNN f0 e * c⁻¹)!
    have hpush_R : qNN hn (f0 hn) e * H =
        qNX hn f e f hef * H * (qNN hn (f0 hn) e * (c_elem hn)⁻¹) := by
      have hinv_nx : (qNX hn e e f hef)⁻¹ = qNX hn f e f hef := by
        change qWord hn [genInv (.negX e e f hef)] = qWord hn [.negX f e f hef]
        simp [genInv, Equiv.swap_apply_left]
      have h := congrArg (·⁻¹) hpush_L
      simp only [_root_.mul_inv_rev, qNN_inv, hH_inv, hinv_nx, mul_assoc] at h
      exact h
    have hcomm_nx : qNX hn e e f hef * qGen hn g = qGen hn g * qNX hn e e f hef :=
      qNX_comm_gen_disjoint e f hef g he.2.2 hf.2.2
    have hnx_cancel : qNX hn e e f hef * qNX hn f e f hef = 1 := by
      have : qNX hn f e f hef = (qNX hn e e f hef)⁻¹ := by
        change qWord hn [.negX f e f hef] = qWord hn [genInv (.negX e e f hef)]
        simp [genInv, Equiv.swap_apply_left]
      rw [this, mul_inv_cancel]
    -- Combine everything!
    rw [hRHS_eq, αZ_qGen, αZ_gen_eq g e he.1 he.2.2, map_mul, map_mul,
        αH_qGen, αH_gen_eq g e f hef he.1 he.2.1 hf.1 hf.2.1 he.2.2 hf.2.2]
    calc αH hn (qNN hn (f0 hn) e) * (H * qGen hn g * H) * αH hn (qNN hn (f0 hn) e)
        = (c_elem hn * qNN hn (f0 hn) e) * (H * qGen hn g * H) * (qNN hn (f0 hn) e * (c_elem hn)⁻¹) := by
          rw [← hαH_z0e.1, ← hαH_z0e.2]
      _ = (c_elem hn * qNN hn (f0 hn) e) * H * qGen hn g * 1 * H * (qNN hn (f0 hn) e * (c_elem hn)⁻¹) := by group
      _ = (c_elem hn * qNN hn (f0 hn) e) * H * (qGen hn g * qNX hn e e f hef) * qNX hn f e f hef *
          H * (qNN hn (f0 hn) e * (c_elem hn)⁻¹) := by
          rw [← hnx_cancel]; group
      _ = ((c_elem hn * qNN hn (f0 hn) e) * H * qNX hn e e f hef) * qGen hn g *
          (qNX hn f e f hef * H * (qNN hn (f0 hn) e * (c_elem hn)⁻¹)) := by
          rw [← hcomm_nx]; group
      _ = (H * qNN hn (f0 hn) e) * qGen hn g * (qNN hn (f0 hn) e * H) := by
          rw [← hpush_L, ← hpush_R]
      _ = H * (qNN hn (f0 hn) e * qGen hn g * qNN hn (f0 hn) e) * H := by group

end AutH

/-! ### Section 4: Crossed-Product Extension `GExt`, Figure 7 Homomorphism `φ`, and Theorem 4.10 -/

section CrossedProduct

variable {n : ℕ} {hn : 3 ≤ n}

/-- The index-4 Schreier crossed-product extension `GExt hn = Q hn × Bool × Bool`,
modeling `𝒢_{2^n}^* / EqvFig7` via the exact coset decomposition
`g = q · (-1)_[0]^z · H_[0,1]^h` (`q ∈ Q hn`, `z, h ∈ ℤ/2ℤ`). -/
@[ext]
structure GExt (hn : 3 ≤ n) where
  q : Q hn
  z : Bool
  h : Bool

/-- Action of `(z, h) ∈ (ℤ/2ℤ)²` on `Q hn`: `act z h q = αZ^z (αH^h q)`. -/
noncomputable def act (hn : 3 ≤ n) (z h : Bool) (q : Q hn) : Q hn :=
  let q1 := if h then αH hn q else q
  if z then αZ hn q1 else q1

lemma act_one (z h : Bool) : act hn z h 1 = 1 := by
  cases z <;> cases h <;> simp [act]

lemma act_mul (z h : Bool) (q1 q2 : Q hn) :
    act hn z h (q1 * q2) = act hn z h q1 * act hn z h q2 := by
  cases z <;> cases h <;> simp [act]

lemma act_inv (z h : Bool) (q : Q hn) :
    act hn z h q⁻¹ = (act hn z h q)⁻¹ := by
  cases z <;> cases h <;> simp [act]

/-- Schreier 2-cocycle `coc z1 h1 z2 ∈ Q hn`:
- `coc false true true = c_elem hn` (from `H_[0,1] (-1)_[0] = (-1)_[0] X_[0,1] (-1)_[0] H_[0,1]`),
- `coc true true true = (c_elem hn)⁻¹`,
- `1` in all other cases. -/
noncomputable def coc (hn : 3 ≤ n) (z1 h1 z2 : Bool) : Q hn :=
  if h1 && z2 then (if z1 then (c_elem hn)⁻¹ else c_elem hn) else 1

/-- Twisted composition law for `act` and `coc`:
`act z1 h1 (act z2 h2 q) * coc z1 h1 z2 = coc z1 h1 z2 * act (xor z1 z2) (xor h1 h2) q`. -/
lemma act_comp (z1 h1 z2 h2 : Bool) (q : Q hn) :
    act hn z1 h1 (act hn z2 h2 q) * coc hn z1 h1 z2 =
      coc hn z1 h1 z2 * act hn (xor z1 z2) (xor h1 h2) q := by
  cases z1 <;> cases h1 <;> cases z2 <;> cases h2
  · simp [act, coc]
  · simp [act, coc]
  · simp [act, coc]
  · simp [act, coc]
  · simp [act, coc]
  · simp [act, coc, αH_invol]
  · simp only [act, coc, Bool.true_and, ↓reduceIte, Bool.false_eq_true, Bool.xor_true,
      Bool.xor_false, Bool.not_false]
    rw [αH_αZ_comm]; group
  · simp only [act, coc, Bool.true_and, ↓reduceIte, Bool.false_eq_true, Bool.xor_true,
      Bool.not_false, Bool.not_true]
    rw [αH_αZ_comm, αH_invol]; group
  · simp [act, coc]
  · simp [act, coc]
  · simp [act, coc, αZ_invol]
  · simp [act, coc, αZ_invol]
  · simp [act, coc]
  · simp [act, coc, αH_invol]
  · simp only [act, coc, Bool.true_and, ↓reduceIte, Bool.false_eq_true, Bool.xor_true,
      Bool.xor_false, Bool.not_true]
    rw [αH_αZ_comm, map_mul, map_mul, map_inv, αZ_c, αZ_invol]; group
  · simp only [act, coc, Bool.true_and, ↓reduceIte, Bool.false_eq_true, Bool.xor_true, Bool.not_true]
    rw [αH_αZ_comm, αH_invol, map_mul, map_mul, map_inv, αZ_c, αZ_invol]; group

/-- Schreier 2-cocycle associativity identity across all 32 boolean triples. -/
lemma coc_assoc (z1 h1 z2 h2 z3 : Bool) :
    coc hn z1 h1 z2 * coc hn (xor z1 z2) (xor h1 h2) z3 =
      act hn z1 h1 (coc hn z2 h2 z3) * coc hn z1 h1 (xor z2 z3) := by
  cases z1 <;> cases h1 <;> cases z2 <;> cases h2 <;> cases z3 <;>
    simp [act, coc, αZ_c, αH_c]

noncomputable instance : Group (GExt hn) where
  mul x y := ⟨x.q * act hn x.z x.h y.q * coc hn x.z x.h y.z, xor x.z y.z, xor x.h y.h⟩
  one := ⟨1, false, false⟩
  inv x := ⟨(coc hn x.z x.h x.z)⁻¹ * (act hn x.z x.h x.q)⁻¹, x.z, x.h⟩
  mul_assoc x y z := by
    apply GExt.ext
    · change (x.q * act hn x.z x.h y.q * coc hn x.z x.h y.z) *
        act hn (xor x.z y.z) (xor x.h y.h) z.q * coc hn (xor x.z y.z) (xor x.h y.h) z.z =
        x.q * act hn x.z x.h (y.q * act hn y.z y.h z.q * coc hn y.z y.h z.z) *
        coc hn x.z x.h (xor y.z z.z)
      rw [act_mul, act_mul]
      calc (x.q * act hn x.z x.h y.q * coc hn x.z x.h y.z) *
            act hn (xor x.z y.z) (xor x.h y.h) z.q * coc hn (xor x.z y.z) (xor x.h y.h) z.z
          = x.q * act hn x.z x.h y.q *
            (coc hn x.z x.h y.z * act hn (xor x.z y.z) (xor x.h y.h) z.q) *
            coc hn (xor x.z y.z) (xor x.h y.h) z.z := by group
        _ = x.q * act hn x.z x.h y.q *
            (act hn x.z x.h (act hn y.z y.h z.q) * coc hn x.z x.h y.z) *
            coc hn (xor x.z y.z) (xor x.h y.h) z.z := by rw [← act_comp]
        _ = x.q * act hn x.z x.h y.q * act hn x.z x.h (act hn y.z y.h z.q) *
            (coc hn x.z x.h y.z * coc hn (xor x.z y.z) (xor x.h y.h) z.z) := by group
        _ = x.q * act hn x.z x.h y.q * act hn x.z x.h (act hn y.z y.h z.q) *
            (act hn x.z x.h (coc hn y.z y.h z.z) * coc hn x.z x.h (xor y.z z.z)) := by
            rw [coc_assoc]
        _ = x.q * (act hn x.z x.h y.q * act hn x.z x.h (act hn y.z y.h z.q) *
            act hn x.z x.h (coc hn y.z y.h z.z)) * coc hn x.z x.h (xor y.z z.z) := by group
    · exact Bool.xor_assoc x.z y.z z.z
    · exact Bool.xor_assoc x.h y.h z.h
  one_mul x := by
    apply GExt.ext
    · change 1 * act hn false false x.q * coc hn false false x.z = x.q
      simp [act, coc]
    · exact Bool.false_xor x.z
    · exact Bool.false_xor x.h
  mul_one x := by
    apply GExt.ext
    · change x.q * act hn x.z x.h 1 * coc hn x.z x.h false = x.q
      simp [act_one, coc]
    · exact Bool.xor_false x.z
    · exact Bool.xor_false x.h
  inv_mul_cancel x := by
    apply GExt.ext
    · change ((coc hn x.z x.h x.z)⁻¹ * (act hn x.z x.h x.q)⁻¹) *
        act hn x.z x.h x.q * coc hn x.z x.h x.z = 1
      group
    · exact Bool.xor_self x.z
    · exact Bool.xor_self x.h

lemma gext_mul_def (x y : GExt hn) :
    x * y = ⟨x.q * act hn x.z x.h y.q * coc hn x.z x.h y.z, xor x.z y.z, xor x.h y.h⟩ := rfl

lemma gext_one_def : (1 : GExt hn) = ⟨1, false, false⟩ := rfl

lemma gext_inv_of_Q (q : Q hn) :
    (⟨q, false, false⟩ : GExt hn)⁻¹ = ⟨q⁻¹, false, false⟩ := by
  apply GExt.ext
  · change (coc hn false false false)⁻¹ * (act hn false false q)⁻¹ = q⁻¹
    simp [coc, act]
  · rfl
  · rfl

lemma gext_mul_Q (q1 q2 : Q hn) :
    (⟨q1, false, false⟩ : GExt hn) * ⟨q2, false, false⟩ = ⟨q1 * q2, false, false⟩ := by
  apply GExt.ext
  · change q1 * act hn false false q2 * coc hn false false false = q1 * q2
    simp [act, coc]
  · rfl
  · rfl

lemma gext_conj_H (q : Q hn) :
    (⟨1, false, true⟩ : GExt hn) * ⟨q, false, false⟩ * ⟨1, false, true⟩ = ⟨αH hn q, false, false⟩ := by
  apply GExt.ext
  · change 1 * act hn false true q * coc hn false true false *
      act hn false true 1 * coc hn false true false = αH hn q
    simp [act, coc]
  · rfl
  · rfl

/-- Homomorphism `φGen : GenG (2^n) → GExt hn` lifting Figure 7 generators into `GExt hn`. -/
noncomputable def φGen (hn : 3 ≤ n) : GenG (2 ^ n) → GExt hn
  | .neg a => ⟨qNN hn a (f0 hn), true, false⟩
  | .X a b hab => ⟨qNX hn (Equiv.swap a b (f0 hn)) a b hab, true, false⟩
  | .H a b hab => ⟨qHH hn a b (f0 hn) (f1 hn) hab (f01_ne hn), false, true⟩

/-- Monoid homomorphism `φ : WordG (2^n) → GExt hn`. -/
noncomputable def φ (hn : 3 ≤ n) : WordG (2 ^ n) → GExt hn
  | [] => 1
  | g :: ws => φGen hn g * φ hn ws

lemma φ_nil : φ hn [] = 1 := rfl
lemma φ_cons (g : GenG (2 ^ n)) (ws : WordG (2 ^ n)) : φ hn (g :: ws) = φGen hn g * φ hn ws := rfl

lemma φ_append (u v : WordG (2 ^ n)) : φ hn (u ++ v) = φ hn u * φ hn v := by
  induction u with
  | nil => simp [φ_nil]
  | cons g ws ih => simp [φ_cons, ih, mul_assoc]

/-- **Embedding Theorem**: on any word `w ∈ 𝒫_{2^n}^*`, `φ (embed w) = ⟨qWord w, false, false⟩`! -/
theorem φ_embed (w : WordP (2 ^ n)) : φ hn (GenP.embed w) = ⟨qWord hn w, false, false⟩ := by
  induction w with
  | nil => rfl
  | cons g ws ih =>
    rw [GenP.embed_cons, φ_append, ih, qWord_cons, ← gext_mul_Q]
    congr 1
    cases g with
    | negNeg a b =>
      simp only [GenP.toWordG, φ_cons, φ_nil, mul_one, φGen, gext_mul_def, act, coc,
        Bool.false_and, ↓reduceIte, Bool.xor_self]
      apply GExt.ext
      · change qNN hn a (f0 hn) * αZ hn (qNN hn b (f0 hn)) * 1 = qNN hn a b
        rw [mul_one, αZ_qNN, qNN_symm b (f0 hn), qNN_mul]
      · rfl
      · rfl
    | negX c a b hab =>
      simp only [GenP.toWordG, φ_cons, φ_nil, mul_one, φGen, gext_mul_def, act, coc,
        Bool.false_and, ↓reduceIte, Bool.xor_self]
      apply GExt.ext
      · change qNN hn c (f0 hn) * αZ hn (qNX hn (Equiv.swap a b (f0 hn)) a b hab) * 1 = qNX hn c a b hab
        rw [mul_one]
        have hα : αZ hn (qNX hn (Equiv.swap a b (f0 hn)) a b hab) =
            αZ_word hn [.negX (Equiv.swap a b (f0 hn)) a b hab] := rfl
        rw [hα]
        obtain ⟨w', hw', hqw, hevw⟩ := αZ_word_hasNoHH (hn := hn)
          [.negX (Equiv.swap a b (f0 hn)) a b hab] (by intro x hx; simp at hx; subst hx; trivial)
        rw [← hqw]
        change qWord hn (.negNeg c (f0 hn) :: w') = qWord hn [.negX c a b hab]
        apply qWord_sound
        apply zx_complete (fun x hx => by simp at hx; rcases hx with rfl | hx; exact trivial; exact hw' x hx)
          (by intro x hx; simp at hx; subst hx; trivial)
        rw [← List.singleton_append, evalWordP_append, hevw]
        simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one]
        have h1 : (GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.X a b hab).toMat =
            (GenG.X a b hab).toMat * (GenG.neg (f0 hn)).toMat := by
          rw [toMat_X_mul_neg]
        have hneg0 : (GenG.neg (f0 hn)).toMat * (GenG.neg (f0 hn)).toMat = 1 := by
          simpa [GenG.evalWord] using (EqvFig7.derives_a1 (f0 hn)).sound
        calc (GenG.neg c).toMat * (GenG.neg (f0 hn)).toMat *
              ((GenG.neg (f0 hn)).toMat * ((GenG.neg (Equiv.swap a b (f0 hn))).toMat *
                (GenG.X a b hab).toMat) * (GenG.neg (f0 hn)).toMat)
            = (GenG.neg c).toMat * ((GenG.neg (f0 hn)).toMat * (GenG.neg (f0 hn)).toMat) *
              ((GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.X a b hab).toMat) *
              (GenG.neg (f0 hn)).toMat := by simp only [Matrix.mul_assoc]
          _ = (GenG.neg c).toMat * ((GenG.X a b hab).toMat * (GenG.neg (f0 hn)).toMat) *
              (GenG.neg (f0 hn)).toMat := by rw [hneg0, Matrix.mul_one, h1]
          _ = (GenG.neg c).toMat * (GenG.X a b hab).toMat *
              ((GenG.neg (f0 hn)).toMat * (GenG.neg (f0 hn)).toMat) := by simp only [Matrix.mul_assoc]
          _ = (GenG.neg c).toMat * (GenG.X a b hab).toMat := by rw [hneg0, Matrix.mul_one]
      · rfl
      · rfl
    | XX a b c d hab hcd =>
      simp only [GenP.toWordG, φ_cons, φ_nil, mul_one, φGen, gext_mul_def, act, coc,
        Bool.false_and, ↓reduceIte, Bool.xor_self]
      apply GExt.ext
      · change qNX hn (Equiv.swap a b (f0 hn)) a b hab *
          αZ hn (qNX hn (Equiv.swap c d (f0 hn)) c d hcd) * 1 = qXX hn a b c d hab hcd
        rw [mul_one]
        have hα : αZ hn (qNX hn (Equiv.swap c d (f0 hn)) c d hcd) =
            αZ_word hn [.negX (Equiv.swap c d (f0 hn)) c d hcd] := rfl
        rw [hα]
        obtain ⟨w', hw', hqw, hevw⟩ := αZ_word_hasNoHH (hn := hn)
          [.negX (Equiv.swap c d (f0 hn)) c d hcd] (by intro x hx; simp at hx; subst hx; trivial)
        rw [← hqw]
        change qWord hn (.negX (Equiv.swap a b (f0 hn)) a b hab :: w') = qWord hn [.XX a b c d hab hcd]
        apply qWord_sound
        apply zx_complete (fun x hx => by simp at hx; rcases hx with rfl | hx; exact trivial; exact hw' x hx)
          (by intro x hx; simp at hx; subst hx; trivial)
        rw [← List.singleton_append, evalWordP_append, hevw]
        simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one]
        have h1 : (GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.X a b hab).toMat =
            (GenG.X a b hab).toMat * (GenG.neg (f0 hn)).toMat := by
          rw [toMat_X_mul_neg]
        have h2 : (GenG.neg (Equiv.swap c d (f0 hn))).toMat * (GenG.X c d hcd).toMat =
            (GenG.X c d hcd).toMat * (GenG.neg (f0 hn)).toMat := by
          rw [toMat_X_mul_neg]
        have hneg0 : (GenG.neg (f0 hn)).toMat * (GenG.neg (f0 hn)).toMat = 1 := by
          simpa [GenG.evalWord] using (EqvFig7.derives_a1 (f0 hn)).sound
        calc (GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.X a b hab).toMat *
              ((GenG.neg (f0 hn)).toMat * ((GenG.neg (Equiv.swap c d (f0 hn))).toMat *
                (GenG.X c d hcd).toMat) * (GenG.neg (f0 hn)).toMat)
            = ((GenG.X a b hab).toMat * (GenG.neg (f0 hn)).toMat) *
              ((GenG.neg (f0 hn)).toMat * ((GenG.X c d hcd).toMat * (GenG.neg (f0 hn)).toMat) *
                (GenG.neg (f0 hn)).toMat) := by rw [h1, h2]
          _ = (GenG.X a b hab).toMat * ((GenG.neg (f0 hn)).toMat * (GenG.neg (f0 hn)).toMat) *
              (GenG.X c d hcd).toMat * ((GenG.neg (f0 hn)).toMat * (GenG.neg (f0 hn)).toMat) := by
              simp only [Matrix.mul_assoc]
          _ = (GenG.X a b hab).toMat * (GenG.X c d hcd).toMat := by
              rw [hneg0, Matrix.mul_one, Matrix.mul_one]
      · rfl
      · rfl
    | HH a b c d hab hcd =>
      simp only [GenP.toWordG, φ_cons, φ_nil, mul_one, φGen, gext_mul_def, act, coc,
        Bool.and_false, ↓reduceIte, Bool.false_eq_true, Bool.xor_self]
      apply GExt.ext
      · change qHH hn a b (f0 hn) (f1 hn) hab (f01_ne hn) *
          αH hn (qHH hn c d (f0 hn) (f1 hn) hcd (f01_ne hn)) * 1 = qHH hn a b c d hab hcd
        rw [mul_one, αH_qHH_01 c d hcd, qHH_mul_cancel a b c d (f0 hn) (f1 hn) hab hcd (f01_ne hn)]
      · rfl
      · rfl

/-- Helper: `αZ (qWord u) = qWord u * qNN (π⁻¹ f0) f0` for any `HH`-free permutation word `u`. -/
lemma αZ_permWord {u : WordP (2 ^ n)} {π : Equiv.Perm (Fin (2 ^ n))}
    (hu : hasNoHH u) (hπ : evalWordP u = permMat π) :
    αZ hn (qWord hn u) = qWord hn u * qNN hn (π⁻¹ (f0 hn)) (f0 hn) := by
  change αZ_word hn u = qWord hn u * qNN hn (π⁻¹ (f0 hn)) (f0 hn)
  set k := π⁻¹ (f0 hn)
  obtain ⟨w', hw', hqw, hevw⟩ := αZ_word_hasNoHH u hu
  rw [← hqw]
  change qWord hn w' = qWord hn (u ++ [.negNeg k (f0 hn)])
  apply qWord_sound
  apply zx_complete hw' (hasNoHH_append hu (by intro g hg; simp at hg; subst hg; trivial))
  rw [hevw, evalWordP_append, hπ]
  apply Matrix.ext; intro i j
  simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, GenG.evalWord, Matrix.mul_one]
  rw [← Matrix.mul_assoc (permMat π), mul_matNeg_apply, mul_matNeg_apply,
      mul_matNeg_apply, matNeg_mul_apply]
  simp only [permMat, Matrix.of_apply]
  have hk : π k = f0 hn := by simp [k]
  by_cases hij : i = π j
  · subst hij
    have hjk : j = k ↔ π j = f0 hn := by rw [← hk, EmbeddingLike.apply_eq_iff_eq]
    simp [hjk]
  · simp [hij]

/-- **Even-Permutation Equivariance of `φ`** on generators:
conjugating `φGen g` by an `.XX`-only permutation word `u` representing `π` yields
`φGen (permGen π g)`! -/
theorem φ_conj_permGen {u : WordP (2 ^ n)} {π : Equiv.Perm (Fin (2 ^ n))}
    (hu : isXXOnly u) (hπ : evalWordP u = permMat π) (g : GenG (2 ^ n)) :
    φ hn (GenP.embed u) * φGen hn g * (φ hn (GenP.embed u))⁻¹ = φGen hn (EqvFig7.permGen π g) := by
  rw [φ_embed, gext_inv_of_Q]
  have hu_noHH : hasNoHH u := isXXOnly_hasNoHH hu
  have hαZ_inv : αZ hn (qWord hn u)⁻¹ = qNN hn (π⁻¹ (f0 hn)) (f0 hn) * (qWord hn u)⁻¹ := by
    rw [map_inv, αZ_permWord hu_noHH hπ, _root_.mul_inv_rev, qNN_inv]
  cases g with
  | neg a =>
    simp only [φGen, EqvFig7.permGen, gext_mul_def, act, coc, Bool.false_and, Bool.and_false,
      ↓reduceIte, Bool.false_eq_true, Bool.false_xor, Bool.xor_false, mul_one]
    apply GExt.ext
    · rw [hαZ_inv]
      calc qWord hn u * qNN hn a (f0 hn) * (qNN hn (π⁻¹ (f0 hn)) (f0 hn) * (qWord hn u)⁻¹)
          = qWord hn u * (qNN hn a (f0 hn) * qNN hn (f0 hn) (π⁻¹ (f0 hn))) * (qWord hn u)⁻¹ := by
            rw [qNN_symm (π⁻¹ (f0 hn)) (f0 hn)]; group
        _ = qWord hn u * qNN hn a (π⁻¹ (f0 hn)) * (qWord hn u)⁻¹ := by rw [qNN_mul]
        _ = qNN hn (π a) (π (π⁻¹ (f0 hn))) := qNN_conj_perm hu_noHH hπ a (π⁻¹ (f0 hn))
        _ = qNN hn (π a) (f0 hn) := by simp
    · rfl
    · rfl
  | X a b hab =>
    simp only [φGen, EqvFig7.permGen, gext_mul_def, act, coc, Bool.false_and, Bool.and_false,
      ↓reduceIte, Bool.false_eq_true, Bool.false_xor, Bool.xor_false, mul_one]
    apply GExt.ext
    · rw [hαZ_inv]
      have hzx : qNX hn (Equiv.swap a b (f0 hn)) a b hab * qNN hn (π⁻¹ (f0 hn)) (f0 hn) =
          qNX hn (Equiv.swap a b (π⁻¹ (f0 hn))) a b hab := by
        change qWord hn [.negX (Equiv.swap a b (f0 hn)) a b hab, .negNeg (π⁻¹ (f0 hn)) (f0 hn)] =
          qWord hn [.negX (Equiv.swap a b (π⁻¹ (f0 hn))) a b hab]
        apply qWord_sound
        apply zx_complete (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> trivial)
          (by intro x hx; simp at hx; subst hx; trivial)
        simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one]
        have hneg_sq : ∀ x : Fin (2 ^ n), (GenG.neg x).toMat * (GenG.neg x).toMat = 1 := fun x => by
          simpa [GenG.evalWord] using (EqvFig7.derives_a1 x).sound
        calc (GenG.neg (Equiv.swap a b (f0 hn))).toMat *
              ((GenG.X a b hab).toMat * ((GenG.neg (π⁻¹ (f0 hn))).toMat * (GenG.neg (f0 hn)).toMat))
            = (GenG.neg (Equiv.swap a b (f0 hn))).toMat *
              (((GenG.X a b hab).toMat * (GenG.neg (π⁻¹ (f0 hn))).toMat) * (GenG.neg (f0 hn)).toMat) := by
              simp only [Matrix.mul_assoc]
          _ = (GenG.neg (Equiv.swap a b (f0 hn))).toMat *
              (((GenG.neg (Equiv.swap a b (π⁻¹ (f0 hn)))).toMat * (GenG.X a b hab).toMat) *
                (GenG.neg (f0 hn)).toMat) := by rw [toMat_X_mul_neg]
          _ = (GenG.neg (Equiv.swap a b (f0 hn))).toMat *
              (GenG.neg (Equiv.swap a b (π⁻¹ (f0 hn)))).toMat *
              ((GenG.X a b hab).toMat * (GenG.neg (f0 hn)).toMat) := by simp only [Matrix.mul_assoc]
          _ = (GenG.neg (Equiv.swap a b (f0 hn))).toMat *
              (GenG.neg (Equiv.swap a b (π⁻¹ (f0 hn)))).toMat *
              ((GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.X a b hab).toMat) := by
              rw [toMat_X_mul_neg]
          _ = ((GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.neg (Equiv.swap a b (f0 hn))).toMat) *
              (GenG.neg (Equiv.swap a b (π⁻¹ (f0 hn)))).toMat * (GenG.X a b hab).toMat := by
              rw [Matrix.mul_assoc (GenG.neg (Equiv.swap a b (f0 hn))).toMat
                    (GenG.neg (Equiv.swap a b (π⁻¹ (f0 hn)))).toMat,
                  ← Matrix.mul_assoc (GenG.neg (Equiv.swap a b (π⁻¹ (f0 hn)))).toMat
                    (GenG.neg (Equiv.swap a b (f0 hn))).toMat,
                  toMat_neg_comm_neg (Equiv.swap a b (π⁻¹ (f0 hn))) (Equiv.swap a b (f0 hn))]
              simp only [Matrix.mul_assoc]
          _ = (GenG.neg (Equiv.swap a b (π⁻¹ (f0 hn)))).toMat * (GenG.X a b hab).toMat := by
              rw [hneg_sq, Matrix.one_mul]
      have hsw : π (Equiv.swap a b (π⁻¹ (f0 hn))) = Equiv.swap (π a) (π b) (f0 hn) := by
        by_cases h1 : π⁻¹ (f0 hn) = a
        · have h1' : f0 hn = π a := by rw [← h1]; simp
          rw [h1, h1', Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases h2 : π⁻¹ (f0 hn) = b
          · have h2' : f0 hn = π b := by rw [← h2]; simp
            rw [h2, h2', Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have h1' : f0 hn ≠ π a := fun he => h1 (π.injective (by simpa using he))
            have h2' : f0 hn ≠ π b := fun he => h2 (π.injective (by simpa using he))
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
            simp
      calc qWord hn u * qNX hn (Equiv.swap a b (f0 hn)) a b hab *
            (qNN hn (π⁻¹ (f0 hn)) (f0 hn) * (qWord hn u)⁻¹)
          = qWord hn u * (qNX hn (Equiv.swap a b (f0 hn)) a b hab * qNN hn (π⁻¹ (f0 hn)) (f0 hn)) *
            (qWord hn u)⁻¹ := by group
        _ = qWord hn u * qNX hn (Equiv.swap a b (π⁻¹ (f0 hn))) a b hab * (qWord hn u)⁻¹ := by rw [hzx]
        _ = qNX hn (π (Equiv.swap a b (π⁻¹ (f0 hn)))) (π a) (π b) (fun h => hab (π.injective h)) :=
            qNX_conj_perm hu_noHH hπ _ a b hab
        _ = qNX hn (Equiv.swap (π a) (π b) (f0 hn)) (π a) (π b) (fun h => hab (π.injective h)) := by
            rw [hsw]
    · rfl
    · rfl
  | H a b hab =>
    simp only [φGen, EqvFig7.permGen, gext_mul_def, act, coc, Bool.and_false,
      ↓reduceIte, Bool.false_eq_true, Bool.false_xor, Bool.xor_false, mul_one]
    apply GExt.ext
    · have h01 := f01_ne hn
      have hπ01 : π⁻¹ (f0 hn) ≠ π⁻¹ (f1 hn) := fun h => h01 (π⁻¹.injective h)
      have hαH_u : αH hn (qWord hn u) =
          qWord hn u * qHH hn (π⁻¹ (f0 hn)) (π⁻¹ (f1 hn)) (f0 hn) (f1 hn) hπ01 h01 := by
        have h := αH_XX_word (hn := hn) hu hπ (π⁻¹ (f0 hn)) (π⁻¹ (f1 hn)) hπ01
        change αH_word hn u = _
        rw [h]
        have hf0 : π (π⁻¹ (f0 hn)) = f0 hn := by simp
        have hf1 : π (π⁻¹ (f1 hn)) = f1 hn := by simp
        have hself : qHH hn (f0 hn) (f1 hn) (π (π⁻¹ (f0 hn))) (π (π⁻¹ (f1 hn))) h01
            (fun h => hπ01 (π.injective h)) = 1 := by
          simp only [hf0, hf1]; exact qHH_self (f0 hn) (f1 hn) h01
        rw [hself, one_mul]
      have hαH_inv : αH hn (qWord hn u)⁻¹ =
          qHH hn (f0 hn) (f1 hn) (π⁻¹ (f0 hn)) (π⁻¹ (f1 hn)) h01 hπ01 * (qWord hn u)⁻¹ := by
        rw [map_inv, hαH_u, _root_.mul_inv_rev, qHH_inv]
      rw [hαH_inv]
      calc qWord hn u * qHH hn a b (f0 hn) (f1 hn) hab h01 *
            (qHH hn (f0 hn) (f1 hn) (π⁻¹ (f0 hn)) (π⁻¹ (f1 hn)) h01 hπ01 * (qWord hn u)⁻¹)
          = qWord hn u * (qHH hn a b (f0 hn) (f1 hn) hab h01 *
              qHH hn (f0 hn) (f1 hn) (π⁻¹ (f0 hn)) (π⁻¹ (f1 hn)) h01 hπ01) * (qWord hn u)⁻¹ := by group
        _ = qWord hn u * qHH hn a b (π⁻¹ (f0 hn)) (π⁻¹ (f1 hn)) hab hπ01 * (qWord hn u)⁻¹ := by
            rw [qHH_mul_cancel]
        _ = qHH hn (π a) (π b) (π (π⁻¹ (f0 hn))) (π (π⁻¹ (f1 hn)))
              (fun h => hab (π.injective h)) (fun h => hπ01 (π.injective h)) :=
            qHH_conj_perm hu_noHH hπ a b (π⁻¹ (f0 hn)) (π⁻¹ (f1 hn)) hab hπ01
        _ = qHH hn (π a) (π b) (f0 hn) (f1 hn) (fun h => hab (π.injective h)) h01 := by simp
    · rfl
    · rfl

theorem φ_conj_permWord {u : WordP (2 ^ n)} {π : Equiv.Perm (Fin (2 ^ n))}
    (hu : isXXOnly u) (hπ : evalWordP u = permMat π) (w : WordG (2 ^ n)) :
    φ hn (GenP.embed u) * φ hn w * (φ hn (GenP.embed u))⁻¹ = φ hn (EqvFig7.permWord π w) := by
  induction w with
  | nil => simp [EqvFig7.permWord, φ_nil]
  | cons g ws ih =>
    simp only [EqvFig7.permWord, List.map_cons, φ_cons]
    calc φ hn (GenP.embed u) * (φGen hn g * φ hn ws) * (φ hn (GenP.embed u))⁻¹
        = (φ hn (GenP.embed u) * φGen hn g * (φ hn (GenP.embed u))⁻¹) *
          (φ hn (GenP.embed u) * φ hn ws * (φ hn (GenP.embed u))⁻¹) := by group
      _ = φGen hn (EqvFig7.permGen π g) * φ hn (EqvFig7.permWord π ws) := by
          rw [φ_conj_permGen hu hπ g, ih]

/-- Opaque existential wrapper around `canonSigma`: produces an `.XX`-only permutation word
mapping `(f0, f1, f3, f2) ↦ (a, b, c, d)` without exposing `evenTransp4` to unification. -/
lemma exists_XX_perm_4 (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ (u : WordP (2 ^ n)) (π : Equiv.Perm (Fin (2 ^ n))),
      isXXOnly u ∧ evalWordP u = permMat π ∧
      π (f0 hn) = a ∧ π (f1 hn) = b ∧ π (f3 hn) = c ∧ π (f2 hn) = d := by
  have hev := evenTransp4_length_even hn a b c d
  have hmaps := evenTransp4_perm_0132 hn hab hac had hbc hbd hcd
  generalize evenTransp4 hn a b c d = ts at hev hmaps
  exact ⟨pairTransps ts, transpPerm ts,
    pairTransps_isXXOnly ts, evalWordP_pairTransps ts hev,
    hmaps.1, hmaps.2.1, hmaps.2.2.1, hmaps.2.2.2⟩

private lemma φ_d4_star_hK_conj {n : ℕ} (hn : 3 ≤ n) :
    let h01 := f01_ne hn
    let h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
    let h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
    let h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
    let h67 : f6 hn ≠ f7 hn := f_ne_f (by simp [f6_val, f7_val])
    let K := qNX hn (f0 hn) (f0 hn) (f3 hn) h03 * qNX hn (f1 hn) (f1 hn) (f2 hn) h12
    K⁻¹ * qHH hn (f3 hn) (f2 hn) (f7 hn) (f6 hn) h23.symm h67.symm * K =
      qHH hn (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm := by
  intro h01 h03 h12 h23 h67 K
  have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
  have h06 : f0 hn ≠ f6 hn := f_ne_f (by simp [f0_val, f6_val])
  have h07 : f0 hn ≠ f7 hn := f_ne_f (by simp [f0_val, f7_val])
  have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
  have h16 : f1 hn ≠ f6 hn := f_ne_f (by simp [f1_val, f6_val])
  have h17 : f1 hn ≠ f7 hn := f_ne_f (by simp [f1_val, f7_val])
  have h26 : f2 hn ≠ f6 hn := f_ne_f (by simp [f2_val, f6_val])
  have h27 : f2 hn ≠ f7 hn := f_ne_f (by simp [f2_val, f7_val])
  have h36 : f3 hn ≠ f6 hn := f_ne_f (by simp [f3_val, f6_val])
  have h37 : f3 hn ≠ f7 hn := f_ne_f (by simp [f3_val, f7_val])
  set π1 : Equiv.Perm (Fin (2 ^ n)) := Equiv.swap (f0 hn) (f3 hn) * Equiv.swap (f1 hn) (f2 hn)
  have hπ1_2 : π1 (f2 hn) = f1 hn := by
    simp [π1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm h13]
  have hπ1_3 : π1 (f3 hn) = f0 hn := by
    simp [π1, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm, Equiv.swap_apply_right]
  have hπ1_6 : π1 (f6 hn) = f6 hn := by
    simp [π1, Equiv.swap_apply_of_ne_of_ne h16.symm h26.symm,
      Equiv.swap_apply_of_ne_of_ne h06.symm h36.symm]
  have hπ1_7 : π1 (f7 hn) = f7 hn := by
    simp [π1, Equiv.swap_apply_of_ne_of_ne h17.symm h27.symm,
      Equiv.swap_apply_of_ne_of_ne h07.symm h37.symm]
  set wK : WordP (2 ^ n) :=
    [genInv (.negX (f1 hn) (f1 hn) (f2 hn) h12), genInv (.negX (f0 hn) (f0 hn) (f3 hn) h03)]
  have hwK_eq : qWord hn wK = K⁻¹ := by
    change qWord hn [genInv (.negX (f1 hn) (f1 hn) (f2 hn) h12)] *
      qWord hn [genInv (.negX (f0 hn) (f0 hn) (f3 hn) h03)] = _
    simp only [K, _root_.mul_inv_rev]; rfl
  have hwK_noHH : hasNoHH wK := by
    intro g hg; simp [wK, genInv] at hg; rcases hg with rfl | rfl <;> trivial
  rw [← hwK_eq, ← inv_inv K, ← hwK_eq]
  apply qHH_conj_ZX hwK_noHH (f3 hn) (f2 hn) (f7 hn) (f6 hn) (f0 hn) (f1 hn) (f7 hn) (f6 hn)
    h23.symm h37 h36 h27 h26 h67.symm h01 h07 h06 h17 h16 h67.symm
  have hneg_sq : ∀ x : Fin (2 ^ n), (GenG.neg x).toMat * (GenG.neg x).toMat = 1 := fun x => by
    simpa [GenG.evalWord] using (EqvFig7.derives_a1 x).sound
  have hdisj : Equiv.swap (f0 hn) (f3 hn) * Equiv.swap (f1 hn) (f2 hn) =
      Equiv.swap (f1 hn) (f2 hn) * Equiv.swap (f0 hn) (f3 hn) := by
    ext y
    by_cases hy0 : y = f0 hn
    · subst hy0; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02,
        Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
    · by_cases hy3 : y = f3 hn
      · subst hy3; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02,
          Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
      · by_cases hy1 : y = f1 hn
        · subst hy1; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01.symm h13,
            Equiv.swap_apply_of_ne_of_ne h02.symm h23]
        · by_cases hy2 : y = f2 hn
          · subst hy2; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm h13,
              Equiv.swap_apply_of_ne_of_ne h02.symm h23]
          · simp [Equiv.swap_apply_of_ne_of_ne hy0 hy3, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
  have hX_comm : (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.X (f0 hn) (f3 hn) h03).toMat =
      permMat π1 := by
    rw [matX_eq_permMat, matX_eq_permMat, ← permMat_mul, ← hdisj]
  have hπ1_inv : π1⁻¹ = π1 := by
    have hsq : π1 * π1 = 1 := by
      have : π1 * π1 = (Equiv.swap (f0 hn) (f3 hn) * Equiv.swap (f0 hn) (f3 hn)) *
          (Equiv.swap (f1 hn) (f2 hn) * Equiv.swap (f1 hn) (f2 hn)) := by
        dsimp only [π1]
        calc Equiv.swap (f0 hn) (f3 hn) * Equiv.swap (f1 hn) (f2 hn) *
              (Equiv.swap (f0 hn) (f3 hn) * Equiv.swap (f1 hn) (f2 hn))
            = Equiv.swap (f0 hn) (f3 hn) * (Equiv.swap (f1 hn) (f2 hn) *
              Equiv.swap (f0 hn) (f3 hn)) * Equiv.swap (f1 hn) (f2 hn) := by group
          _ = Equiv.swap (f0 hn) (f3 hn) * (Equiv.swap (f0 hn) (f3 hn) *
              Equiv.swap (f1 hn) (f2 hn)) * Equiv.swap (f1 hn) (f2 hn) := by rw [← hdisj]
          _ = _ := by group
      rw [this]; simp
    exact (eq_inv_of_mul_eq_one_left hsq).symm
  have hwK_fac : evalWordP wK = (GenG.neg (f2 hn)).toMat * (GenG.neg (f3 hn)).toMat * permMat π1 := by
    have h1 : (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.neg (f3 hn)).toMat =
        (GenG.neg (f3 hn)).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat := by
      rw [toMat_X_mul_neg, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
    simp only [wK, genInv, Equiv.swap_apply_left, evalWordP, GenP.evalWord, GenP.embed_cons,
      GenP.embed_nil, GenP.toWordG, List.append_nil, List.cons_append, List.nil_append,
      GenG.evalWord, Matrix.mul_one]
    calc (GenG.neg (f2 hn)).toMat * ((GenG.X (f1 hn) (f2 hn) h12).toMat *
          ((GenG.neg (f3 hn)).toMat * (GenG.X (f0 hn) (f3 hn) h03).toMat))
        = (GenG.neg (f2 hn)).toMat * ((GenG.X (f1 hn) (f2 hn) h12).toMat *
          (GenG.neg (f3 hn)).toMat) * (GenG.X (f0 hn) (f3 hn) h03).toMat := by
          simp only [Matrix.mul_assoc]
      _ = (GenG.neg (f2 hn)).toMat * ((GenG.neg (f3 hn)).toMat *
          (GenG.X (f1 hn) (f2 hn) h12).toMat) * (GenG.X (f0 hn) (f3 hn) h03).toMat := by rw [h1]
      _ = (GenG.neg (f2 hn)).toMat * (GenG.neg (f3 hn)).toMat *
          ((GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.X (f0 hn) (f3 hn) h03).toMat) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hX_comm]
  have hwK_inv_fac : evalWordP (wordInv wK) =
      permMat π1 * ((GenG.neg (f3 hn)).toMat * (GenG.neg (f2 hn)).toMat) := by
    have h1 : (GenG.neg (f0 hn)).toMat * (GenG.X (f0 hn) (f3 hn) h03).toMat =
        (GenG.X (f0 hn) (f3 hn) h03).toMat * (GenG.neg (f3 hn)).toMat := by
      rw [toMat_X_mul_neg, Equiv.swap_apply_right]
    have h2 : (GenG.neg (f1 hn)).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat =
        (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.neg (f2 hn)).toMat := by
      rw [toMat_X_mul_neg, Equiv.swap_apply_right]
    have h3 : (GenG.neg (f3 hn)).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat =
        (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.neg (f3 hn)).toMat := by
      rw [toMat_X_mul_neg, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
    have hX03_12 : (GenG.X (f0 hn) (f3 hn) h03).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat =
        permMat π1 := by
      rw [matX_eq_permMat, matX_eq_permMat, ← permMat_mul]
    have hinv_eq : wordInv wK =
        [.negX (f0 hn) (f0 hn) (f3 hn) h03, .negX (f1 hn) (f1 hn) (f2 hn) h12] := by
      simp [wK, wordInv, genInv, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [hinv_eq]
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one]
    calc (GenG.neg (f0 hn)).toMat * ((GenG.X (f0 hn) (f3 hn) h03).toMat *
          ((GenG.neg (f1 hn)).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat))
        = ((GenG.neg (f0 hn)).toMat * (GenG.X (f0 hn) (f3 hn) h03).toMat) *
          ((GenG.neg (f1 hn)).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat) := by
          simp only [Matrix.mul_assoc]
      _ = ((GenG.X (f0 hn) (f3 hn) h03).toMat * (GenG.neg (f3 hn)).toMat) *
          ((GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.neg (f2 hn)).toMat) := by rw [h1, h2]
      _ = (GenG.X (f0 hn) (f3 hn) h03).toMat * ((GenG.neg (f3 hn)).toMat *
          (GenG.X (f1 hn) (f2 hn) h12).toMat) * (GenG.neg (f2 hn)).toMat := by
          simp only [Matrix.mul_assoc]
      _ = (GenG.X (f0 hn) (f3 hn) h03).toMat * ((GenG.X (f1 hn) (f2 hn) h12).toMat *
          (GenG.neg (f3 hn)).toMat) * (GenG.neg (f2 hn)).toMat := by rw [h3]
      _ = ((GenG.X (f0 hn) (f3 hn) h03).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat) *
          ((GenG.neg (f3 hn)).toMat * (GenG.neg (f2 hn)).toMat) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hX03_12]
  have hπ1_HH : permMat π1 *
      ((GenG.H (f3 hn) (f2 hn) h23.symm).toMat * (GenG.H (f7 hn) (f6 hn) h67.symm).toMat) *
      permMat π1 =
      (GenG.H (f0 hn) (f1 hn) h01).toMat * (GenG.H (f7 hn) (f6 hn) h67.symm).toMat := by
    have h1 : permMat π1 * (GenG.H (f3 hn) (f2 hn) h23.symm).toMat * permMat π1 =
        (GenG.H (f0 hn) (f1 hn) h01).toMat := by
      simpa only [hπ1_inv, hπ1_3, hπ1_2] using
        permMat_conj_H π1 (f3 hn) (f2 hn) h23.symm
    have h2 : permMat π1 * (GenG.H (f7 hn) (f6 hn) h67.symm).toMat * permMat π1 =
        (GenG.H (f7 hn) (f6 hn) h67.symm).toMat := by
      simpa only [hπ1_inv, hπ1_7, hπ1_6] using
        permMat_conj_H π1 (f7 hn) (f6 hn) h67.symm
    have hsq : permMat π1 * permMat π1 = 1 := by
      rw [← permMat_mul]
      nth_rw 2 [← hπ1_inv]
      rw [mul_inv_cancel, permMat_one]
    calc permMat π1 * ((GenG.H (f3 hn) (f2 hn) h23.symm).toMat *
          (GenG.H (f7 hn) (f6 hn) h67.symm).toMat) * permMat π1
        = permMat π1 * (GenG.H (f3 hn) (f2 hn) h23.symm).toMat * (permMat π1 * permMat π1) *
          (GenG.H (f7 hn) (f6 hn) h67.symm).toMat * permMat π1 := by
          rw [hsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (permMat π1 * (GenG.H (f3 hn) (f2 hn) h23.symm).toMat * permMat π1) *
          (permMat π1 * (GenG.H (f7 hn) (f6 hn) h67.symm).toMat * permMat π1) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h2]
  have h2_01 := toMat_neg_comm_H (f2 hn) (f0 hn) (f1 hn) h01 h02.symm h12.symm
  have h3_01 := toMat_neg_comm_H (f3 hn) (f0 hn) (f1 hn) h01 h03.symm h13.symm
  have h2_76 := toMat_neg_comm_H (f2 hn) (f7 hn) (f6 hn) h67.symm h27 h26
  have h3_76 := toMat_neg_comm_H (f3 hn) (f7 hn) (f6 hn) h67.symm h37 h36
  rw [evalWordP_append, evalWordP_append, hwK_fac, hwK_inv_fac]
  simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, GenG.evalWord, Matrix.mul_one]
  calc (GenG.neg (f2 hn)).toMat * (GenG.neg (f3 hn)).toMat * permMat π1 *
        ((GenG.H (f3 hn) (f2 hn) h23.symm).toMat * (GenG.H (f7 hn) (f6 hn) h67.symm).toMat) *
        (permMat π1 * ((GenG.neg (f3 hn)).toMat * (GenG.neg (f2 hn)).toMat))
      = (GenG.neg (f2 hn)).toMat * (GenG.neg (f3 hn)).toMat *
        (permMat π1 * ((GenG.H (f3 hn) (f2 hn) h23.symm).toMat *
          (GenG.H (f7 hn) (f6 hn) h67.symm).toMat) * permMat π1) *
        ((GenG.neg (f3 hn)).toMat * (GenG.neg (f2 hn)).toMat) := by
        simp only [Matrix.mul_assoc]
    _ = (GenG.neg (f2 hn)).toMat * ((GenG.neg (f3 hn)).toMat * (GenG.H (f0 hn) (f1 hn) h01).toMat) *
        (GenG.H (f7 hn) (f6 hn) h67.symm).toMat *
        (GenG.neg (f3 hn)).toMat * (GenG.neg (f2 hn)).toMat := by
        rw [hπ1_HH]; simp only [Matrix.mul_assoc]
    _ = (GenG.neg (f2 hn)).toMat * (GenG.H (f0 hn) (f1 hn) h01).toMat *
        ((GenG.neg (f3 hn)).toMat * (GenG.H (f7 hn) (f6 hn) h67.symm).toMat) *
        (GenG.neg (f3 hn)).toMat * (GenG.neg (f2 hn)).toMat := by
        rw [h3_01]; simp only [Matrix.mul_assoc]
    _ = ((GenG.neg (f2 hn)).toMat * (GenG.H (f0 hn) (f1 hn) h01).toMat) *
        (GenG.H (f7 hn) (f6 hn) h67.symm).toMat *
        ((GenG.neg (f3 hn)).toMat * (GenG.neg (f3 hn)).toMat) * (GenG.neg (f2 hn)).toMat := by
        rw [h3_76]; simp only [Matrix.mul_assoc]
    _ = (GenG.H (f0 hn) (f1 hn) h01).toMat *
        ((GenG.neg (f2 hn)).toMat * (GenG.H (f7 hn) (f6 hn) h67.symm).toMat) *
        (GenG.neg (f2 hn)).toMat := by
        rw [hneg_sq, Matrix.mul_one, h2_01]; simp only [Matrix.mul_assoc]
    _ = (GenG.H (f0 hn) (f1 hn) h01).toMat * (GenG.H (f7 hn) (f6 hn) h67.symm).toMat *
        ((GenG.neg (f2 hn)).toMat * (GenG.neg (f2 hn)).toMat) := by
        rw [h2_76]; simp only [Matrix.mul_assoc]
    _ = (GenG.H (f0 hn) (f1 hn) h01).toMat * (GenG.H (f7 hn) (f6 hn) h67.symm).toMat := by
        rw [hneg_sq, Matrix.mul_one]

private lemma φ_d4_star_step3 {n : ℕ} (hn : 3 ≤ n) :
    let h01 := f01_ne hn
    let h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
    let h04 : f0 hn ≠ f4 hn := f_ne_f (by simp [f0_val, f4_val])
    let h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
    let h15 : f1 hn ≠ f5 hn := f_ne_f (by simp [f1_val, f5_val])
    let h67 : f6 hn ≠ f7 hn := f_ne_f (by simp [f6_val, f7_val])
    let C := qHH hn (f0 hn) (f4 hn) (f1 hn) (f5 hn) h04 h15
    let Z01 := qNN hn (f0 hn) (f1 hn)
    let H76 := qHH hn (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm
    let g2 := qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12
    H76 * (g2 * C * H76 * Z01 * C * g2) = (g2 * C * H76 * Z01 * C * g2) * H76 := by
  intro h01 h03 h04 h12 h15 h67 C Z01 H76 g2
  have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
  have h05 : f0 hn ≠ f5 hn := f_ne_f (by simp [f0_val, f5_val])
  have h06 : f0 hn ≠ f6 hn := f_ne_f (by simp [f0_val, f6_val])
  have h07 : f0 hn ≠ f7 hn := f_ne_f (by simp [f0_val, f7_val])
  have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
  have h14 : f1 hn ≠ f4 hn := f_ne_f (by simp [f1_val, f4_val])
  have h16 : f1 hn ≠ f6 hn := f_ne_f (by simp [f1_val, f6_val])
  have h17 : f1 hn ≠ f7 hn := f_ne_f (by simp [f1_val, f7_val])
  have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
  have h24 : f2 hn ≠ f4 hn := f_ne_f (by simp [f2_val, f4_val])
  have h25 : f2 hn ≠ f5 hn := f_ne_f (by simp [f2_val, f5_val])
  have h26 : f2 hn ≠ f6 hn := f_ne_f (by simp [f2_val, f6_val])
  have h27 : f2 hn ≠ f7 hn := f_ne_f (by simp [f2_val, f7_val])
  have h34 : f3 hn ≠ f4 hn := f_ne_f (by simp [f3_val, f4_val])
  have h35 : f3 hn ≠ f5 hn := f_ne_f (by simp [f3_val, f5_val])
  have h36 : f3 hn ≠ f6 hn := f_ne_f (by simp [f3_val, f6_val])
  have h37 : f3 hn ≠ f7 hn := f_ne_f (by simp [f3_val, f7_val])
  have h45 : f4 hn ≠ f5 hn := f_ne_f (by simp [f4_val, f5_val])
  have h46 : f4 hn ≠ f6 hn := f_ne_f (by simp [f4_val, f6_val])
  have h47 : f4 hn ≠ f7 hn := f_ne_f (by simp [f4_val, f7_val])
  have h56 : f5 hn ≠ f6 hn := f_ne_f (by simp [f5_val, f6_val])
  have h57 : f5 hn ≠ f7 hn := f_ne_f (by simp [f5_val, f7_val])
  set g3 := qHH hn (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25
  set g4 := qHH hn (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45
  set g5 := qHH hn (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45
  set g6 := qNN hn (f2 hn) (f3 hn)
  set H3276 := qHH hn (f3 hn) (f2 hn) (f7 hn) (f6 hn) h23.symm h67.symm
  have heq46 : H76 * g2 * g3 * g4 * g5 * g6 * g3 * g2 = g2 * g3 * g6 * g5 * g4 * g3 * g2 * H76 := by
    have he := qWord_sound (EqvFig8.eq46 (hn := hn) (M := canonM n hn))
    change qWord hn [.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm,
        .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
        .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
        .HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45,
        .HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45,
        .negNeg (f2 hn) (f3 hn),
        .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
        .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12] =
      qWord hn [.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
        .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
        .negNeg (f2 hn) (f3 hn),
        .HH (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45,
        .HH (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45,
        .HH (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25,
        .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
        .HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm] at he
    simp only [qWord_cons, qWord_nil, mul_one] at he
    simpa only [H76, g2, g3, g4, g5, g6, qHH, qNN, mul_assoc] using he
  have hg45 : g4 * g5 = H3276 := by
    have hsym := qHH_symm_distinct (hn := hn) (f7 hn) (f6 hn) (f4 hn) (f5 hn)
      h67.symm h47.symm h57.symm h46.symm h56.symm h45
    change qHH hn (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45 *
      qHH hn (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45 = _
    rw [hsym, qHH_mul_cancel]
  have hg54 : g5 * g4 = H3276 := by
    have hsym1 := qHH_symm_distinct (hn := hn) (f3 hn) (f2 hn) (f4 hn) (f5 hn)
      h23.symm h34 h35 h24 h25 h45
    have hsym2 := qHH_symm_distinct (hn := hn) (f7 hn) (f6 hn) (f3 hn) (f2 hn)
      h67.symm h37.symm h27.symm h36.symm h26.symm h23.symm
    change qHH hn (f7 hn) (f6 hn) (f4 hn) (f5 hn) h67.symm h45 *
      qHH hn (f3 hn) (f2 hn) (f4 hn) (f5 hn) h23.symm h45 = _
    rw [hsym1, qHH_mul_cancel, hsym2]
  have hg6_H : g6 * H3276 = H3276 * g6 := by
    have hsym := qHH_symm_distinct (hn := hn) (f3 hn) (f2 hn) (f7 hn) (f6 hn)
      h23.symm h37 h36 h27 h26 h67.symm
    dsimp only [g6, H3276]
    rw [hsym, qNN_symm (f2 hn) (f3 hn)]
    exact qNN_comm_qHH_same (f7 hn) (f6 hn) (f3 hn) (f2 hn) h67.symm h37.symm h27.symm h36.symm h26.symm h23.symm
  have hg2_sq : g2 * g2 = 1 :=
    qHH_sq_distinct (hn := hn) (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h01 h02 h13.symm h23.symm h12
  have hcomm_step2 : (g2 * H76 * g2) * (g3 * H3276 * g6 * g3) =
      (g3 * H3276 * g6 * g3) * (g2 * H76 * g2) := by
    have h46' : H76 * (g2 * g3 * H3276 * g6 * g3 * g2) = (g2 * g3 * H3276 * g6 * g3 * g2) * H76 := by
      calc H76 * (g2 * g3 * H3276 * g6 * g3 * g2)
          = H76 * g2 * g3 * (g4 * g5) * g6 * g3 * g2 := by rw [hg45]; group
        _ = H76 * g2 * g3 * g4 * g5 * g6 * g3 * g2 := by group
        _ = g2 * g3 * g6 * g5 * g4 * g3 * g2 * H76 := heq46
        _ = g2 * g3 * (g6 * (g5 * g4)) * g3 * g2 * H76 := by group
        _ = g2 * g3 * (g6 * H3276) * g3 * g2 * H76 := by rw [hg54]
        _ = g2 * g3 * (H3276 * g6) * g3 * g2 * H76 := by rw [hg6_H]
        _ = (g2 * g3 * H3276 * g6 * g3 * g2) * H76 := by group
    have hm := congrArg (fun x => g2 * x * g2) h46'
    calc (g2 * H76 * g2) * (g3 * H3276 * g6 * g3)
        = g2 * H76 * g2 * g3 * H3276 * g6 * g3 * (g2 * g2) := by rw [hg2_sq, mul_one]; group
      _ = g2 * (H76 * (g2 * g3 * H3276 * g6 * g3 * g2)) * g2 := by group
      _ = g2 * ((g2 * g3 * H3276 * g6 * g3 * g2) * H76) * g2 := hm
      _ = (g2 * g2) * g3 * H3276 * g6 * g3 * (g2 * H76 * g2) := by group
      _ = (g3 * H3276 * g6 * g3) * (g2 * H76 * g2) := by rw [hg2_sq, one_mul]
  set P := qXX hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12
  set π1 : Equiv.Perm (Fin (2 ^ n)) := Equiv.swap (f0 hn) (f3 hn) * Equiv.swap (f1 hn) (f2 hn)
  have hP_noHH : hasNoHH ([.XX (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12] : WordP (2 ^ n)) := by
    intro g hg; simp at hg; subst hg; trivial
  have hP_mat : evalWordP [.XX (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12] = permMat π1 :=
    evalWordP_XX_eq_permMat (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12
  have hπ1_0 : π1 (f0 hn) = f3 hn := by
    simp [π1, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
  have hπ1_1 : π1 (f1 hn) = f2 hn := by
    simp [π1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h23]
  have hπ1_2 : π1 (f2 hn) = f1 hn := by
    simp [π1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm h13]
  have hπ1_3 : π1 (f3 hn) = f0 hn := by
    simp [π1, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm, Equiv.swap_apply_right]
  have hπ1_4 : π1 (f4 hn) = f4 hn := by
    simp [π1, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm,
      Equiv.swap_apply_of_ne_of_ne h04.symm h34.symm]
  have hπ1_5 : π1 (f5 hn) = f5 hn := by
    simp [π1, Equiv.swap_apply_of_ne_of_ne h15.symm h25.symm,
      Equiv.swap_apply_of_ne_of_ne h05.symm h35.symm]
  have hπ1_6 : π1 (f6 hn) = f6 hn := by
    simp [π1, Equiv.swap_apply_of_ne_of_ne h16.symm h26.symm,
      Equiv.swap_apply_of_ne_of_ne h06.symm h36.symm]
  have hπ1_7 : π1 (f7 hn) = f7 hn := by
    simp [π1, Equiv.swap_apply_of_ne_of_ne h17.symm h27.symm,
      Equiv.swap_apply_of_ne_of_ne h07.symm h37.symm]
  have hP_g3 : P * g3 * P⁻¹ = C := by
    simpa only [P, qXX, qGen, g3, C, hπ1_3, hπ1_4, hπ1_2, hπ1_5] using
      qHH_conj_perm hP_noHH hP_mat (f3 hn) (f4 hn) (f2 hn) (f5 hn) h34 h25
  have hP_H3276 : P * H3276 * P⁻¹ = H76 := by
    simpa only [P, qXX, qGen, H3276, H76, hπ1_3, hπ1_2, hπ1_7, hπ1_6] using
      qHH_conj_perm hP_noHH hP_mat (f3 hn) (f2 hn) (f7 hn) (f6 hn) h23.symm h67.symm
  have hP_g6 : P * g6 * P⁻¹ = Z01 := by
    have h := qNN_conj_perm (hn := hn) hP_noHH hP_mat (f2 hn) (f3 hn)
    simp only [hπ1_2, hπ1_3] at h
    exact h.trans (qNN_symm (f1 hn) (f0 hn))
  have hP_g2 : P * g2 * P⁻¹ = qHH hn (f3 hn) (f0 hn) (f2 hn) (f1 hn) h03.symm h12.symm := by
    simpa only [P, qXX, qGen, g2, hπ1_0, hπ1_3, hπ1_1, hπ1_2] using
      qHH_conj_perm hP_noHH hP_mat (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12
  have hP_H76 : P * H76 * P⁻¹ = H3276 := by
    simpa only [P, qXX, qGen, H76, H3276, hπ1_0, hπ1_1, hπ1_7, hπ1_6] using
      qHH_conj_perm hP_noHH hP_mat (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm
  have hP_g2H76g2 : P * (g2 * H76 * g2) * P⁻¹ = g2 * H76 * g2 := by
    set K := qNX hn (f0 hn) (f0 hn) (f3 hn) h03 * qNX hn (f1 hn) (f1 hn) (f2 hn) h12
    have h3021_eq : qHH hn (f3 hn) (f0 hn) (f2 hn) (f1 hn) h03.symm h12.symm = K * g2 := by
      have hL1 := qHH_flip_left (hn := hn) (f0 hn) (f3 hn) (f2 hn) (f1 hn) h03 h12.symm
      have hS1 := qHH_symm_distinct (hn := hn) (f0 hn) (f3 hn) (f2 hn) (f1 hn)
        h03 h02 h01 h23.symm h13.symm h12.symm
      have hL2 := qHH_flip_left (hn := hn) (f1 hn) (f2 hn) (f0 hn) (f3 hn) h12 h03
      have hS2 := qHH_symm_distinct (hn := hn) (f1 hn) (f2 hn) (f0 hn) (f3 hn)
        h12 h01.symm h13 h02.symm h23 h03
      calc qHH hn (f3 hn) (f0 hn) (f2 hn) (f1 hn) h03.symm h12.symm
          = qNX hn (f0 hn) (f0 hn) (f3 hn) h03 *
            qHH hn (f0 hn) (f3 hn) (f2 hn) (f1 hn) h03 h12.symm := hL1
        _ = qNX hn (f0 hn) (f0 hn) (f3 hn) h03 *
            qHH hn (f2 hn) (f1 hn) (f0 hn) (f3 hn) h12.symm h03 := by rw [hS1]
        _ = qNX hn (f0 hn) (f0 hn) (f3 hn) h03 *
            (qNX hn (f1 hn) (f1 hn) (f2 hn) h12 *
             qHH hn (f1 hn) (f2 hn) (f0 hn) (f3 hn) h12 h03) := by rw [hL2]
        _ = K * g2 := by rw [hS2]; dsimp only [K, g2]; group
    have h3021_inv : (qHH hn (f3 hn) (f0 hn) (f2 hn) (f1 hn) h03.symm h12.symm)⁻¹ =
        qHH hn (f3 hn) (f0 hn) (f2 hn) (f1 hn) h03.symm h12.symm :=
      (eq_inv_of_mul_eq_one_left (qHH_sq_distinct (hn := hn) (f3 hn) (f0 hn) (f2 hn) (f1 hn)
        h03.symm h23.symm h13.symm h02 h01 h12.symm)).symm
    have hg2_inv : g2⁻¹ = g2 := (eq_inv_of_mul_eq_one_left hg2_sq).symm
    have h3021_eq' : qHH hn (f3 hn) (f0 hn) (f2 hn) (f1 hn) h03.symm h12.symm = g2 * K⁻¹ := by
      have h := congrArg (·⁻¹) h3021_eq
      rw [h3021_inv, _root_.mul_inv_rev, hg2_inv] at h
      exact h
    have hK_conj : K⁻¹ * H3276 * K = H76 := φ_d4_star_hK_conj hn
    calc P * (g2 * H76 * g2) * P⁻¹
        = (P * g2 * P⁻¹) * (P * H76 * P⁻¹) * (P * g2 * P⁻¹) := by group
      _ = qHH hn (f3 hn) (f0 hn) (f2 hn) (f1 hn) h03.symm h12.symm * H3276 *
          qHH hn (f3 hn) (f0 hn) (f2 hn) (f1 hn) h03.symm h12.symm := by rw [hP_g2, hP_H76]
      _ = (g2 * K⁻¹) * H3276 * (K * g2) := by nth_rw 1 [h3021_eq']; rw [h3021_eq]
      _ = g2 * (K⁻¹ * H3276 * K) * g2 := by group
      _ = g2 * H76 * g2 := by rw [hK_conj]
  have hP_W : P * (g3 * H3276 * g6 * g3) * P⁻¹ = C * H76 * Z01 * C := by
    calc P * (g3 * H3276 * g6 * g3) * P⁻¹
        = (P * g3 * P⁻¹) * (P * H3276 * P⁻¹) * (P * g6 * P⁻¹) * (P * g3 * P⁻¹) := by group
      _ = C * H76 * Z01 * C := by rw [hP_g3, hP_H3276, hP_g6]
  have h1 : (g2 * H76 * g2) * (C * H76 * Z01 * C) = (C * H76 * Z01 * C) * (g2 * H76 * g2) := by
    rw [← hP_g2H76g2, ← hP_W]
    calc (P * (g2 * H76 * g2) * P⁻¹) * (P * (g3 * H3276 * g6 * g3) * P⁻¹)
        = P * ((g2 * H76 * g2) * (g3 * H3276 * g6 * g3)) * P⁻¹ := by group
      _ = P * ((g3 * H3276 * g6 * g3) * (g2 * H76 * g2)) * P⁻¹ := by rw [hcomm_step2]
      _ = (P * (g3 * H3276 * g6 * g3) * P⁻¹) * (P * (g2 * H76 * g2) * P⁻¹) := by group
  have h2 := congrArg (fun x => g2 * x * g2) h1
  calc H76 * (g2 * C * H76 * Z01 * C * g2)
      = (g2 * g2) * H76 * g2 * C * H76 * Z01 * C * g2 := by rw [hg2_sq, one_mul]; group
    _ = g2 * ((g2 * H76 * g2) * (C * H76 * Z01 * C)) * g2 := by group
    _ = g2 * ((C * H76 * Z01 * C) * (g2 * H76 * g2)) * g2 := h2
    _ = g2 * C * H76 * Z01 * C * g2 * H76 * (g2 * g2) := by group
    _ = (g2 * C * H76 * Z01 * C * g2) * H76 := by rw [hg2_sq, mul_one]

private lemma φ_d4_star_comm {n : ℕ} (hn : 3 ≤ n) :
    let h01 := f01_ne hn
    let h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
    let h04 : f0 hn ≠ f4 hn := f_ne_f (by simp [f0_val, f4_val])
    let h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
    let h15 : f1 hn ≠ f5 hn := f_ne_f (by simp [f1_val, f5_val])
    let h67 : f6 hn ≠ f7 hn := f_ne_f (by simp [f6_val, f7_val])
    let B := qHH hn (f0 hn) (f2 hn) (f1 hn) (f3 hn) h02 h13
    let C := qHH hn (f0 hn) (f4 hn) (f1 hn) (f5 hn) h04 h15
    let Z01 := qNN hn (f0 hn) (f1 hn)
    let H67 := qHH hn (f0 hn) (f1 hn) (f6 hn) (f7 hn) h01 h67
    H67 * B * C * H67 * Z01 * C * B = B * C * Z01 * H67 * C * B * H67 := by
  intro h01 h02 h04 h13 h15 h67 B C Z01 H67
  have h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
  have h06 : f0 hn ≠ f6 hn := f_ne_f (by simp [f0_val, f6_val])
  have h07 : f0 hn ≠ f7 hn := f_ne_f (by simp [f0_val, f7_val])
  have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
  have h16 : f1 hn ≠ f6 hn := f_ne_f (by simp [f1_val, f6_val])
  have h17 : f1 hn ≠ f7 hn := f_ne_f (by simp [f1_val, f7_val])
  have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
  have h24 : f2 hn ≠ f4 hn := f_ne_f (by simp [f2_val, f4_val])
  have h25 : f2 hn ≠ f5 hn := f_ne_f (by simp [f2_val, f5_val])
  have h26 : f2 hn ≠ f6 hn := f_ne_f (by simp [f2_val, f6_val])
  have h27 : f2 hn ≠ f7 hn := f_ne_f (by simp [f2_val, f7_val])
  have h34 : f3 hn ≠ f4 hn := f_ne_f (by simp [f3_val, f4_val])
  have h35 : f3 hn ≠ f5 hn := f_ne_f (by simp [f3_val, f5_val])
  have h36 : f3 hn ≠ f6 hn := f_ne_f (by simp [f3_val, f6_val])
  have h37 : f3 hn ≠ f7 hn := f_ne_f (by simp [f3_val, f7_val])
  have h46 : f4 hn ≠ f6 hn := f_ne_f (by simp [f4_val, f6_val])
  have h47 : f4 hn ≠ f7 hn := f_ne_f (by simp [f4_val, f7_val])
  have h56 : f5 hn ≠ f6 hn := f_ne_f (by simp [f5_val, f6_val])
  have h57 : f5 hn ≠ f7 hn := f_ne_f (by simp [f5_val, f7_val])
  set H76 := qHH hn (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm
  set g2 := qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12
  have hZ01_H67 : Z01 * H67 = H67 * Z01 := by
    have hsym := qHH_symm_distinct (hn := hn) (f0 hn) (f1 hn) (f6 hn) (f7 hn) h01 h06 h07 h16 h17 h67
    dsimp only [Z01, H67]
    rw [hsym]
    exact qNN_comm_qHH_same (f6 hn) (f7 hn) (f0 hn) (f1 hn) h67 h06.symm h16.symm h07.symm h17.symm h01
  have hcomm_step3 : H76 * (g2 * C * H76 * Z01 * C * g2) =
      (g2 * C * H76 * Z01 * C * g2) * H76 := φ_d4_star_step3 hn
  set Qp := qXX hn (f2 hn) (f3 hn) (f6 hn) (f7 hn) h23 h67
  set π2 : Equiv.Perm (Fin (2 ^ n)) := Equiv.swap (f2 hn) (f3 hn) * Equiv.swap (f6 hn) (f7 hn)
  have hQ_noHH : hasNoHH ([.XX (f2 hn) (f3 hn) (f6 hn) (f7 hn) h23 h67] : WordP (2 ^ n)) := by
    intro g hg; simp at hg; subst hg; trivial
  have hQ_mat : evalWordP [.XX (f2 hn) (f3 hn) (f6 hn) (f7 hn) h23 h67] = permMat π2 :=
    evalWordP_XX_eq_permMat (f2 hn) (f3 hn) (f6 hn) (f7 hn) h23 h67
  have hπ2_0 : π2 (f0 hn) = f0 hn := by
    simp [π2, Equiv.swap_apply_of_ne_of_ne h06 h07, Equiv.swap_apply_of_ne_of_ne h02 h03]
  have hπ2_1 : π2 (f1 hn) = f1 hn := by
    simp [π2, Equiv.swap_apply_of_ne_of_ne h16 h17, Equiv.swap_apply_of_ne_of_ne h12 h13]
  have hπ2_2 : π2 (f2 hn) = f3 hn := by
    simp [π2, Equiv.swap_apply_of_ne_of_ne h26 h27, Equiv.swap_apply_left]
  have hπ2_3 : π2 (f3 hn) = f2 hn := by
    simp [π2, Equiv.swap_apply_of_ne_of_ne h36 h37, Equiv.swap_apply_right]
  have hπ2_4 : π2 (f4 hn) = f4 hn := by
    simp [π2, Equiv.swap_apply_of_ne_of_ne h46 h47, Equiv.swap_apply_of_ne_of_ne h24.symm h34.symm]
  have hπ2_5 : π2 (f5 hn) = f5 hn := by
    simp [π2, Equiv.swap_apply_of_ne_of_ne h56 h57, Equiv.swap_apply_of_ne_of_ne h25.symm h35.symm]
  have hπ2_6 : π2 (f6 hn) = f7 hn := by
    simp [π2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h27.symm h37.symm]
  have hπ2_7 : π2 (f7 hn) = f6 hn := by
    simp [π2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h26.symm h36.symm]
  have hQ_H76 : Qp * H76 * Qp⁻¹ = H67 := by
    simpa only [Qp, qXX, qGen, H76, H67, hπ2_0, hπ2_1, hπ2_7, hπ2_6] using
      qHH_conj_perm hQ_noHH hQ_mat (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm
  have hQ_g2 : Qp * g2 * Qp⁻¹ = B := by
    simpa only [Qp, qXX, qGen, g2, B, hπ2_0, hπ2_3, hπ2_1, hπ2_2] using
      qHH_conj_perm hQ_noHH hQ_mat (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12
  have hQ_C : Qp * C * Qp⁻¹ = C := by
    simpa only [Qp, qXX, qGen, C, hπ2_0, hπ2_4, hπ2_1, hπ2_5] using
      qHH_conj_perm hQ_noHH hQ_mat (f0 hn) (f4 hn) (f1 hn) (f5 hn) h04 h15
  have hQ_Z01 : Qp * Z01 * Qp⁻¹ = Z01 := by
    simpa only [Qp, qXX, qGen, Z01, hπ2_0, hπ2_1] using qNN_conj_perm hQ_noHH hQ_mat (f0 hn) (f1 hn)
  have hconj := congrArg (fun x => Qp * x * Qp⁻¹) hcomm_step3
  have hL : Qp * (H76 * (g2 * C * H76 * Z01 * C * g2)) * Qp⁻¹ =
      H67 * B * C * H67 * Z01 * C * B := by
    calc Qp * (H76 * (g2 * C * H76 * Z01 * C * g2)) * Qp⁻¹
        = (Qp * H76 * Qp⁻¹) * (Qp * g2 * Qp⁻¹) * (Qp * C * Qp⁻¹) *
          (Qp * H76 * Qp⁻¹) * (Qp * Z01 * Qp⁻¹) * (Qp * C * Qp⁻¹) * (Qp * g2 * Qp⁻¹) := by group
      _ = H67 * B * C * H67 * Z01 * C * B := by rw [hQ_H76, hQ_g2, hQ_C, hQ_Z01]
  have hR : Qp * ((g2 * C * H76 * Z01 * C * g2) * H76) * Qp⁻¹ =
      B * C * H67 * Z01 * C * B * H67 := by
    calc Qp * ((g2 * C * H76 * Z01 * C * g2) * H76) * Qp⁻¹
        = (Qp * g2 * Qp⁻¹) * (Qp * C * Qp⁻¹) * (Qp * H76 * Qp⁻¹) *
          (Qp * Z01 * Qp⁻¹) * (Qp * C * Qp⁻¹) * (Qp * g2 * Qp⁻¹) * (Qp * H76 * Qp⁻¹) := by group
      _ = B * C * H67 * Z01 * C * B * H67 := by rw [hQ_H76, hQ_g2, hQ_C, hQ_Z01]
  rw [hL, hR] at hconj
  calc H67 * B * C * H67 * Z01 * C * B
      = B * C * (H67 * Z01) * C * B * H67 := by simpa [mul_assoc] using hconj
    _ = B * C * (Z01 * H67) * C * B * H67 := by rw [← hZ01_H67]
    _ = B * C * Z01 * H67 * C * B * H67 := by group

/-- Helper: `φ` respects `(d4*)` in dimension `2^n` (`n ≥ 3`), derived directly from `EqvFig8.eq46`! -/
lemma φ_d4_star :
    φ hn (GenG.d4StarLhs6.map (GenG.liftGen (by have := eight_le_two_pow hn; omega))) =
      φ hn (GenG.d4StarRhs6.map (GenG.liftGen (by have := eight_le_two_pow hn; omega))) := by
  have h01 := f01_ne hn
  have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
  have h04 : f0 hn ≠ f4 hn := f_ne_f (by simp [f0_val, f4_val])
  have h06 : f0 hn ≠ f6 hn := f_ne_f (by simp [f0_val, f6_val])
  have h07 : f0 hn ≠ f7 hn := f_ne_f (by simp [f0_val, f7_val])
  have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
  have h15 : f1 hn ≠ f5 hn := f_ne_f (by simp [f1_val, f5_val])
  have h16 : f1 hn ≠ f6 hn := f_ne_f (by simp [f1_val, f6_val])
  have h17 : f1 hn ≠ f7 hn := f_ne_f (by simp [f1_val, f7_val])
  have h26 : f2 hn ≠ f6 hn := f_ne_f (by simp [f2_val, f6_val])
  have h27 : f2 hn ≠ f7 hn := f_ne_f (by simp [f2_val, f7_val])
  have h36 : f3 hn ≠ f6 hn := f_ne_f (by simp [f3_val, f6_val])
  have h37 : f3 hn ≠ f7 hn := f_ne_f (by simp [f3_val, f7_val])
  have h46 : f4 hn ≠ f6 hn := f_ne_f (by simp [f4_val, f6_val])
  have h47 : f4 hn ≠ f7 hn := f_ne_f (by simp [f4_val, f7_val])
  have h56 : f5 hn ≠ f6 hn := f_ne_f (by simp [f5_val, f6_val])
  have h57 : f5 hn ≠ f7 hn := f_ne_f (by simp [f5_val, f7_val])
  have h67 : f6 hn ≠ f7 hn := f_ne_f (by simp [f6_val, f7_val])
  set B := qHH hn (f0 hn) (f2 hn) (f1 hn) (f3 hn) h02 h13
  set C := qHH hn (f0 hn) (f4 hn) (f1 hn) (f5 hn) h04 h15
  set Z01 := qNN hn (f0 hn) (f1 hn)
  set H67 := qHH hn (f0 hn) (f1 hn) (f6 hn) (f7 hn) h01 h67
  have hφH01 : φGen hn (.H (f0 hn) (f1 hn) h01) = ⟨1, false, true⟩ := by
    simp [φGen, qHH_self]
  have hφB : φ hn [.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13] = ⟨B, false, false⟩ :=
    φ_embed (hn := hn) [.HH (f0 hn) (f2 hn) (f1 hn) (f3 hn) h02 h13]
  have hφC : φ hn [.H (f0 hn) (f4 hn) h04, .H (f1 hn) (f5 hn) h15] = ⟨C, false, false⟩ :=
    φ_embed (hn := hn) [.HH (f0 hn) (f4 hn) (f1 hn) (f5 hn) h04 h15]
  have hφZ : φ hn [.neg (f0 hn), .neg (f1 hn)] = ⟨Z01, false, false⟩ :=
    φ_embed (hn := hn) [.negNeg (f0 hn) (f1 hn)]
  have hH67_sq : H67 * H67 = 1 :=
    qHH_sq_distinct (hn := hn) (f0 hn) (f1 hn) (f6 hn) (f7 hn) h01 h06 h07 h16 h17 h67
  have hαH_B : αH hn B = H67 * B * H67 := by
    rw [αH_qHH_gen, αH_gen_eq (.HH (f0 hn) (f2 hn) (f1 hn) (f3 hn) h02 h13) (f6 hn) (f7 hn) h67
      h06.symm h16.symm h07.symm h17.symm
      (by simp [genSupp, h06.symm, h26.symm, h16.symm, h36.symm])
      (by simp [genSupp, h07.symm, h27.symm, h17.symm, h37.symm])]
    rfl
  have hαH_C : αH hn C = H67 * C * H67 := by
    rw [αH_qHH_gen, αH_gen_eq (.HH (f0 hn) (f4 hn) (f1 hn) (f5 hn) h04 h15) (f6 hn) (f7 hn) h67
      h06.symm h16.symm h07.symm h17.symm
      (by simp [genSupp, h06.symm, h46.symm, h16.symm, h56.symm])
      (by simp [genSupp, h07.symm, h47.symm, h17.symm, h57.symm])]
    rfl
  have hαH_Z01 : αH hn Z01 = Z01 := αH_qNN_01
  have hcomm_fin : H67 * B * C * H67 * Z01 * C * B = B * C * Z01 * H67 * C * B * H67 :=
    φ_d4_star_comm hn
  have hLHS : φ hn (GenG.d4StarLhs6.map (GenG.liftGen (by have := eight_le_two_pow hn; omega))) =
      ⟨H67 * B * C * H67 * Z01 * C * B, false, false⟩ := by
    have hsplit : GenG.d4StarLhs6.map (GenG.liftGen (by have := eight_le_two_pow hn; omega)) =
        [.H (f0 hn) (f1 hn) h01] ++
        ([.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13] ++
         [.H (f0 hn) (f4 hn) h04, .H (f1 hn) (f5 hn) h15]) ++
        [.H (f0 hn) (f1 hn) h01] ++
        ([.neg (f0 hn), .neg (f1 hn)] ++
         [.H (f0 hn) (f4 hn) h04, .H (f1 hn) (f5 hn) h15] ++
         [.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13]) := rfl
    rw [hsplit, φ_append, φ_append, φ_append, φ_append, φ_append, φ_append,
        hφB, hφC, hφZ, φ_cons, φ_nil, mul_one, hφH01,
        gext_mul_Q, gext_mul_Q, gext_mul_Q, gext_conj_H, gext_mul_Q]
    congr 1
    rw [map_mul, hαH_B, hαH_C]
    calc H67 * B * H67 * (H67 * C * H67) * (Z01 * C * B)
        = H67 * B * (H67 * H67) * C * H67 * Z01 * C * B := by group
      _ = H67 * B * C * H67 * Z01 * C * B := by rw [hH67_sq, mul_one]
  have hRHS : φ hn (GenG.d4StarRhs6.map (GenG.liftGen (by have := eight_le_two_pow hn; omega))) =
      ⟨B * C * Z01 * H67 * C * B * H67, false, false⟩ := by
    have hsplit : GenG.d4StarRhs6.map (GenG.liftGen (by have := eight_le_two_pow hn; omega)) =
        ([.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13] ++
         [.H (f0 hn) (f4 hn) h04, .H (f1 hn) (f5 hn) h15]) ++
        ([.H (f0 hn) (f1 hn) h01] ++
         ([.neg (f0 hn), .neg (f1 hn)] ++
          [.H (f0 hn) (f4 hn) h04, .H (f1 hn) (f5 hn) h15] ++
          [.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13]) ++
         [.H (f0 hn) (f1 hn) h01]) := rfl
    rw [hsplit, φ_append, φ_append, φ_append, φ_append, φ_append, φ_append,
        hφB, hφC, hφZ, φ_cons, φ_nil, mul_one, hφH01,
        gext_mul_Q, gext_mul_Q, gext_mul_Q, gext_conj_H, gext_mul_Q]
    congr 1
    rw [map_mul, map_mul, hαH_Z01, hαH_C, hαH_B]
    calc B * C * (Z01 * (H67 * C * H67) * (H67 * B * H67))
        = B * C * Z01 * H67 * C * (H67 * H67) * B * H67 := by group
      _ = B * C * Z01 * H67 * C * B * H67 := by rw [hH67_sq, mul_one]
  rw [hLHS, hRHS, hcomm_fin]

/-- **Main Figure 7 Homomorphism Theorem**:
`φ : WordG (2^n) → GExt hn` respects ALL 12 axioms of Figure 7 (`EqvFig7`)! -/
theorem φ_eqvFig7 {u v : WordG (2 ^ n)} (h : GenG.EqvFig7 u v) : φ hn u = φ hn v := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => rw [φ_append, φ_append, ih1, ih2]
  | a1_star h0 =>
    have hL : φ hn [.neg ⟨0, h0⟩, .neg ⟨0, h0⟩] = φ hn (GenP.embed [.negNeg (f0 hn) (f0 hn)]) := rfl
    rw [hL, φ_embed, φ_nil, gext_one_def]
    exact congrArg (fun q => (⟨q, false, false⟩ : GExt hn)) (qNN_self (f0 hn))
  | a2 a b hab =>
    have hL : φ hn [.X a b hab, .X a b hab] = φ hn (GenP.embed [.XX a b a b hab hab]) := rfl
    rw [hL, φ_embed, φ_nil, gext_one_def]
    congr 1
    change qWord hn [.XX a b a b hab hab] = qWord hn []
    apply qWord_sound
    apply zx_complete (by intro g hg; simp at hg; subst hg; trivial) (by intro g hg; cases hg)
    simpa [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG] using
      (EqvFig7.a2 a b hab).sound
  | a3 a b hab =>
    have hL : φ hn [.H a b hab, .H a b hab] = φ hn (GenP.embed [.HH a b a b hab hab]) := rfl
    rw [hL, φ_embed, φ_nil, gext_one_def]
    exact congrArg (fun q => (⟨q, false, false⟩ : GExt hn)) (qHH_self a b hab)
  | b1_star h2 =>
    have hL : φ hn [.neg ⟨0, by omega⟩, .neg ⟨1, by omega⟩] =
        φ hn (GenP.embed [.negNeg (f0 hn) (f1 hn)]) := rfl
    have hR : φ hn [.neg ⟨1, by omega⟩, .neg ⟨0, by omega⟩] =
        φ hn (GenP.embed [.negNeg (f1 hn) (f0 hn)]) := rfl
    rw [hL, hR, φ_embed, φ_embed]
    exact congrArg (fun q => (⟨q, false, false⟩ : GExt hn)) (qNN_symm (f0 hn) (f1 hn))
  | b4_star h3 =>
    have h01 := f01_ne hn
    have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
    have h04 : f0 hn ≠ f4 hn := f_ne_f (by simp [f0_val, f4_val])
    have h05 : f0 hn ≠ f5 hn := f_ne_f (by simp [f0_val, f5_val])
    have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
    have h14 : f1 hn ≠ f4 hn := f_ne_f (by simp [f1_val, f4_val])
    have h15 : f1 hn ≠ f5 hn := f_ne_f (by simp [f1_val, f5_val])
    have h24 : f2 hn ≠ f4 hn := f_ne_f (by simp [f2_val, f4_val])
    have h25 : f2 hn ≠ f5 hn := f_ne_f (by simp [f2_val, f5_val])
    have h45 : f4 hn ≠ f5 hn := f_ne_f (by simp [f4_val, f5_val])
    change φGen hn (.neg (f1 hn)) * (φGen hn (.H (f0 hn) (f2 hn) h02) * 1) =
      φGen hn (.H (f0 hn) (f2 hn) h02) * (φGen hn (.neg (f1 hn)) * 1)
    simp only [mul_one, φGen, gext_mul_def, act, coc, Bool.false_and, Bool.true_and,
      ↓reduceIte, Bool.false_eq_true, Bool.false_xor, Bool.xor_false]
    apply GExt.ext
    · dsimp only
      rw [qNN_symm (f1 hn) (f0 hn), αH_qNN_01]
      have hsplit : qHH hn (f0 hn) (f2 hn) (f0 hn) (f1 hn) h02 h01 =
          qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 *
          qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01 :=
        (qHH_mul_cancel (f0 hn) (f2 hn) (f0 hn) (f1 hn) (f4 hn) (f5 hn) h02 h01 h45).symm
      have hαZ1 : αZ hn (qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45) =
          qNN hn (f0 hn) (f1 hn) * qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 *
          qNN hn (f0 hn) (f1 hn) := by
        rw [αZ_qHH_gen, αZ_gen_eq (.HH (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45) (f1 hn) h01.symm
          (by simp [genSupp, h01.symm, h12, h14, h15])]
        rfl
      have hαZ2 : αZ hn (qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01) =
          qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01 * c_elem hn := by
        have hsym := qHH_symm_distinct (hn := hn) (f4 hn) (f5 hn) (f0 hn) (f1 hn)
          h45 h04.symm h14.symm h05.symm h15.symm h01
        rw [hsym]
        exact (αZ_qHH_01ef (hn := hn) (f4 hn) (f5 hn) h45 h04.symm h14.symm h05.symm h15.symm).1
      have hcomm : qNN hn (f0 hn) (f1 hn) * qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01 =
          qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01 * qNN hn (f0 hn) (f1 hn) :=
        qNN_comm_qHH_same (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h04.symm h14.symm h05.symm h15.symm h01
      rw [hsplit, map_mul, hαZ1, hαZ2]
      calc qNN hn (f0 hn) (f1 hn) *
            (qNN hn (f0 hn) (f1 hn) * qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 *
              qNN hn (f0 hn) (f1 hn) *
              (qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01 * c_elem hn))
          = (qNN hn (f0 hn) (f1 hn) * qNN hn (f0 hn) (f1 hn)) *
            qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 *
            (qNN hn (f0 hn) (f1 hn) * qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01) *
            c_elem hn := by group
        _ = qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 *
            (qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01 * qNN hn (f0 hn) (f1 hn)) *
            c_elem hn := by rw [qNN_sq, one_mul, hcomm]
        _ = (qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 *
              qHH hn (f4 hn) (f5 hn) (f0 hn) (f1 hn) h45 h01) *
            qNN hn (f0 hn) (f1 hn) * c_elem hn := by group
    · rfl
    · rfl
  | b6_star h4 =>
    have h01 := f01_ne hn
    have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
    have h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
    have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
    have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
    have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
    have hL : φ hn [.H (f0 hn) (f1 hn) h01, .H (f2 hn) (f3 hn) h23] =
        φ hn (GenP.embed [.HH (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h23]) := rfl
    have hR : φ hn [.H (f2 hn) (f3 hn) h23, .H (f0 hn) (f1 hn) h01] =
        φ hn (GenP.embed [.HH (f2 hn) (f3 hn) (f0 hn) (f1 hn) h23 h01]) := rfl
    change φ hn [.H (f0 hn) (f1 hn) h01, .H (f2 hn) (f3 hn) h23] =
      φ hn [.H (f2 hn) (f3 hn) h23, .H (f0 hn) (f1 hn) h01]
    rw [hL, hR, φ_embed, φ_embed]
    exact congrArg (fun q => (⟨q, false, false⟩ : GExt hn))
      (qHH_symm_distinct (f0 hn) (f1 hn) (f2 hn) (f3 hn) h01 h02 h03 h12 h13 h23)
  | c1 a b hab =>
    have hL : φ hn [.neg a, .X a b hab] = φ hn (GenP.embed [.negX a a b hab]) := rfl
    rw [hL, φ_embed]
    simp only [φ_cons, φ_nil, mul_one, φGen, gext_mul_def, act, coc, Bool.false_and,
      ↓reduceIte, Bool.false_eq_true, Bool.xor_self]
    apply GExt.ext
    · dsimp only
      rw [αZ_qNN]
      change qWord hn [.negX a a b hab] =
        qWord hn [.negX (Equiv.swap a b (f0 hn)) a b hab, .negNeg b (f0 hn)]
      apply qWord_sound
      apply zx_complete (by intro g hg; simp at hg; subst hg; trivial)
        (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial)
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one]
      have hneg_sq : ∀ x : Fin (2 ^ n), (GenG.neg x).toMat * (GenG.neg x).toMat = 1 := fun x => by
        simpa [GenG.evalWord] using (EqvFig7.derives_a1 x).sound
      symm
      calc (GenG.neg (Equiv.swap a b (f0 hn))).toMat *
            ((GenG.X a b hab).toMat * ((GenG.neg b).toMat * (GenG.neg (f0 hn)).toMat))
          = (GenG.neg (Equiv.swap a b (f0 hn))).toMat *
            (((GenG.X a b hab).toMat * (GenG.neg b).toMat) * (GenG.neg (f0 hn)).toMat) := by
            simp only [Matrix.mul_assoc]
        _ = (GenG.neg (Equiv.swap a b (f0 hn))).toMat *
            (((GenG.neg a).toMat * (GenG.X a b hab).toMat) * (GenG.neg (f0 hn)).toMat) := by
            rw [toMat_X_mul_neg, Equiv.swap_apply_right]
        _ = (GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.neg a).toMat *
            ((GenG.X a b hab).toMat * (GenG.neg (f0 hn)).toMat) := by simp only [Matrix.mul_assoc]
        _ = (GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.neg a).toMat *
            ((GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.X a b hab).toMat) := by
            rw [toMat_X_mul_neg]
        _ = ((GenG.neg (Equiv.swap a b (f0 hn))).toMat * (GenG.neg (Equiv.swap a b (f0 hn))).toMat) *
            (GenG.neg a).toMat * (GenG.X a b hab).toMat := by
            rw [Matrix.mul_assoc (GenG.neg (Equiv.swap a b (f0 hn))).toMat (GenG.neg a).toMat,
                ← Matrix.mul_assoc (GenG.neg a).toMat (GenG.neg (Equiv.swap a b (f0 hn))).toMat,
                toMat_neg_comm_neg a (Equiv.swap a b (f0 hn))]
            simp only [Matrix.mul_assoc]
        _ = (GenG.neg a).toMat * (GenG.X a b hab).toMat := by rw [hneg_sq, Matrix.one_mul]
    · rfl
    · rfl
  | c5 a b c hab hac hbc =>
    have h01 := f01_ne hn
    have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
    have h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
    have h04 : f0 hn ≠ f4 hn := f_ne_f (by simp [f0_val, f4_val])
    have h05 : f0 hn ≠ f5 hn := f_ne_f (by simp [f0_val, f5_val])
    have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
    have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
    have h14 : f1 hn ≠ f4 hn := f_ne_f (by simp [f1_val, f4_val])
    have h15 : f1 hn ≠ f5 hn := f_ne_f (by simp [f1_val, f5_val])
    have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
    have h24 : f2 hn ≠ f4 hn := f_ne_f (by simp [f2_val, f4_val])
    have h25 : f2 hn ≠ f5 hn := f_ne_f (by simp [f2_val, f5_val])
    have h34 : f3 hn ≠ f4 hn := f_ne_f (by simp [f3_val, f4_val])
    have h35 : f3 hn ≠ f5 hn := f_ne_f (by simp [f3_val, f5_val])
    have h45 : f4 hn ≠ f5 hn := f_ne_f (by simp [f4_val, f5_val])
    have hbase : φ hn [.H (f0 hn) (f2 hn) h02, .X (f1 hn) (f2 hn) h12] =
        φ hn [.X (f1 hn) (f2 hn) h12, .H (f0 hn) (f1 hn) h01] := by
      have hsw : Equiv.swap (f1 hn) (f2 hn) (f0 hn) = f0 hn :=
        Equiv.swap_apply_of_ne_of_ne h01 h02
      simp only [φ_cons, φ_nil, mul_one, φGen, hsw, qHH_self, gext_mul_def, act, coc,
        Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true,
        Bool.false_xor, Bool.xor_false, map_one, mul_one]
      apply GExt.ext
      · rw [αH_qNX_gen, αH_gen_eq (.negX (f0 hn) (f1 hn) (f2 hn) h12) (f4 hn) (f5 hn) h45
          h04.symm h14.symm h05.symm h15.symm
          (by simp [genSupp, h04.symm, h14.symm, h24.symm])
          (by simp [genSupp, h05.symm, h15.symm, h25.symm])]
        have hfac : qNX hn (f0 hn) (f1 hn) (f2 hn) h12 =
            qNX hn (f3 hn) (f1 hn) (f2 hn) h12 * qNN hn (f0 hn) (f3 hn) := by
          change qWord hn [.negX (f0 hn) (f1 hn) (f2 hn) h12] =
            qWord hn [.negX (f3 hn) (f1 hn) (f2 hn) h12, .negNeg (f0 hn) (f3 hn)]
          apply qWord_sound
          apply zx_complete (by intro g hg; simp at hg; subst hg; trivial)
            (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> trivial)
          apply Matrix.ext; intro i j
          simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
            List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
            matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
          by_cases hi1 : i = f1 hn
          · subst hi1; simp [h13, h23, h01.symm, h02.symm, Equiv.swap_apply_left]
          · by_cases hi2 : i = f2 hn
            · subst hi2; simp [h13, h23, h01.symm, h02.symm, h12.symm, Equiv.swap_apply_right]
            · by_cases hi3 : i = f3 hn
              · subst hi3; simp [h03.symm, h13.symm, h23.symm,
                  Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]; split_ifs <;> simp
              · simp [hi1, hi2, hi3, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
        have hpush : qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 *
            qNX hn (f3 hn) (f1 hn) (f2 hn) h12 =
            qNX hn (f3 hn) (f1 hn) (f2 hn) h12 *
            qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 := by
          have hconj : qNX hn (f3 hn) (f1 hn) (f2 hn) h12 *
              qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 *
              (qNX hn (f3 hn) (f1 hn) (f2 hn) h12)⁻¹ =
              qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 := by
            apply qHH_conj_ZX (by intro g hg; simp at hg; subst hg; trivial)
              (f0 hn) (f1 hn) (f4 hn) (f5 hn) (f0 hn) (f2 hn) (f4 hn) (f5 hn)
              h01 h04 h05 h14 h15 h45 h02 h04 h05 h24 h25 h45
            have hinv_nx : evalWordP (wordInv [.negX (f3 hn) (f1 hn) (f2 hn) h12]) =
                evalWordP [.negX (f3 hn) (f1 hn) (f2 hn) h12] := by
              simp [wordInv, genInv, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
            rw [evalWordP_append, evalWordP_append, hinv_nx]
            simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
              List.append_nil, GenG.evalWord, Matrix.mul_one]
            have h3_01 := toMat_neg_comm_H (f3 hn) (f0 hn) (f1 hn) h01 h03.symm h13.symm
            have h3_45 := toMat_neg_comm_H (f3 hn) (f4 hn) (f5 hn) h45 h34 h35
            have h3_sq : (GenG.neg (f3 hn)).toMat * (GenG.neg (f3 hn)).toMat = 1 := by
              simpa [GenG.evalWord] using (EqvFig7.derives_a1 (f3 hn)).sound
            have hX_45 : (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.H (f4 hn) (f5 hn) h45).toMat =
                (GenG.H (f4 hn) (f5 hn) h45).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat := by
              have h := permMat_conj_H (Equiv.swap (f1 hn) (f2 hn)) (f4 hn) (f5 hn) h45
              simp only [Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm,
                Equiv.swap_apply_of_ne_of_ne h15.symm h25.symm, Equiv.swap_inv,
                ← matX_eq_permMat (f1 hn) (f2 hn) h12] at h
              have hX2 : (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat = 1 := by
                simpa [GenG.evalWord] using (EqvFig7.a2 (f1 hn) (f2 hn) h12).sound
              calc (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.H (f4 hn) (f5 hn) h45).toMat
                  = ((GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.H (f4 hn) (f5 hn) h45).toMat *
                      (GenG.X (f1 hn) (f2 hn) h12).toMat) * (GenG.X (f1 hn) (f2 hn) h12).toMat := by
                    rw [Matrix.mul_assoc, hX2, Matrix.mul_one]
                _ = (GenG.H (f4 hn) (f5 hn) h45).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat := by rw [h]
            have hX_01 : (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.H (f0 hn) (f1 hn) h01).toMat *
                (GenG.X (f1 hn) (f2 hn) h12).toMat = (GenG.H (f0 hn) (f2 hn) h02).toMat := by
              have h := permMat_conj_H (Equiv.swap (f1 hn) (f2 hn)) (f0 hn) (f1 hn) h01
              simp only [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left,
                Equiv.swap_inv, ← matX_eq_permMat (f1 hn) (f2 hn) h12] at h
              exact h
            have hX_3 : (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.neg (f3 hn)).toMat =
                (GenG.neg (f3 hn)).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat := by
              rw [toMat_X_mul_neg, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
            calc (GenG.neg (f3 hn)).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat *
                  ((GenG.H (f0 hn) (f1 hn) h01).toMat * (GenG.H (f4 hn) (f5 hn) h45).toMat) *
                  ((GenG.neg (f3 hn)).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat)
                = ((GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.neg (f3 hn)).toMat) *
                  (GenG.H (f0 hn) (f1 hn) h01).toMat * (GenG.H (f4 hn) (f5 hn) h45).toMat *
                  (GenG.neg (f3 hn)).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat := by
                  nth_rw 1 [← hX_3]; simp only [Matrix.mul_assoc]
              _ = (GenG.X (f1 hn) (f2 hn) h12).toMat *
                  ((GenG.neg (f3 hn)).toMat * (GenG.H (f0 hn) (f1 hn) h01).toMat) *
                  ((GenG.H (f4 hn) (f5 hn) h45).toMat * (GenG.neg (f3 hn)).toMat) *
                  (GenG.X (f1 hn) (f2 hn) h12).toMat := by simp only [Matrix.mul_assoc]
              _ = (GenG.X (f1 hn) (f2 hn) h12).toMat *
                  ((GenG.H (f0 hn) (f1 hn) h01).toMat * (GenG.neg (f3 hn)).toMat) *
                  ((GenG.neg (f3 hn)).toMat * (GenG.H (f4 hn) (f5 hn) h45).toMat) *
                  (GenG.X (f1 hn) (f2 hn) h12).toMat := by rw [h3_01, ← h3_45]
              _ = (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.H (f0 hn) (f1 hn) h01).toMat *
                  ((GenG.neg (f3 hn)).toMat * (GenG.neg (f3 hn)).toMat) *
                  ((GenG.H (f4 hn) (f5 hn) h45).toMat * (GenG.X (f1 hn) (f2 hn) h12).toMat) := by
                  simp only [Matrix.mul_assoc]
              _ = (GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.H (f0 hn) (f1 hn) h01).toMat *
                  ((GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.H (f4 hn) (f5 hn) h45).toMat) := by
                  rw [h3_sq, Matrix.mul_one, ← hX_45]
              _ = ((GenG.X (f1 hn) (f2 hn) h12).toMat * (GenG.H (f0 hn) (f1 hn) h01).toMat *
                  (GenG.X (f1 hn) (f2 hn) h12).toMat) * (GenG.H (f4 hn) (f5 hn) h45).toMat := by
                  simp only [Matrix.mul_assoc]
              _ = (GenG.H (f0 hn) (f2 hn) h02).toMat * (GenG.H (f4 hn) (f5 hn) h45).toMat := by
                  rw [hX_01]
          rw [← hconj]; group
        have hαH_03 : qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 * qNN hn (f0 hn) (f3 hn) *
            qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 = qNN hn (f0 hn) (f3 hn) * (c_elem hn)⁻¹ := by
          have h1 := αH_gen_eq (hn := hn) (.negNeg (f0 hn) (f3 hn)) (f4 hn) (f5 hn) h45
            h04.symm h14.symm h05.symm h15.symm
            (by simp [genSupp, h04.symm, h34.symm]) (by simp [genSupp, h05.symm, h35.symm])
          rw [← αH_qNN_gen] at h1
          exact h1.symm.trans (αH_qNN_0e (hn := hn) (f3 hn) h03.symm h13.symm).2
        change qHH hn (f0 hn) (f2 hn) (f0 hn) (f1 hn) h02 h01 *
          (qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 * qNX hn (f0 hn) (f1 hn) (f2 hn) h12 *
           qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45) * c_elem hn = _
        calc qHH hn (f0 hn) (f2 hn) (f0 hn) (f1 hn) h02 h01 *
              (qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 * qNX hn (f0 hn) (f1 hn) (f2 hn) h12 *
               qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45) * c_elem hn
            = (qHH hn (f0 hn) (f2 hn) (f0 hn) (f1 hn) h02 h01 *
                qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45) *
              qNX hn (f0 hn) (f1 hn) (f2 hn) h12 *
              qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 * c_elem hn := by group
          _ = qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 *
              (qNX hn (f3 hn) (f1 hn) (f2 hn) h12 * qNN hn (f0 hn) (f3 hn)) *
              qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 * c_elem hn := by
              rw [qHH_mul_cancel, hfac]
          _ = (qHH hn (f0 hn) (f2 hn) (f4 hn) (f5 hn) h02 h45 * qNX hn (f3 hn) (f1 hn) (f2 hn) h12) *
              qNN hn (f0 hn) (f3 hn) *
              qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 * c_elem hn := by group
          _ = qNX hn (f3 hn) (f1 hn) (f2 hn) h12 *
              (qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45 * qNN hn (f0 hn) (f3 hn) *
                qHH hn (f0 hn) (f1 hn) (f4 hn) (f5 hn) h01 h45) * c_elem hn := by
              rw [hpush]; group
          _ = qNX hn (f3 hn) (f1 hn) (f2 hn) h12 * (qNN hn (f0 hn) (f3 hn) * (c_elem hn)⁻¹) *
              c_elem hn := by rw [hαH_03]
          _ = qNX hn (f3 hn) (f1 hn) (f2 hn) h12 * qNN hn (f0 hn) (f3 hn) := by group
          _ = qNX hn (f0 hn) (f1 hn) (f2 hn) h12 := hfac.symm
      · rfl
      · rfl
    obtain ⟨e, he⟩ := exists_idx_outside_6 hn [a, b, c] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
    obtain ⟨u, π, hu, hπ, hπ0, hπ1, _, hπ2⟩ := exists_XX_perm_4 (hn := hn) a b e c
      hab (Ne.symm he.1) hac (Ne.symm he.2.1) hbc he.2.2
    have hconj := congrArg (fun x => φ hn (GenP.embed u) * x * (φ hn (GenP.embed u))⁻¹) hbase
    rw [φ_conj_permWord hu hπ, φ_conj_permWord hu hπ] at hconj
    simpa only [EqvFig7.permWord, List.map_cons, List.map_nil, EqvFig7.permGen, hπ0, hπ1, hπ2] using hconj
  | d2 a b hab =>
    have h01 := f01_ne hn
    have hbase : φ hn [.neg (f1 hn), .H (f0 hn) (f1 hn) h01] =
        φ hn [.H (f0 hn) (f1 hn) h01, .X (f0 hn) (f1 hn) h01] := by
      simp only [φ_cons, φ_nil, mul_one, φGen, qHH_self, Equiv.swap_apply_left, gext_mul_def,
        act, coc, Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true,
        Bool.false_xor, Bool.xor_false, map_one, one_mul, mul_one]
      apply GExt.ext
      · rw [← c_elem_inv, map_inv, αH_c, inv_inv, c_elem_sq, qNN_symm (f1 hn) (f0 hn)]
      · rfl
      · rfl
    obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn [a, b] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
    obtain ⟨u, π, hu, hπ, hπ0, hπ1, _, _⟩ := exists_XX_perm_4 (hn := hn) a b e f
      hab (Ne.symm he.1) (Ne.symm hf.1) (Ne.symm he.2) (Ne.symm hf.2) hef
    have hconj := congrArg (fun x => φ hn (GenP.embed u) * x * (φ hn (GenP.embed u))⁻¹) hbase
    rw [φ_conj_permWord hu hπ, φ_conj_permWord hu hπ] at hconj
    simpa only [EqvFig7.permWord, List.map_cons, List.map_nil, EqvFig7.permGen, hπ0, hπ1] using hconj
  | d3_star h4 =>
    have h01 := f01_ne hn
    have h02 : f0 hn ≠ f2 hn := f_ne_f (by simp [f0_val, f2_val])
    have h03 : f0 hn ≠ f3 hn := f_ne_f (by simp [f0_val, f3_val])
    have h06 : f0 hn ≠ f6 hn := f_ne_f (by simp [f0_val, f6_val])
    have h07 : f0 hn ≠ f7 hn := f_ne_f (by simp [f0_val, f7_val])
    have h12 : f1 hn ≠ f2 hn := f_ne_f (by simp [f1_val, f2_val])
    have h13 : f1 hn ≠ f3 hn := f_ne_f (by simp [f1_val, f3_val])
    have h16 : f1 hn ≠ f6 hn := f_ne_f (by simp [f1_val, f6_val])
    have h17 : f1 hn ≠ f7 hn := f_ne_f (by simp [f1_val, f7_val])
    have h23 : f2 hn ≠ f3 hn := f_ne_f (by simp [f2_val, f3_val])
    have h24 : f2 hn ≠ f4 hn := f_ne_f (by simp [f2_val, f4_val])
    have h25 : f2 hn ≠ f5 hn := f_ne_f (by simp [f2_val, f5_val])
    have h26 : f2 hn ≠ f6 hn := f_ne_f (by simp [f2_val, f6_val])
    have h27 : f2 hn ≠ f7 hn := f_ne_f (by simp [f2_val, f7_val])
    have h34 : f3 hn ≠ f4 hn := f_ne_f (by simp [f3_val, f4_val])
    have h35 : f3 hn ≠ f5 hn := f_ne_f (by simp [f3_val, f5_val])
    have h36 : f3 hn ≠ f6 hn := f_ne_f (by simp [f3_val, f6_val])
    have h37 : f3 hn ≠ f7 hn := f_ne_f (by simp [f3_val, f7_val])
    have h45 : f4 hn ≠ f5 hn := f_ne_f (by simp [f4_val, f5_val])
    have h04 : f0 hn ≠ f4 hn := f_ne_f (by simp [f0_val, f4_val])
    have h05 : f0 hn ≠ f5 hn := f_ne_f (by simp [f0_val, f5_val])
    have h14 : f1 hn ≠ f4 hn := f_ne_f (by simp [f1_val, f4_val])
    have h15 : f1 hn ≠ f5 hn := f_ne_f (by simp [f1_val, f5_val])
    have h46 : f4 hn ≠ f6 hn := f_ne_f (by simp [f4_val, f6_val])
    have h47 : f4 hn ≠ f7 hn := f_ne_f (by simp [f4_val, f7_val])
    have h56 : f5 hn ≠ f6 hn := f_ne_f (by simp [f5_val, f6_val])
    have h57 : f5 hn ≠ f7 hn := f_ne_f (by simp [f5_val, f7_val])
    have h67 : f6 hn ≠ f7 hn := f_ne_f (by simp [f6_val, f7_val])
    set B := qHH hn (f0 hn) (f2 hn) (f1 hn) (f3 hn) h02 h13
    set Z01 := qNN hn (f0 hn) (f1 hn)
    set H76 := qHH hn (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm
    have hφH01 : φGen hn (.H (f0 hn) (f1 hn) h01) = ⟨1, false, true⟩ := by
      simp [φGen, qHH_self]
    have hφB : φ hn [.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13] = ⟨B, false, false⟩ :=
      φ_embed (hn := hn) [.HH (f0 hn) (f2 hn) (f1 hn) (f3 hn) h02 h13]
    have hφZ : φ hn [.neg (f0 hn), .neg (f1 hn)] = ⟨Z01, false, false⟩ :=
      φ_embed (hn := hn) [.negNeg (f0 hn) (f1 hn)]
    have hαH_B : αH hn B = H76 * B * H76 := by
      rw [αH_qHH_gen, αH_gen_eq (.HH (f0 hn) (f2 hn) (f1 hn) (f3 hn) h02 h13) (f7 hn) (f6 hn) h67.symm
        h07.symm h17.symm h06.symm h16.symm
        (by simp [genSupp, h07.symm, h27.symm, h17.symm, h37.symm])
        (by simp [genSupp, h06.symm, h26.symm, h16.symm, h36.symm])]
      rfl
    -- Conjugate Eq (45) by P = qXX 2 3 4 5 (swaps 2↔3, fixes 0,1,6,7)!
    have heq45 : H76 * qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * H76 * Z01 *
        qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 =
        qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * Z01 * H76 *
        qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * H76 := by
      have he := qWord_sound (EqvFig8.eq45 (hn := hn) (M := canonM n hn))
      change qWord hn [.HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm,
          .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
          .HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm,
          .negNeg (f0 hn) (f1 hn),
          .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12] =
        qWord hn [.HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
          .negNeg (f0 hn) (f1 hn),
          .HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm,
          .HH (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12,
          .HH (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm] at he
      simp only [qWord_cons, qWord_nil, mul_one] at he
      simpa only [H76, Z01, qHH, qNN, mul_assoc] using he
    set P := qXX hn (f2 hn) (f3 hn) (f4 hn) (f5 hn) h23 h45
    set π : Equiv.Perm (Fin (2 ^ n)) := Equiv.swap (f2 hn) (f3 hn) * Equiv.swap (f4 hn) (f5 hn)
    have hP_noHH : hasNoHH ([.XX (f2 hn) (f3 hn) (f4 hn) (f5 hn) h23 h45] : WordP (2 ^ n)) := by
      intro g hg; simp at hg; subst hg; trivial
    have hP_mat : evalWordP [.XX (f2 hn) (f3 hn) (f4 hn) (f5 hn) h23 h45] = permMat π :=
      evalWordP_XX_eq_permMat (f2 hn) (f3 hn) (f4 hn) (f5 hn) h23 h45
    have hπ0 : π (f0 hn) = f0 hn := by
      simp [π, Equiv.swap_apply_of_ne_of_ne h04 h05, Equiv.swap_apply_of_ne_of_ne h02 h03]
    have hπ1 : π (f1 hn) = f1 hn := by
      simp [π, Equiv.swap_apply_of_ne_of_ne h14 h15, Equiv.swap_apply_of_ne_of_ne h12 h13]
    have hπ2 : π (f2 hn) = f3 hn := by
      simp [π, Equiv.swap_apply_of_ne_of_ne h24 h25, Equiv.swap_apply_left]
    have hπ3 : π (f3 hn) = f2 hn := by
      simp [π, Equiv.swap_apply_of_ne_of_ne h34 h35, Equiv.swap_apply_right]
    have hπ6 : π (f6 hn) = f6 hn := by
      simp [π, Equiv.swap_apply_of_ne_of_ne h46.symm h56.symm, Equiv.swap_apply_of_ne_of_ne h26.symm h36.symm]
    have hπ7 : π (f7 hn) = f7 hn := by
      simp [π, Equiv.swap_apply_of_ne_of_ne h47.symm h57.symm, Equiv.swap_apply_of_ne_of_ne h27.symm h37.symm]
    have hP_H76 : P * H76 * P⁻¹ = H76 := by
      simpa only [P, qXX, qGen, H76, hπ0, hπ1, hπ7, hπ6] using
        qHH_conj_perm hP_noHH hP_mat (f0 hn) (f1 hn) (f7 hn) (f6 hn) h01 h67.symm
    have hP_g : P * qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * P⁻¹ = B := by
      simpa only [P, qXX, qGen, B, hπ0, hπ3, hπ1, hπ2] using
        qHH_conj_perm hP_noHH hP_mat (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12
    have hP_Z : P * Z01 * P⁻¹ = Z01 := by
      simpa only [P, qXX, qGen, Z01, hπ0, hπ1] using qNN_conj_perm hP_noHH hP_mat (f0 hn) (f1 hn)
    have h45_B : H76 * B * H76 * Z01 * B = B * Z01 * H76 * B * H76 := by
      have hc := congrArg (fun x => P * x * P⁻¹) heq45
      calc H76 * B * H76 * Z01 * B
          = (P * H76 * P⁻¹) * (P * qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * P⁻¹) *
            (P * H76 * P⁻¹) * (P * Z01 * P⁻¹) *
            (P * qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * P⁻¹) := by
            rw [hP_H76, hP_g, hP_Z]
        _ = P * (H76 * qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * H76 * Z01 *
            qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12) * P⁻¹ := by group
        _ = P * (qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * Z01 * H76 *
            qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * H76) * P⁻¹ := hc
        _ = (P * qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * P⁻¹) * (P * Z01 * P⁻¹) *
            (P * H76 * P⁻¹) * (P * qHH hn (f0 hn) (f3 hn) (f1 hn) (f2 hn) h03 h12 * P⁻¹) *
            (P * H76 * P⁻¹) := by group
        _ = B * Z01 * H76 * B * H76 := by rw [hP_H76, hP_g, hP_Z]
    have hL : GenG.d3StarLhs4.map (GenG.liftGen h4) =
        [.H (f0 hn) (f1 hn) h01] ++ [.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13] ++
        [.H (f0 hn) (f1 hn) h01] ++ [.neg (f0 hn), .neg (f1 hn)] ++
        [.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13] := rfl
    have hR : GenG.d3StarRhs4.map (GenG.liftGen h4) =
        [.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13] ++ [.H (f0 hn) (f1 hn) h01] ++
        [.neg (f0 hn), .neg (f1 hn)] ++ [.H (f0 hn) (f2 hn) h02, .H (f1 hn) (f3 hn) h13] ++
        [.H (f0 hn) (f1 hn) h01] := rfl
    have hαH_Z01 : αH hn Z01 = Z01 := αH_qNN_01
    rw [hL, hR, φ_append, φ_append, φ_append, φ_append, φ_append, φ_append, φ_append, φ_append,
        hφB, hφZ, φ_cons, φ_nil, mul_one, hφH01]
    apply GExt.ext
    · simp only [gext_mul_def, act, coc, Bool.and_false, ↓reduceIte,
        Bool.false_eq_true, Bool.false_xor, Bool.xor_false, Bool.xor_self,
        map_one, one_mul, mul_one, hαH_Z01, hαH_B]
      simpa only [mul_assoc] using h45_B
    · rfl
    · rfl
  | d4_star h6 => exact φ_d4_star
  | e2_star b c hbc =>
    have h01 := f01_ne hn
    have hbase : φ hn [.H (f1 hn) (f0 hn) h01.symm, .X (f0 hn) (f1 hn) h01] =
        φ hn [.X (f0 hn) (f1 hn) h01, .H (f0 hn) (f1 hn) h01] := by
      have hH10 : qHH hn (f1 hn) (f0 hn) (f0 hn) (f1 hn) h01.symm h01 = c_elem hn := by
        rw [qHH_flip_left (f0 hn) (f1 hn) (f0 hn) (f1 hn) h01 h01, qHH_self, mul_one]; rfl
      simp only [φ_cons, φ_nil, mul_one, φGen, hH10, qHH_self, Equiv.swap_apply_left, gext_mul_def,
        act, coc, Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true,
        Bool.false_xor, Bool.xor_false, map_one, mul_one]
      apply GExt.ext
      · rw [← c_elem_inv, map_inv, αH_c, inv_inv]
        have hc4 : (c_elem hn * c_elem hn) * (c_elem hn * c_elem hn) = 1 := by
          rw [c_elem_sq, qNN_sq]
        calc c_elem hn * c_elem hn * c_elem hn
            = c_elem hn * c_elem hn * c_elem hn * (c_elem hn * (c_elem hn)⁻¹) := by
              rw [mul_inv_cancel, mul_one]
          _ = ((c_elem hn * c_elem hn) * (c_elem hn * c_elem hn)) * (c_elem hn)⁻¹ := by group
          _ = (c_elem hn)⁻¹ := by rw [hc4, one_mul]
      · rfl
      · rfl
    obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 hn [b, c] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
    obtain ⟨u, π, hu, hπ, hπ0, hπ1, _, _⟩ := exists_XX_perm_4 (hn := hn) b c e f
      hbc (Ne.symm he.1) (Ne.symm hf.1) (Ne.symm he.2) (Ne.symm hf.2) hef
    have hconj := congrArg (fun x => φ hn (GenP.embed u) * x * (φ hn (GenP.embed u))⁻¹) hbase
    rw [φ_conj_permWord hu hπ, φ_conj_permWord hu hπ] at hconj
    simpa only [EqvFig7.permWord, List.map_cons, List.map_nil, EqvFig7.permGen, hπ0, hπ1] using hconj

/-- **Theorem 4.10 / Appendix A.4.2 (Completeness of Figure 8 for `𝒫_{2^n}^*`, `n ≥ 3` —
PROVED WITH ZERO `sorry`s!)**:
Given Theorem 4.4 (`CompletenessFig6 (2 ^ n)`) of Fang–Heunen–Kaarsgaard [17],
the 27-axiom Figure 8 equational theory (`EqvFig8 hn (canonFig8Macros n hn)`) is
both sound and complete for `𝒫_{2^n}^*`! -/
theorem theorem_4_10_completeness_fig8 {n : ℕ} (hn : 3 ≤ n)
    (hComp : GenG.CompletenessFig6 (2 ^ n)) :
    GenP.CompletenessFig8 hn (canonFig8Macros n hn) := by
  intro w1 w2
  constructor
  · intro heval
    have h7 : GenG.EqvFig7 (GenP.embed w1) (GenP.embed w2) :=
      (GenG.EqvFig7.proposition_4_8_complete hComp (GenP.embed w1) (GenP.embed w2)).mp heval
    have hφ : φ hn (GenP.embed w1) = φ hn (GenP.embed w2) := φ_eqvFig7 h7
    rw [φ_embed, φ_embed] at hφ
    have hq : qWord hn w1 = qWord hn w2 := congrArg GExt.q hφ
    exact qWord_eq_iff.mp hq
  · exact EqvFig8.sound

end CrossedProduct

end AppendixA4

end GenP

end RealCliffordCH

end
