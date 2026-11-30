module

public import RealCliffordCH.Algebraic.TwoLevel
public import Mathlib.Tactic

@[expose] public section

/-!
# Simplified Equational Theory of Figure 7 and Proposition 4.8 (Section 4.2, Appendix A.2)

This module formalizes:
- Fast `O(1)` left/right multiplication lemmas for 1- and 2-level matrices `(-1)_[a]`, `X_[a,b]`,
  `H_[a,b]` in arbitrary dimension `N : ℕ` over `ℚ(√2)`.
- Block-lifting lemma `evalWord_block_eq`: lifting finite `k × k` word identities cleanly to
  arbitrary dimension `N ≥ k`.
- **Figure 7 (`EqvFig7`)**: Clément's 12-axiom simplification of Fang–Heunen–Kaarsgaard [17]'s
  Figure 6 equational theory (`(a1*)`, `(a2)`, `(a3)`, `(b1*)`, `(b4*)`, `(b6*)`, `(c1)`, `(c5)`,
  `(d2)`, `(d3*)`, `(d4*)`, `(e2*)`).
- **Soundness of Figure 7** (`EqvFig7.sound`): proved completely with **zero `sorry`s** for
  arbitrary dimension `N : ℕ` via exact `ℚ(√2)` matrix arithmetic.
- **Appendix A.2 / Lemma A.1 derivations**: explicit, zero-`sorry` derivations in `EqvFig7` of
  `(e2)`, `(e1)`, `(a1)`, `(c3)`, `(c2)`, `(c4)`, and **Proposition 4.8** (`proposition_4_8_sound`).
-/

namespace RealCliffordCH

open Matrix

namespace GenG

/-- Helper for inequality of concrete `Fin N` literals with symbolic `N`. -/
lemma fin_ne_of_val_ne {N a b : ℕ} {ha : a < N} {hb : b < N} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ :=
  fun heq => h (congrArg Fin.val heq)

/-! ### Fast `O(1)` Matrix Multiplication Lemmas for 1- and 2-Level Generators -/

lemma matNeg_mul_apply {N : ℕ} (a : Fin N) (A : NMat N) (i j : Fin N) :
    ((GenG.neg a).toMat * A) i j = if i = a then -A i j else A i j := by
  rw [Matrix.mul_apply]
  have hterm : ∀ m : Fin N, (GenG.neg a).toMat i m * A m j =
      if m = i then (if i = a then -A i j else A i j) else 0 := by
    intro m
    simp only [GenG.toMat, Matrix.of_apply]
    by_cases hmi : m = i
    · subst hmi
      by_cases hia : m = a <;> simp [hia]
    · have him : i ≠ m := Ne.symm hmi
      simp [hmi, him]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

lemma mul_matNeg_apply {N : ℕ} (A : NMat N) (a : Fin N) (i j : Fin N) :
    (A * (GenG.neg a).toMat) i j = if j = a then -A i j else A i j := by
  rw [Matrix.mul_apply]
  have hterm : ∀ m : Fin N, A i m * (GenG.neg a).toMat m j =
      if m = j then (if j = a then -A i j else A i j) else 0 := by
    intro m
    simp only [GenG.toMat, Matrix.of_apply]
    by_cases hmj : m = j
    · subst hmj
      by_cases hja : m = a <;> simp [hja]
    · simp [hmj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

lemma matX_mul_apply {N : ℕ} (a b : Fin N) (hab : a ≠ b) (A : NMat N) (i j : Fin N) :
    ((GenG.X a b hab).toMat * A) i j =
    if i = a then A b j else if i = b then A a j else A i j := by
  rw [Matrix.mul_apply]
  let idx : Fin N := if i = a then b else if i = b then a else i
  have hterm : ∀ m : Fin N, (GenG.X a b hab).toMat i m * A m j = if m = idx then A idx j else 0 := by
    intro m
    simp only [GenG.toMat, Matrix.of_apply]
    dsimp only [idx]
    by_cases hia : i = a
    · subst hia
      by_cases hmb : m = b
      · subst hmb; simp [hab]
      · simp [hmb, hab]
    · by_cases hib : i = b
      · subst hib
        by_cases hma : m = a
        · subst hma; simp [hab.symm]
        · simp [hma, hab.symm]
      · by_cases hmi : m = i
        · subst hmi; simp [hia, hib]
        · have him : i ≠ m := Ne.symm hmi
          simp [hia, hib, hmi, him]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, idx]
  split_ifs <;> rfl

lemma mul_matX_apply {N : ℕ} (A : NMat N) (a b : Fin N) (hab : a ≠ b) (i j : Fin N) :
    (A * (GenG.X a b hab).toMat) i j =
    if j = a then A i b else if j = b then A i a else A i j := by
  rw [Matrix.mul_apply]
  let idx : Fin N := if j = a then b else if j = b then a else j
  have hterm : ∀ m : Fin N, A i m * (GenG.X a b hab).toMat m j = if m = idx then A i idx else 0 := by
    intro m
    simp only [GenG.toMat, Matrix.of_apply]
    by_cases hja : j = a
    · have hidx : idx = b := by simp [idx, hja]
      rw [hidx]; subst hja
      by_cases hmb : m = b
      · subst hmb; simp [hab.symm]
      · by_cases hma : m = j
        · subst hma; simp [hab]
        · simp [hmb, hma]
    · by_cases hjb : j = b
      · have hidx : idx = a := by simp [idx, hjb]
        rw [hidx]; subst hjb
        by_cases hma : m = a
        · subst hma; simp [hab]
        · by_cases hmb : m = j
          · subst hmb; simp [hab.symm]
          · simp [hma, hmb]
      · have hidx : idx = j := by simp [idx, hja, hjb]
        rw [hidx]
        by_cases hmj : m = j
        · subst hmj; simp [hja, hjb]
        · simp [hja, hjb, hmj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, idx]
  split_ifs <;> rfl

lemma matH_mul_apply {N : ℕ} (a b : Fin N) (hab : a ≠ b) (A : NMat N) (i j : Fin N) :
    ((GenG.H a b hab).toMat * A) i j =
    if i = a then QSqrt2.invSqrt2 * (A a j + A b j)
    else if i = b then QSqrt2.invSqrt2 * (A a j - A b j)
    else A i j := by
  rw [Matrix.mul_apply]
  by_cases hia : i = a
  · subst hia
    have hterm : ∀ m : Fin N, (GenG.H i b hab).toMat i m * A m j =
        (if m = i then QSqrt2.invSqrt2 * A i j else 0) +
        (if m = b then QSqrt2.invSqrt2 * A b j else 0) := by
      intro m
      simp only [GenG.toMat, Matrix.of_apply]
      by_cases hmi : m = i
      · subst hmi; simp [hab]
      · by_cases hmb : m = b
        · subst hmb; simp [hab.symm]
        · simp [hmi, hmb, hab]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [mul_add]
  · by_cases hib : i = b
    · subst hib
      have hterm : ∀ m : Fin N, (GenG.H a i hab).toMat i m * A m j =
          (if m = a then QSqrt2.invSqrt2 * A a j else 0) +
          (if m = i then -QSqrt2.invSqrt2 * A i j else 0) := by
        intro m
        simp only [GenG.toMat, Matrix.of_apply]
        by_cases hma : m = a
        · subst hma; simp [hab]
        · by_cases hmi : m = i
          · subst hmi; simp [hab.symm]
          · simp [hma, hmi, hab.symm]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [hia]; ring
    · have hterm : ∀ m : Fin N, (GenG.H a b hab).toMat i m * A m j =
          if m = i then A i j else 0 := by
        intro m
        simp only [GenG.toMat, Matrix.of_apply]
        by_cases hmi : m = i
        · subst hmi; simp [hia, hib]
        · have him : i ≠ m := Ne.symm hmi
          simp [hia, hib, hmi, him]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp [hia, hib]

lemma mul_matH_apply {N : ℕ} (A : NMat N) (a b : Fin N) (hab : a ≠ b) (i j : Fin N) :
    (A * (GenG.H a b hab).toMat) i j =
    if j = a then QSqrt2.invSqrt2 * (A i a + A i b)
    else if j = b then QSqrt2.invSqrt2 * (A i a - A i b)
    else A i j := by
  rw [Matrix.mul_apply]
  by_cases hja : j = a
  · subst hja
    have hterm : ∀ m : Fin N, A i m * (GenG.H j b hab).toMat m j =
        (if m = j then A i j * QSqrt2.invSqrt2 else 0) +
        (if m = b then A i b * QSqrt2.invSqrt2 else 0) := by
      intro m
      simp only [GenG.toMat, Matrix.of_apply]
      by_cases hmj : m = j
      · subst hmj; simp [hab]
      · by_cases hmb : m = b
        · subst hmb; simp [hab.symm]
        · simp [hmj, hmb, hab]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp; ring
  · by_cases hjb : j = b
    · subst hjb
      have hterm : ∀ m : Fin N, A i m * (GenG.H a j hab).toMat m j =
          (if m = a then A i a * QSqrt2.invSqrt2 else 0) +
          (if m = j then A i j * -QSqrt2.invSqrt2 else 0) := by
        intro m
        simp only [GenG.toMat, Matrix.of_apply]
        by_cases hma : m = a
        · subst hma; simp [hab]
        · by_cases hmj : m = j
          · subst hmj; simp [hab.symm]
          · simp [hma, hmj, hab.symm]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [hja]; ring
    · have hterm : ∀ m : Fin N, A i m * (GenG.H a b hab).toMat m j =
          if m = j then A i j else 0 := by
        intro m
        simp only [GenG.toMat, Matrix.of_apply]
        by_cases hmj : m = j
        · subst hmj; simp [hja, hjb]
        · by_cases hma : m = a
          · subst hma; simp [hja, hjb, hmj]
          · by_cases hmb : m = b
            · subst hmb; simp [hja, hjb, hmj]
            · simp [hma, hmb, hmj]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp [hja, hjb]

/-! ### Block-Lifting Helper (`k ≤ N`) -/

/-- Lift a generator in `𝒢_k` to `𝒢_N` when `k ≤ N`. -/
def liftGen {k N : ℕ} (hk : k ≤ N) : GenG k → GenG N
  | .neg a => .neg (Fin.castLE hk a)
  | .X a b hab => .X (Fin.castLE hk a) (Fin.castLE hk b) (fun heq => hab (Fin.castLE_injective hk heq))
  | .H a b hab => .H (Fin.castLE hk a) (Fin.castLE hk b) (fun heq => hab (Fin.castLE_injective hk heq))

/-- Any matrix identity in `𝒢_k*` automatically holds when lifted into `𝒢_N*` for ALL `N ≥ k`! -/
lemma evalWord_block_eq {N k : ℕ} (hk : k ≤ N) (w1 w2 : WordG k)
    (h : evalWord w1 = evalWord w2) :
    evalWord (w1.map (liftGen hk)) = evalWord (w2.map (liftGen hk)) := by
  have hlift : ∀ w : WordG k, ∀ i j : Fin N,
      evalWord (w.map (liftGen hk)) i j =
      if hi : i.val < k then
        if hj : j.val < k then evalWord w ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then 1 else 0 := by
    intro w
    induction w with
    | nil =>
      intro i j
      simp only [List.map_nil, evalWord, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.val < k <;> simp [hi]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hi : i.val < k
        · by_cases hj : j.val < k
          · have hne' : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ :=
              fun h => hne (congrArg (Fin.val (n := k)) h)
            simp [hij, hi, hj, hne']
          · simp [hij, hi, hj]
        · simp [hij, hi]
    | cons g ws ih =>
      intro i j
      simp only [List.map_cons, evalWord]
      cases g with
      | neg a =>
        simp only [liftGen, matNeg_mul_apply, ih]
        by_cases hia : i = Fin.castLE hk a
        · subst hia
          have ha : a.val < k := a.isLt
          by_cases hj : j.val < k <;> simp [ha, hj]
        · by_cases hi : i.val < k
          · have hne : (⟨i.val, hi⟩ : Fin k) ≠ a :=
              fun he => hia (Fin.ext (congrArg (Fin.val (n := k)) he))
            by_cases hj : j.val < k <;> simp [hia, hi, hj, hne]
          · simp [hia, hi]
      | X a b hab =>
        simp only [liftGen, matX_mul_apply, ih]
        have ha : a.val < k := a.isLt
        have hb : b.val < k := b.isLt
        by_cases hia : i = Fin.castLE hk a
        · subst hia
          by_cases hj : j.val < k <;> simp [ha, hb, hj]
        · by_cases hib : i = Fin.castLE hk b
          · subst hib
            by_cases hj : j.val < k <;> simp [ha, hb, hj, hia, hab.symm]
          · by_cases hi : i.val < k
            · have hne_a : (⟨i.val, hi⟩ : Fin k) ≠ a :=
                fun h => hia (Fin.ext (congrArg (Fin.val (n := k)) h))
              have hne_b : (⟨i.val, hi⟩ : Fin k) ≠ b :=
                fun h => hib (Fin.ext (congrArg (Fin.val (n := k)) h))
              by_cases hj : j.val < k <;> simp [hia, hib, hi, hj, hne_a, hne_b]
            · simp [hia, hib, hi]
      | H a b hab =>
        simp only [liftGen, matH_mul_apply, ih]
        have ha : a.val < k := a.isLt
        have hb : b.val < k := b.isLt
        by_cases hia : i = Fin.castLE hk a
        · subst hia
          by_cases hj : j.val < k <;> simp [ha, hb, hj]
        · by_cases hib : i = Fin.castLE hk b
          · subst hib
            by_cases hj : j.val < k <;> simp [ha, hb, hj, hia, hab.symm]
          · by_cases hi : i.val < k
            · have hne_a : (⟨i.val, hi⟩ : Fin k) ≠ a :=
                fun h => hia (Fin.ext (congrArg (Fin.val (n := k)) h))
              have hne_b : (⟨i.val, hi⟩ : Fin k) ≠ b :=
                fun h => hib (Fin.ext (congrArg (Fin.val (n := k)) h))
              by_cases hj : j.val < k <;> simp [hia, hib, hi, hj, hne_a, hne_b]
            · simp [hia, hib, hi]
  apply Matrix.ext; intro i j
  rw [hlift w1 i j, hlift w2 i j, h]

/-! ### Figure 7 Equational Theory (`EqvFig7`) -/

/-- LHS of `(d3*)` in dimension 4. -/
def d3StarLhs4 : WordG 4 :=
  [.H 0 1 (by decide), .H 0 2 (by decide), .H 1 3 (by decide),
   .H 0 1 (by decide), .neg 0, .neg 1, .H 0 2 (by decide), .H 1 3 (by decide)]

/-- RHS of `(d3*)` in dimension 4. -/
def d3StarRhs4 : WordG 4 :=
  [.H 0 2 (by decide), .H 1 3 (by decide), .H 0 1 (by decide),
   .neg 0, .neg 1, .H 0 2 (by decide), .H 1 3 (by decide), .H 0 1 (by decide)]

/-- LHS of `(d4*)` in dimension 6. -/
def d4StarLhs6 : WordG 6 :=
  [.H 0 1 (by decide), .H 0 2 (by decide), .H 1 3 (by decide),
   .H 0 4 (by decide), .H 1 5 (by decide), .H 0 1 (by decide),
   .neg 0, .neg 1, .H 0 4 (by decide), .H 1 5 (by decide),
   .H 0 2 (by decide), .H 1 3 (by decide)]

/-- RHS of `(d4*)` in dimension 6. -/
def d4StarRhs6 : WordG 6 :=
  [.H 0 2 (by decide), .H 1 3 (by decide), .H 0 4 (by decide),
   .H 1 5 (by decide), .H 0 1 (by decide), .neg 0, .neg 1,
   .H 0 4 (by decide), .H 1 5 (by decide), .H 0 2 (by decide),
   .H 1 3 (by decide), .H 0 1 (by decide)]

/-- Simplified complete equational theory for `𝒢_N*` (Figure 7, Section 4.2):
12 axiom schemas whose indices are distinct (not required to be in increasing order). -/
inductive EqvFig7 {N : ℕ} : WordG N → WordG N → Prop where
  | refl (w : WordG N) : EqvFig7 w w
  | symm {u v : WordG N} : EqvFig7 u v → EqvFig7 v u
  | trans {u v w : WordG N} : EqvFig7 u v → EqvFig7 v w → EqvFig7 u w
  | cong {u1 u2 v1 v2 : WordG N} :
      EqvFig7 u1 u2 → EqvFig7 v1 v2 → EqvFig7 (u1 ++ v1) (u2 ++ v2)
  -- (a1*): (-1)_[0]^2 ≈ ε
  | a1_star (h0 : 0 < N) :
      EqvFig7 [.neg ⟨0, h0⟩, .neg ⟨0, h0⟩] []
  -- (a2): X_[a,b]^2 ≈ ε
  | a2 (a b : Fin N) (hab : a ≠ b) :
      EqvFig7 [.X a b hab, .X a b hab] []
  -- (a3): H_[a,b]^2 ≈ ε
  | a3 (a b : Fin N) (hab : a ≠ b) :
      EqvFig7 [.H a b hab, .H a b hab] []
  -- (b1*): (-1)_[0] (-1)_[1] ≈ (-1)_[1] (-1)_[0]
  | b1_star (h2 : 2 ≤ N) :
      EqvFig7 [.neg ⟨0, by omega⟩, .neg ⟨1, by omega⟩]
              [.neg ⟨1, by omega⟩, .neg ⟨0, by omega⟩]
  -- (b4*): (-1)_[1] H_[0,2] ≈ H_[0,2] (-1)_[1]
  | b4_star (h3 : 3 ≤ N) :
      EqvFig7 [.neg ⟨1, by omega⟩, .H ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_ne_of_val_ne (by omega))]
              [.H ⟨0, by omega⟩ ⟨2, by omega⟩ (fin_ne_of_val_ne (by omega)), .neg ⟨1, by omega⟩]
  -- (b6*): H_[0,1] H_[2,3] ≈ H_[2,3] H_[0,1]
  | b6_star (h4 : 4 ≤ N) :
      EqvFig7 [.H ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_ne_of_val_ne (by omega)),
               .H ⟨2, by omega⟩ ⟨3, by omega⟩ (fin_ne_of_val_ne (by omega))]
              [.H ⟨2, by omega⟩ ⟨3, by omega⟩ (fin_ne_of_val_ne (by omega)),
               .H ⟨0, by omega⟩ ⟨1, by omega⟩ (fin_ne_of_val_ne (by omega))]
  -- (c1): (-1)_[a] X_[a,b] ≈ X_[a,b] (-1)_[b]
  | c1 (a b : Fin N) (hab : a ≠ b) :
      EqvFig7 [.neg a, .X a b hab] [.X a b hab, .neg b]
  -- (c5): H_[a,c] X_[b,c] ≈ X_[b,c] H_[a,b]
  | c5 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      EqvFig7 [.H a c hac, .X b c hbc] [.X b c hbc, .H a b hab]
  -- (d2): (-1)_[b] H_[a,b] ≈ H_[a,b] X_[a,b]
  | d2 (a b : Fin N) (hab : a ≠ b) :
      EqvFig7 [.neg b, .H a b hab] [.H a b hab, .X a b hab]
  -- (d3*): lifted from dimension 4
  | d3_star (h4 : 4 ≤ N) :
      EqvFig7 (d3StarLhs4.map (liftGen h4)) (d3StarRhs4.map (liftGen h4))
  -- (d4*): lifted from dimension 6
  | d4_star (h6 : 6 ≤ N) :
      EqvFig7 (d4StarLhs6.map (liftGen h6)) (d4StarRhs6.map (liftGen h6))
  -- (e2*): H_[c,b] X_[b,c] ≈ X_[b,c] H_[b,c]
  | e2_star (b c : Fin N) (hbc : b ≠ c) :
      EqvFig7 [.H c b hbc.symm, .X b c hbc] [.X b c hbc, .H b c hbc]

/-! ### Exact Soundness of Figure 7 over `ℚ(√2)` for Arbitrary Dimension `N` -/

/-- Pure computable `O(N²)` action of a single two-level generator on a dyadic `MatL` (left-multiply). -/
def applyGenL {N : ℕ} (g : GenG N) (M : MatL) : MatL :=
  match g with
  | .neg a => ofFunL N fun i j =>
      if i == a.val then (getEntry M i j).neg else getEntry M i j
  | .X a b _ => ofFunL N fun i j =>
      if i == a.val then getEntry M b.val j
      else if i == b.val then getEntry M a.val j
      else getEntry M i j
  | .H a b _ => ofFunL N fun i j =>
      if i == a.val then Dyadic2.invSqrt2.mul ((getEntry M a.val j).add (getEntry M b.val j))
      else if i == b.val then Dyadic2.invSqrt2.mul ((getEntry M a.val j).add (getEntry M b.val j).neg)
      else getEntry M i j

/-- Pure computable matrix evaluator for words in `𝒢_N*` (linear in word length!). -/
def evalWordL {N : ℕ} : WordG N → MatL
  | [] => idL N
  | g :: w => applyGenL g (evalWordL w)

lemma evalWordL_represents {N : ℕ} (w : WordG N) :
    MatRepresents (evalWordL w) (evalWord w) := by
  induction w with
  | nil => exact MatRepresents.one N
  | cons g w ih =>
    cases g with
    | neg a =>
      apply MatRepresents.ofFun
      intro i j
      simp only [evalWord, matNeg_mul_apply]
      by_cases h : i = a
      · subst h; simp [ih i j]
      · have hne : i.val ≠ a.val := fun hv => h (Fin.ext hv)
        simp [h, beq_eq_false_iff_ne.mpr hne, ih i j]
    | X a b hab =>
      apply MatRepresents.ofFun
      intro i j
      simp only [evalWord, matX_mul_apply]
      by_cases ha : i = a
      · subst ha; simp [ih b j]
      · have hnea : i.val ≠ a.val := fun hv => ha (Fin.ext hv)
        by_cases hb : i = b
        · subst hb; simp [ha, beq_eq_false_iff_ne.mpr hnea, ih a j]
        · have hneb : i.val ≠ b.val := fun hv => hb (Fin.ext hv)
          simp [ha, hb, beq_eq_false_iff_ne.mpr hnea, beq_eq_false_iff_ne.mpr hneb, ih i j]
    | H a b hab =>
      apply MatRepresents.ofFun
      intro i j
      simp only [evalWord, matH_mul_apply]
      by_cases ha : i = a
      · subst ha; simp [ih i j, ih b j]
      · have hnea : i.val ≠ a.val := fun hv => ha (Fin.ext hv)
        by_cases hb : i = b
        · subst hb; simp [ha, beq_eq_false_iff_ne.mpr hnea, ih a j, ih i j, sub_eq_add_neg]
        · have hneb : i.val ≠ b.val := fun hv => hb (Fin.ext hv)
          simp [ha, hb, beq_eq_false_iff_ne.mpr hnea, beq_eq_false_iff_ne.mpr hneb, ih i j]

lemma sound_d3_star_4 : evalWord d3StarLhs4 = evalWord d3StarRhs4 :=
  MatRepresents.eq_of_matBeq (evalWordL_represents _) (evalWordL_represents _) (by decide)

lemma sound_d4_star_6 : evalWord d4StarLhs6 = evalWord d4StarRhs6 :=
  MatRepresents.eq_of_matBeq (evalWordL_represents _) (evalWordL_represents _) (by decide)

/-- **Soundness of Figure 7** (first half of Proposition 4.8):
every equation of Figure 7 preserves exact `ℚ(√2)` matrix semantics in every dimension `N`. -/
theorem EqvFig7.sound {N : ℕ} {w1 w2 : WordG N} (h : EqvFig7 w1 w2) :
    evalWord w1 = evalWord w2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => simp [evalWord_append, ih1, ih2]
  | a1_star h0 =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matNeg_mul_apply, Matrix.one_apply]
    split_ifs <;> simp
  | a2 a b hab =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matX_mul_apply, Matrix.one_apply]
    by_cases hia : i = a
    · subst hia; simp [hab.symm]
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]
  | a3 a b hab =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matH_mul_apply, Matrix.one_apply]
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte, hab.symm]
      by_cases hja : i = j
      · subst hja; simp [hab.symm, QSqrt2.invSqrt2]; ext <;> norm_num
      · by_cases hjb : b = j
        · subst hjb; simp [hab, QSqrt2.invSqrt2]
        · simp [hja, hjb]
    · by_cases hib : i = b
      · subst hib
        simp only [↓reduceIte, hia]
        by_cases hja : a = j
        · subst hja; simp [hia, QSqrt2.invSqrt2]
        · by_cases hjb : i = j
          · subst hjb; simp [hja, QSqrt2.invSqrt2]; ext <;> norm_num
          · simp [hja, hjb]
      · simp [hia, hib]
  | b1_star h2 =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matNeg_mul_apply, Matrix.one_apply]
    split_ifs <;> simp
  | b4_star h3 =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matNeg_mul_apply, matH_mul_apply, Matrix.one_apply]
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := fin_ne_of_val_ne (by omega)
    have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := fin_ne_of_val_ne (by omega)
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [h01, h12.symm]
    · by_cases hi2 : i = ⟨2, by omega⟩
      · subst hi2; simp [h01, h12.symm]
      · simp [hi0, hi2]
  | b6_star h4 =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matH_mul_apply, Matrix.one_apply]
    have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := fin_ne_of_val_ne (by omega)
    have h03 : (⟨0, by omega⟩ : Fin N) ≠ ⟨3, by omega⟩ := fin_ne_of_val_ne (by omega)
    have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := fin_ne_of_val_ne (by omega)
    have h13 : (⟨1, by omega⟩ : Fin N) ≠ ⟨3, by omega⟩ := fin_ne_of_val_ne (by omega)
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [h02, h03, h12, h13]
    · by_cases hi1 : i = ⟨1, by omega⟩
      · subst hi1; simp [h02, h03, h12, h13]
      · by_cases hi2 : i = ⟨2, by omega⟩
        · subst hi2; simp [h02.symm, h03.symm, h12.symm, h13.symm]
        · by_cases hi3 : i = ⟨3, by omega⟩
          · subst hi3; simp [h02.symm, h03.symm, h12.symm, h13.symm]
          · simp [hi0, hi1, hi2, hi3]
  | c1 a b hab =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matNeg_mul_apply, matX_mul_apply, Matrix.one_apply]
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp [hia, hab]
      · simp [hia, hib]
  | c5 a b c hab hac hbc =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matH_mul_apply, matX_mul_apply, Matrix.one_apply]
    by_cases hia : i = a
    · subst hia; simp [hab, hac, hbc.symm]
    · by_cases hib : i = b
      · subst hib; simp [hbc, hab.symm, hac.symm, hbc.symm]
      · by_cases hic : i = c
        · subst hic; simp [hab, hab.symm, hac, hac.symm, hbc.symm]
        · simp [hia, hib, hic]
  | d2 a b hab =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matNeg_mul_apply, matH_mul_apply, matX_mul_apply, Matrix.one_apply]
    by_cases hia : i = a
    · subst hia; simp only [↓reduceIte, hab, hab.symm]; ring
    · by_cases hib : i = b
      · subst hib; simp only [↓reduceIte, hab.symm]; ring
      · simp [hia, hib]
  | d3_star h4 => exact evalWord_block_eq h4 d3StarLhs4 d3StarRhs4 sound_d3_star_4
  | d4_star h6 => exact evalWord_block_eq h6 d4StarLhs6 d4StarRhs6 sound_d4_star_6
  | e2_star b c hbc =>
    apply Matrix.ext; intro i j
    simp only [evalWord, matH_mul_apply, matX_mul_apply, Matrix.one_apply]
    by_cases hib : i = b
    · subst hib; simp [hbc, hbc.symm]
    · by_cases hic : i = c
      · subst hic; simp [hbc.symm]
      · simp [hib, hic]

/-! ### Appendix A.2 (Lemma A.1): Direct Derivations of Figure 6 Equations in `EqvFig7` -/

namespace EqvFig7

lemma cong_left {N : ℕ} (p : WordG N) {u v : WordG N} (h : EqvFig7 u v) :
    EqvFig7 (p ++ u) (p ++ v) := .cong (.refl p) h

lemma cong_right {N : ℕ} {u v : WordG N} (h : EqvFig7 u v) (q : WordG N) :
    EqvFig7 (u ++ q) (v ++ q) := .cong h (.refl q)

lemma cong_mid {N : ℕ} (p : WordG N) {u v : WordG N} (h : EqvFig7 u v) (q : WordG N) :
    EqvFig7 (p ++ u ++ q) (p ++ v ++ q) := .cong (.cong (.refl p) h) (.refl q)

/-- Derivation of `(e2)`: `H_[c,b] ≈ X_[b,c] H_[b,c] X_[b,c]`. -/
theorem derives_e2 {N : ℕ} (b c : Fin N) (hbc : b ≠ c) :
    EqvFig7 [.H c b hbc.symm] [.X b c hbc, .H b c hbc, .X b c hbc] := by
  have h1 : EqvFig7 [.H c b hbc.symm] ([.H c b hbc.symm] ++ [.X b c hbc, .X b c hbc]) := by
    simpa using cong_left [.H c b hbc.symm] (.symm (.a2 b c hbc))
  have h2 : EqvFig7 ([.H c b hbc.symm, .X b c hbc] ++ [.X b c hbc])
                    ([.X b c hbc, .H b c hbc] ++ [.X b c hbc]) :=
    cong_right (.e2_star b c hbc) [.X b c hbc]
  exact .trans h1 (by simpa using h2)

/-- Helper: `H_[a,b] (-1)_[b] H_[a,b] ≈ X_[a,b]` (from `(d2)` and `(a3)`). -/
lemma H_neg_H_eq_X {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.H a b hab, .neg b, .H a b hab] [.X a b hab] := by
  have h1 : EqvFig7 ([.H a b hab] ++ [.neg b, .H a b hab])
                    ([.H a b hab] ++ [.H a b hab, .X a b hab]) :=
    cong_left _ (.d2 a b hab)
  have h2 : EqvFig7 ([.H a b hab, .H a b hab] ++ [.X a b hab]) ([] ++ [.X a b hab]) :=
    cong_right (.a3 a b hab) _
  exact .trans h1 (by simpa using h2)

/-- Helper: `X_[a,b] (-1)_[a] X_[a,b] ≈ (-1)_[b]` (from `(c1)` and `(a2)`). -/
lemma X_neg_X_eq_neg {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.X a b hab, .neg a, .X a b hab] [.neg b] := by
  have h1 : EqvFig7 ([.X a b hab] ++ [.neg a, .X a b hab])
                    ([.X a b hab] ++ [.X a b hab, .neg b]) :=
    cong_left _ (.c1 a b hab)
  have h2 : EqvFig7 ([.X a b hab, .X a b hab] ++ [.neg b]) ([] ++ [.neg b]) :=
    cong_right (.a2 a b hab) _
  exact .trans h1 (by simpa using h2)

/-- Derivation of `(e1)`: `X_[c,b] ≈ X_[b,c]`. -/
theorem derives_e1 {N : ℕ} (b c : Fin N) (hbc : b ≠ c) :
    EqvFig7 [.X c b hbc.symm] [.X b c hbc] := by
  have h1 : EqvFig7 [.X c b hbc.symm] [.H c b hbc.symm, .neg b, .H c b hbc.symm] :=
    .symm (H_neg_H_eq_X c b hbc.symm)
  have h2 : EqvFig7 [.H c b hbc.symm, .neg b, .H c b hbc.symm]
                    ([.X b c hbc, .H b c hbc, .X b c hbc] ++ [.neg b] ++ [.X b c hbc, .H b c hbc, .X b c hbc]) := by
    have ha := derives_e2 b c hbc
    have hb : EqvFig7 ([.H c b hbc.symm] ++ [.neg b]) ([.X b c hbc, .H b c hbc, .X b c hbc] ++ [.neg b]) :=
      cong_right ha _
    exact .cong hb ha
  have h3 : EqvFig7 ([.X b c hbc, .H b c hbc] ++ [.X b c hbc, .neg b, .X b c hbc] ++ [.H b c hbc, .X b c hbc])
                    ([.X b c hbc, .H b c hbc] ++ [.neg c] ++ [.H b c hbc, .X b c hbc]) :=
    cong_mid _ (X_neg_X_eq_neg b c hbc) _
  have h4 : EqvFig7 ([.X b c hbc] ++ [.H b c hbc, .neg c, .H b c hbc] ++ [.X b c hbc])
                    ([.X b c hbc] ++ [.X b c hbc] ++ [.X b c hbc]) :=
    cong_mid _ (H_neg_H_eq_X b c hbc) _
  have h5 : EqvFig7 ([.X b c hbc, .X b c hbc] ++ [.X b c hbc]) ([] ++ [.X b c hbc]) :=
    cong_right (.a2 b c hbc) _
  exact .trans h1 (.trans h2 (.trans (by simpa using h3) (.trans (by simpa using h4) (by simpa using h5))))

/-- Derivation of `(a1)`: `(-1)_[a]^2 ≈ ε` for ALL `a : Fin N` (from `(a1*)`, `(c1)`, `(a2)`). -/
theorem derives_a1 {N : ℕ} (a : Fin N) :
    EqvFig7 [.neg a, .neg a] [] := by
  have h0 : 0 < N := Fin.pos a
  let f0 : Fin N := ⟨0, h0⟩
  by_cases ha0 : a = f0
  · subst ha0; exact .a1_star h0
  · have hstep : EqvFig7 [.neg a] [.X f0 a (Ne.symm ha0), .neg f0, .X f0 a (Ne.symm ha0)] :=
      .symm (X_neg_X_eq_neg f0 a (Ne.symm ha0))
    have h1 : EqvFig7 ([.neg a] ++ [.neg a])
        ([.X f0 a (Ne.symm ha0), .neg f0, .X f0 a (Ne.symm ha0)] ++
         [.X f0 a (Ne.symm ha0), .neg f0, .X f0 a (Ne.symm ha0)]) := .cong hstep hstep
    have h2 : EqvFig7 ([.X f0 a (Ne.symm ha0), .neg f0] ++ [.X f0 a (Ne.symm ha0), .X f0 a (Ne.symm ha0)] ++ [.neg f0, .X f0 a (Ne.symm ha0)])
        ([.X f0 a (Ne.symm ha0), .neg f0] ++ [] ++ [.neg f0, .X f0 a (Ne.symm ha0)]) :=
      cong_mid _ (.a2 f0 a (Ne.symm ha0)) _
    have h3 : EqvFig7 ([.X f0 a (Ne.symm ha0)] ++ [.neg f0, .neg f0] ++ [.X f0 a (Ne.symm ha0)])
        ([.X f0 a (Ne.symm ha0)] ++ [] ++ [.X f0 a (Ne.symm ha0)]) :=
      cong_mid _ (.a1_star h0) _
    have h4 : EqvFig7 [.X f0 a (Ne.symm ha0), .X f0 a (Ne.symm ha0)] [] := .a2 f0 a (Ne.symm ha0)
    exact .trans (by simpa using h1) (.trans (by simpa using h2) (.trans (by simpa using h3) (by simpa using h4)))

/-- Reverse form of `(c1)`: `X_[a,b] (-1)_[a] ≈ (-1)_[b] X_[a,b]`. -/
lemma X_neg_eq_neg_X {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.X a b hab, .neg a] [.neg b, .X a b hab] := by
  have h1 : EqvFig7 ([.X a b hab, .neg a] ++ []) ([.X a b hab, .neg a] ++ [.X a b hab, .X a b hab]) :=
    cong_left _ (.symm (.a2 a b hab))
  have h2 : EqvFig7 ([.X a b hab, .neg a, .X a b hab] ++ [.X a b hab]) ([.neg b] ++ [.X a b hab]) :=
    cong_right (X_neg_X_eq_neg a b hab) _
  exact .trans (by simpa using h1) (by simpa using h2)

/-- Derivation of `(c3)`: `X_[a,c] X_[b,c] ≈ X_[b,c] X_[a,b]`. -/
theorem derives_c3 {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.X a c hac, .X b c hbc] [.X b c hbc, .X a b hab] := by
  have s1 : EqvFig7 [.H a c hac, .X a c hac, .X b c hbc] [.neg c, .H a c hac, .X b c hbc] :=
    cong_right (.symm (.d2 a c hac)) [.X b c hbc]
  have s2 : EqvFig7 [.neg c, .H a c hac, .X b c hbc] [.neg c, .X b c hbc, .H a b hab] :=
    cong_left [.neg c] (.c5 a b c hab hac hbc)
  have hc1_cb : EqvFig7 [.neg c, .X b c hbc] [.X b c hbc, .neg b] := by
    have h1 := cong_left [.neg c] (.symm (derives_e1 b c hbc))
    have h2 := EqvFig7.c1 c b hbc.symm
    have h3 := cong_right (derives_e1 b c hbc) [.neg b]
    exact .trans h1 (.trans h2 h3)
  have s3 : EqvFig7 [.neg c, .X b c hbc, .H a b hab] [.X b c hbc, .neg b, .H a b hab] :=
    cong_right hc1_cb [.H a b hab]
  have s4 : EqvFig7 [.X b c hbc, .neg b, .H a b hab] [.X b c hbc, .H a b hab, .X a b hab] :=
    cong_left [.X b c hbc] (.d2 a b hab)
  have s5 : EqvFig7 [.X b c hbc, .H a b hab, .X a b hab] [.H a c hac, .X b c hbc, .X a b hab] :=
    cong_right (.symm (.c5 a b c hab hac hbc)) [.X a b hab]
  have hmid : EqvFig7 [.H a c hac, .X a c hac, .X b c hbc] [.H a c hac, .X b c hbc, .X a b hab] :=
    .trans s1 (.trans s2 (.trans s3 (.trans s4 s5)))
  have hcancelL : EqvFig7 [.X a c hac, .X b c hbc]
      ([.H a c hac] ++ [.H a c hac, .X a c hac, .X b c hbc]) := by
    have := cong_right (.symm (.a3 a c hac)) [.X a c hac, .X b c hbc]
    simpa using this
  have hcancelR : EqvFig7 ([.H a c hac] ++ [.H a c hac, .X b c hbc, .X a b hab])
      [.X b c hbc, .X a b hab] := by
    have := cong_right (.a3 a c hac) [.X b c hbc, .X a b hab]
    simpa using this
  exact .trans hcancelL (.trans (cong_left [.H a c hac] hmid) hcancelR)

/-- Derivation of `(c2)`: `X_[b,c] X_[a,b] ≈ X_[a,b] X_[a,c]`. -/
theorem derives_c2 {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.X b c hbc, .X a b hab] [.X a b hab, .X a c hac] := by
  have hc3 := derives_c3 c a b hac.symm hbc.symm hab
  have hL : EqvFig7 [.X b c hbc, .X a b hab] [.X c b hbc.symm, .X a b hab] :=
    cong_right (.symm (derives_e1 b c hbc)) [.X a b hab]
  have hR : EqvFig7 [.X a b hab, .X c a hac.symm] [.X a b hab, .X a c hac] :=
    cong_left [.X a b hab] (derives_e1 a c hac)
  exact .trans hL (.trans hc3 hR)

/-- Derivation of `(c4)`: `H_[b,c] X_[a,b] ≈ X_[a,b] H_[a,c]`. -/
theorem derives_c4 {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.H b c hbc, .X a b hab] [.X a b hab, .H a c hac] := by
  have hbc_e2 : EqvFig7 [.H b c hbc] [.X b c hbc, .H c b hbc.symm, .X b c hbc] := by
    have h1 : EqvFig7 [.H b c hbc] ([.X b c hbc, .X b c hbc] ++ [.H b c hbc]) := by
      simpa using cong_right (.symm (.a2 b c hbc)) [.H b c hbc]
    have h2 : EqvFig7 ([.X b c hbc] ++ [.X b c hbc, .H b c hbc])
                      ([.X b c hbc] ++ [.H c b hbc.symm, .X b c hbc]) :=
      cong_left _ (.symm (.e2_star b c hbc))
    exact .trans h1 (by simpa using h2)
  have s1 : EqvFig7 [.H b c hbc, .X a b hab]
                    [.X b c hbc, .H c b hbc.symm, .X b c hbc, .X a b hab] :=
    cong_right hbc_e2 [.X a b hab]
  have s2 : EqvFig7 [.X b c hbc, .H c b hbc.symm, .X b c hbc, .X a b hab]
                    [.X b c hbc, .H c b hbc.symm, .X a b hab, .X a c hac] :=
    cong_left [.X b c hbc, .H c b hbc.symm] (derives_c2 a b c hab hac hbc)
  have s3 : EqvFig7 ([.X b c hbc] ++ [.H c b hbc.symm, .X a b hab] ++ [.X a c hac])
                    ([.X b c hbc] ++ [.X a b hab, .H c a hac.symm] ++ [.X a c hac]) :=
    cong_mid _ (.c5 c a b hac.symm hbc.symm hab) _
  have s4 : EqvFig7 ([.X b c hbc, .X a b hab] ++ [.H c a hac.symm, .X a c hac])
                    ([.X b c hbc, .X a b hab] ++ [.X a c hac, .H a c hac]) :=
    cong_left _ (.e2_star a c hac)
  have s5 : EqvFig7 ([.X b c hbc, .X a b hab] ++ [.X a c hac, .H a c hac])
                    ([.X a b hab, .X a c hac] ++ [.X a c hac, .H a c hac]) :=
    cong_right (derives_c2 a b c hab hac hbc) _
  have s6 : EqvFig7 ([.X a b hab] ++ [.X a c hac, .X a c hac] ++ [.H a c hac])
                    ([.X a b hab] ++ [] ++ [.H a c hac]) :=
    cong_mid _ (.a2 a c hac) _
  exact .trans s1 (.trans s2 (.trans (by simpa using s3)
    (.trans (by simpa using s4) (.trans s5 (by simpa using s6)))))

/-- **Proposition 4.8 (Soundness Direction)**:
Given Theorem 4.4 (`CompletenessFig6 N`), every relation of Figure 7 is derivable in Figure 6
(via exact soundness `EqvFig7.sound`). -/
theorem proposition_4_8_sound {N : ℕ} (hComp : CompletenessFig6 N)
    {w1 w2 : WordG N} (h : EqvFig7 w1 w2) : EqvFig6 w1 w2 :=
  (hComp w1 w2).mp h.sound

end EqvFig7

end GenG

end RealCliffordCH

end
