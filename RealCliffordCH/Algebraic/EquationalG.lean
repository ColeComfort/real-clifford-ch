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

/-! ### Full Lemma A.1 (Appendix A.2): Deriving All of Figure 6 from Figure 7 -/

/-- Every generator in `𝒢_N` is an involution in `EqvFig7`. -/
lemma gen_sq {N : ℕ} (g : GenG N) : EqvFig7 [g, g] [] := by
  cases g with
  | neg a => exact derives_a1 a
  | X a b hab => exact .a2 a b hab
  | H a b hab => exact .a3 a b hab

lemma word_mul_reverse {N : ℕ} (w : WordG N) : EqvFig7 (w ++ w.reverse) [] := by
  induction w with
  | nil => exact .refl []
  | cons g ws ih =>
    have h1 : EqvFig7 ([g] ++ (ws ++ ws.reverse) ++ [g]) ([g] ++ [] ++ [g]) :=
      cong_mid [g] ih [g]
    have h2 : EqvFig7 ([g] ++ [] ++ [g]) [] := by simpa using gen_sq g
    simpa [List.append_assoc] using EqvFig7.trans h1 h2

lemma reverse_mul_word {N : ℕ} (w : WordG N) : EqvFig7 (w.reverse ++ w) [] := by
  simpa using word_mul_reverse w.reverse

lemma cancel_left {N : ℕ} (p : WordG N) {u v : WordG N} (h : EqvFig7 (p ++ u) (p ++ v)) :
    EqvFig7 u v := by
  have h1 : EqvFig7 u ((p.reverse ++ p) ++ u) := by
    simpa using cong_right (.symm (reverse_mul_word p)) u
  have h2 : EqvFig7 (p.reverse ++ (p ++ u)) (p.reverse ++ (p ++ v)) := cong_left p.reverse h
  have h3 : EqvFig7 ((p.reverse ++ p) ++ v) v := by
    simpa using cong_right (reverse_mul_word p) v
  exact .trans h1 (.trans (by simpa [List.append_assoc] using h2) (by simpa [List.append_assoc] using h3))

lemma cancel_right {N : ℕ} (q : WordG N) {u v : WordG N} (h : EqvFig7 (u ++ q) (v ++ q)) :
    EqvFig7 u v := by
  have h1 : EqvFig7 u (u ++ (q ++ q.reverse)) := by
    simpa using cong_left u (.symm (word_mul_reverse q))
  have h2 : EqvFig7 ((u ++ q) ++ q.reverse) ((v ++ q) ++ q.reverse) := cong_right h q.reverse
  have h3 : EqvFig7 (v ++ (q ++ q.reverse)) v := by
    simpa using cong_left v (word_mul_reverse q)
  exact .trans h1 (.trans (by simpa [List.append_assoc] using h2) (by simpa [List.append_assoc] using h3))

lemma eqv_reverse {N : ℕ} {u v : WordG N} (h : EqvFig7 u v) : EqvFig7 u.reverse v.reverse := by
  have h1 : EqvFig7 u.reverse (u.reverse ++ (v ++ v.reverse)) := by
    simpa using cong_left u.reverse (.symm (word_mul_reverse v))
  have h2 : EqvFig7 (u.reverse ++ (v ++ v.reverse)) (u.reverse ++ (u ++ v.reverse)) :=
    cong_left u.reverse (cong_right (.symm h) v.reverse)
  have h3 : EqvFig7 ((u.reverse ++ u) ++ v.reverse) v.reverse := by
    simpa using cong_right (reverse_mul_word u) v.reverse
  exact .trans h1 (.trans h2 (by simpa [List.append_assoc] using h3))

lemma conj_eqv {N : ℕ} (p : WordG N) {u v : WordG N} (h : EqvFig7 u v) :
    EqvFig7 (p ++ u ++ p.reverse) (p ++ v ++ p.reverse) :=
  cong_mid p h p.reverse

lemma eqv_of_conj_cancel {N : ℕ} {p u v : WordG N} (h : EqvFig7 (p ++ u ++ p.reverse) v) :
    EqvFig7 (p ++ u) (v ++ p) := by
  have h1 : EqvFig7 ((p ++ u ++ p.reverse) ++ p) (v ++ p) := cong_right h p
  have h2 : EqvFig7 (p ++ u) ((p ++ u) ++ (p.reverse ++ p)) := by
    simpa using cong_left (p ++ u) (.symm (reverse_mul_word p))
  exact .trans h2 (by simpa [List.append_assoc] using h1)

lemma comm_append_right {N : ℕ} {u v w : WordG N}
    (h1 : EqvFig7 (u ++ v) (v ++ u)) (h2 : EqvFig7 (u ++ w) (w ++ u)) :
    EqvFig7 (u ++ (v ++ w)) ((v ++ w) ++ u) := by
  have s1 : EqvFig7 ((u ++ v) ++ w) ((v ++ u) ++ w) := cong_right h1 w
  have s2 : EqvFig7 (v ++ (u ++ w)) (v ++ (w ++ u)) := cong_left v h2
  exact .trans (by simpa [List.append_assoc] using s1) (by simpa [List.append_assoc] using s2)

lemma comm_append_left {N : ℕ} {u v w : WordG N}
    (h1 : EqvFig7 (u ++ w) (w ++ u)) (h2 : EqvFig7 (v ++ w) (w ++ v)) :
    EqvFig7 ((u ++ v) ++ w) (w ++ (u ++ v)) := by
  have s1 : EqvFig7 (u ++ (v ++ w)) (u ++ (w ++ v)) := cong_left u h2
  have s2 : EqvFig7 ((u ++ w) ++ v) ((w ++ u) ++ v) := cong_right h1 v
  exact .trans (by simpa [List.append_assoc] using s1) (by simpa [List.append_assoc] using s2)

lemma comm_of_conj {N : ℕ} {p u v u' v' : WordG N}
    (hcomm : EqvFig7 (u ++ v) (v ++ u))
    (hu : EqvFig7 (p ++ u ++ p.reverse) u')
    (hv : EqvFig7 (p ++ v ++ p.reverse) v') :
    EqvFig7 (u' ++ v') (v' ++ u') := by
  have hmul : EqvFig7 ((p ++ u ++ p.reverse) ++ (p ++ v ++ p.reverse))
                      (p ++ (u ++ v) ++ p.reverse) := by
    have s := cong_mid (p ++ u) (reverse_mul_word p) (v ++ p.reverse)
    simpa [List.append_assoc] using s
  have hmul' : EqvFig7 ((p ++ v ++ p.reverse) ++ (p ++ u ++ p.reverse))
                       (p ++ (v ++ u) ++ p.reverse) := by
    have s := cong_mid (p ++ v) (reverse_mul_word p) (u ++ p.reverse)
    simpa [List.append_assoc] using s
  exact .trans (.symm (.cong hu hv))
    (.trans hmul (.trans (conj_eqv p hcomm) (.trans (.symm hmul') (.cong hv hu))))

lemma comm_of_conj_gen {N : ℕ} {p : GenG N} {g1 g2 g1' g2' : GenG N}
    (hcomm : EqvFig7 [g1, g2] [g2, g1])
    (h1 : EqvFig7 [p, g1, p] [g1'])
    (h2 : EqvFig7 [p, g2, p] [g2']) :
    EqvFig7 [g1', g2'] [g2', g1'] :=
  comm_of_conj (p := [p]) (u := [g1]) (v := [g2]) (u' := [g1']) (v' := [g2']) hcomm h1 h2

lemma comm_pair_left {N : ℕ} {g1 g2 : GenG N} {w : WordG N}
    (h1 : EqvFig7 ([g1] ++ w) (w ++ [g1]))
    (h2 : EqvFig7 ([g2] ++ w) (w ++ [g2])) :
    EqvFig7 ([g1, g2] ++ w) (w ++ [g1, g2]) :=
  comm_append_left (u := [g1]) (v := [g2]) (w := w) h1 h2

lemma comm_pair_right {N : ℕ} {u : WordG N} {g1 g2 : GenG N}
    (h1 : EqvFig7 (u ++ [g1]) ([g1] ++ u))
    (h2 : EqvFig7 (u ++ [g2]) ([g2] ++ u)) :
    EqvFig7 (u ++ [g1, g2]) ([g1, g2] ++ u) :=
  comm_append_right (u := u) (v := [g1]) (w := [g2]) h1 h2

lemma exists_perm_fin {N : ℕ} (k : ℕ) (hk : k ≤ N) (f : Fin k → Fin N) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin N), ∀ (i : ℕ) (hi : i < k), σ ⟨i, by omega⟩ = f ⟨i, hi⟩ := by
  induction k with
  | zero => exact ⟨1, fun _ hi => absurd hi (by omega)⟩
  | succ k ih =>
    let f' : Fin k → Fin N := fun i => f ⟨i.val, by omega⟩
    have hf' : Function.Injective f' := fun a b hab => by
      have h := congrArg Fin.val (hf hab)
      exact Fin.ext h
    obtain ⟨σ₀, hσ₀⟩ := ih (by omega) f' hf'
    let p : Fin N := σ₀ ⟨k, by omega⟩
    let q : Fin N := f ⟨k, by omega⟩
    refine ⟨Equiv.swap p q * σ₀, fun i hi => ?_⟩
    by_cases hik : i < k
    · rw [Equiv.Perm.mul_apply, hσ₀ i hik]
      have hne_q : f' ⟨i, hik⟩ ≠ q := fun heq => by
        have := congrArg Fin.val (hf heq)
        dsimp [f', q] at this; omega
      have hne_p : f' ⟨i, hik⟩ ≠ p := fun heq => by
        rw [← hσ₀ i hik] at heq
        have := congrArg Fin.val (σ₀.injective heq)
        dsimp at this; omega
      exact Equiv.swap_apply_of_ne_of_ne hne_p hne_q
    · have hik' : i = k := by omega
      subst hik'
      rw [Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_left p q

/-- Helper: `X_[b,c] X_[a,b] X_[b,c] ≈ X_[a,c]`. -/
lemma X_conj_X_bc {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.X b c hbc, .X a b hab, .X b c hbc] [.X a c hac] := by
  have s1 := cong_right (.symm (derives_c3 a b c hab hac hbc)) [.X b c hbc]
  have s2 := cong_left [.X a c hac] (.a2 b c hbc)
  exact .trans (by simpa using s1) (by simpa using s2)

/-- Helper: `X_[a,b] X_[b,c] X_[a,c] ≈ X_[b,c]`. -/
lemma X_ab_bc_ac {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.X a b hab, .X b c hbc, .X a c hac] [.X b c hbc] := by
  have hrev : EqvFig7 [.X b c hbc, .X a c hac] [.X a b hab, .X b c hbc] :=
    eqv_reverse (derives_c3 a b c hab hac hbc)
  have s1 := cong_left [.X a b hab] hrev
  have s2 := cong_right (.a2 a b hab) [.X b c hbc]
  exact .trans (by simpa using s1) (by simpa using s2)

/-- Helper: `(-1)_[b] X_[a,b] ≈ X_[a,b] (-1)_[a]`. -/
lemma neg_b_X_ab {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.neg b, .X a b hab] [.X a b hab, .neg a] := by
  have s1 := cong_left [.neg b] (.symm (derives_e1 a b hab))
  have s2 := EqvFig7.c1 b a hab.symm
  have s3 := cong_right (derives_e1 a b hab) [.neg a]
  exact .trans s1 (.trans s2 s3)

/-- Derivation of `(b2)`: `(-1)_[a] X_[b,c] ≈ X_[b,c] (-1)_[a]` for distinct `a, b, c`. -/
theorem derives_b2 {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.neg a, .X b c hbc] [.X b c hbc, .neg a] := by
  have s1 : EqvFig7 [.neg a, .X b c hbc] [.X a b hab, .X a b hab, .neg a, .X b c hbc] := by
    simpa using cong_right (.symm (.a2 a b hab)) [.neg a, .X b c hbc]
  have s2 : EqvFig7 [.X a b hab, .X a b hab, .neg a, .X b c hbc]
                    [.X a b hab, .neg b, .X a b hab, .X b c hbc] :=
    cong_mid [.X a b hab] (X_neg_eq_neg_X a b hab) [.X b c hbc]
  have s3 : EqvFig7 [.X a b hab, .neg b, .X a b hab, .X b c hbc]
                    [.X a b hab, .X b c hbc, .neg c, .X b c hbc, .X a b hab, .X b c hbc] := by
    have hnb : EqvFig7 [.neg b] [.X b c hbc, .neg c, .X b c hbc] := by
      have t1 := cong_left [.neg b] (.symm (.a2 b c hbc))
      have t2 := cong_right (.c1 b c hbc) [.X b c hbc]
      exact .trans (by simpa using t1) (by simpa using t2)
    simpa using cong_mid [.X a b hab] hnb [.X a b hab, .X b c hbc]
  have s4 : EqvFig7 [.X a b hab, .X b c hbc, .neg c, .X b c hbc, .X a b hab, .X b c hbc]
                    [.X a b hab, .X b c hbc, .neg c, .X a c hac] :=
    cong_left [.X a b hab, .X b c hbc, .neg c] (X_conj_X_bc a b c hab hac hbc)
  have s5 : EqvFig7 [.X a b hab, .X b c hbc, .neg c, .X a c hac]
                    [.X a b hab, .X b c hbc, .X a c hac, .neg a] :=
    cong_left [.X a b hab, .X b c hbc] (neg_b_X_ab a c hac)
  have s6 : EqvFig7 [.X a b hab, .X b c hbc, .X a c hac, .neg a] [.X b c hbc, .neg a] :=
    cong_right (X_ab_bc_ac a b c hab hac hbc) [.neg a]
  exact .trans s1 (.trans s2 (.trans s3 (.trans s4 (.trans s5 s6))))

/-- Conjugating `(-1)_[x]` by `X_[u,v]` yields `(-1)_[swap u v x]`. -/
lemma X_conj_neg {N : ℕ} (u v : Fin N) (huv : u ≠ v) (x : Fin N) :
    EqvFig7 [.X u v huv, .neg x, .X u v huv] [.neg (Equiv.swap u v x)] := by
  by_cases hxu : x = u
  · subst hxu; rw [Equiv.swap_apply_left]; exact X_neg_X_eq_neg x v huv
  · by_cases hxv : x = v
    · subst hxv; rw [Equiv.swap_apply_right]
      have s1' : EqvFig7 [.X u x huv, .neg x, .X u x huv] [.X x u huv.symm, .neg x, .X u x huv] :=
        cong_right (.symm (derives_e1 u x huv)) [.neg x, .X u x huv]
      have s1 : EqvFig7 [.X x u huv.symm, .neg x, .X u x huv] [.neg u, .X x u huv.symm, .X u x huv] :=
        cong_right (X_neg_eq_neg_X x u huv.symm) [.X u x huv]
      have s2 : EqvFig7 [.neg u, .X x u huv.symm, .X u x huv] [.neg u, .X u x huv, .X u x huv] :=
        cong_mid [.neg u] (derives_e1 u x huv) [.X u x huv]
      have s3 : EqvFig7 [.neg u, .X u x huv, .X u x huv] [.neg u] := by
        simpa using cong_left [.neg u] (.a2 u x huv)
      exact .trans s1' (.trans s1 (.trans s2 s3))
    · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      have s1 := cong_right (.symm (derives_b2 x u v hxu hxv huv)) [.X u v huv]
      have s2 := cong_left [.neg x] (.a2 u v huv)
      exact .trans (by simpa using s1) (by simpa using s2)

/-- Derivation of `(b1)`: `(-1)_[a] (-1)_[b] ≈ (-1)_[b] (-1)_[a]` for `a ≠ b`. -/
theorem derives_b1 {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.neg a, .neg b] [.neg b, .neg a] := by
  have h2 : 2 ≤ N := by
    by_contra hlt
    have : a.val = b.val := by omega
    exact hab (Fin.ext this)
  have hswap : ∀ {x y : Fin N} (u v : Fin N) (huv : u ≠ v),
      EqvFig7 [.neg x, .neg y] [.neg y, .neg x] →
      EqvFig7 [.neg (Equiv.swap u v x), .neg (Equiv.swap u v y)]
              [.neg (Equiv.swap u v y), .neg (Equiv.swap u v x)] := fun u v huv h =>
    comm_of_conj_gen h (X_conj_neg u v huv _) (X_conj_neg u v huv _)
  have hperm : ∀ (σ : Equiv.Perm (Fin N)) {x y : Fin N},
      EqvFig7 [.neg x, .neg y] [.neg y, .neg x] →
      EqvFig7 [.neg (σ x), .neg (σ y)] [.neg (σ y), .neg (σ x)] := by
    intro σ
    refine Equiv.Perm.swap_induction_on σ (fun h => h) ?_
    intro τ u v huv ih h
    simpa [Equiv.Perm.mul_apply] using hswap u v huv (ih h)
  let f : Fin 2 → Fin N := fun i => if i.val = 0 then a else b
  have hf : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f, hab, hab.symm] at hij ⊢
  obtain ⟨σ, hσ⟩ := exists_perm_fin 2 h2 f hf
  have h0 : σ ⟨0, by omega⟩ = a := by simpa [f] using hσ 0 (by omega)
  have h1 : σ ⟨1, by omega⟩ = b := by simpa [f] using hσ 1 (by omega)
  simpa [h0, h1] using hperm σ (.b1_star h2)

/-- Helper: `X_[a,b] H_[a,b] ≈ H_[a,b] (-1)_[b]`. -/
lemma X_H_eq_H_neg {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.X a b hab, .H a b hab] [.H a b hab, .neg b] := by
  have s1 := cong_right (.symm (H_neg_H_eq_X a b hab)) [.H a b hab]
  have s2 := cong_left [.H a b hab, .neg b] (.a3 a b hab)
  exact .trans (by simpa using s1) (by simpa using s2)

/-- Helper: `H_[b,a] ≈ (-1)_[a] H_[a,b] (-1)_[b]`. -/
lemma H_rev_eq {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.H b a hab.symm] [.neg a, .H a b hab, .neg b] := by
  have s1 := derives_e2 a b hab
  have s2 : EqvFig7 [.X a b hab, .H a b hab, .X a b hab] [.X a b hab, .neg b, .H a b hab] :=
    cong_left [.X a b hab] (.symm (.d2 a b hab))
  have s3 : EqvFig7 [.X a b hab, .neg b, .H a b hab] [.neg a, .X a b hab, .H a b hab] :=
    cong_right (.symm (.c1 a b hab)) [.H a b hab]
  have s4 : EqvFig7 [.neg a, .X a b hab, .H a b hab] [.neg a, .H a b hab, .neg b] :=
    cong_left [.neg a] (X_H_eq_H_neg a b hab)
  exact .trans s1 (.trans s2 (.trans s3 s4))

/-- Derivation of `(d1)`: `(-1)_[a] (-1)_[b] H_[a,b] ≈ H_[a,b] (-1)_[a] (-1)_[b]`. -/
theorem derives_d1 {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.neg a, .neg b, .H a b hab] [.H a b hab, .neg a, .neg b] := by
  have h1 : EqvFig7 [.H a b hab] [.neg b, .H b a hab.symm, .neg a] := H_rev_eq b a hab.symm
  have h2 : EqvFig7 [.neg b, .H b a hab.symm, .neg a]
                    [.neg b, .neg a, .H a b hab, .neg b, .neg a] := by
    simpa using cong_mid [.neg b] (H_rev_eq a b hab) [.neg a]
  have h3 : EqvFig7 [.H a b hab, .neg a, .neg b]
                    [.neg b, .neg a, .H a b hab, .neg b, .neg a, .neg a, .neg b] := by
    simpa using cong_right (.trans h1 h2) [.neg a, .neg b]
  have h4 : EqvFig7 [.neg b, .neg a, .H a b hab, .neg b, .neg a, .neg a, .neg b]
                    [.neg b, .neg a, .H a b hab, .neg b, .neg b] := by
    simpa using cong_mid [.neg b, .neg a, .H a b hab, .neg b] (derives_a1 a) [.neg b]
  have h5 : EqvFig7 [.neg b, .neg a, .H a b hab, .neg b, .neg b]
                    [.neg b, .neg a, .H a b hab] := by
    simpa using cong_left [.neg b, .neg a, .H a b hab] (derives_a1 b)
  have h6 : EqvFig7 [.neg b, .neg a, .H a b hab] [.neg a, .neg b, .H a b hab] :=
    cong_right (derives_b1 b a hab.symm) [.H a b hab]
  exact .symm (.trans h3 (.trans h4 (.trans h5 h6)))

/-- Helper: `X_[a,c] X_[b,c] X_[a,c] ≈ X_[a,b]`. -/
lemma X_conj_X_mid {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.X a c hac, .X b c hbc, .X a c hac] [.X a b hab] := by
  have s1 : EqvFig7 [.X a c hac, .X b c hbc, .X a c hac]
                    [.X a c hac, .X c b hbc.symm, .X a c hac] :=
    cong_mid [.X a c hac] (.symm (derives_e1 b c hbc)) [.X a c hac]
  have s2 : EqvFig7 [.X a c hac, .X c b hbc.symm, .X a c hac]
                    [.X a c hac, .X a c hac, .X a b hab] :=
    cong_left [.X a c hac] (derives_c2 a c b hac hab hbc.symm)
  have s3 : EqvFig7 [.X a c hac, .X a c hac, .X a b hab] [.X a b hab] := by
    simpa using cong_right (.a2 a c hac) [.X a b hab]
  exact .trans s1 (.trans s2 s3)

/-- Helper: `X_[a,c] X_[c,d] ≈ X_[c,d] X_[a,d]`. -/
lemma X_slide_right {N : ℕ} (a c d : Fin N) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    EqvFig7 [.X a c hac, .X c d hcd] [.X c d hcd, .X a d had] := by
  have s1 := cong_left [.X a c hac] (.symm (derives_e1 c d hcd))
  have s2 := derives_c3 a d c had hac hcd.symm
  have s3 := cong_right (derives_e1 c d hcd) [.X a d had]
  exact .trans s1 (.trans s2 s3)

/-- Derivation of `(b3)`: `X_[a,b] X_[c,d] ≈ X_[c,d] X_[a,b]` for distinct `a, b, c, d`. -/
theorem derives_b3 {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 [.X a b hab, .X c d hcd] [.X c d hcd, .X a b hab] := by
  have s1 : EqvFig7 [.X a b hab, .X c d hcd] [.X a c hac, .X b c hbc, .X a c hac, .X c d hcd] :=
    cong_right (.symm (X_conj_X_mid a b c hab hac hbc)) [.X c d hcd]
  have s2 : EqvFig7 [.X a c hac, .X b c hbc, .X a c hac, .X c d hcd]
                    [.X a c hac, .X b c hbc, .X c d hcd, .X a d had] :=
    cong_left [.X a c hac, .X b c hbc] (X_slide_right a c d hac had hcd)
  have s3 : EqvFig7 [.X a c hac, .X b c hbc, .X c d hcd, .X a d had]
                    [.X a c hac, .X c d hcd, .X b d hbd, .X a d had] :=
    cong_mid [.X a c hac] (X_slide_right b c d hbc hbd hcd) [.X a d had]
  have s4 : EqvFig7 [.X a c hac, .X c d hcd, .X b d hbd, .X a d had]
                    [.X c d hcd, .X a d had, .X b d hbd, .X a d had] :=
    cong_right (X_slide_right a c d hac had hcd) [.X b d hbd, .X a d had]
  have s5 : EqvFig7 [.X c d hcd, .X a d had, .X b d hbd, .X a d had]
                    [.X c d hcd, .X a b hab] :=
    cong_left [.X c d hcd] (X_conj_X_mid a b d hab had hbd)
  exact .trans s1 (.trans s2 (.trans s3 (.trans s4 s5)))

/-- Conjugating `X_[a,b]` by `X_[u,v]` yields `X_[swap u v a, swap u v b]`. -/
lemma X_conj_X {N : ℕ} (u v : Fin N) (huv : u ≠ v) (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.X u v huv, .X a b hab, .X u v huv]
            [.X (Equiv.swap u v a) (Equiv.swap u v b) (fun h => hab ((Equiv.swap u v).injective h))] := by
  by_cases hau : a = u
  · subst hau
    by_cases hbv : b = v
    · subst hbv
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      have s1 := cong_right (.a2 a b huv) [.X a b huv]
      exact .trans (by simpa using s1) (.symm (derives_e1 a b huv))
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbv]
      have s1 := cong_right (.symm (derives_e1 a v huv)) [.X a b hab, .X a v huv]
      have s2 := cong_left [.X v a huv.symm] (X_slide_right b a v hab.symm hbv huv)
      have s1' : EqvFig7 [.X a v huv, .X a b hab, .X a v huv]
                         [.X a v huv, .X b a hab.symm, .X a v huv] :=
        cong_mid [.X a v huv] (.symm (derives_e1 a b hab)) [.X a v huv]
      have s2' : EqvFig7 [.X a v huv, .X b a hab.symm, .X a v huv]
                         [.X a v huv, .X a v huv, .X b v hbv] :=
        cong_left [.X a v huv] (X_slide_right b a v hab.symm hbv huv)
      have s3' : EqvFig7 [.X a v huv, .X a v huv, .X b v hbv] [.X b v hbv] := by
        simpa using cong_right (.a2 a v huv) [.X b v hbv]
      have s4' := derives_e1 v b (Ne.symm hbv)
      exact .trans s1' (.trans s2' (.trans s3' s4'))
  · by_cases hav : a = v
    · subst hav
      by_cases hbu : b = u
      · subst hbu
        simp only [Equiv.swap_apply_right, Equiv.swap_apply_left]
        have s1 := cong_mid [.X b a huv] (derives_e1 b a huv) [.X b a huv]
        have s2 := cong_right (.a2 b a huv) [.X b a huv]
        exact .trans s1 (by simpa using s2)
      · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hab.symm]
        have t1 : EqvFig7 [.X u a huv, .X a b hab, .X u a huv] [.X u b (Ne.symm hbu)] := by
          have p1 : EqvFig7 [.X u a huv, .X a b hab, .X u a huv]
                            [.X a u huv.symm, .X a b hab, .X a u huv.symm] :=
            .cong (.cong (.symm (derives_e1 u a huv)) (.refl [.X a b hab])) (.symm (derives_e1 u a huv))
          have p2 : EqvFig7 [.X a u huv.symm, .X a b hab, .X a u huv.symm]
                            [.X a u huv.symm, .X b a hab.symm, .X a u huv.symm] :=
            cong_mid [.X a u huv.symm] (.symm (derives_e1 a b hab)) [.X a u huv.symm]
          have p3 : EqvFig7 [.X a u huv.symm, .X b a hab.symm, .X a u huv.symm]
                            [.X a u huv.symm, .X a u huv.symm, .X b u hbu] :=
            cong_left [.X a u huv.symm] (X_slide_right b a u hab.symm hbu huv.symm)
          have p4 : EqvFig7 [.X a u huv.symm, .X a u huv.symm, .X b u hbu] [.X b u hbu] := by
            simpa using cong_right (.a2 a u huv.symm) [.X b u hbu]
          exact .trans (by simpa using p1) (.trans p2 (.trans p3 (.trans p4 (derives_e1 u b (Ne.symm hbu)))))
        exact t1
    · by_cases hbu : b = u
      · subst hbu
        simp only [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_left]
        have s1 : EqvFig7 [.X b v huv, .X a b hab, .X b v huv]
                          [.X b v huv, .X b v huv, .X a v hav] :=
          cong_left [.X b v huv] (X_slide_right a b v hab hav huv)
        have s2 : EqvFig7 [.X b v huv, .X b v huv, .X a v hav] [.X a v hav] := by
          simpa using cong_right (.a2 b v huv) [.X a v hav]
        exact .trans s1 s2
      · by_cases hbv : b = v
        · subst hbv
          simp only [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_right]
          exact .trans (X_conj_X_mid u a b (Ne.symm hau) huv hab) (derives_e1 a u hau)
        · simp only [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hbu hbv]
          have s1 := cong_right (derives_b3 u v a b huv (Ne.symm hau) (Ne.symm hbu) (Ne.symm hav) (Ne.symm hbv) hab) [.X u v huv]
          have s2 := cong_left [.X a b hab] (.a2 u v huv)
          exact .trans (by simpa using s1) (by simpa using s2)

/-- Conjugating `H_[b,c]` by a transposition `X_[u,v]` that touches `{b, c}` (no `b5` needed). -/
lemma X_conj_H_touch {N : ℕ} (u v : Fin N) (huv : u ≠ v) (b c : Fin N) (hbc : b ≠ c)
    (htouch : u = b ∨ u = c ∨ v = b ∨ v = c) :
    EqvFig7 [.X u v huv, .H b c hbc, .X u v huv]
            [.H (Equiv.swap u v b) (Equiv.swap u v c) (fun h => hbc ((Equiv.swap u v).injective h))] := by
  by_cases hbu : b = u
  · subst hbu
    by_cases hcv : c = v
    · subst hcv
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact .symm (derives_e2 b c huv)
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc.symm hcv]
      have s1 : EqvFig7 [.X b v huv, .H b c hbc, .X b v huv]
                        [.X v b huv.symm, .H b c hbc, .X v b huv.symm] :=
        .cong (.cong (.symm (derives_e1 b v huv)) (.refl [.H b c hbc])) (.symm (derives_e1 b v huv))
      have s2 : EqvFig7 [.X v b huv.symm, .H b c hbc, .X v b huv.symm]
                        [.X v b huv.symm, .X v b huv.symm, .H v c (Ne.symm hcv)] :=
        cong_left [.X v b huv.symm] (derives_c4 v b c huv.symm (Ne.symm hcv) hbc)
      have s3 : EqvFig7 [.X v b huv.symm, .X v b huv.symm, .H v c (Ne.symm hcv)]
                        [.H v c (Ne.symm hcv)] := by
        simpa using cong_right (.a2 v b huv.symm) [.H v c (Ne.symm hcv)]
      exact .trans (by simpa using s1) (.trans s2 s3)
  · by_cases hbv : b = v
    · subst hbv
      by_cases hcu : c = u
      · subst hcu
        simp only [Equiv.swap_apply_right, Equiv.swap_apply_left]
        have s1 : EqvFig7 [.X c b huv, .H b c hbc, .X c b huv]
                          [.X b c hbc, .H b c hbc, .X b c hbc] :=
          .cong (.cong (derives_e1 b c hbc) (.refl [.H b c hbc])) (derives_e1 b c hbc)
        exact .trans (by simpa using s1) (.symm (derives_e2 b c hbc))
      · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hcu hbc.symm]
        have s1 : EqvFig7 [.X u b huv, .H b c hbc, .X u b huv]
                          [.X u b huv, .X u b huv, .H u c (Ne.symm hcu)] :=
          cong_left [.X u b huv] (derives_c4 u b c huv (Ne.symm hcu) hbc)
        have s2 : EqvFig7 [.X u b huv, .X u b huv, .H u c (Ne.symm hcu)]
                          [.H u c (Ne.symm hcu)] := by
          simpa using cong_right (.a2 u b huv) [.H u c (Ne.symm hcu)]
        exact .trans s1 s2
    · by_cases hcu : c = u
      · subst hcu
        simp only [Equiv.swap_apply_of_ne_of_ne hbu hbv, Equiv.swap_apply_left]
        have s1 : EqvFig7 [.X c v huv, .H b c hbc, .X c v huv]
                          [.X v c huv.symm, .H b c hbc, .X v c huv.symm] :=
          .cong (.cong (.symm (derives_e1 c v huv)) (.refl [.H b c hbc])) (.symm (derives_e1 c v huv))
        have s2 : EqvFig7 [.X v c huv.symm, .H b c hbc, .X v c huv.symm]
                          [.X v c huv.symm, .X v c huv.symm, .H b v hbv] :=
          cong_left [.X v c huv.symm] (.c5 b v c hbv hbc huv.symm)
        have s3 : EqvFig7 [.X v c huv.symm, .X v c huv.symm, .H b v hbv] [.H b v hbv] := by
          simpa using cong_right (.a2 v c huv.symm) [.H b v hbv]
        exact .trans (by simpa using s1) (.trans s2 s3)
      · have hcv : c = v := by
          rcases htouch with rfl | rfl | rfl | rfl
          · exact absurd rfl hbu
          · exact absurd rfl hcu
          · exact absurd rfl hbv
          · rfl
        subst hcv
        simp only [Equiv.swap_apply_of_ne_of_ne hbu hbv, Equiv.swap_apply_right]
        have s1 : EqvFig7 [.X u c huv, .H b c hbc, .X u c huv]
                          [.X u c huv, .X u c huv, .H b u hbu] :=
          cong_left [.X u c huv] (.c5 b u c hbu hbc huv)
        have s2 : EqvFig7 [.X u c huv, .X u c huv, .H b u hbu] [.H b u hbu] := by
          simpa using cong_right (.a2 u c huv) [.H b u hbu]
        exact .trans s1 s2

/-- Helper: decomposing a disjoint transposition `swap u v` into three transpositions touching `c`. -/
private lemma swap_decomp_disjoint {N : ℕ} (c u v : Fin N) (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) :
    Equiv.swap c v * (Equiv.swap u v * Equiv.swap c u) = Equiv.swap u v := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hxc : x = c
  · subst hxc
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hcu hcv]
  · by_cases hxu : x = u
    · subst hxu
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hcu hcv,
          Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hxv : x = v
      · subst hxv
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hcv) (Ne.symm huv),
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hcu.symm huv]
      · rw [Equiv.swap_apply_of_ne_of_ne hxc hxu,
            Equiv.swap_apply_of_ne_of_ne hxu hxv,
            Equiv.swap_apply_of_ne_of_ne hxc hxv]

/-- Derivation of `(b4)`: `(-1)_[a] H_[b,c] ≈ H_[b,c] (-1)_[a]` for distinct `a, b, c`. -/
theorem derives_b4 {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    EqvFig7 [.neg a, .H b c hbc] [.H b c hbc, .neg a] := by
  have h3 : 3 ≤ N := by
    by_contra hlt
    have : a.val = b.val ∨ a.val = c.val ∨ b.val = c.val := by omega
    rcases this with h | h | h
    · exact hab (Fin.ext h)
    · exact hac (Fin.ext h)
    · exact hbc (Fin.ext h)
  have htouch : ∀ {x y z : Fin N} {hyz : y ≠ z} (u v : Fin N) (huv : u ≠ v),
      (u = y ∨ u = z ∨ v = y ∨ v = z) →
      EqvFig7 [.neg x, .H y z hyz] [.H y z hyz, .neg x] →
      EqvFig7 [.neg (Equiv.swap u v x),
               .H (Equiv.swap u v y) (Equiv.swap u v z) (fun h => hyz ((Equiv.swap u v).injective h))]
              [.H (Equiv.swap u v y) (Equiv.swap u v z) (fun h => hyz ((Equiv.swap u v).injective h)),
               .neg (Equiv.swap u v x)] := fun u v huv ht h =>
    comm_of_conj_gen h (X_conj_neg u v huv _) (X_conj_H_touch u v huv _ _ _ ht)
  have hswap : ∀ {x y z : Fin N} {hyz : y ≠ z} (u v : Fin N) (huv : u ≠ v),
      EqvFig7 [.neg x, .H y z hyz] [.H y z hyz, .neg x] →
      EqvFig7 [.neg (Equiv.swap u v x),
               .H (Equiv.swap u v y) (Equiv.swap u v z) (fun h => hyz ((Equiv.swap u v).injective h))]
              [.H (Equiv.swap u v y) (Equiv.swap u v z) (fun h => hyz ((Equiv.swap u v).injective h)),
               .neg (Equiv.swap u v x)] := by
    intro x y z hyz u v huv h
    by_cases ht : u = y ∨ u = z ∨ v = y ∨ v = z
    · exact htouch u v huv ht h
    · push Not at ht
      rcases ht with ⟨huy, huz, hvy, hvz⟩
      have s1 := htouch y u huy.symm (Or.inl rfl) h
      have hy1 : Equiv.swap y u y = u := Equiv.swap_apply_left y u
      have s2 := htouch u v huv (Or.inl hy1.symm) s1
      have hy2 : Equiv.swap u v (Equiv.swap y u y) = v := by rw [hy1, Equiv.swap_apply_left]
      have s3 := htouch y v hvy.symm (Or.inr (Or.inr (Or.inl hy2.symm))) s2
      have hdec := swap_decomp_disjoint y u v huy.symm hvy.symm huv
      have heq : ∀ w, Equiv.swap y v (Equiv.swap u v (Equiv.swap y u w)) = Equiv.swap u v w := fun w => by
        simpa [Equiv.Perm.mul_apply] using congrFun (congrArg DFunLike.coe hdec) w
      have hy_fix : Equiv.swap u v y = y := Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm
      simpa [heq, hy_fix] using s3
  have hperm : ∀ (σ : Equiv.Perm (Fin N)) {x y z : Fin N} {hyz : y ≠ z},
      EqvFig7 [.neg x, .H y z hyz] [.H y z hyz, .neg x] →
      EqvFig7 [.neg (σ x), .H (σ y) (σ z) (fun h => hyz (σ.injective h))]
              [.H (σ y) (σ z) (fun h => hyz (σ.injective h)), .neg (σ x)] := by
    intro σ
    refine Equiv.Perm.swap_induction_on σ (fun h => h) ?_
    intro τ u v huv ih h
    simpa [Equiv.Perm.mul_apply] using hswap u v huv (ih h)
  let f : Fin 3 → Fin N := fun i => match i.val with | 0 => b | 1 => a | _ => c
  have hf : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f, hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at hij ⊢
  obtain ⟨σ, hσ⟩ := exists_perm_fin 3 h3 f hf
  have h0 : σ ⟨0, by omega⟩ = b := by simpa [f] using hσ 0 (by omega)
  have h1 : σ ⟨1, by omega⟩ = a := by simpa [f] using hσ 1 (by omega)
  have h2 : σ ⟨2, by omega⟩ = c := by simpa [f] using hσ 2 (by omega)
  simpa [h0, h1, h2] using hperm σ (.b4_star h3)

/-- Helper: `(-1)_[a] H_[a,b] (-1)_[a] H_[a,b] ≈ (-1)_[b] X_[a,b]`. -/
lemma neg_H_neg_H {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.neg a, .H a b hab, .neg a, .H a b hab] [.neg b, .X a b hab] := by
  have s1 : EqvFig7 [.neg a, .H a b hab, .neg a, .H a b hab]
                    [.neg a, .neg b, .neg b, .H a b hab, .neg a, .H a b hab] := by
    simpa using cong_mid [.neg a] (.symm (derives_a1 b)) [.H a b hab, .neg a, .H a b hab]
  have s2 : EqvFig7 [.neg a, .neg b, .neg b, .H a b hab, .neg a, .H a b hab]
                    [.neg b, .neg a, .neg b, .H a b hab, .neg a, .H a b hab] :=
    cong_right (derives_b1 a b hab) [.neg b, .H a b hab, .neg a, .H a b hab]
  have s3 : EqvFig7 [.neg b, .neg a, .neg b, .H a b hab, .neg a, .H a b hab]
                    [.neg b, .H a b hab, .neg a, .neg b, .neg a, .H a b hab] :=
    cong_mid [.neg b] (derives_d1 a b hab) [.neg a, .H a b hab]
  have s4 : EqvFig7 [.neg b, .H a b hab, .neg a, .neg b, .neg a, .H a b hab]
                    [.neg b, .H a b hab, .neg b, .neg a, .neg a, .H a b hab] :=
    cong_mid [.neg b, .H a b hab] (derives_b1 a b hab) [.neg a, .H a b hab]
  have s5 : EqvFig7 [.neg b, .H a b hab, .neg b, .neg a, .neg a, .H a b hab]
                    [.neg b, .H a b hab, .neg b, .H a b hab] := by
    simpa using cong_mid [.neg b, .H a b hab, .neg b] (derives_a1 a) [.H a b hab]
  have s6 : EqvFig7 [.neg b, .H a b hab, .neg b, .H a b hab] [.neg b, .X a b hab] :=
    cong_left [.neg b] (H_neg_H_eq_X a b hab)
  exact .trans s1 (.trans s2 (.trans s3 (.trans s4 (.trans s5 s6))))

/-- Derivation of `(b5)`: `X_[a,b] H_[c,d] ≈ H_[c,d] X_[a,b]` for distinct `a, b, c, d`. -/
theorem derives_b5 {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 [.X a b hab, .H c d hcd] [.H c d hcd, .X a b hab] := by
  have h4 : 4 ≤ N := by
    by_contra hlt
    have : a.val = b.val ∨ a.val = c.val ∨ a.val = d.val ∨
           b.val = c.val ∨ b.val = d.val ∨ c.val = d.val := by omega
    rcases this with h | h | h | h | h | h
    · exact hab (Fin.ext h)
    · exact hac (Fin.ext h)
    · exact had (Fin.ext h)
    · exact hbc (Fin.ext h)
    · exact hbd (Fin.ext h)
    · exact hcd (Fin.ext h)
  -- Base case: X_[2,3] commutes with H_[0,1]
  let f0 : Fin N := ⟨0, by omega⟩
  let f1 : Fin N := ⟨1, by omega⟩
  let f2 : Fin N := ⟨2, by omega⟩
  let f3 : Fin N := ⟨3, by omega⟩
  have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by omega)
  have h23 : f2 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h20 : f2 ≠ f0 := fin_ne_of_val_ne (by omega)
  have h21 : f2 ≠ f1 := fin_ne_of_val_ne (by omega)
  have h30 : f3 ≠ f0 := fin_ne_of_val_ne (by omega)
  have h31 : f3 ≠ f1 := fin_ne_of_val_ne (by omega)
  have hbase : EqvFig7 [.X f2 f3 h23, .H f0 f1 h01] [.H f0 f1 h01, .X f2 f3 h23] := by
    have hW : EqvFig7 [.neg f2, .H f2 f3 h23, .neg f2, .H f2 f3 h23] [.neg f3, .X f2 f3 h23] :=
      neg_H_neg_H f2 f3 h23
    have hc1 : EqvFig7 ([.neg f2] ++ [.H f0 f1 h01]) ([.H f0 f1 h01] ++ [.neg f2]) :=
      derives_b4 f2 f0 f1 h20 h21 h01
    have hc2 : EqvFig7 ([.H f2 f3 h23] ++ [.H f0 f1 h01]) ([.H f0 f1 h01] ++ [.H f2 f3 h23]) :=
      .symm (.b6_star h4)
    have hcW2 : EqvFig7 ([.neg f2, .H f2 f3 h23] ++ [.H f0 f1 h01])
                        ([.H f0 f1 h01] ++ [.neg f2, .H f2 f3 h23]) :=
      comm_append_left hc1 hc2
    have hcW : EqvFig7 ([.neg f2, .H f2 f3 h23, .neg f2, .H f2 f3 h23] ++ [.H f0 f1 h01])
                       ([.H f0 f1 h01] ++ [.neg f2, .H f2 f3 h23, .neg f2, .H f2 f3 h23]) :=
      comm_append_left hcW2 hcW2
    have hcomm3 : EqvFig7 [.neg f3, .X f2 f3 h23, .H f0 f1 h01]
                          [.H f0 f1 h01, .neg f3, .X f2 f3 h23] :=
      .trans (cong_right (.symm hW) [.H f0 f1 h01]) (.trans hcW (cong_left [.H f0 f1 h01] hW))
    have hcomm3' : EqvFig7 [.neg f3, .X f2 f3 h23, .H f0 f1 h01]
                           [.neg f3, .H f0 f1 h01, .X f2 f3 h23] :=
      .trans hcomm3 (cong_right (.symm (derives_b4 f3 f0 f1 h30 h31 h01)) [.X f2 f3 h23])
    exact cancel_left [.neg f3] hcomm3'
  -- Transfer via arbitrary permutations using the 3-swap decomposition for disjoint transpositions
  have htouch : ∀ {w x y z : Fin N} {hwx : w ≠ x} {hyz : y ≠ z} (u v : Fin N) (huv : u ≠ v),
      (u = y ∨ u = z ∨ v = y ∨ v = z) →
      EqvFig7 [.X w x hwx, .H y z hyz] [.H y z hyz, .X w x hwx] →
      EqvFig7 [.X (Equiv.swap u v w) (Equiv.swap u v x) (fun h => hwx ((Equiv.swap u v).injective h)),
               .H (Equiv.swap u v y) (Equiv.swap u v z) (fun h => hyz ((Equiv.swap u v).injective h))]
              [.H (Equiv.swap u v y) (Equiv.swap u v z) (fun h => hyz ((Equiv.swap u v).injective h)),
               .X (Equiv.swap u v w) (Equiv.swap u v x) (fun h => hwx ((Equiv.swap u v).injective h))] :=
    fun u v huv ht h => comm_of_conj_gen h (X_conj_X u v huv _ _ _) (X_conj_H_touch u v huv _ _ _ ht)
  have hswap : ∀ {w x y z : Fin N} {hwx : w ≠ x} {hyz : y ≠ z} (u v : Fin N) (huv : u ≠ v),
      EqvFig7 [.X w x hwx, .H y z hyz] [.H y z hyz, .X w x hwx] →
      EqvFig7 [.X (Equiv.swap u v w) (Equiv.swap u v x) (fun h => hwx ((Equiv.swap u v).injective h)),
               .H (Equiv.swap u v y) (Equiv.swap u v z) (fun h => hyz ((Equiv.swap u v).injective h))]
              [.H (Equiv.swap u v y) (Equiv.swap u v z) (fun h => hyz ((Equiv.swap u v).injective h)),
               .X (Equiv.swap u v w) (Equiv.swap u v x) (fun h => hwx ((Equiv.swap u v).injective h))] := by
    intro w x y z hwx hyz u v huv h
    by_cases ht : u = y ∨ u = z ∨ v = y ∨ v = z
    · exact htouch u v huv ht h
    · push Not at ht
      rcases ht with ⟨huy, huz, hvy, hvz⟩
      have s1 := htouch y u huy.symm (Or.inl rfl) h
      have hy1 : Equiv.swap y u y = u := Equiv.swap_apply_left y u
      have s2 := htouch u v huv (Or.inl hy1.symm) s1
      have hy2 : Equiv.swap u v (Equiv.swap y u y) = v := by rw [hy1, Equiv.swap_apply_left]
      have s3 := htouch y v hvy.symm (Or.inr (Or.inr (Or.inl hy2.symm))) s2
      have hdec := swap_decomp_disjoint y u v huy.symm hvy.symm huv
      have heq : ∀ p, Equiv.swap y v (Equiv.swap u v (Equiv.swap y u p)) = Equiv.swap u v p := fun p => by
        simpa [Equiv.Perm.mul_apply] using congrFun (congrArg DFunLike.coe hdec) p
      have hy_fix : Equiv.swap u v y = y := Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm
      simpa [heq, hy_fix] using s3
  have hperm : ∀ (σ : Equiv.Perm (Fin N)) {w x y z : Fin N} {hwx : w ≠ x} {hyz : y ≠ z},
      EqvFig7 [.X w x hwx, .H y z hyz] [.H y z hyz, .X w x hwx] →
      EqvFig7 [.X (σ w) (σ x) (fun h => hwx (σ.injective h)),
               .H (σ y) (σ z) (fun h => hyz (σ.injective h))]
              [.H (σ y) (σ z) (fun h => hyz (σ.injective h)),
               .X (σ w) (σ x) (fun h => hwx (σ.injective h))] := by
    intro σ
    refine Equiv.Perm.swap_induction_on σ (fun h => h) ?_
    intro τ u v huv ih h
    simpa [Equiv.Perm.mul_apply] using hswap u v huv (ih h)
  let f : Fin 4 → Fin N := fun i => match i.val with | 0 => c | 1 => d | 2 => a | _ => b
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f, hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at hij ⊢
  obtain ⟨σ, hσ⟩ := exists_perm_fin 4 h4 f hf
  have h0 : σ f0 = c := by simpa [f, f0] using hσ 0 (by omega)
  have h1 : σ f1 = d := by simpa [f, f1] using hσ 1 (by omega)
  have h2 : σ f2 = a := by simpa [f, f2] using hσ 2 (by omega)
  have h3 : σ f3 = b := by simpa [f, f3] using hσ 3 (by omega)
  simpa [h0, h1, h2, h3] using hperm σ hbase

/-- Action of a permutation `σ ∈ S_N` on generators of `𝒢_N`. -/
def permGen {N : ℕ} (σ : Equiv.Perm (Fin N)) : GenG N → GenG N
  | .neg a => .neg (σ a)
  | .X a b hab => .X (σ a) (σ b) (fun h => hab (σ.injective h))
  | .H a b hab => .H (σ a) (σ b) (fun h => hab (σ.injective h))

/-- Action of a permutation `σ ∈ S_N` on words of `𝒢_N*`. -/
def permWord {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : WordG N) : WordG N :=
  w.map (permGen σ)

lemma permGen_one {N : ℕ} (g : GenG N) : permGen 1 g = g := by
  cases g <;> rfl

lemma permGen_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (g : GenG N) :
    permGen (σ * τ) g = permGen σ (permGen τ g) := by
  cases g <;> rfl

lemma permWord_one {N : ℕ} (w : WordG N) : permWord 1 w = w := by
  induction w with
  | nil => rfl
  | cons g ws ih =>
    simp only [permWord, List.map_cons, permGen_one]
    exact congrArg (g :: ·) ih

lemma permWord_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (w : WordG N) :
    permWord (σ * τ) w = permWord σ (permWord τ w) := by
  simp [permWord, List.map_map, Function.comp_def, permGen_mul]

lemma permWord_append {N : ℕ} (σ : Equiv.Perm (Fin N)) (u v : WordG N) :
    permWord σ (u ++ v) = permWord σ u ++ permWord σ v := List.map_append

lemma permWord_wordPow {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : WordG N) (k : ℕ) :
    permWord σ (wordPow w k) = wordPow (permWord σ w) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [wordPow, permWord_append, ih]

lemma X_conj_H {N : ℕ} (u v : Fin N) (huv : u ≠ v) (b c : Fin N) (hbc : b ≠ c) :
    EqvFig7 [.X u v huv, .H b c hbc, .X u v huv]
            [.H (Equiv.swap u v b) (Equiv.swap u v c) (fun h => hbc ((Equiv.swap u v).injective h))] := by
  by_cases ht : u = b ∨ u = c ∨ v = b ∨ v = c
  · exact X_conj_H_touch u v huv b c hbc ht
  · push Not at ht
    rcases ht with ⟨hub, huc, hvb, hvc⟩
    simp only [Equiv.swap_apply_of_ne_of_ne (Ne.symm hub) (Ne.symm hvb),
               Equiv.swap_apply_of_ne_of_ne (Ne.symm huc) (Ne.symm hvc)]
    have s1 := cong_right (derives_b5 u v b c huv hub huc hvb hvc hbc) [.X u v huv]
    have s2 := cong_left [.H b c hbc] (.a2 u v huv)
    exact .trans (by simpa using s1) (by simpa using s2)

lemma X_conj_gen {N : ℕ} (u v : Fin N) (huv : u ≠ v) (g : GenG N) :
    EqvFig7 [.X u v huv, g, .X u v huv] [permGen (Equiv.swap u v) g] := by
  cases g with
  | neg a => exact X_conj_neg u v huv a
  | X a b hab => exact X_conj_X u v huv a b hab
  | H a b hab => exact X_conj_H u v huv a b hab

lemma X_conj_word {N : ℕ} (u v : Fin N) (huv : u ≠ v) (w : WordG N) :
    EqvFig7 ([.X u v huv] ++ w ++ [.X u v huv]) (permWord (Equiv.swap u v) w) := by
  induction w with
  | nil => simpa [permWord] using EqvFig7.a2 u v huv
  | cons g ws ih =>
    have s1 : EqvFig7 ([.X u v huv, g] ++ ws ++ [.X u v huv])
                      ([.X u v huv, g, .X u v huv] ++ ([.X u v huv] ++ ws ++ [.X u v huv])) := by
      simpa [List.append_assoc] using cong_mid [.X u v huv, g] (.symm (.a2 u v huv)) (ws ++ [.X u v huv])
    have s2 : EqvFig7 ([.X u v huv, g, .X u v huv] ++ ([.X u v huv] ++ ws ++ [.X u v huv]))
                      ([permGen (Equiv.swap u v) g] ++ permWord (Equiv.swap u v) ws) :=
      .cong (X_conj_gen u v huv g) ih
    simpa [permWord, List.append_assoc] using EqvFig7.trans s1 s2

/-- General permutation equivariance of `EqvFig7`: any `σ ∈ S_N` preserves `EqvFig7`! -/
theorem eqv_permWord {N : ℕ} (σ : Equiv.Perm (Fin N)) {w1 w2 : WordG N} (h : EqvFig7 w1 w2) :
    EqvFig7 (permWord σ w1) (permWord σ w2) := by
  refine Equiv.Perm.swap_induction_on σ (by simpa [permWord_one] using h) ?_
  intro τ u v huv ih
  rw [permWord_mul, permWord_mul]
  exact .trans (.symm (X_conj_word u v huv _))
    (.trans (conj_eqv [.X u v huv] ih) (X_conj_word u v huv _))

/-- Derivation of `(b6)`: `H_[a,b] H_[c,d] ≈ H_[c,d] H_[a,b]` for distinct `a, b, c, d`. -/
theorem derives_b6 {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 [.H a b hab, .H c d hcd] [.H c d hcd, .H a b hab] := by
  have h4 : 4 ≤ N := by
    by_contra hlt
    have : a.val = b.val ∨ a.val = c.val ∨ a.val = d.val ∨
           b.val = c.val ∨ b.val = d.val ∨ c.val = d.val := by omega
    rcases this with h | h | h | h | h | h
    · exact hab (Fin.ext h)
    · exact hac (Fin.ext h)
    · exact had (Fin.ext h)
    · exact hbc (Fin.ext h)
    · exact hbd (Fin.ext h)
    · exact hcd (Fin.ext h)
  let f : Fin 4 → Fin N := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f, hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at hij ⊢
  obtain ⟨σ, hσ⟩ := exists_perm_fin 4 h4 f hf
  have h0 : σ ⟨0, by omega⟩ = a := by simpa [f] using hσ 0 (by omega)
  have h1 : σ ⟨1, by omega⟩ = b := by simpa [f] using hσ 1 (by omega)
  have h2 : σ ⟨2, by omega⟩ = c := by simpa [f] using hσ 2 (by omega)
  have h3 : σ ⟨3, by omega⟩ = d := by simpa [f] using hσ 3 (by omega)
  simpa [permWord, permGen, h0, h1, h2, h3] using eqv_permWord σ (.b6_star h4)

/-- Helper: `(-1)_[a] H_[a,b] ≈ H_[a,b] (-1)_[a] (-1)_[b] X_[a,b]`. -/
lemma neg_a_H_ab {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 [.neg a, .H a b hab] [.H a b hab, .neg a, .neg b, .X a b hab] := by
  have s1 : EqvFig7 [.neg a, .H a b hab] [.neg a, .neg b, .neg b, .H a b hab] := by
    simpa using cong_mid [.neg a] (.symm (derives_a1 b)) [.H a b hab]
  have s2 : EqvFig7 [.neg a, .neg b, .neg b, .H a b hab] [.neg a, .neg b, .H a b hab, .X a b hab] :=
    cong_left [.neg a, .neg b] (.d2 a b hab)
  have s3 : EqvFig7 [.neg a, .neg b, .H a b hab, .X a b hab] [.H a b hab, .neg a, .neg b, .X a b hab] :=
    cong_right (derives_d1 a b hab) [.X a b hab]
  exact .trans s1 (.trans s2 s3)

/-- Helper for 4 distinct indices `(a,b,c,d)`:
`Z_{a,b} A ≈ A Z_{a,b} Z_{c,d} S` where `A = H_[a,c] H_[b,d]`, `S = X_[a,c] X_[b,d]`. -/
lemma Z_pair_A {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 ([.neg a, .neg b] ++ [.H a c hac, .H b d hbd])
            ([.H a c hac, .H b d hbd] ++ [.neg a, .neg b, .neg c, .neg d, .X a c hac, .X b d hbd]) := by
  have s1 : EqvFig7 [.neg a, .neg b, .H a c hac, .H b d hbd]
                    [.neg a, .H a c hac, .neg b, .H b d hbd] :=
    cong_mid [.neg a] (derives_b4 b a c hab.symm hbc hac) [.H b d hbd]
  have s2 : EqvFig7 [.neg a, .H a c hac, .neg b, .H b d hbd]
                    [.H a c hac, .neg a, .neg c, .X a c hac, .H b d hbd, .neg b, .neg d, .X b d hbd] :=
    .cong (neg_a_H_ab a c hac) (neg_a_H_ab b d hbd)
  -- Move H_[b,d] left past neg_a, neg_c, X_[a,c]
  have hcommH : EqvFig7 ([.neg a, .neg c, .X a c hac] ++ [.H b d hbd])
                        ([.H b d hbd] ++ [.neg a, .neg c, .X a c hac]) :=
    comm_append_left (u := [.neg a, .neg c]) (v := [.X a c hac]) (w := [.H b d hbd])
      (comm_pair_left (derives_b4 a b d hab had hbd) (derives_b4 c b d hbc.symm hcd hbd))
      (derives_b5 a c b d hac hab had hbc.symm hcd hbd)
  have s3 : EqvFig7 ([.H a c hac] ++ ([.neg a, .neg c, .X a c hac] ++ [.H b d hbd]) ++ [.neg b, .neg d, .X b d hbd])
                    ([.H a c hac] ++ ([.H b d hbd] ++ [.neg a, .neg c, .X a c hac]) ++ [.neg b, .neg d, .X b d hbd]) :=
    cong_mid [.H a c hac] hcommH [.neg b, .neg d, .X b d hbd]
  -- Reorder [neg a, neg c, X a c, neg b, neg d, X b d] to [neg a, neg b, neg c, neg d, X a c, X b d]
  have hX_bd : EqvFig7 ([.X a c hac] ++ [.neg b, .neg d]) ([.neg b, .neg d] ++ [.X a c hac]) :=
    comm_pair_right (.symm (derives_b2 b a c hab.symm hbc hac)) (.symm (derives_b2 d a c had.symm hcd.symm hac))
  have s4 : EqvFig7 ([.H a c hac, .H b d hbd, .neg a, .neg c] ++ ([.X a c hac] ++ [.neg b, .neg d]) ++ [.X b d hbd])
                    ([.H a c hac, .H b d hbd, .neg a, .neg c] ++ ([.neg b, .neg d] ++ [.X a c hac]) ++ [.X b d hbd]) :=
    cong_mid [.H a c hac, .H b d hbd, .neg a, .neg c] hX_bd [.X b d hbd]
  have s5 : EqvFig7 ([.H a c hac, .H b d hbd, .neg a] ++ [.neg c, .neg b] ++ [.neg d, .X a c hac, .X b d hbd])
                    ([.H a c hac, .H b d hbd, .neg a] ++ [.neg b, .neg c] ++ [.neg d, .X a c hac, .X b d hbd]) :=
    cong_mid [.H a c hac, .H b d hbd, .neg a] (derives_b1 c b hbc.symm) [.neg d, .X a c hac, .X b d hbd]
  exact .trans s1 (.trans s2 (.trans (by simpa [List.append_assoc] using s3)
    (.trans (by simpa [List.append_assoc] using s4) (by simpa [List.append_assoc] using s5))))

/-- Helper: `H_[c,a] H_[d,b] ≈ (-1)_[a] (-1)_[b] H_[a,c] H_[b,d] (-1)_[c] (-1)_[d]`. -/
lemma H_pair_rev {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 [.H c a hac.symm, .H d b hbd.symm]
            ([.neg a, .neg b] ++ [.H a c hac, .H b d hbd] ++ [.neg c, .neg d]) := by
  have s1 : EqvFig7 [.H c a hac.symm, .H d b hbd.symm]
                    [.neg a, .H a c hac, .neg c, .neg b, .H b d hbd, .neg d] :=
    .cong (H_rev_eq a c hac) (H_rev_eq b d hbd)
  have s2 : EqvFig7 [.neg a, .H a c hac, .neg c, .neg b, .H b d hbd, .neg d]
                    [.neg a, .H a c hac, .neg b, .neg c, .H b d hbd, .neg d] :=
    cong_mid [.neg a, .H a c hac] (derives_b1 c b hbc.symm) [.H b d hbd, .neg d]
  have s3 : EqvFig7 [.neg a, .H a c hac, .neg b, .neg c, .H b d hbd, .neg d]
                    [.neg a, .neg b, .H a c hac, .neg c, .H b d hbd, .neg d] :=
    cong_mid [.neg a] (.symm (derives_b4 b a c hab.symm hbc hac)) [.neg c, .H b d hbd, .neg d]
  have s4 : EqvFig7 [.neg a, .neg b, .H a c hac, .neg c, .H b d hbd, .neg d]
                    [.neg a, .neg b, .H a c hac, .H b d hbd, .neg c, .neg d] :=
    cong_mid [.neg a, .neg b, .H a c hac] (derives_b4 c b d hbc.symm hcd hbd) [.neg d]
  exact .trans s1 (.trans s2 (.trans s3 (by simpa [List.append_assoc] using s4)))

/-- Helper: `A^2 ≈ ε` for `A = H_[a,c] H_[b,d]`. -/
lemma H_pair_sq {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 ([.H a c hac, .H b d hbd] ++ [.H a c hac, .H b d hbd]) [] := by
  have s1 := cong_mid [.H a c hac] (derives_b6 b d a c hbd hab.symm hbc had.symm hcd.symm hac) [.H b d hbd]
  have s2 := cong_right (.a3 a c hac) [.H b d hbd, .H b d hbd]
  exact .trans (by simpa using s1) (.trans (by simpa using s2) (.a3 b d hbd))

/-- Helper: `S^2 ≈ ε` for `S = X_[a,c] X_[b,d]`. -/
lemma X_pair_sq {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 ([.X a c hac, .X b d hbd] ++ [.X a c hac, .X b d hbd]) [] := by
  have s1 := cong_mid [.X a c hac] (derives_b3 b d a c hbd hab.symm hbc had.symm hcd.symm hac) [.X b d hbd]
  have s2 := cong_right (.a2 a c hac) [.X b d hbd, .X b d hbd]
  exact .trans (by simpa using s1) (.trans (by simpa using s2) (.a2 b d hbd))

/-- Helper: `Z_{a,b}^2 ≈ ε`. -/
lemma Z_pair_sq {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig7 ([.neg a, .neg b] ++ [.neg a, .neg b]) [] := by
  have s1 := cong_mid [.neg a] (derives_b1 b a hab.symm) [.neg b]
  have s2 := cong_right (derives_a1 a) [.neg b, .neg b]
  exact .trans (by simpa using s1) (.trans (by simpa using s2) (derives_a1 b))

/-- Helper: `(X_[a,c] X_[b,d]) H_[a,b] ≈ H_[c,d] (X_[a,c] X_[b,d])`. -/
lemma X_pair_H_ab {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (_hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 ([.X a c hac, .X b d hbd] ++ [.H a b hab])
            ([.H c d hcd] ++ [.X a c hac, .X b d hbd]) := by
  have s1 : EqvFig7 [.X a c hac, .X b d hbd, .H a b hab] [.X a c hac, .H a d had, .X b d hbd] :=
    cong_left [.X a c hac] (.symm (.c5 a b d hab had hbd))
  have s2 : EqvFig7 [.X a c hac, .H a d had, .X b d hbd] [.H c d hcd, .X a c hac, .X b d hbd] :=
    cong_right (.symm (derives_c4 a c d hac had hcd)) [.X b d hbd]
  exact .trans s1 s2

/-- Derivation of `(d3)` on `(0, 1, 2, 3)` when `4 ≤ N`. -/
private theorem derives_d3_0123 {N : ℕ} (h4 : 4 ≤ N) :
    let f0 : Fin N := ⟨0, by omega⟩
    let f1 : Fin N := ⟨1, by omega⟩
    let f2 : Fin N := ⟨2, by omega⟩
    let f3 : Fin N := ⟨3, by omega⟩
    EqvFig7 (wordPow [.H f2 f3 (fin_ne_of_val_ne (by omega)),
                      .H f0 f2 (fin_ne_of_val_ne (by omega)),
                      .H f1 f3 (fin_ne_of_val_ne (by omega))] 4)
            [.H f0 f1 (fin_ne_of_val_ne (by omega)),
             .H f2 f3 (fin_ne_of_val_ne (by omega))] := by
  intro f0 f1 f2 f3
  have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by omega)
  have h02 : f0 ≠ f2 := fin_ne_of_val_ne (by omega)
  have h03 : f0 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h12 : f1 ≠ f2 := fin_ne_of_val_ne (by omega)
  have h13 : f1 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h23 : f2 ≠ f3 := fin_ne_of_val_ne (by omega)
  let B : WordG N := [.H f0 f1 h01]
  let C : WordG N := [.H f2 f3 h23]
  let A : WordG N := [.H f0 f2 h02, .H f1 f3 h13]
  let Z01 : WordG N := [.neg f0, .neg f1]
  let Z23 : WordG N := [.neg f2, .neg f3]
  let S : WordG N := [.X f0 f2 h02, .X f1 f3 h13]
  let Q : WordG N := Z01 ++ Z23 ++ S
  have hZA : EqvFig7 (Z01 ++ A) (A ++ Q) := by
    simpa [Z01, Z23, S, A, Q, List.append_assoc] using Z_pair_A f0 f1 f2 f3 h01 h02 h03 h12 h13 h23
  have hQB : EqvFig7 (Q ++ B) (C ++ Q) := by
    have hZ01C : EqvFig7 (Z01 ++ C) (C ++ Z01) :=
      comm_pair_left (derives_b4 f0 f2 f3 h02 h03 h23) (derives_b4 f1 f2 f3 h12 h13 h23)
    have hZ23C : EqvFig7 (Z23 ++ C) (C ++ Z23) := derives_d1 f2 f3 h23
    have hSB : EqvFig7 (S ++ B) (C ++ S) := X_pair_H_ab f0 f1 f2 f3 h01 h02 h03 h12 h13 h23
    have s1 := cong_left (Z01 ++ Z23) hSB
    have s2 := cong_right (comm_append_left hZ01C hZ23C) S
    simpa [Q, List.append_assoc] using EqvFig7.trans (by simpa [List.append_assoc] using s1)
      (by simpa [List.append_assoc] using s2)
  -- From d3_star: B A B Z01 A ≈ A B Z01 A B
  have hd3s : EqvFig7 (B ++ A ++ B ++ Z01 ++ A) (A ++ B ++ Z01 ++ A ++ B) := by
    have h0' : Fin.castLE h4 (0 : Fin 4) = f0 := rfl
    have h1' : Fin.castLE h4 (1 : Fin 4) = f1 := rfl
    have h2' : Fin.castLE h4 (2 : Fin 4) = f2 := rfl
    have h3' : Fin.castLE h4 (3 : Fin 4) = f3 := rfl
    simpa [d3StarLhs4, d3StarRhs4, liftGen, B, A, Z01, h0', h1', h2', h3', List.append_assoc] using
      EqvFig7.d3_star h4
  have hBABA : EqvFig7 (B ++ A ++ B ++ A) (A ++ B ++ A ++ C) := by
    have s1 : EqvFig7 (B ++ A ++ B ++ A ++ Q) (B ++ A ++ B ++ Z01 ++ A) := by
      simpa [List.append_assoc] using cong_left (B ++ A ++ B) (.symm hZA)
    have s2 : EqvFig7 (A ++ B ++ Z01 ++ A ++ B) (A ++ B ++ A ++ Q ++ B) := by
      simpa [List.append_assoc] using cong_mid (A ++ B) hZA B
    have s3 : EqvFig7 (A ++ B ++ A ++ Q ++ B) (A ++ B ++ A ++ C ++ Q) := by
      simpa [List.append_assoc] using cong_left (A ++ B ++ A) hQB
    exact cancel_right Q (.trans s1 (.trans hd3s (.trans s2 s3)))
  -- Multiply by B A B A: (B A)^4 ≈ B C
  have hA2 : EqvFig7 (A ++ A) [] := H_pair_sq f0 f1 f2 f3 h01 h02 h03 h12 h13 h23
  have hB2 : EqvFig7 (B ++ B) [] := .a3 f0 f1 h01
  have hBA4 : EqvFig7 (wordPow (B ++ A) 4) (B ++ C) := by
    have lhs_eq : wordPow (B ++ A) 4 = (B ++ A ++ B ++ A) ++ (B ++ A ++ B ++ A) := by
      simp [wordPow, List.append_assoc]
    rw [lhs_eq]
    have s1 := cong_left (B ++ A ++ B ++ A) hBABA
    have s2 : EqvFig7 ((B ++ A ++ B) ++ (A ++ A) ++ (B ++ A ++ C))
                      ((B ++ A ++ B) ++ [] ++ (B ++ A ++ C)) :=
      cong_mid (B ++ A ++ B) hA2 (B ++ A ++ C)
    have s3 : EqvFig7 ((B ++ A) ++ (B ++ B) ++ (A ++ C))
                      ((B ++ A) ++ [] ++ (A ++ C)) :=
      cong_mid (B ++ A) hB2 (A ++ C)
    have s4 : EqvFig7 (B ++ (A ++ A) ++ C) (B ++ [] ++ C) := cong_mid B hA2 C
    exact .trans s1 (.trans (by simpa [List.append_assoc] using s2)
      (.trans (by simpa [List.append_assoc] using s3) (by simpa [List.append_assoc] using s4)))
  -- Permute (0,1) <-> (2,3) to get (C A')^4 ≈ C B ≈ B C
  let σ : Equiv.Perm (Fin N) := Equiv.swap f0 f2 * Equiv.swap f1 f3
  have hσ0 : σ f0 = f2 := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h03, Equiv.swap_apply_left]
  have hσ1 : σ f1 = f3 := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h03.symm h23.symm]
  have hσ2 : σ f2 = f0 := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12.symm h23, Equiv.swap_apply_right]
  have hσ3 : σ f3 = f1 := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm h12]
  let A' : WordG N := [.H f2 f0 h02.symm, .H f3 f1 h13.symm]
  have hCA'4 : EqvFig7 (wordPow (C ++ A') 4) (B ++ C) := by
    have hp := eqv_permWord σ hBA4
    rw [permWord_wordPow, permWord_append, permWord_append] at hp
    have hCB : EqvFig7 (C ++ B) (B ++ C) := .symm (.b6_star h4)
    have h1 : permWord σ B = C := by simp [permWord, permGen, B, C, hσ0, hσ1]
    have h2 : permWord σ C = B := by simp [permWord, permGen, B, C, hσ2, hσ3]
    have h3 : permWord σ A = A' := by simp [permWord, permGen, A, A', hσ0, hσ1, hσ2, hσ3]
    rw [h1, h2, h3] at hp
    exact .trans hp hCB
  -- Show (C A')^2 ≈ Z01 (C A)^2 Z01
  have hA'eq : EqvFig7 A' (Z01 ++ A ++ Z23) := H_pair_rev f0 f1 f2 f3 h01 h02 h03 h12 h13 h23
  have hZ01C : EqvFig7 (Z01 ++ C) (C ++ Z01) :=
    comm_pair_left (derives_b4 f0 f2 f3 h02 h03 h23) (derives_b4 f1 f2 f3 h12 h13 h23)
  have hZ23C : EqvFig7 (Z23 ++ C) (C ++ Z23) := derives_d1 f2 f3 h23
  have hZ01Z23_A : EqvFig7 ((Z01 ++ Z23) ++ A) (A ++ (Z01 ++ Z23)) := by
    have h02_comm : EqvFig7 ([.neg f0, .neg f2] ++ A) (A ++ [.neg f0, .neg f2]) :=
      comm_pair_right (derives_d1 f0 f2 h02)
        (comm_pair_left (derives_b4 f0 f1 f3 h01 h03 h13) (derives_b4 f2 f1 f3 h12.symm h23 h13))
    have h13_comm : EqvFig7 ([.neg f1, .neg f3] ++ A) (A ++ [.neg f1, .neg f3]) :=
      comm_pair_right
        (comm_pair_left (derives_b4 f1 f0 f2 h01.symm h12 h02) (derives_b4 f3 f0 f2 h03.symm h23.symm h02))
        (derives_d1 f1 f3 h13)
    have hreord : EqvFig7 (Z01 ++ Z23) ([.neg f0, .neg f2] ++ [.neg f1, .neg f3]) :=
      cong_mid [.neg f0] (derives_b1 f1 f2 h12) [.neg f3]
    exact .trans (cong_right hreord A)
      (.trans (comm_append_left h02_comm h13_comm) (cong_left A (.symm hreord)))
  have hZ23Z01 : EqvFig7 (Z23 ++ Z01) (Z01 ++ Z23) :=
    comm_pair_left
      (comm_pair_right (derives_b1 f2 f0 h02.symm) (derives_b1 f2 f1 h12.symm))
      (comm_pair_right (derives_b1 f3 f0 h03.symm) (derives_b1 f3 f1 h13.symm))
  have hZ23_sq : EqvFig7 (Z23 ++ Z23) [] := Z_pair_sq f2 f3 h23
  have hZ01_sq : EqvFig7 (Z01 ++ Z01) [] := Z_pair_sq f0 f1 h01
  have hCA'2 : EqvFig7 ((C ++ A') ++ (C ++ A')) (Z01 ++ ((C ++ A) ++ (C ++ A)) ++ Z01) := by
    have s1 := EqvFig7.cong (cong_left C hA'eq) (cong_left C hA'eq)
    have s2 : EqvFig7 (C ++ Z01 ++ A ++ Z23 ++ C ++ Z01 ++ A ++ Z23)
                      (Z01 ++ C ++ A ++ Z23 ++ C ++ Z01 ++ A ++ Z23) := by
      simpa [List.append_assoc] using cong_right (.symm hZ01C) (A ++ Z23 ++ C ++ Z01 ++ A ++ Z23)
    have s3 : EqvFig7 (Z01 ++ C ++ A ++ (Z23 ++ C) ++ Z01 ++ A ++ Z23)
                      (Z01 ++ C ++ A ++ (C ++ Z23) ++ Z01 ++ A ++ Z23) :=
      cong_mid (Z01 ++ C ++ A) hZ23C (Z01 ++ A ++ Z23)
    have s4 : EqvFig7 (Z01 ++ C ++ A ++ C ++ (Z23 ++ Z01) ++ A ++ Z23)
                      (Z01 ++ C ++ A ++ C ++ (Z01 ++ Z23) ++ A ++ Z23) :=
      cong_mid (Z01 ++ C ++ A ++ C) hZ23Z01 (A ++ Z23)
    have s5 : EqvFig7 (Z01 ++ C ++ A ++ C ++ ((Z01 ++ Z23) ++ A) ++ Z23)
                      (Z01 ++ C ++ A ++ C ++ (A ++ (Z01 ++ Z23)) ++ Z23) :=
      cong_mid (Z01 ++ C ++ A ++ C) hZ01Z23_A Z23
    have s6 : EqvFig7 (Z01 ++ C ++ A ++ C ++ A ++ Z01 ++ (Z23 ++ Z23))
                      (Z01 ++ C ++ A ++ C ++ A ++ Z01 ++ []) :=
      cong_left (Z01 ++ C ++ A ++ C ++ A ++ Z01) hZ23_sq
    exact .trans (by simpa [List.append_assoc] using s1)
      (.trans (by simpa [List.append_assoc] using s2)
      (.trans (by simpa [List.append_assoc] using s3)
      (.trans (by simpa [List.append_assoc] using s4)
      (.trans (by simpa [List.append_assoc] using s5)
      (by simpa [List.append_assoc] using s6)))))
  have hCA'4_conj : EqvFig7 (wordPow (C ++ A') 4) (Z01 ++ wordPow (C ++ A) 4 ++ Z01) := by
    have hl : wordPow (C ++ A') 4 = ((C ++ A') ++ (C ++ A')) ++ ((C ++ A') ++ (C ++ A')) := by
      simp [wordPow, List.append_assoc]
    have hr : wordPow (C ++ A) 4 = ((C ++ A) ++ (C ++ A)) ++ ((C ++ A) ++ (C ++ A)) := by
      simp [wordPow, List.append_assoc]
    rw [hl, hr]
    have s1 := EqvFig7.cong hCA'2 hCA'2
    have s2 := cong_mid (Z01 ++ ((C ++ A) ++ (C ++ A))) hZ01_sq (((C ++ A) ++ (C ++ A)) ++ Z01)
    exact .trans s1 (by simpa [List.append_assoc] using s2)
  have hZ01_BC : EqvFig7 (Z01 ++ (B ++ C) ++ Z01) (B ++ C) := by
    have hc : EqvFig7 (Z01 ++ (B ++ C)) ((B ++ C) ++ Z01) :=
      comm_append_right (derives_d1 f0 f1 h01) hZ01C
    have s1 := cong_right hc Z01
    have s2 := cong_left (B ++ C) hZ01_sq
    exact .trans (by simpa [List.append_assoc] using s1) (by simpa [List.append_assoc] using s2)
  have hfinal : EqvFig7 (Z01 ++ wordPow (C ++ A) 4 ++ Z01) (Z01 ++ (B ++ C) ++ Z01) :=
    .trans (.symm hCA'4_conj) (.trans hCA'4 (.symm hZ01_BC))
  have hCA4 : EqvFig7 (wordPow (C ++ A) 4) (B ++ C) :=
    cancel_right Z01 (cancel_left Z01 (by simpa [List.append_assoc] using hfinal))
  simpa [C, A, B] using hCA4

/-- Derivation of `(d3)`: `(H_[c,d] H_[a,c] H_[b,d])^4 ≈ H_[a,b] H_[c,d]`. -/
theorem derives_d3 {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 (wordPow [.H c d hcd, .H a c hac, .H b d hbd] 4) [.H a b hab, .H c d hcd] := by
  have h4 : 4 ≤ N := by
    by_contra hlt
    have : a.val = b.val ∨ a.val = c.val ∨ a.val = d.val ∨
           b.val = c.val ∨ b.val = d.val ∨ c.val = d.val := by omega
    rcases this with h | h | h | h | h | h
    · exact hab (Fin.ext h)
    · exact hac (Fin.ext h)
    · exact had (Fin.ext h)
    · exact hbc (Fin.ext h)
    · exact hbd (Fin.ext h)
    · exact hcd (Fin.ext h)
  let f : Fin 4 → Fin N := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f, hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at hij ⊢
  obtain ⟨σ, hσ⟩ := exists_perm_fin 4 h4 f hf
  have h0 : σ ⟨0, by omega⟩ = a := by simpa [f] using hσ 0 (by omega)
  have h1 : σ ⟨1, by omega⟩ = b := by simpa [f] using hσ 1 (by omega)
  have h2 : σ ⟨2, by omega⟩ = c := by simpa [f] using hσ 2 (by omega)
  have h3 : σ ⟨3, by omega⟩ = d := by simpa [f] using hσ 3 (by omega)
  have hp := eqv_permWord σ (derives_d3_0123 h4)
  rw [permWord_wordPow] at hp
  simpa [permWord, permGen, h0, h1, h2, h3] using hp

/-- Helper: `Z_{c,d} A ≈ A S` for `A = H_[a,c] H_[b,d]`, `S = X_[a,c] X_[b,d]`. -/
lemma Z_pair_right_A {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 ([.neg c, .neg d] ++ [.H a c hac, .H b d hbd])
            ([.H a c hac, .H b d hbd] ++ [.X a c hac, .X b d hbd]) := by
  have s1 := cong_mid [.neg c] (derives_b4 d a c had.symm hcd.symm hac) [.H b d hbd]
  have s2 := EqvFig7.cong (.d2 a c hac) (.d2 b d hbd)
  have s3 := cong_mid [.H a c hac] (derives_b5 a c b d hac hab had hbc.symm hcd hbd) [.X b d hbd]
  exact .trans s1 (.trans s2 (by simpa [List.append_assoc] using s3))

/-- Helper: `A Z_{c,d} ≈ S A` for `A = H_[a,c] H_[b,d]`, `S = X_[a,c] X_[b,d]`. -/
lemma A_Z_pair_right {N : ℕ} (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig7 ([.H a c hac, .H b d hbd] ++ [.neg c, .neg d])
            ([.X a c hac, .X b d hbd] ++ [.H a c hac, .H b d hbd]) := by
  have s1 := cong_mid [.H a c hac] (.symm (derives_b4 c b d hbc.symm hcd hbd)) [.neg d]
  have s2 := EqvFig7.cong (.symm (X_H_eq_H_neg a c hac)) (.symm (X_H_eq_H_neg b d hbd))
  have s3 := cong_mid [.X a c hac] (.symm (derives_b5 b d a c hbd hab.symm hbc had.symm hcd.symm hac)) [.H b d hbd]
  exact .trans s1 (.trans s2 (by simpa [List.append_assoc] using s3))

/-- Derivation of `(d4)` on `(0, 1, 2, 3, 4, 5)` when `6 ≤ N`. -/
private theorem derives_d4_012345 {N : ℕ} (h6 : 6 ≤ N) :
    let f0 : Fin N := ⟨0, by omega⟩
    let f1 : Fin N := ⟨1, by omega⟩
    let f2 : Fin N := ⟨2, by omega⟩
    let f3 : Fin N := ⟨3, by omega⟩
    let f4 : Fin N := ⟨4, by omega⟩
    let f5 : Fin N := ⟨5, by omega⟩
    EqvFig7
      (wordPow [.H f0 f2 (fin_ne_of_val_ne (by omega)), .H f1 f3 (fin_ne_of_val_ne (by omega)),
                .H f0 f1 (fin_ne_of_val_ne (by omega)), .H f0 f2 (fin_ne_of_val_ne (by omega)),
                .H f1 f3 (fin_ne_of_val_ne (by omega)), .X f2 f4 (fin_ne_of_val_ne (by omega)),
                .X f3 f5 (fin_ne_of_val_ne (by omega))] 3)
      [.H f2 f4 (fin_ne_of_val_ne (by omega)), .H f3 f5 (fin_ne_of_val_ne (by omega)),
       .H f4 f5 (fin_ne_of_val_ne (by omega)), .H f2 f4 (fin_ne_of_val_ne (by omega)),
       .H f3 f5 (fin_ne_of_val_ne (by omega)), .X f2 f4 (fin_ne_of_val_ne (by omega)),
       .X f3 f5 (fin_ne_of_val_ne (by omega))] := by
  intro f0 f1 f2 f3 f4 f5
  have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by omega)
  have h02 : f0 ≠ f2 := fin_ne_of_val_ne (by omega)
  have h03 : f0 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h04 : f0 ≠ f4 := fin_ne_of_val_ne (by omega)
  have h05 : f0 ≠ f5 := fin_ne_of_val_ne (by omega)
  have h12 : f1 ≠ f2 := fin_ne_of_val_ne (by omega)
  have h13 : f1 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h14 : f1 ≠ f4 := fin_ne_of_val_ne (by omega)
  have h15 : f1 ≠ f5 := fin_ne_of_val_ne (by omega)
  have h23 : f2 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h24 : f2 ≠ f4 := fin_ne_of_val_ne (by omega)
  have h25 : f2 ≠ f5 := fin_ne_of_val_ne (by omega)
  have h34 : f3 ≠ f4 := fin_ne_of_val_ne (by omega)
  have h35 : f3 ≠ f5 := fin_ne_of_val_ne (by omega)
  have h45 : f4 ≠ f5 := fin_ne_of_val_ne (by omega)
  let B01 : WordG N := [.H f0 f1 h01]
  let B23 : WordG N := [.H f2 f3 h23]
  let B45 : WordG N := [.H f4 f5 h45]
  let A02 : WordG N := [.H f0 f2 h02, .H f1 f3 h13]
  let A04 : WordG N := [.H f0 f4 h04, .H f1 f5 h15]
  let A24 : WordG N := [.H f2 f4 h24, .H f3 f5 h35]
  let S04 : WordG N := [.X f0 f4 h04, .X f1 f5 h15]
  let S24 : WordG N := [.X f2 f4 h24, .X f3 f5 h35]
  let Z01 : WordG N := [.neg f0, .neg f1]
  let Z23 : WordG N := [.neg f2, .neg f3]
  let Z45 : WordG N := [.neg f4, .neg f5]
  let P1 : WordG N := A02 ++ B01 ++ A02
  let P2 : WordG N := A04 ++ B01 ++ A04
  let P3 : WordG N := A24 ++ B45 ++ A24
  let Q2 : WordG N := Z01 ++ Z45 ++ S04
  have hA02_sq : EqvFig7 (A02 ++ A02) [] := H_pair_sq f0 f1 f2 f3 h01 h02 h03 h12 h13 h23
  have hA04_sq : EqvFig7 (A04 ++ A04) [] := H_pair_sq f0 f1 f4 f5 h01 h04 h05 h14 h15 h45
  have hA24_sq : EqvFig7 (A24 ++ A24) [] := H_pair_sq f2 f3 f4 f5 h23 h24 h25 h34 h35 h45
  have hS04_sq : EqvFig7 (S04 ++ S04) [] := X_pair_sq f0 f1 f4 f5 h01 h04 h05 h14 h15 h45
  have hS24_sq : EqvFig7 (S24 ++ S24) [] := X_pair_sq f2 f3 f4 f5 h23 h24 h25 h34 h35 h45
  have hZ01_sq : EqvFig7 (Z01 ++ Z01) [] := Z_pair_sq f0 f1 h01
  have hZ23_sq : EqvFig7 (Z23 ++ Z23) [] := Z_pair_sq f2 f3 h23
  have hZ45_sq : EqvFig7 (Z45 ++ Z45) [] := Z_pair_sq f4 f5 h45
  have hP2_sq : EqvFig7 (P2 ++ P2) [] := by
    have s1 := cong_mid (A04 ++ B01) hA04_sq (B01 ++ A04)
    have s2 := cong_mid A04 (.a3 f0 f1 h01) A04
    exact .trans (by simpa [P2, List.append_assoc] using s1)
      (.trans (by simpa [B01, List.append_assoc] using s2) hA04_sq)
  -- Step 1: From d4_star, derive P1 P2 Q2 ≈ P2 Q2 P1
  have hd4s : EqvFig7 (B01 ++ A02 ++ A04 ++ B01 ++ Z01 ++ A04 ++ A02)
                      (A02 ++ A04 ++ B01 ++ Z01 ++ A04 ++ A02 ++ B01) := by
    have h0' : Fin.castLE h6 (0 : Fin 6) = f0 := rfl
    have h1' : Fin.castLE h6 (1 : Fin 6) = f1 := rfl
    have h2' : Fin.castLE h6 (2 : Fin 6) = f2 := rfl
    have h3' : Fin.castLE h6 (3 : Fin 6) = f3 := rfl
    have h4' : Fin.castLE h6 (4 : Fin 6) = f4 := rfl
    have h5' : Fin.castLE h6 (5 : Fin 6) = f5 := rfl
    simpa [d4StarLhs6, d4StarRhs6, liftGen, B01, A02, A04, Z01, h0', h1', h2', h3', h4', h5',
      List.append_assoc] using EqvFig7.d4_star h6
  have hM_eq : EqvFig7 (A04 ++ B01 ++ Z01 ++ A04) (P2 ++ Q2) := by
    have hZ01A : EqvFig7 (Z01 ++ A04) (A04 ++ Q2) := by
      simpa [Z01, Z45, S04, A04, Q2, List.append_assoc] using Z_pair_A f0 f1 f4 f5 h01 h04 h05 h14 h15 h45
    simpa [P2, List.append_assoc] using cong_left (A04 ++ B01) hZ01A
  have hP1P2Q2 : EqvFig7 (P1 ++ P2 ++ Q2) (P2 ++ Q2 ++ P1) := by
    have hconj := cong_mid A02 hd4s A02
    have hL : EqvFig7 (A02 ++ (B01 ++ A02 ++ A04 ++ B01 ++ Z01 ++ A04 ++ A02) ++ A02)
                      (P1 ++ (A04 ++ B01 ++ Z01 ++ A04)) := by
      simpa [P1, List.append_assoc] using cong_left (A02 ++ B01 ++ A02 ++ A04 ++ B01 ++ Z01 ++ A04) hA02_sq
    have hR : EqvFig7 (A02 ++ (A02 ++ A04 ++ B01 ++ Z01 ++ A04 ++ A02 ++ B01) ++ A02)
                      ((A04 ++ B01 ++ Z01 ++ A04) ++ P1) := by
      simpa [P1, List.append_assoc] using cong_right hA02_sq (A04 ++ B01 ++ Z01 ++ A04 ++ A02 ++ B01 ++ A02)
    have hcore := EqvFig7.trans (.symm hL) (.trans hconj hR)
    exact .trans (cong_left P1 (.symm hM_eq))
      (.trans (by simpa [List.append_assoc] using hcore) (by simpa [List.append_assoc] using cong_right hM_eq P1))
  -- Shared A42 rewrite lemmas
  let A42 : WordG N := [.H f4 f2 h24.symm, .H f5 f3 h35.symm]
  have hA42_R : EqvFig7 A42 (Z23 ++ A24 ++ Z45) := H_pair_rev f2 f3 f4 f5 h23 h24 h25 h34 h35 h45
  have hA42_L : EqvFig7 A42 (Z45 ++ A24 ++ Z23) := by
    have hZ23Z45_A24 : EqvFig7 ((Z23 ++ Z45) ++ A24) (A24 ++ (Z23 ++ Z45)) := by
      have h24_c : EqvFig7 ([.neg f2, .neg f4] ++ A24) (A24 ++ [.neg f2, .neg f4]) :=
        comm_pair_right (derives_d1 f2 f4 h24)
          (comm_pair_left (derives_b4 f2 f3 f5 h23 h25 h35) (derives_b4 f4 f3 f5 h34.symm h45 h35))
      have h35_c : EqvFig7 ([.neg f3, .neg f5] ++ A24) (A24 ++ [.neg f3, .neg f5]) :=
        comm_pair_right
          (comm_pair_left (derives_b4 f3 f2 f4 h23.symm h34 h24) (derives_b4 f5 f2 f4 h25.symm h45.symm h24))
          (derives_d1 f3 f5 h35)
      have hre : EqvFig7 (Z23 ++ Z45) ([.neg f2, .neg f4] ++ [.neg f3, .neg f5]) :=
        cong_mid [.neg f2] (derives_b1 f3 f4 h34) [.neg f5]
      exact .trans (cong_right hre A24)
        (.trans (comm_append_left h24_c h35_c) (cong_left A24 (.symm hre)))
    have hZ23Z45 : EqvFig7 (Z23 ++ Z45) (Z45 ++ Z23) :=
      comm_pair_left
        (comm_pair_right (derives_b1 f2 f4 h24) (derives_b1 f2 f5 h25))
        (comm_pair_right (derives_b1 f3 f4 h34) (derives_b1 f3 f5 h35))
    have u1 := cong_right (.symm hZ45_sq) (Z23 ++ A24 ++ Z45)
    have u2 := cong_mid Z45 (.symm hZ23Z45) (A24 ++ Z45)
    have u3 := cong_mid Z45 hZ23Z45_A24 Z45
    have u4 := cong_left (Z45 ++ A24 ++ Z23) hZ45_sq
    exact .trans hA42_R (.trans (by simpa [List.append_assoc] using u1)
      (.trans (by simpa [List.append_assoc] using u2)
      (.trans (by simpa [List.append_assoc] using u3) (by simpa [List.append_assoc] using u4))))
  -- Step 2: S04 P1 S04 ≈ Z45 P3 Z45, so Q2 P1 ≈ P3 Q2
  have hS04_P1 : EqvFig7 (S04 ++ P1 ++ S04) (Z45 ++ P3 ++ Z45) := by
    let σ04 : Equiv.Perm (Fin N) := Equiv.swap f0 f4 * Equiv.swap f1 f5
    have hσ0 : σ04 f0 = f4 := by
      simp [σ04, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h05, Equiv.swap_apply_left]
    have hσ1 : σ04 f1 = f5 := by
      simp [σ04, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h05.symm h45.symm]
    have hσ2 : σ04 f2 = f2 := by
      simp [σ04, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12.symm h25, Equiv.swap_apply_of_ne_of_ne h02.symm h24]
    have hσ3 : σ04 f3 = f3 := by
      simp [σ04, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h13.symm h35, Equiv.swap_apply_of_ne_of_ne h03.symm h34]
    have hconj1 : EqvFig7 (S04 ++ P1 ++ S04) (permWord σ04 P1) := by
      have c0 := cong_left (S04 ++ P1) (derives_b3 f0 f4 f1 f5 h04 h01 h05 h14.symm h45 h15)
      have c1 := cong_mid [.X f0 f4 h04] (X_conj_word f1 f5 h15 P1) [.X f0 f4 h04]
      have c2 := X_conj_word f0 f4 h04 (permWord (Equiv.swap f1 f5) P1)
      exact .trans (by simpa [S04, List.append_assoc] using c0)
        (.trans (by simpa [S04, List.append_assoc] using c1) (by simpa [σ04, permWord_mul] using c2))
    have hp : permWord σ04 P1 = A42 ++ B45 ++ A42 := by
      simp [permWord, permGen, P1, A02, B01, A42, B45, hσ0, hσ1, hσ2, hσ3]
    have hZ23_B45 : EqvFig7 (Z23 ++ B45) (B45 ++ Z23) :=
      comm_pair_left (derives_b4 f2 f4 f5 h24 h25 h45) (derives_b4 f3 f4 f5 h34 h35 h45)
    have hbody : EqvFig7 (A42 ++ B45 ++ A42) (Z45 ++ P3 ++ Z45) := by
      have s1 := EqvFig7.cong (cong_right hA42_L B45) hA42_R
      have s2 := cong_mid (Z45 ++ A24) hZ23_B45 (Z23 ++ A24 ++ Z45)
      have s3 := cong_mid (Z45 ++ A24 ++ B45) hZ23_sq (A24 ++ Z45)
      exact .trans (by simpa [List.append_assoc] using s1)
        (.trans (by simpa [List.append_assoc] using s2) (by simpa [P3, List.append_assoc] using s3))
    rw [hp] at hconj1
    exact .trans hconj1 hbody
  have hQ2_P1 : EqvFig7 (Q2 ++ P1) (P3 ++ Q2) := by
    have hZ01_P3 : EqvFig7 (Z01 ++ P3) (P3 ++ Z01) := by
      have hZ01_A24 : EqvFig7 (Z01 ++ A24) (A24 ++ Z01) :=
        comm_pair_right
          (comm_pair_left (derives_b4 f0 f2 f4 h02 h04 h24) (derives_b4 f1 f2 f4 h12 h14 h24))
          (comm_pair_left (derives_b4 f0 f3 f5 h03 h05 h35) (derives_b4 f1 f3 f5 h13 h15 h35))
      have hZ01_B45 : EqvFig7 (Z01 ++ B45) (B45 ++ Z01) :=
        comm_pair_left (derives_b4 f0 f4 f5 h04 h05 h45) (derives_b4 f1 f4 f5 h14 h15 h45)
      exact comm_append_right (comm_append_right hZ01_A24 hZ01_B45) hZ01_A24
    have s1 : EqvFig7 (Q2 ++ P1) (Z01 ++ Z45 ++ (S04 ++ P1 ++ S04) ++ S04) := by
      simpa [Q2, List.append_assoc] using cong_left (Z01 ++ Z45 ++ S04 ++ P1) (.symm hS04_sq)
    have s2 := cong_mid (Z01 ++ Z45) hS04_P1 S04
    have s3 := cong_mid Z01 hZ45_sq (P3 ++ Z45 ++ S04)
    have s4 := cong_right hZ01_P3 (Z45 ++ S04)
    exact .trans s1 (.trans s2 (.trans (by simpa [List.append_assoc] using s3)
      (by simpa [Q2, List.append_assoc] using s4)))
  -- Step 3: P1 P2 Q2 ≈ P2 Q2 P1 ≈ P2 P3 Q2  =>  P1 P2 ≈ P2 P3  =>  P2 P1 P2 ≈ P3
  have hP1P2 : EqvFig7 (P1 ++ P2) (P2 ++ P3) :=
    cancel_right Q2 (.trans hP1P2Q2 (by simpa [List.append_assoc] using cong_left P2 hQ2_P1))
  have hP2P1P2 : EqvFig7 (P2 ++ P1 ++ P2) P3 := by
    have s1 := cong_left P2 hP1P2
    have s2 := cong_right hP2_sq P3
    exact .trans (by simpa [List.append_assoc] using s1) (by simpa [List.append_assoc] using s2)
  -- Step 4: S24 P3 S24 ≈ P3
  have hS24_P3 : EqvFig7 (S24 ++ P3 ++ S24) P3 := by
    let σ24 : Equiv.Perm (Fin N) := Equiv.swap f2 f4 * Equiv.swap f3 f5
    have hσ2 : σ24 f2 = f4 := by
      simp [σ24, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h23 h25, Equiv.swap_apply_left]
    have hσ3 : σ24 f3 = f5 := by
      simp [σ24, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h25.symm h45.symm]
    have hσ4 : σ24 f4 = f2 := by
      simp [σ24, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h34.symm h45, Equiv.swap_apply_right]
    have hσ5 : σ24 f5 = f3 := by
      simp [σ24, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h23.symm h34]
    have hconj1 : EqvFig7 (S24 ++ P3 ++ S24) (permWord σ24 P3) := by
      have c0 := cong_left (S24 ++ P3) (derives_b3 f2 f4 f3 f5 h24 h23 h25 h34.symm h45 h35)
      have c1 := cong_mid [.X f2 f4 h24] (X_conj_word f3 f5 h35 P3) [.X f2 f4 h24]
      have c2 := X_conj_word f2 f4 h24 (permWord (Equiv.swap f3 f5) P3)
      exact .trans (by simpa [S24, List.append_assoc] using c0)
        (.trans (by simpa [S24, List.append_assoc] using c1) (by simpa [σ24, permWord_mul] using c2))
    have hp : permWord σ24 P3 = A42 ++ B23 ++ A42 := by
      simp [permWord, permGen, P3, A24, B45, A42, B23, hσ2, hσ3, hσ4, hσ5]
    have s1 := EqvFig7.cong (cong_right hA42_L B23) hA42_R
    have s2 : EqvFig7 (Z45 ++ A24 ++ Z23 ++ B23 ++ Z23 ++ A24 ++ Z45)
                      (Z45 ++ A24 ++ B23 ++ Z23 ++ Z23 ++ A24 ++ Z45) := by
      simpa [Z23, B23, List.append_assoc] using cong_mid (Z45 ++ A24) (derives_d1 f2 f3 h23) (Z23 ++ A24 ++ Z45)
    have s3 : EqvFig7 (Z45 ++ A24 ++ B23 ++ Z23 ++ Z23 ++ A24 ++ Z45)
                      (Z45 ++ A24 ++ B23 ++ A24 ++ Z45) := by
      simpa [List.append_assoc] using cong_mid (Z45 ++ A24 ++ B23) hZ23_sq (A24 ++ Z45)
    have s4 : EqvFig7 (Z45 ++ A24 ++ B23 ++ A24 ++ Z45)
                      (A24 ++ S24 ++ B23 ++ A24 ++ Z45) := by
      simpa [Z45, A24, S24, List.append_assoc] using
        cong_right (Z_pair_right_A f2 f3 f4 f5 h23 h24 h25 h34 h35 h45) (B23 ++ A24 ++ Z45)
    have s5 : EqvFig7 (A24 ++ S24 ++ B23 ++ A24 ++ Z45)
                      (A24 ++ S24 ++ B23 ++ S24 ++ A24) := by
      simpa [Z45, A24, S24, List.append_assoc] using
        cong_left (A24 ++ S24 ++ B23) (A_Z_pair_right f2 f3 f4 f5 h23 h24 h25 h34 h35 h45)
    have hS24B23 : EqvFig7 (S24 ++ B23 ++ S24) B45 := by
      have t1 : EqvFig7 (S24 ++ B23 ++ S24) (B45 ++ S24 ++ S24) := by
        simpa [S24, B23, B45, List.append_assoc] using
          cong_right (X_pair_H_ab f2 f3 f4 f5 h23 h24 h25 h34 h35 h45) S24
      have t2 : EqvFig7 (B45 ++ S24 ++ S24) B45 := by
        simpa [List.append_assoc] using cong_left B45 hS24_sq
      exact .trans t1 t2
    have s6 : EqvFig7 (A24 ++ S24 ++ B23 ++ S24 ++ A24) P3 := by
      simpa [P3, List.append_assoc] using cong_mid A24 hS24B23 A24
    rw [hp] at hconj1
    exact .trans hconj1 (.trans (by simpa [List.append_assoc] using s1)
      (.trans s2 (.trans s3 (.trans s4 (.trans s5 s6)))))
  -- Step 5: Conjugate P2 P1 P2 ≈ P3 by S24 to get P1 P2 P1 ≈ P3
  have hS24_P1 : EqvFig7 (S24 ++ P1 ++ S24) P2 := by
    let σ24 : Equiv.Perm (Fin N) := Equiv.swap f2 f4 * Equiv.swap f3 f5
    have hσ0 : σ24 f0 = f0 := by
      simp [σ24, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h03 h05, Equiv.swap_apply_of_ne_of_ne h02 h04]
    have hσ1 : σ24 f1 = f1 := by
      simp [σ24, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h13 h15, Equiv.swap_apply_of_ne_of_ne h12 h14]
    have hσ2 : σ24 f2 = f4 := by
      simp [σ24, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h23 h25, Equiv.swap_apply_left]
    have hσ3 : σ24 f3 = f5 := by
      simp [σ24, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h25.symm h45.symm]
    have c0 := cong_left (S24 ++ P1) (derives_b3 f2 f4 f3 f5 h24 h23 h25 h34.symm h45 h35)
    have c1 := cong_mid [.X f2 f4 h24] (X_conj_word f3 f5 h35 P1) [.X f2 f4 h24]
    have c2 := X_conj_word f2 f4 h24 (permWord (Equiv.swap f3 f5) P1)
    have hp : permWord (Equiv.swap f2 f4) (permWord (Equiv.swap f3 f5) P1) = P2 := by
      rw [← permWord_mul]
      simp [permWord, permGen, P1, P2, A02, A04, B01, σ24, hσ0, hσ1, hσ2, hσ3]
    exact .trans (by simpa [S24, List.append_assoc] using c0)
      (.trans (by simpa [S24, List.append_assoc] using c1) (by simpa [hp] using c2))
  have hS24_P2 : EqvFig7 (S24 ++ P2 ++ S24) P1 := by
    have t1 := cong_mid S24 (.symm hS24_P1) S24
    have t2 := cong_right hS24_sq (P1 ++ S24 ++ S24)
    have t3 := cong_left P1 hS24_sq
    exact .trans t1 (.trans (by simpa [List.append_assoc] using t2) (by simpa [List.append_assoc] using t3))
  have hP1P2P1 : EqvFig7 (P1 ++ P2 ++ P1) P3 := by
    have s1 : EqvFig7 (P1 ++ P2 ++ P1) (S24 ++ (P2 ++ P1 ++ P2) ++ S24) := by
      have c := EqvFig7.cong (EqvFig7.cong (.symm hS24_P2) (.symm hS24_P1)) (.symm hS24_P2)
      have m1 := cong_mid (S24 ++ P2) hS24_sq (P1 ++ S24 ++ S24 ++ P2 ++ S24)
      have m2 := cong_mid (S24 ++ P2 ++ P1) hS24_sq (P2 ++ S24)
      exact .trans c (.trans (by simpa [List.append_assoc] using m1) (by simpa [List.append_assoc] using m2))
    exact .trans s1 (.trans (cong_mid S24 hP2P1P2 S24) hS24_P3)
  -- Step 6: (P1 S24)^3 = P1 (S24 P1 S24) P1 S24 ≈ P1 P2 P1 S24 ≈ P3 S24
  have hfinal : EqvFig7 (wordPow (P1 ++ S24) 3) (P3 ++ S24) := by
    have hl : wordPow (P1 ++ S24) 3 = P1 ++ (S24 ++ P1 ++ S24) ++ P1 ++ S24 := by
      simp [wordPow, List.append_assoc]
    rw [hl]
    exact .trans (cong_mid P1 hS24_P1 (P1 ++ S24)) (cong_right hP1P2P1 S24)
  simpa [P1, P3, A02, A24, B01, B45, S24, List.append_assoc] using hfinal

/-- Derivation of `(d4)` for all 6 pairwise distinct indices. -/
theorem derives_d4 {N : ℕ} (a b c d e f : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    EqvFig7
      (wordPow [.H a c hac, .H b d hbd, .H a b hab, .H a c hac, .H b d hbd, .X c e hce, .X d f hdf] 3)
      [.H c e hce, .H d f hdf, .H e f hef, .H c e hce, .H d f hdf, .X c e hce, .X d f hdf] := by
  have h6 : 6 ≤ N := by
    by_contra hlt
    have : a.val = b.val ∨ a.val = c.val ∨ a.val = d.val ∨ a.val = e.val ∨ a.val = f.val ∨
           b.val = c.val ∨ b.val = d.val ∨ b.val = e.val ∨ b.val = f.val ∨
           c.val = d.val ∨ c.val = e.val ∨ c.val = f.val ∨
           d.val = e.val ∨ d.val = f.val ∨ e.val = f.val := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hab (Fin.ext h)
    · exact hac (Fin.ext h)
    · exact had (Fin.ext h)
    · exact hae (Fin.ext h)
    · exact haf (Fin.ext h)
    · exact hbc (Fin.ext h)
    · exact hbd (Fin.ext h)
    · exact hbe (Fin.ext h)
    · exact hbf (Fin.ext h)
    · exact hcd (Fin.ext h)
    · exact hce (Fin.ext h)
    · exact hcf (Fin.ext h)
    · exact hde (Fin.ext h)
    · exact hdf (Fin.ext h)
    · exact hef (Fin.ext h)
  let g : Fin 6 → Fin N := fun i =>
    match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [g, hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm,
            hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm,
            hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm,
            hde, hde.symm, hdf, hdf.symm, hef, hef.symm] at hij ⊢
  obtain ⟨σ, hσ⟩ := exists_perm_fin 6 h6 g hg
  have h0 : σ ⟨0, by omega⟩ = a := by simpa [g] using hσ 0 (by omega)
  have h1 : σ ⟨1, by omega⟩ = b := by simpa [g] using hσ 1 (by omega)
  have h2 : σ ⟨2, by omega⟩ = c := by simpa [g] using hσ 2 (by omega)
  have h3 : σ ⟨3, by omega⟩ = d := by simpa [g] using hσ 3 (by omega)
  have h4 : σ ⟨4, by omega⟩ = e := by simpa [g] using hσ 4 (by omega)
  have h5 : σ ⟨5, by omega⟩ = f := by simpa [g] using hσ 5 (by omega)
  have hp := eqv_permWord σ (derives_d4_012345 h6)
  rw [permWord_wordPow] at hp
  simpa [permWord, permGen, h0, h1, h2, h3, h4, h5] using hp

/-- **Lemma A.1 (Appendix A.2, Unconditional)**:
Every equation of Figure 6 (`EqvFig6`) is derivable from Figure 7 (`EqvFig7`), with ZERO hypotheses! -/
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

/-- **Proposition 4.8 (Soundness Direction)**:
Given Theorem 4.4 (`CompletenessFig6 N`), every relation of Figure 7 is derivable in Figure 6
(via exact soundness `EqvFig7.sound`). -/
theorem proposition_4_8_sound {N : ℕ} (hComp : CompletenessFig6 N)
    {w1 w2 : WordG N} (h : EqvFig7 w1 w2) : EqvFig6 w1 w2 :=
  (hComp w1 w2).mp h.sound

/-- **Proposition 4.8 (Full Equivalence & Completeness of Figure 7)**:
Given Theorem 4.4 (`CompletenessFig6 N`), `EqvFig7` is both sound and complete for `𝒢_N*`! -/
theorem proposition_4_8_equiv {N : ℕ} (hComp : CompletenessFig6 N) (w1 w2 : WordG N) :
    EqvFig6 w1 w2 ↔ EqvFig7 w1 w2 :=
  ⟨lemma_A_1, proposition_4_8_sound hComp⟩

theorem proposition_4_8_complete {N : ℕ} (hComp : CompletenessFig6 N) (w1 w2 : WordG N) :
    evalWord w1 = evalWord w2 ↔ EqvFig7 w1 w2 :=
  (hComp w1 w2).trans (proposition_4_8_equiv hComp w1 w2)

end EqvFig7

/-- **Unconditional Soundness of Figure 6 (`EqvFig6`)** for all dimensions `N : ℕ`
(immediate from unconditional `lemma_A_1` and unconditional `EqvFig7.sound`). -/
theorem EqvFig6.sound {N : ℕ} {w1 w2 : WordG N} (h : EqvFig6 w1 w2) :
    evalWord w1 = evalWord w2 :=
  (EqvFig7.lemma_A_1 h).sound

end GenG

end RealCliffordCH

end
