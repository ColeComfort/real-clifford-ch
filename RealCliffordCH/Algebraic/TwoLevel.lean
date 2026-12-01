module

public import RealCliffordCH.Algebraic.QSqrt2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

@[expose] public section

/-!
# Auxiliary Language of 1- and 2-Level Matrices `𝒢_N*` and `𝒫_N*` (Section 4)

This module formalizes Section 4 of Clément (2026):
- **Definition 4.1 & 4.3**: Generating set `𝒢_N = { (-1)_[a], X_[a,b], H_[a,b] }` and exact
  matrix semantics `⟦w⟧ : Matrix (Fin N) (Fin N) QSqrt2` over `ℤ[1/√2]`.
- **Figure 6**: The complete equational theory `EqvFig6` of Fang–Heunen–Kaarsgaard [17] for
  `U_N(ℤ[1/√2])`, together with **Theorem 4.4** (`CompletenessFig6 N`) stated cleanly as the
  external completeness property cited from [17].
- **Lemma 4.5 (Parity Invariance — PROVED with zero `sorry`)**: Both the `H`-parity and the
  `ZX`-parity of a word in `𝒢_N*` are invariant under `EqvFig6`, hence depend only on the
  represented matrix `⟦w⟧` (given Theorem 4.4).
- **Proposition 4.6**: Generating set `𝒫_N` of pairs of generators and free monoid `𝒫_N*`
  embedding into `𝒢_N*` with guaranteed even `H`- and `ZX`-parities.
-/

namespace RealCliffordCH

open Matrix

/-- `N × N` matrix over `ℚ(√2)`. -/
abbrev NMat (N : ℕ) := Matrix (Fin N) (Fin N) QSqrt2

/-! ### Generators `𝒢_N` and Matrix Semantics (Definitions 4.1 & 4.3) -/

/-- Generators of `𝒢_N` (Proposition 4.2):
`(-1)_[a]`, `X_[a,b]` (`a ≠ b`), and `H_[a,b]` (`a ≠ b`). -/
inductive GenG (N : ℕ) : Type where
  | neg (a : Fin N) : GenG N
  | X (a b : Fin N) (hab : a ≠ b) : GenG N
  | H (a b : Fin N) (hab : a ≠ b) : GenG N
  deriving DecidableEq

/-- Free monoid `𝒢_N*` of words over `𝒢_N` (Definition 4.3). -/
abbrev WordG (N : ℕ) := List (GenG N)

namespace GenG

/-- Exact 1- or 2-level `N × N` matrix of a generator in `𝒢_N` (Definition 4.1). -/
def toMat {N : ℕ} : GenG N → NMat N
  | .neg a => Matrix.of fun i j =>
      if i = j then (if i = a then -1 else 1) else 0
  | .X a b _ => Matrix.of fun i j =>
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1
      else if i ≠ a ∧ i ≠ b ∧ i = j then 1
      else 0
  | .H a b _ => Matrix.of fun i j =>
      if (i = a ∧ j = a) ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) then QSqrt2.invSqrt2
      else if i = b ∧ j = b then -QSqrt2.invSqrt2
      else if i ≠ a ∧ i ≠ b ∧ i = j then 1
      else 0

/-- Matrix semantics `⟦w⟧ = G₁ · G₂ · ... · G_k` for `w ∈ 𝒢_N*` (Definition 4.3). -/
def evalWord {N : ℕ} : WordG N → NMat N
  | [] => 1
  | g :: ws => g.toMat * evalWord ws

@[simp] lemma evalWord_nil (N : ℕ) : evalWord ([] : WordG N) = 1 := rfl
@[simp] lemma evalWord_cons {N : ℕ} (g : GenG N) (w : WordG N) :
    evalWord (g :: w) = g.toMat * evalWord w := rfl

lemma evalWord_append {N : ℕ} (w1 w2 : WordG N) :
    evalWord (w1 ++ w2) = evalWord w1 * evalWord w2 := by
  induction w1 with
  | nil => simp
  | cons g w1 ih => simp [ih, Matrix.mul_assoc]

/-- Word power `w^k` in the free monoid `𝒢_N*`. -/
def wordPow {N : ℕ} (w : WordG N) : ℕ → WordG N
  | 0 => []
  | k + 1 => w ++ wordPow w k

/-- `H`-parity of a single generator (`true` for `H_[a,b]`, `false` for `(-1)_[a]` and `X_[a,b]`). -/
def isH {N : ℕ} : GenG N → Bool
  | .H _ _ _ => true
  | _ => false

/-- `ZX`-parity of a single generator (`true` for `(-1)_[a]` and `X_[a,b]`, `false` for `H_[a,b]`). -/
def isZX {N : ℕ} : GenG N → Bool
  | .H _ _ _ => false
  | _ => true

/-- `H`-parity of a word in `𝒢_N*` (Lemma 4.5). -/
def hParity {N : ℕ} (w : WordG N) : Bool :=
  w.foldl (fun acc g => xor acc g.isH) false

/-- `ZX`-parity of a word in `𝒢_N*` (Lemma 4.5). -/
def zxParity {N : ℕ} (w : WordG N) : Bool :=
  w.foldl (fun acc g => xor acc g.isZX) false

private lemma foldl_xor {α : Type*} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f x)), ih (f x), Bool.xor_assoc]

lemma hParity_append {N : ℕ} (w1 w2 : WordG N) :
    hParity (w1 ++ w2) = xor (hParity w1) (hParity w2) := by
  simp only [hParity, List.foldl_append]
  exact foldl_xor isH w2 _

lemma zxParity_append {N : ℕ} (w1 w2 : WordG N) :
    zxParity (w1 ++ w2) = xor (zxParity w1) (zxParity w2) := by
  simp only [zxParity, List.foldl_append]
  exact foldl_xor isZX w2 _

@[simp] lemma hParity_nil (N : ℕ) : hParity ([] : WordG N) = false := rfl
@[simp] lemma zxParity_nil (N : ℕ) : zxParity ([] : WordG N) = false := rfl

lemma hParity_wordPow_even {N : ℕ} (w : WordG N) (k : ℕ) :
    hParity (wordPow w (2 * k)) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    rw [h]
    simp only [wordPow, hParity_append, ih, Bool.xor_false]
    cases hParity w <;> rfl

lemma zxParity_wordPow_even {N : ℕ} (w : WordG N) (k : ℕ) :
    zxParity (wordPow w (2 * k)) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    rw [h]
    simp only [wordPow, zxParity_append, ih, Bool.xor_false]
    cases zxParity w <;> rfl

/-! ### Figure 6: Complete Equational Theory of [17] for `𝒢_N*` -/

/-- The equational theory of Figure 6 (`w1 ≈ w2` in `𝒢_N*`, from [17]).
Following the note after Theorem 4.4, indices in each relation are pairwise distinct,
with `b < c` in `(e1), (e2)` and increasing indices in each `H, X` of the remaining rules. -/
inductive EqvFig6 {N : ℕ} : WordG N → WordG N → Prop where
  | refl (w : WordG N) : EqvFig6 w w
  | symm {w1 w2} : EqvFig6 w1 w2 → EqvFig6 w2 w1
  | trans {w1 w2 w3} : EqvFig6 w1 w2 → EqvFig6 w2 w3 → EqvFig6 w1 w3
  | cong {u1 u2 v1 v2} : EqvFig6 u1 u2 → EqvFig6 v1 v2 → EqvFig6 (u1 ++ v1) (u2 ++ v2)
  -- (a1): (-1)_[a]^2 ≈ ε
  | a1 (a : Fin N) : EqvFig6 [.neg a, .neg a] []
  -- (a2): X_[a,b]^2 ≈ ε
  | a2 (a b : Fin N) (hab : a ≠ b) : EqvFig6 [.X a b hab, .X a b hab] []
  -- (a3): H_[a,b]^2 ≈ ε
  | a3 (a b : Fin N) (hab : a ≠ b) : EqvFig6 [.H a b hab, .H a b hab] []
  -- (b1): (-1)_[a] (-1)_[b] ≈ (-1)_[b] (-1)_[a]
  | b1 (a b : Fin N) (hab : a ≠ b) : EqvFig6 [.neg a, .neg b] [.neg b, .neg a]
  -- (b2): (-1)_[a] X_[b,c] ≈ X_[b,c] (-1)_[a]
  | b2 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      EqvFig6 [.neg a, .X b c hbc] [.X b c hbc, .neg a]
  -- (b3): X_[a,b] X_[c,d] ≈ X_[c,d] X_[a,b]
  | b3 (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      EqvFig6 [.X a b hab, .X c d hcd] [.X c d hcd, .X a b hab]
  -- (b4): (-1)_[a] H_[b,c] ≈ H_[b,c] (-1)_[a]
  | b4 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      EqvFig6 [.neg a, .H b c hbc] [.H b c hbc, .neg a]
  -- (b5): X_[a,b] H_[c,d] ≈ H_[c,d] X_[a,b]
  | b5 (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      EqvFig6 [.X a b hab, .H c d hcd] [.H c d hcd, .X a b hab]
  -- (b6): H_[a,b] H_[c,d] ≈ H_[c,d] H_[a,b]
  | b6 (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      EqvFig6 [.H a b hab, .H c d hcd] [.H c d hcd, .H a b hab]
  -- (c1): (-1)_[a] X_[a,b] ≈ X_[a,b] (-1)_[b]
  | c1 (a b : Fin N) (hab : a ≠ b) :
      EqvFig6 [.neg a, .X a b hab] [.X a b hab, .neg b]
  -- (c2): X_[b,c] X_[a,b] ≈ X_[a,b] X_[a,c]
  | c2 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      EqvFig6 [.X b c hbc, .X a b hab] [.X a b hab, .X a c hac]
  -- (c3): X_[a,c] X_[b,c] ≈ X_[b,c] X_[a,b]
  | c3 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      EqvFig6 [.X a c hac, .X b c hbc] [.X b c hbc, .X a b hab]
  -- (c4): H_[b,c] X_[a,b] ≈ X_[a,b] H_[a,c]
  | c4 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      EqvFig6 [.H b c hbc, .X a b hab] [.X a b hab, .H a c hac]
  -- (c5): H_[a,c] X_[b,c] ≈ X_[b,c] H_[a,b]
  | c5 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      EqvFig6 [.H a c hac, .X b c hbc] [.X b c hbc, .H a b hab]
  -- (d1): (-1)_[a] (-1)_[b] H_[a,b] ≈ H_[a,b] (-1)_[a] (-1)_[b]
  | d1 (a b : Fin N) (hab : a ≠ b) :
      EqvFig6 [.neg a, .neg b, .H a b hab] [.H a b hab, .neg a, .neg b]
  -- (d2): (-1)_[b] H_[a,b] ≈ H_[a,b] X_[a,b]
  | d2 (a b : Fin N) (hab : a ≠ b) :
      EqvFig6 [.neg b, .H a b hab] [.H a b hab, .X a b hab]
  -- (d3): (H_[c,d] H_[a,c] H_[b,d])^4 ≈ H_[a,b] H_[c,d]
  | d3 (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      EqvFig6 (wordPow [.H c d hcd, .H a c hac, .H b d hbd] 4)
              [.H a b hab, .H c d hcd]
  -- (d4): (H_[a,c] H_[b,d] H_[a,b] H_[a,c] H_[b,d] X_[c,e] X_[d,f])^3
  --     ≈ H_[c,e] H_[d,f] H_[e,f] H_[c,e] H_[d,f] X_[c,e] X_[d,f]
  | d4 (a b c d e f : Fin N)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
      (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
      (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
      (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
      EqvFig6
        (wordPow [.H a c hac, .H b d hbd, .H a b hab, .H a c hac, .H b d hbd, .X c e hce, .X d f hdf] 3)
        [.H c e hce, .H d f hdf, .H e f hef, .H c e hce, .H d f hdf, .X c e hce, .X d f hdf]
  -- (e1): X_[c,b] ≈ X_[b,c]
  | e1 (b c : Fin N) (hbc : b ≠ c) :
      EqvFig6 [.X c b hbc.symm] [.X b c hbc]
  -- (e2): H_[c,b] ≈ X_[b,c] H_[b,c] X_[b,c]
  | e2 (b c : Fin N) (hbc : b ≠ c) :
      EqvFig6 [.H c b hbc.symm] [.X b c hbc, .H b c hbc, .X b c hbc]

/-- **Theorem 4.4 (External Completeness of [17])**:
`CompletenessFig6 N` packages the cited completeness result of Fang–Heunen–Kaarsgaard [17]
for `𝒢_N*` representing `U_N(ℤ[1/√2])`. Keeping it as an explicit hypothesis ensures that every
proof in this repository built on top of [17] is 100% axiom-free in Lean's kernel! -/
def CompletenessFig6 (N : ℕ) : Prop :=
  ∀ w1 w2 : WordG N, evalWord w1 = evalWord w2 ↔ EqvFig6 w1 w2

/-- Every relation of Figure 6 preserves `H`-parity (Key step of Lemma 4.5). -/
theorem EqvFig6.hParity_eq {N : ℕ} {w1 w2 : WordG N} (h : EqvFig6 w1 w2) :
    hParity w1 = hParity w2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => simp [hParity_append, ih1, ih2]
  | a1 _ => rfl
  | a2 _ _ _ => rfl
  | a3 _ _ _ => rfl
  | b1 _ _ _ => rfl
  | b2 _ _ _ _ _ _ => rfl
  | b3 _ _ _ _ _ _ _ _ _ _ => rfl
  | b4 _ _ _ _ _ _ => rfl
  | b5 _ _ _ _ _ _ _ _ _ _ => rfl
  | b6 _ _ _ _ _ _ _ _ _ _ => rfl
  | c1 _ _ _ => rfl
  | c2 _ _ _ _ _ _ => rfl
  | c3 _ _ _ _ _ _ => rfl
  | c4 _ _ _ _ _ _ => rfl
  | c5 _ _ _ _ _ _ => rfl
  | d1 _ _ _ => rfl
  | d2 _ _ _ => rfl
  | d3 _ _ _ _ _ _ _ _ _ _ => rfl
  | d4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | e1 _ _ _ => rfl
  | e2 _ _ _ => rfl

/-- Every relation of Figure 6 preserves `ZX`-parity (Key step of Lemma 4.5). -/
theorem EqvFig6.zxParity_eq {N : ℕ} {w1 w2 : WordG N} (h : EqvFig6 w1 w2) :
    zxParity w1 = zxParity w2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => simp [zxParity_append, ih1, ih2]
  | a1 _ => rfl
  | a2 _ _ _ => rfl
  | a3 _ _ _ => rfl
  | b1 _ _ _ => rfl
  | b2 _ _ _ _ _ _ => rfl
  | b3 _ _ _ _ _ _ _ _ _ _ => rfl
  | b4 _ _ _ _ _ _ => rfl
  | b5 _ _ _ _ _ _ _ _ _ _ => rfl
  | b6 _ _ _ _ _ _ _ _ _ _ => rfl
  | c1 _ _ _ => rfl
  | c2 _ _ _ _ _ _ => rfl
  | c3 _ _ _ _ _ _ => rfl
  | c4 _ _ _ _ _ _ => rfl
  | c5 _ _ _ _ _ _ => rfl
  | d1 _ _ _ => rfl
  | d2 _ _ _ => rfl
  | d3 _ _ _ _ _ _ _ _ _ _ => rfl
  | d4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | e1 _ _ _ => rfl
  | e2 _ _ _ => rfl

/-- **Lemma 4.5 (Parity Invariance)**: Given Theorem 4.4 (`CompletenessFig6 N`), any two
decompositions `w1, w2 ∈ 𝒢_N*` of the same matrix `A ∈ U_N(ℤ[1/√2])` have the exact same
`H`-parity and `ZX`-parity. -/
theorem lemma_4_5_parity_invariance {N : ℕ} (hComp : CompletenessFig6 N)
    {w1 w2 : WordG N} (hsem : evalWord w1 = evalWord w2) :
    hParity w1 = hParity w2 ∧ zxParity w1 = zxParity w2 := by
  have heqv := (hComp w1 w2).mp hsem
  exact ⟨heqv.hParity_eq, heqv.zxParity_eq⟩

end GenG

/-! ### Even-Parity Submonoid Generators `𝒫_N` and `𝒫_N*` (Proposition 4.6, Definition 4.9) -/

/-- Generators of `𝒫_N` (Proposition 4.6): pairs of generators with even `H`- and `ZX`-parities. -/
inductive GenP (N : ℕ) : Type where
  | negNeg (a c : Fin N) : GenP N
  | negX (a c d : Fin N) (hcd : c ≠ d) : GenP N
  | XX (a b c d : Fin N) (hab : a ≠ b) (hcd : c ≠ d) : GenP N
  | HH (a b c d : Fin N) (hab : a ≠ b) (hcd : c ≠ d) : GenP N
  deriving DecidableEq

/-- Free monoid `𝒫_N*` of words over `𝒫_N` (Definition 4.9). -/
abbrev WordP (N : ℕ) := List (GenP N)

namespace GenP

/-- Predicate testing whether a generator of `𝒫_N` is of the `H_[a,b] H_[c,d]` family
(Definition 8.3 requires `Σ_{a,b,c,d}` and `Σ'_{a,b,c,d}` to contain no `HH` generators). -/
def isHH {N : ℕ} : GenP N → Bool
  | .HH _ _ _ _ _ _ => true
  | _ => false

/-- Canonical embedding of a generator of `𝒫_N` as a 2-letter word in `𝒢_N*`. -/
def toWordG {N : ℕ} : GenP N → WordG N
  | .negNeg a c => [.neg a, .neg c]
  | .negX a c d hcd => [.neg a, .X c d hcd]
  | .XX a b c d hab hcd => [.X a b hab, .X c d hcd]
  | .HH a b c d hab hcd => [.H a b hab, .H c d hcd]

/-- Canonical monoid homomorphism `𝒫_N* → 𝒢_N*`. -/
def embed {N : ℕ} (w : WordP N) : WordG N :=
  w.flatMap toWordG

@[simp] lemma embed_nil (N : ℕ) : embed ([] : WordP N) = [] := rfl
@[simp] lemma embed_cons {N : ℕ} (p : GenP N) (w : WordP N) :
    embed (p :: w) = p.toWordG ++ embed w := rfl
@[simp] lemma embed_append {N : ℕ} (w1 w2 : WordP N) :
    embed (w1 ++ w2) = embed w1 ++ embed w2 := List.flatMap_append

/-- Exact matrix semantics `⟦w⟧` of a word `w ∈ 𝒫_N*` (Definition 4.9). -/
def evalWord {N : ℕ} (w : WordP N) : NMat N :=
  GenG.evalWord (embed w)

lemma evalWord_nil (N : ℕ) : evalWord ([] : WordP N) = 1 := rfl
lemma evalWord_append {N : ℕ} (w1 w2 : WordP N) :
    evalWord (w1 ++ w2) = evalWord w1 * evalWord w2 := by
  simp [evalWord, GenG.evalWord_append]

/-- Every word in `𝒫_N*` has EVEN `H`-parity (`false`) and EVEN `ZX`-parity (`false`)
(forward direction of Proposition 4.6). -/
theorem embed_even_parities {N : ℕ} (w : WordP N) :
    GenG.hParity (embed w) = false ∧ GenG.zxParity (embed w) = false := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ws ih =>
    rw [embed_cons, GenG.hParity_append, GenG.zxParity_append, ih.1, ih.2]
    cases p <;> simp [toWordG, GenG.hParity, GenG.zxParity, GenG.isH, GenG.isZX]

/-- Reverse direction of Proposition 4.6 (at the word level):
any word `w ∈ 𝒢_N*` with even `H`-parity and even `ZX`-parity can be rewritten (using Figure 6
commutation rules, or directly into `H`-then-`ZX` blocks) to the embedding of a word in `𝒫_N*`.
Specifically, given a separated word `wH ++ wZX` of even `H`-length and even `ZX`-length,
`pairUp` explicitly groups it into `𝒫_N*` preserving semantics! -/
def pairUpH {N : ℕ} : List { p : Fin N × Fin N // p.1 ≠ p.2 } → WordP N
  | ⟨(a, b), hab⟩ :: ⟨(c, d), hcd⟩ :: rest => .HH a b c d hab hcd :: pairUpH rest
  | _ => []

/-- Group a pair of `ZX`-generators into a single `GenP N` generator with identical semantics
(handling the `(X_[c,d] (-1)_[a])` swap from the proof of Proposition 4.6!). -/
def pairTwoZX {N : ℕ} (g1 g2 : GenG N) : Option (GenP N) :=
  match g1, g2 with
  | .neg a, .neg c => some (.negNeg a c)
  | .neg a, .X c d hcd => some (.negX a c d hcd)
  | .X a b hab, .X c d hcd => some (.XX a b c d hab hcd)
  | .X c d hcd, .neg a =>
    if a = c then some (.negX d c d hcd)
    else if a = d then some (.negX c c d hcd)
    else some (.negX a c d hcd)
  | _, _ => none

/-- Exact justification of the final step in the proof of Proposition 4.6:
`X_[c,d] (-1)_[a]` is `EqvFig6`-equivalent to `(-1)_[a'] X_[c,d]`! -/
theorem eqv_X_neg_to_negX {N : ℕ} (a c d : Fin N) (hcd : c ≠ d) :
    ∃ a' : Fin N, GenG.EqvFig6 [.X c d hcd, .neg a] [.neg a', .X c d hcd] := by
  by_cases hac : a = c
  · subst hac
    refine ⟨d, ?_⟩
    have h1 : GenG.EqvFig6 [.X a d hcd, .neg a] [.X d a hcd.symm, .neg a] :=
      GenG.EqvFig6.cong (GenG.EqvFig6.e1 a d hcd).symm (GenG.EqvFig6.refl [.neg a])
    have h2 : GenG.EqvFig6 [.neg d, .X d a hcd.symm] [.X d a hcd.symm, .neg a] :=
      GenG.EqvFig6.c1 d a hcd.symm
    have h3 : GenG.EqvFig6 [.neg d, .X d a hcd.symm] [.neg d, .X a d hcd] :=
      GenG.EqvFig6.cong (GenG.EqvFig6.refl [.neg d]) (GenG.EqvFig6.e1 a d hcd)
    exact GenG.EqvFig6.trans h1 (GenG.EqvFig6.trans h2.symm h3)
  · by_cases had : a = d
    · subst had
      exact ⟨c, (GenG.EqvFig6.c1 c a hcd).symm⟩
    · exact ⟨a, (GenG.EqvFig6.b2 a c d hac had hcd).symm⟩

end GenP

end RealCliffordCH

end
