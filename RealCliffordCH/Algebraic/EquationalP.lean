module

public import RealCliffordCH.Algebraic.EquationalG
public import RealCliffordCH.Algebraic.ReidemeisterSchreier
public import RealCliffordCH.Algebraic.GrayCode
public import Mathlib.Tactic

@[expose] public section

/-!
# Complete Equational Theory for the Even-Parity Submonoid `𝒫_N*` (Section 4.2, Figure 8, Appendix A.3–A.4)

This module formalizes:
1. **Appendix A.3 (Reidemeister–Schreier Presentation of `𝒫_N*`, `N ≥ 2`) — PROVED with zero `sorry`s**:
   - Equivalence of `GenG.EqvFig6` with `ReidemeisterSchreier.MonCong Fig6Rel`.
   - Exact pushing lemmas (`push_H_neg`, `push_H_X`) and even-ZX pairing (`pair_even_zx`) in `EqvFig6`.
   - Full instantiation of `ReidemeisterSchreier.RSData (GenG N) (GenP N) (Bool × Bool)` using the
     4-coset Schreier transversal `{ ε, (-1)_[0], H_[0,1], (-1)_[0] H_[0,1] }` indexed by
     `(hParity, zxParity) : Bool × Bool`.
   - **Theorem `rs_complete_P`**: Given `CompletenessFig6 N`, the Reidemeister–Schreier presentation
     `RSCong (rsDataP h2)` is sound and complete for `𝒫_N*`:
     `evalWordP w1 = evalWordP w2 ↔ RSCong (rsDataP h2) w1 w2`!
2. **Figure 8 (`EqvFig8`, Equations `(20)–(46)`) and Theorem 4.10**:
   - Exact definitions of all 27 equation schemas of Figure 8 for `N = 2^n` (`n ≥ 3`), parameterized
     by `Fig8Macros` (the permutation words `Σ_{a,b,c,d}`, `Σ'_{a,b,c,d}` of Definition 8.3 /
     Appendix E.1 and the decoding-adapted words `W_1`, `W_2` of Appendix A.4.1).
   - **Soundness of Figure 8 (`EqvFig8.sound`)**: proved completely with **zero `sorry`s** over `ℚ(√2)`.
   - Statement of **Theorem 4.10** (`CompletenessFig8`).
-/

namespace RealCliffordCH

open Matrix

namespace GenG

/-! ### Equivalence of `EqvFig6` with `ReidemeisterSchreier.MonCong` -/

/-- The raw generating relation of Figure 6 (for use with `ReidemeisterSchreier.MonCong`). -/
inductive Fig6Rel {N : ℕ} : WordG N → WordG N → Prop where
  | a1 (a : Fin N) : Fig6Rel [.neg a, .neg a] []
  | a2 (a b : Fin N) (hab : a ≠ b) : Fig6Rel [.X a b hab, .X a b hab] []
  | a3 (a b : Fin N) (hab : a ≠ b) : Fig6Rel [.H a b hab, .H a b hab] []
  | b1 (a b : Fin N) (hab : a ≠ b) : Fig6Rel [.neg a, .neg b] [.neg b, .neg a]
  | b2 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Fig6Rel [.neg a, .X b c hbc] [.X b c hbc, .neg a]
  | b3 (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      Fig6Rel [.X a b hab, .X c d hcd] [.X c d hcd, .X a b hab]
  | b4 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Fig6Rel [.neg a, .H b c hbc] [.H b c hbc, .neg a]
  | b5 (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      Fig6Rel [.X a b hab, .H c d hcd] [.H c d hcd, .X a b hab]
  | b6 (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      Fig6Rel [.H a b hab, .H c d hcd] [.H c d hcd, .H a b hab]
  | c1 (a b : Fin N) (hab : a ≠ b) : Fig6Rel [.neg a, .X a b hab] [.X a b hab, .neg b]
  | c2 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Fig6Rel [.X b c hbc, .X a b hab] [.X a b hab, .X a c hac]
  | c3 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Fig6Rel [.X a c hac, .X b c hbc] [.X b c hbc, .X a b hab]
  | c4 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Fig6Rel [.H b c hbc, .X a b hab] [.X a b hab, .H a c hac]
  | c5 (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Fig6Rel [.H a c hac, .X b c hbc] [.X b c hbc, .H a b hab]
  | d1 (a b : Fin N) (hab : a ≠ b) :
      Fig6Rel [.neg a, .neg b, .H a b hab] [.H a b hab, .neg a, .neg b]
  | d2 (a b : Fin N) (hab : a ≠ b) :
      Fig6Rel [.neg b, .H a b hab] [.H a b hab, .X a b hab]
  | d3 (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      Fig6Rel (wordPow [.H c d hcd, .H a c hac, .H b d hbd] 4) [.H a b hab, .H c d hcd]
  | d4 (a b c d e f : Fin N)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
      (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
      (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
      (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
      Fig6Rel
        (wordPow [.H a c hac, .H b d hbd, .H a b hab, .H a c hac, .H b d hbd, .X c e hce, .X d f hdf] 3)
        [.H c e hce, .H d f hdf, .H e f hef, .H c e hce, .H d f hdf, .X c e hce, .X d f hdf]
  | e1 (b c : Fin N) (hbc : b ≠ c) : Fig6Rel [.X c b hbc.symm] [.X b c hbc]
  | e2 (b c : Fin N) (hbc : b ≠ c) :
      Fig6Rel [.H c b hbc.symm] [.X b c hbc, .H b c hbc, .X b c hbc]

lemma fig6Rel_to_eqvFig6 {N : ℕ} {u v : WordG N} (h : Fig6Rel u v) : EqvFig6 u v := by
  cases h with
  | a1 a => exact .a1 a
  | a2 a b hab => exact .a2 a b hab
  | a3 a b hab => exact .a3 a b hab
  | b1 a b hab => exact .b1 a b hab
  | b2 a b c hab hac hbc => exact .b2 a b c hab hac hbc
  | b3 a b c d hab hac had hbc hbd hcd => exact .b3 a b c d hab hac had hbc hbd hcd
  | b4 a b c hab hac hbc => exact .b4 a b c hab hac hbc
  | b5 a b c d hab hac had hbc hbd hcd => exact .b5 a b c d hab hac had hbc hbd hcd
  | b6 a b c d hab hac had hbc hbd hcd => exact .b6 a b c d hab hac had hbc hbd hcd
  | c1 a b hab => exact .c1 a b hab
  | c2 a b c hab hac hbc => exact .c2 a b c hab hac hbc
  | c3 a b c hab hac hbc => exact .c3 a b c hab hac hbc
  | c4 a b c hab hac hbc => exact .c4 a b c hab hac hbc
  | c5 a b c hab hac hbc => exact .c5 a b c hab hac hbc
  | d1 a b hab => exact .d1 a b hab
  | d2 a b hab => exact .d2 a b hab
  | d3 a b c d hab hac had hbc hbd hcd => exact .d3 a b c d hab hac had hbc hbd hcd
  | d4 a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef =>
    exact .d4 a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  | e1 b c hbc => exact .e1 b c hbc
  | e2 b c hbc => exact .e2 b c hbc

theorem eqvFig6_iff_monCong {N : ℕ} (u v : WordG N) :
    EqvFig6 u v ↔ ReidemeisterSchreier.MonCong (@Fig6Rel N) u v := by
  constructor
  · intro h
    induction h with
    | refl w => exact .refl w
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | cong _ _ ih1 ih2 => exact .cong ih1 ih2
    | a1 a => exact .rel (.a1 a)
    | a2 a b hab => exact .rel (.a2 a b hab)
    | a3 a b hab => exact .rel (.a3 a b hab)
    | b1 a b hab => exact .rel (.b1 a b hab)
    | b2 a b c hab hac hbc => exact .rel (.b2 a b c hab hac hbc)
    | b3 a b c d hab hac had hbc hbd hcd => exact .rel (.b3 a b c d hab hac had hbc hbd hcd)
    | b4 a b c hab hac hbc => exact .rel (.b4 a b c hab hac hbc)
    | b5 a b c d hab hac had hbc hbd hcd => exact .rel (.b5 a b c d hab hac had hbc hbd hcd)
    | b6 a b c d hab hac had hbc hbd hcd => exact .rel (.b6 a b c d hab hac had hbc hbd hcd)
    | c1 a b hab => exact .rel (.c1 a b hab)
    | c2 a b c hab hac hbc => exact .rel (.c2 a b c hab hac hbc)
    | c3 a b c hab hac hbc => exact .rel (.c3 a b c hab hac hbc)
    | c4 a b c hab hac hbc => exact .rel (.c4 a b c hab hac hbc)
    | c5 a b c hab hac hbc => exact .rel (.c5 a b c hab hac hbc)
    | d1 a b hab => exact .rel (.d1 a b hab)
    | d2 a b hab => exact .rel (.d2 a b hab)
    | d3 a b c d hab hac had hbc hbd hcd => exact .rel (.d3 a b c d hab hac had hbc hbd hcd)
    | d4 a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef =>
      exact .rel (.d4 a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef)
    | e1 b c hbc => exact .rel (.e1 b c hbc)
    | e2 b c hbc => exact .rel (.e2 b c hbc)
  · intro h
    induction h with
    | refl w => exact .refl w
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | rel hr => exact fig6Rel_to_eqvFig6 hr
    | cong _ _ ih1 ih2 => exact .cong ih1 ih2

/-! ### Pushing `(-1)` and `X` Left Past `H` in `EqvFig6`, and Pairing Even ZX-Words -/

/-- Helper congruence lemmas for `EqvFig6`. -/
lemma EqvFig6.cong_left {N : ℕ} (p : WordG N) {u v : WordG N} (h : EqvFig6 u v) :
    EqvFig6 (p ++ u) (p ++ v) := .cong (.refl p) h

lemma EqvFig6.cong_right {N : ℕ} {u v : WordG N} (h : EqvFig6 u v) (q : WordG N) :
    EqvFig6 (u ++ q) (v ++ q) := .cong h (.refl q)

lemma EqvFig6.cong_mid {N : ℕ} (p : WordG N) {u v : WordG N} (h : EqvFig6 u v) (q : WordG N) :
    EqvFig6 (p ++ u ++ q) (p ++ v ++ q) := .cong (.cong (.refl p) h) (.refl q)

/-- `H_[a,b] (-1)_[b] ≈ X_[a,b] H_[a,b]` in `EqvFig6`. -/
lemma eqvFig6_H_neg_second {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig6 [.H a b hab, .neg b] [.X a b hab, .H a b hab] := by
  have h1 : EqvFig6 [.H a b hab, .neg b] ([.H a b hab, .neg b] ++ [.H a b hab, .H a b hab]) := by
    simpa using EqvFig6.cong_left [.H a b hab, .neg b] (.symm (.a3 a b hab))
  have h2 : EqvFig6 ([.H a b hab] ++ [.neg b, .H a b hab] ++ [.H a b hab])
                    ([.H a b hab] ++ [.H a b hab, .X a b hab] ++ [.H a b hab]) :=
    .cong_mid [.H a b hab] (.d2 a b hab) [.H a b hab]
  have h3 : EqvFig6 ([.H a b hab, .H a b hab] ++ [.X a b hab, .H a b hab])
                    ([] ++ [.X a b hab, .H a b hab]) :=
    .cong_right (.a3 a b hab) [.X a b hab, .H a b hab]
  exact .trans h1 (.trans (by simpa using h2) (by simpa using h3))

/-- `H_[a,b] (-1)_[a] ≈ (-1)_[a] (-1)_[b] X_[a,b] H_[a,b]` in `EqvFig6`. -/
lemma eqvFig6_H_neg_first {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    EqvFig6 [.H a b hab, .neg a] [.neg a, .neg b, .X a b hab, .H a b hab] := by
  have h1 : EqvFig6 [.H a b hab, .neg a] ([.H a b hab, .neg a] ++ [.neg b, .neg b]) := by
    simpa using EqvFig6.cong_left [.H a b hab, .neg a] (.symm (.a1 b))
  have h2 : EqvFig6 ([.H a b hab, .neg a, .neg b] ++ [.neg b])
                    ([.neg a, .neg b, .H a b hab] ++ [.neg b]) :=
    .cong_right (.symm (.d1 a b hab)) [.neg b]
  have h3 : EqvFig6 ([.neg a, .neg b] ++ [.H a b hab, .neg b])
                    ([.neg a, .neg b] ++ [.X a b hab, .H a b hab]) :=
    .cong_left [.neg a, .neg b] (eqvFig6_H_neg_second a b hab)
  exact .trans h1 (.trans (by simpa using h2) (by simpa using h3))

/-- Explicit odd-ZX prefix produced when pushing `(-1)_[u]` left past `H_[a,b]`. -/
def pushHNegWord {N : ℕ} (a b : Fin N) (hab : a ≠ b) (u : Fin N) : WordG N :=
  if u = b then [.X a b hab]
  else if u = a then [.neg a, .neg b, .X a b hab]
  else [.neg u]

lemma pushHNegWord_isZX {N : ℕ} (a b : Fin N) (hab : a ≠ b) (u : Fin N) :
    ∀ g ∈ pushHNegWord a b hab u, g.isZX = true := by
  unfold pushHNegWord
  split_ifs <;> simp [GenG.isZX]

lemma pushHNegWord_len {N : ℕ} (a b : Fin N) (hab : a ≠ b) (u : Fin N) :
    (pushHNegWord a b hab u).length % 2 = 1 := by
  unfold pushHNegWord
  split_ifs <;> simp

lemma eqvFig6_push_H_neg {N : ℕ} (a b : Fin N) (hab : a ≠ b) (u : Fin N) :
    EqvFig6 [.H a b hab, .neg u] (pushHNegWord a b hab u ++ [.H a b hab]) := by
  unfold pushHNegWord
  split_ifs with hub hua
  · subst hub; exact eqvFig6_H_neg_second a u hab
  · subst hua; exact eqvFig6_H_neg_first u b hab
  · exact .symm (.b4 u a b hua hub hab)

/-- Clean explicit function pushing `X_[c,d]` left past `H_[a,b]`, returning `(z, H')`
where `z` is a single ZX-generator and `H'` is a single `H`-generator. -/
def pushHX {N : ℕ} (a b : Fin N) (hab : a ≠ b) (c d : Fin N) (hcd : c ≠ d) :
    GenG N × GenG N :=
  if hca : c = a then
    if hdb : d = b then (.neg b, .H a b hab)
    else (.X c d hcd, .H d b hdb)
  else if hcb : c = b then
    if hda : d = a then (.neg b, .H a b hab)
    else (.X c d hcd, .H a d (Ne.symm hda))
  else if _hda : d = a then
    (.X c d hcd, .H c b hcb)
  else if _hdb : d = b then
    (.X c d hcd, .H a c (Ne.symm hca))
  else
    (.X c d hcd, .H a b hab)

lemma pushHX_spec {N : ℕ} (a b : Fin N) (hab : a ≠ b) (c d : Fin N) (hcd : c ≠ d) :
    (pushHX a b hab c d hcd).1.isZX = true ∧
    (∃ a' b' hab', (pushHX a b hab c d hcd).2 = .H a' b' hab') ∧
    EqvFig6 [.H a b hab, .X c d hcd] [(pushHX a b hab c d hcd).1, (pushHX a b hab c d hcd).2] := by
  unfold pushHX
  split_ifs with hca hdb hcb hda hda2 hdb2
  · subst hca hdb
    exact ⟨rfl, ⟨c, d, hab, rfl⟩, .symm (.d2 c d hab)⟩
  · subst hca
    refine ⟨rfl, ⟨d, b, hdb, rfl⟩, ?_⟩
    have h1 := EqvFig6.cong_left [.H c b hab] (.symm (.e1 c d hcd))
    have h2 := EqvFig6.c4 d c b hcd.symm hdb hab
    have h3 := EqvFig6.cong_right (.e1 c d hcd) [.H d b hdb]
    exact .trans h1 (.trans h2 h3)
  · subst hcb hda
    refine ⟨rfl, ⟨d, c, hab, rfl⟩, ?_⟩
    have h1 := EqvFig6.cong_left [.H d c hab] (.e1 d c hab)
    exact .trans h1 (.symm (.d2 d c hab))
  · subst hcb
    refine ⟨rfl, ⟨a, d, Ne.symm hda, rfl⟩, ?_⟩
    have h1 := EqvFig6.cong_left [.H a c hab] (.symm (.e1 c d hcd))
    have h2 := EqvFig6.c5 a d c (Ne.symm hda) hab hcd.symm
    have h3 := EqvFig6.cong_right (.e1 c d hcd) [.H a d (Ne.symm hda)]
    exact .trans h1 (.trans h2 h3)
  · subst hda2
    refine ⟨rfl, ⟨c, b, hcb, rfl⟩, ?_⟩
    exact .c4 c d b hcd hcb hab
  · subst hdb2
    refine ⟨rfl, ⟨a, c, Ne.symm hca, rfl⟩, ?_⟩
    exact .c5 a c d (Ne.symm hca) hab hcd
  · refine ⟨rfl, ⟨a, b, hab, rfl⟩, ?_⟩
    exact .symm (.b5 c d a b hcd hca hcb hda2 hdb2 hab)

/-- Pair any two ZX-generators into a single `GenP N` generator, provably equal in `EqvFig6`! -/
def pairZX {N : ℕ} (g1 g2 : GenG N) (h1 : g1.isZX = true) (h2 : g2.isZX = true) : GenP N :=
  match g1, g2, h1, h2 with
  | .neg a, .neg c, _, _ => .negNeg a c
  | .neg a, .X c d hcd, _, _ => .negX a c d hcd
  | .X a b hab, .X c d hcd, _, _ => .XX a b c d hab hcd
  | .X c d hcd, .neg a, _, _ =>
    if a = c then .negX d c d hcd
    else if a = d then .negX c c d hcd
    else .negX a c d hcd

lemma pairZX_eqv {N : ℕ} (g1 g2 : GenG N) (h1 : g1.isZX = true) (h2 : g2.isZX = true) :
    EqvFig6 [g1, g2] (pairZX g1 g2 h1 h2).toWordG := by
  cases g1 with
  | neg a =>
    cases g2 with
    | neg c => exact .refl _
    | X c d hcd => exact .refl _
    | H _ _ _ => simp [GenG.isZX] at h2
  | X c d hcd =>
    cases g2 with
    | neg a =>
      simp only [pairZX]
      split_ifs with hac had
      · subst hac
        have h_1 : EqvFig6 [.X a d hcd, .neg a] [.X d a hcd.symm, .neg a] :=
          .cong_right (.symm (.e1 a d hcd)) [.neg a]
        have h_2 : EqvFig6 [.neg d, .X d a hcd.symm] [.X d a hcd.symm, .neg a] :=
          .c1 d a hcd.symm
        have h_3 : EqvFig6 [.neg d, .X d a hcd.symm] [.neg d, .X a d hcd] :=
          .cong_left [.neg d] (.e1 a d hcd)
        exact .trans h_1 (.trans h_2.symm h_3)
      · subst had
        exact .symm (.c1 c a hcd)
      · exact .symm (.b2 a c d hac had hcd)
    | X e f hef => exact .refl _
    | H _ _ _ => simp [GenG.isZX] at h2
  | H _ _ _ => simp [GenG.isZX] at h1

/-- Pair ANY even-length list of ZX-generators into a word in `𝒫_N*`, provably equal in `EqvFig6`! -/
def pairEvenZX {N : ℕ} : (w : WordG N) → w.length % 2 = 0 → (∀ g ∈ w, g.isZX = true) → WordP N
  | [], _, _ => []
  | [_], hlen, _ => False.elim (by simp at hlen)
  | g1 :: g2 :: ws, hlen, hzx =>
    pairZX g1 g2 (hzx g1 (by simp)) (hzx g2 (by simp)) ::
      pairEvenZX ws (by simp at hlen; omega) (fun g hg => hzx g (by simp [hg]))

lemma pairEvenZX_eqv {N : ℕ} :
    ∀ (w : WordG N) (hlen : w.length % 2 = 0) (hzx : ∀ g ∈ w, g.isZX = true),
    EqvFig6 w (GenP.embed (pairEvenZX w hlen hzx))
  | [], _, _ => .refl []
  | [_], hlen, _ => False.elim (by simp at hlen)
  | g1 :: g2 :: ws, hlen, hzx => by
    simp only [pairEvenZX, GenP.embed_cons]
    have h1 := pairZX_eqv g1 g2 (hzx g1 (by simp)) (hzx g2 (by simp))
    have h2 := pairEvenZX_eqv ws (by simp at hlen; omega) (fun g hg => hzx g (by simp [hg]))
    exact .cong h1 h2

end GenG

/-! ### Instantiating `ReidemeisterSchreier.RSData` for `𝒫_N* ⊂ 𝒢_N*` (`N ≥ 2`) -/

namespace GenP

open GenG ReidemeisterSchreier

/-- Alias for `GenP.evalWord` (`WordP N → NMat N`). -/
abbrev evalWordP {N : ℕ} (w : WordP N) : NMat N := GenP.evalWord w

lemma evalWordP_append {N : ℕ} (w1 w2 : WordP N) :
    evalWordP (w1 ++ w2) = evalWordP w1 * evalWordP w2 :=
  GenP.evalWord_append w1 w2

/-- The 4 cosets of `𝒫_N*` inside `𝒢_N*` indexed by `(hParity, zxParity)`. -/
abbrev CosetP := Bool × Bool

/-- Canonical index `0 : Fin N` when `2 ≤ N`. -/
def f0P {N : ℕ} (h2 : 2 ≤ N) : Fin N := ⟨0, by omega⟩
/-- Canonical index `1 : Fin N` when `2 ≤ N`. -/
def f1P {N : ℕ} (h2 : 2 ≤ N) : Fin N := ⟨1, by omega⟩
lemma h01P {N : ℕ} (h2 : 2 ≤ N) : f0P h2 ≠ f1P h2 := fin_ne_of_val_ne (by omega)

/-- Schreier transversal representatives for the 4 cosets (`N ≥ 2`). -/
def transversalP {N : ℕ} (h2 : 2 ≤ N) : CosetP → WordG N
  | (false, false) => []
  | (false, true)  => [.neg (f0P h2)]
  | (true, false)  => [.H (f0P h2) (f1P h2) (h01P h2)]
  | (true, true)   => [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)]

/-- Coset transition action `(h, z) · g`. -/
def cosetAct {N : ℕ} (t : CosetP) (g : GenG N) : CosetP :=
  (xor t.1 g.isH, xor t.2 g.isZX)

/-- Compute `stepP h2 t a : WordP N` for every coset `t` and generator `a`. -/
def stepP {N : ℕ} (h2 : 2 ≤ N) (t : CosetP) (a : GenG N) : WordP N :=
  match t, a with
  -- From t = (false, false) (rep = [])
  | (false, false), .neg c => [.negNeg c (f0P h2)]
  | (false, false), .X c d hcd => [pairZX (.X c d hcd) (.neg (f0P h2)) rfl rfl]
  | (false, false), .H c d hcd => [.HH c d (f0P h2) (f1P h2) hcd (h01P h2)]
  -- From t = (false, true) (rep = [(-1)_0])
  | (false, true), .neg c => [.negNeg (f0P h2) c]
  | (false, true), .X c d hcd => [.negX (f0P h2) c d hcd]
  | (false, true), .H c d hcd =>
    match (pushHX c d hcd (f0P h2) (f1P h2) (h01P h2)).2 with
    | .H c' d' hcd' =>
      let zs : WordG N := [.neg (f0P h2)] ++ pushHNegWord c d hcd (f0P h2) ++
        pushHNegWord c d hcd (f1P h2) ++ [(pushHX c d hcd (f0P h2) (f1P h2) (h01P h2)).1]
      pairEvenZX zs
        (by
          have hl0 := pushHNegWord_len c d hcd (f0P h2)
          have hl1 := pushHNegWord_len c d hcd (f1P h2)
          simp [zs]; omega)
        (by
          intro g hg
          simp only [zs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with ((rfl | h) | h) | rfl
          · rfl
          · exact pushHNegWord_isZX c d hcd (f0P h2) g h
          · exact pushHNegWord_isZX c d hcd (f1P h2) g h
          · exact (pushHX_spec c d hcd (f0P h2) (f1P h2) (h01P h2)).1)
        ++ [.HH c' d' (f0P h2) (f1P h2) hcd' (h01P h2)]
    | _ => []
  -- From t = (true, false) (rep = [H_{0,1}])
  | (true, false), .neg c =>
    let zs : WordG N := pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ [.neg (f0P h2)]
    pairEvenZX zs
      (by have hl := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) c; simp [zs]; omega)
      (by
        intro g hg
        simp only [zs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with h | rfl
        · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) c g h
        · rfl)
  | (true, false), .X c d hcd =>
    match (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).2 with
    | .H a' b' hab' =>
      match (pushHX a' b' hab' (f0P h2) (f1P h2) (h01P h2)).2 with
      | .H a'' b'' hab'' =>
        let zs : WordG N := [(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1] ++
          pushHNegWord a' b' hab' (f0P h2) ++ pushHNegWord a' b' hab' (f1P h2) ++
          [(pushHX a' b' hab' (f0P h2) (f1P h2) (h01P h2)).1]
        pairEvenZX zs
          (by
            have hl0 := pushHNegWord_len a' b' hab' (f0P h2)
            have hl1 := pushHNegWord_len a' b' hab' (f1P h2)
            simp [zs]; omega)
          (by
            intro g hg
            simp only [zs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with ((rfl | h) | h) | rfl
            · exact (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).1
            · exact pushHNegWord_isZX a' b' hab' (f0P h2) g h
            · exact pushHNegWord_isZX a' b' hab' (f1P h2) g h
            · exact (pushHX_spec a' b' hab' (f0P h2) (f1P h2) (h01P h2)).1)
          ++ [.HH a'' b'' (f0P h2) (f1P h2) hab'' (h01P h2)]
      | _ => []
    | _ => []
  | (true, false), .H c d hcd => [.HH (f0P h2) (f1P h2) c d (h01P h2) hcd]
  -- From t = (true, true) (rep = [(-1)_0, H_{0,1}])
  | (true, true), .neg c =>
    let zs : WordG N := [.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) c
    pairEvenZX zs
      (by have hl := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) c; simp [zs]; omega)
      (by
        intro g hg
        simp only [zs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | h
        · rfl
        · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) c g h)
  | (true, true), .X c d hcd =>
    match (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).2 with
    | .H a' b' hab' =>
      [pairZX (.neg (f0P h2)) (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1 rfl
         (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).1,
       .HH a' b' (f0P h2) (f1P h2) hab' (h01P h2)]
    | _ => []
  | (true, true), .H c d hcd =>
    if _h0d : f0P h2 = d then
      match (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).2 with
      | .H a' b' hab' =>
        [pairZX (.neg (f0P h2)) (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1 rfl
           (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).1,
         .HH a' b' c d hab' hcd]
      | _ => []
    else if _h0c : f0P h2 = c then
      match (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).2 with
      | .H a' b' hab' =>
        let zs : WordG N := [.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++
          pushHNegWord (f0P h2) (f1P h2) (h01P h2) d ++ [(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1]
        pairEvenZX zs
          (by
            have hl0 := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) c
            have hl1 := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) d
            simp [zs]; omega)
          (by
            intro g hg
            simp only [zs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with ((rfl | h) | h) | rfl
            · rfl
            · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) c g h
            · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) d g h
            · exact (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).1)
          ++ [.HH a' b' c d hab' hcd]
      | _ => []
    else
      let zs : WordG N := [.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) (f0P h2)
      pairEvenZX zs
        (by have hl := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) (f0P h2); simp [zs]; omega)
        (by
          intro g hg
          simp only [zs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | h
          · rfl
          · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) (f0P h2) g h)
        ++ [.HH (f0P h2) (f1P h2) c d (h01P h2) hcd]

/-- Helper: `H_[a,b] H_[0,1] (-1)_[0] ≈ pushHNegWord a b f0 ++ pushHNegWord a b f1 ++ [zX, H_{a',b'}, H_{0,1}]`. -/
lemma eqvFig6_H_H01_neg0 {N : ℕ} (h2 : 2 ≤ N) (a b : Fin N) (hab : a ≠ b) :
    EqvFig6 [.H a b hab, .H (f0P h2) (f1P h2) (h01P h2), .neg (f0P h2)]
      (pushHNegWord a b hab (f0P h2) ++ pushHNegWord a b hab (f1P h2) ++
        [(pushHX a b hab (f0P h2) (f1P h2) (h01P h2)).1,
         (pushHX a b hab (f0P h2) (f1P h2) (h01P h2)).2,
         .H (f0P h2) (f1P h2) (h01P h2)]) := by
  have s1 : EqvFig6 [.H a b hab, .H (f0P h2) (f1P h2) (h01P h2), .neg (f0P h2)]
      ([.H a b hab] ++ [.neg (f0P h2), .neg (f1P h2), .X (f0P h2) (f1P h2) (h01P h2),
        .H (f0P h2) (f1P h2) (h01P h2)]) :=
    EqvFig6.cong_left [.H a b hab] (eqvFig6_H_neg_first (f0P h2) (f1P h2) (h01P h2))
  have s2 : EqvFig6 ([.H a b hab, .neg (f0P h2)] ++
      [.neg (f1P h2), .X (f0P h2) (f1P h2) (h01P h2), .H (f0P h2) (f1P h2) (h01P h2)])
      ((pushHNegWord a b hab (f0P h2) ++ [.H a b hab]) ++
      [.neg (f1P h2), .X (f0P h2) (f1P h2) (h01P h2), .H (f0P h2) (f1P h2) (h01P h2)]) :=
    EqvFig6.cong_right (eqvFig6_push_H_neg a b hab (f0P h2)) _
  have s3 : EqvFig6 (pushHNegWord a b hab (f0P h2) ++ [.H a b hab, .neg (f1P h2)] ++
      [.X (f0P h2) (f1P h2) (h01P h2), .H (f0P h2) (f1P h2) (h01P h2)])
      (pushHNegWord a b hab (f0P h2) ++ (pushHNegWord a b hab (f1P h2) ++ [.H a b hab]) ++
      [.X (f0P h2) (f1P h2) (h01P h2), .H (f0P h2) (f1P h2) (h01P h2)]) :=
    EqvFig6.cong_mid _ (eqvFig6_push_H_neg a b hab (f1P h2)) _
  have s4 : EqvFig6 ((pushHNegWord a b hab (f0P h2) ++ pushHNegWord a b hab (f1P h2)) ++
      [.H a b hab, .X (f0P h2) (f1P h2) (h01P h2)] ++ [.H (f0P h2) (f1P h2) (h01P h2)])
      ((pushHNegWord a b hab (f0P h2) ++ pushHNegWord a b hab (f1P h2)) ++
      [(pushHX a b hab (f0P h2) (f1P h2) (h01P h2)).1,
       (pushHX a b hab (f0P h2) (f1P h2) (h01P h2)).2] ++ [.H (f0P h2) (f1P h2) (h01P h2)]) :=
    EqvFig6.cong_mid _ (pushHX_spec a b hab (f0P h2) (f1P h2) (h01P h2)).2.2 _
  exact .trans s1 (.trans (by simpa [List.append_assoc] using s2)
    (.trans (by simpa [List.append_assoc] using s3) (by simpa [List.append_assoc] using s4)))

/-- Core verification of the Reidemeister–Schreier coset transition law for ALL 12 `(t, a)` cases! -/
theorem stepP_law {N : ℕ} (h2 : 2 ≤ N) (t : CosetP) (a : GenG N) :
    EqvFig6 (transversalP h2 t ++ [a])
      (GenP.embed (stepP h2 t a) ++ transversalP h2 (cosetAct t a)) := by
  rcases t with ⟨hpar, zpar⟩
  cases hpar with
  | false =>
    cases zpar with
    | false =>
      cases a with
      | neg c =>
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false,
          Bool.xor_true, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.nil_append, List.append_nil]
        simpa using EqvFig6.cong_left [.neg c] (.symm (.a1 (f0P h2)))
      | X c d hcd =>
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false,
          Bool.xor_true, GenP.embed_cons, GenP.embed_nil, List.nil_append, List.append_nil]
        have h1 : EqvFig6 [.X c d hcd] ([.X c d hcd, .neg (f0P h2)] ++ [.neg (f0P h2)]) := by
          simpa using EqvFig6.cong_left [.X c d hcd] (.symm (.a1 (f0P h2)))
        have h2' := EqvFig6.cong_right (pairZX_eqv (.X c d hcd) (.neg (f0P h2)) rfl rfl) [.neg (f0P h2)]
        exact .trans h1 h2'
      | H c d hcd =>
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false,
          Bool.xor_true, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.nil_append, List.append_nil]
        simpa using EqvFig6.cong_left [.H c d hcd] (.symm (.a3 (f0P h2) (f1P h2) (h01P h2)))
    | true =>
      cases a with
      | neg c =>
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false,
          Bool.xor_true, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil]
        exact .refl _
      | X c d hcd =>
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false,
          Bool.xor_true, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil]
        exact .refl _
      | H c d hcd =>
        obtain ⟨c', d', hcd', hpX⟩ := (pushHX_spec c d hcd (f0P h2) (f1P h2) (h01P h2)).2.1
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false,
          Bool.xor_true, hpX, GenP.embed_append, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil]
        have hIns : EqvFig6 [.neg (f0P h2), .H c d hcd]
            ([.neg (f0P h2)] ++ [.H c d hcd, .H (f0P h2) (f1P h2) (h01P h2), .neg (f0P h2)] ++
              [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)]) := by
          have ha : EqvFig6 [] [.neg (f0P h2), .neg (f0P h2)] := .symm (.a1 (f0P h2))
          have hb : EqvFig6 [.H (f0P h2) (f1P h2) (h01P h2), .H (f0P h2) (f1P h2) (h01P h2)]
              [.H (f0P h2) (f1P h2) (h01P h2), .neg (f0P h2), .neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)] :=
            EqvFig6.cong_mid [.H (f0P h2) (f1P h2) (h01P h2)] ha [.H (f0P h2) (f1P h2) (h01P h2)]
          have hc : EqvFig6 [] [.H (f0P h2) (f1P h2) (h01P h2), .neg (f0P h2), .neg (f0P h2),
              .H (f0P h2) (f1P h2) (h01P h2)] :=
            .trans (.symm (.a3 (f0P h2) (f1P h2) (h01P h2))) hb
          simpa [List.append_assoc] using EqvFig6.cong_left [.neg (f0P h2), .H c d hcd] hc
        have hPush := EqvFig6.cong_mid [.neg (f0P h2)] (eqvFig6_H_H01_neg0 h2 c d hcd)
          [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)]
        rw [hpX] at hPush
        have hPair := EqvFig6.cong_right (pairEvenZX_eqv
          ([.neg (f0P h2)] ++ pushHNegWord c d hcd (f0P h2) ++ pushHNegWord c d hcd (f1P h2) ++
            [(pushHX c d hcd (f0P h2) (f1P h2) (h01P h2)).1])
          (by have hl0 := pushHNegWord_len c d hcd (f0P h2); have hl1 := pushHNegWord_len c d hcd (f1P h2); simp; omega)
          (by intro g hg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with ((rfl | h) | h) | rfl
              · rfl
              · exact pushHNegWord_isZX c d hcd (f0P h2) g h
              · exact pushHNegWord_isZX c d hcd (f1P h2) g h
              · exact (pushHX_spec c d hcd (f0P h2) (f1P h2) (h01P h2)).1))
          ([.H c' d' hcd', .H (f0P h2) (f1P h2) (h01P h2)] ++ [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)])
        exact .trans hIns (.trans (by simpa [List.append_assoc] using hPush)
          (by simpa [List.append_assoc] using hPair))
  | true =>
    cases zpar with
    | false =>
      cases a with
      | neg c =>
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false, Bool.xor_true]
        have s1 : EqvFig6 [.H (f0P h2) (f1P h2) (h01P h2), .neg c]
            (pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ [.H (f0P h2) (f1P h2) (h01P h2)]) :=
          eqvFig6_push_H_neg (f0P h2) (f1P h2) (h01P h2) c
        have s2 : EqvFig6 (pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ [] ++ [.H (f0P h2) (f1P h2) (h01P h2)])
            (pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ [.neg (f0P h2), .neg (f0P h2)] ++ [.H (f0P h2) (f1P h2) (h01P h2)]) :=
          EqvFig6.cong_mid _ (.symm (.a1 (f0P h2))) _
        have s3 := EqvFig6.cong_right (pairEvenZX_eqv (pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ [.neg (f0P h2)])
          (by have hl := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) c; simp; omega)
          (by intro g hg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with h | rfl
              · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) c g h
              · rfl))
          [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)]
        exact .trans s1 (.trans (by simpa [List.append_assoc] using s2)
          (by simpa [List.append_assoc] using s3))
      | X c d hcd =>
        obtain ⟨a', b', hab', hpX⟩ := (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).2.1
        obtain ⟨a'', b'', hab'', hpX2⟩ := (pushHX_spec a' b' hab' (f0P h2) (f1P h2) (h01P h2)).2.1
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false,
          Bool.xor_true, hpX, hpX2, GenP.embed_append, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil]
        have s1 : EqvFig6 [.H (f0P h2) (f1P h2) (h01P h2), .X c d hcd]
            [(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1, .H a' b' hab'] := by
          simpa [hpX] using (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).2.2
        have hIns : EqvFig6 [(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1, .H a' b' hab']
            ([(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1] ++
              [.H a' b' hab', .H (f0P h2) (f1P h2) (h01P h2), .neg (f0P h2)] ++
              [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)]) := by
          have hc : EqvFig6 [] [.H (f0P h2) (f1P h2) (h01P h2), .neg (f0P h2), .neg (f0P h2),
              .H (f0P h2) (f1P h2) (h01P h2)] :=
            .trans (.symm (.a3 (f0P h2) (f1P h2) (h01P h2)))
              (EqvFig6.cong_mid [.H (f0P h2) (f1P h2) (h01P h2)] (.symm (.a1 (f0P h2)))
                [.H (f0P h2) (f1P h2) (h01P h2)])
          simpa [List.append_assoc] using
            EqvFig6.cong_left [(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1, .H a' b' hab'] hc
        have hPush := EqvFig6.cong_mid [(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1]
          (eqvFig6_H_H01_neg0 h2 a' b' hab') [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)]
        rw [hpX2] at hPush
        have hPair := EqvFig6.cong_right (pairEvenZX_eqv
          ([(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1] ++ pushHNegWord a' b' hab' (f0P h2) ++
            pushHNegWord a' b' hab' (f1P h2) ++ [(pushHX a' b' hab' (f0P h2) (f1P h2) (h01P h2)).1])
          (by have hl0 := pushHNegWord_len a' b' hab' (f0P h2); have hl1 := pushHNegWord_len a' b' hab' (f1P h2); simp; omega)
          (by intro g hg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with ((rfl | h) | h) | rfl
              · exact (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).1
              · exact pushHNegWord_isZX a' b' hab' (f0P h2) g h
              · exact pushHNegWord_isZX a' b' hab' (f1P h2) g h
              · exact (pushHX_spec a' b' hab' (f0P h2) (f1P h2) (h01P h2)).1))
          ([.H a'' b'' hab'', .H (f0P h2) (f1P h2) (h01P h2)] ++ [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)])
        exact .trans s1 (.trans hIns (.trans (by simpa [List.append_assoc] using hPush)
          (by simpa [List.append_assoc] using hPair)))
      | H c d hcd =>
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false,
          Bool.xor_true, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil]
        exact .refl _
    | true =>
      cases a with
      | neg c =>
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false, Bool.xor_true]
        have s1 : EqvFig6 ([.neg (f0P h2)] ++ [.H (f0P h2) (f1P h2) (h01P h2), .neg c])
            ([.neg (f0P h2)] ++ (pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ [.H (f0P h2) (f1P h2) (h01P h2)])) :=
          EqvFig6.cong_left [.neg (f0P h2)] (eqvFig6_push_H_neg (f0P h2) (f1P h2) (h01P h2) c)
        have s2 := EqvFig6.cong_right (pairEvenZX_eqv ([.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) c)
          (by have hl := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) c; simp; omega)
          (by intro g hg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | h
              · rfl
              · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) c g h))
          [.H (f0P h2) (f1P h2) (h01P h2)]
        exact .trans (by simpa [List.append_assoc] using s1) (by simpa [List.append_assoc] using s2)
      | X c d hcd =>
        obtain ⟨a', b', hab', hpX⟩ := (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).2.1
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false,
          Bool.xor_true, hpX, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil]
        have s1 : EqvFig6 ([.neg (f0P h2)] ++ [.H (f0P h2) (f1P h2) (h01P h2), .X c d hcd])
            ([.neg (f0P h2)] ++ [(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1, .H a' b' hab']) := by
          simpa [hpX] using EqvFig6.cong_left [.neg (f0P h2)]
            (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).2.2
        have s2 := EqvFig6.cong_right
          (pairZX_eqv (.neg (f0P h2)) (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1 rfl
            (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).1)
          [.H a' b' hab']
        have s3 := EqvFig6.cong_left
          ((pairZX (.neg (f0P h2)) (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1 rfl
            (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).1).toWordG ++ [.H a' b' hab'])
          (.symm (.a3 (f0P h2) (f1P h2) (h01P h2)))
        exact .trans (by simpa using s1) (.trans (by simpa using s2)
          (by simpa [GenP.toWordG, List.append_assoc] using s3))
      | H c d hcd =>
        simp only [transversalP, stepP, cosetAct, GenG.isH, GenG.isZX, Bool.xor_false, Bool.xor_true]
        have hIns : EqvFig6 [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2), .H c d hcd]
            ([.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)] ++ [.H c d hcd, .neg (f0P h2)] ++ [.neg (f0P h2)]) := by
          simpa [List.append_assoc] using
            EqvFig6.cong_left [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2), .H c d hcd] (.symm (.a1 (f0P h2)))
        split_ifs with h0d h0c
        · obtain ⟨a', b', hab', hpX⟩ := (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).2.1
          simp only [hpX, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil]
          have s1 : EqvFig6 [.H c d hcd, .neg (f0P h2)] [.X c d hcd, .H c d hcd] := by
            rw [h0d]; exact eqvFig6_H_neg_second c d hcd
          have s2 : EqvFig6 [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2), .X c d hcd, .H c d hcd, .neg (f0P h2)]
              ([.neg (f0P h2), (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1, .H a' b' hab', .H c d hcd, .neg (f0P h2)]) := by
            simpa [hpX, List.append_assoc] using
              EqvFig6.cong_mid [.neg (f0P h2)] (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).2.2 [.H c d hcd, .neg (f0P h2)]
          have s3 := EqvFig6.cong_right
            (pairZX_eqv (.neg (f0P h2)) (pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1 rfl
              (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).1)
            [.H a' b' hab', .H c d hcd, .neg (f0P h2)]
          exact .trans hIns (.trans (by simpa [List.append_assoc] using EqvFig6.cong_mid [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)] s1 [.neg (f0P h2)])
            (.trans s2 (by simpa [GenP.toWordG, List.append_assoc] using s3)))
        · obtain ⟨a', b', hab', hpX⟩ := (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).2.1
          simp only [hpX, GenP.embed_append, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil]
          have s1 : EqvFig6 [.H c d hcd, .neg (f0P h2)] [.neg c, .neg d, .X c d hcd, .H c d hcd] := by
            rw [h0c]; exact eqvFig6_H_neg_first c d hcd
          have s2 : EqvFig6 ([.neg (f0P h2)] ++ [.H (f0P h2) (f1P h2) (h01P h2), .neg c] ++ [.neg d, .X c d hcd, .H c d hcd, .neg (f0P h2)])
              ([.neg (f0P h2)] ++ (pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ [.H (f0P h2) (f1P h2) (h01P h2)]) ++ [.neg d, .X c d hcd, .H c d hcd, .neg (f0P h2)]) :=
            EqvFig6.cong_mid _ (eqvFig6_push_H_neg (f0P h2) (f1P h2) (h01P h2) c) _
          have s3 : EqvFig6 (([.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) c) ++ [.H (f0P h2) (f1P h2) (h01P h2), .neg d] ++ [.X c d hcd, .H c d hcd, .neg (f0P h2)])
              (([.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) c) ++ (pushHNegWord (f0P h2) (f1P h2) (h01P h2) d ++ [.H (f0P h2) (f1P h2) (h01P h2)]) ++ [.X c d hcd, .H c d hcd, .neg (f0P h2)]) :=
            EqvFig6.cong_mid _ (eqvFig6_push_H_neg (f0P h2) (f1P h2) (h01P h2) d) _
          have s4_raw := EqvFig6.cong_mid
            ([.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) d)
            (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).2.2 [.H c d hcd, .neg (f0P h2)]
          rw [hpX] at s4_raw
          have s4 : EqvFig6 (([.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) d) ++ [.H (f0P h2) (f1P h2) (h01P h2), .X c d hcd] ++ [.H c d hcd, .neg (f0P h2)])
              (([.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) d) ++ [(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1, .H a' b' hab'] ++ [.H c d hcd, .neg (f0P h2)]) := by
            simpa [List.append_assoc] using s4_raw
          have s5 := EqvFig6.cong_right (pairEvenZX_eqv
            ([.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) c ++
              pushHNegWord (f0P h2) (f1P h2) (h01P h2) d ++ [(pushHX (f0P h2) (f1P h2) (h01P h2) c d hcd).1])
            (by have hl0 := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) c; have hl1 := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) d; simp; omega)
            (by intro g hg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with ((rfl | h) | h) | rfl
                · rfl
                · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) c g h
                · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) d g h
                · exact (pushHX_spec (f0P h2) (f1P h2) (h01P h2) c d hcd).1))
            ([.H a' b' hab', .H c d hcd] ++ [.neg (f0P h2)])
          exact .trans hIns (.trans (by simpa [List.append_assoc] using EqvFig6.cong_mid [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)] s1 [.neg (f0P h2)])
            (.trans (by simpa [List.append_assoc] using s2)
              (.trans (by simpa [List.append_assoc] using s3)
                (.trans (by simpa [List.append_assoc] using s4)
                  (by simpa [List.append_assoc] using s5)))))
        · simp only [GenP.embed_append, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil]
          have s1 : EqvFig6 [.H c d hcd, .neg (f0P h2)] [.neg (f0P h2), .H c d hcd] :=
            .symm (.b4 (f0P h2) c d h0c h0d hcd)
          have s2 := EqvFig6.cong_mid [.neg (f0P h2)] (eqvFig6_push_H_neg (f0P h2) (f1P h2) (h01P h2) (f0P h2)) [.H c d hcd, .neg (f0P h2)]
          have s3 := EqvFig6.cong_right (pairEvenZX_eqv ([.neg (f0P h2)] ++ pushHNegWord (f0P h2) (f1P h2) (h01P h2) (f0P h2))
            (by have hl := pushHNegWord_len (f0P h2) (f1P h2) (h01P h2) (f0P h2); simp; omega)
            (by intro g hg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | h
                · rfl
                · exact pushHNegWord_isZX (f0P h2) (f1P h2) (h01P h2) (f0P h2) g h))
            ([.H (f0P h2) (f1P h2) (h01P h2), .H c d hcd] ++ [.neg (f0P h2)])
          exact .trans hIns (.trans (by simpa [List.append_assoc] using EqvFig6.cong_mid [.neg (f0P h2), .H (f0P h2) (f1P h2) (h01P h2)] s1 [.neg (f0P h2)])
            (.trans (by simpa [List.append_assoc] using s2) (by simpa [List.append_assoc] using s3)))

/-- Complete, zero-`sorry` instantiation of `ReidemeisterSchreier.RSData` for `𝒫_N* ⊂ 𝒢_N*` (`N ≥ 2`)
(Appendix A.3.1)! -/
def rsDataP {N : ℕ} (h2 : 2 ≤ N) : RSData (GenG N) (GenP N) CosetP where
  R := @Fig6Rel N
  embedGen := GenP.toWordG
  t0 := (false, false)
  toWord := transversalP h2
  toWord_t0 := rfl
  act := cosetAct
  act_rel := by
    intro t u v hr
    have heqv : EqvFig6 u v := fig6Rel_to_eqvFig6 hr
    have hh := heqv.hParity_eq
    have hz := heqv.zxParity_eq
    have hfold_xor : ∀ (f : GenG N → Bool) (w : WordG N) (b : Bool),
        List.foldl (fun acc g => xor acc (f g)) b w = xor b (List.foldl (fun acc g => xor acc (f g)) false w) := by
      intro f w
      induction w with
      | nil => intro b; simp
      | cons g ws ih =>
        intro b
        simp only [List.foldl, Bool.false_xor]
        rw [ih (xor b (f g)), ih (f g), Bool.xor_assoc]
    have hact_eq : ∀ w : WordG N, ∀ s : CosetP,
        List.foldl cosetAct s w = (xor s.1 (hParity w), xor s.2 (zxParity w)) := by
      intro w
      induction w with
      | nil => intro s; simp [hParity, zxParity]
      | cons g ws ih =>
        intro s
        simp only [List.foldl, ih, cosetAct, hParity, zxParity, Bool.false_xor]
        rw [hfold_xor GenG.isH ws g.isH, hfold_xor GenG.isZX ws g.isZX, Bool.xor_assoc, Bool.xor_assoc]
    show List.foldl cosetAct t u = List.foldl cosetAct t v
    rw [hact_eq u t, hact_eq v t, hh, hz]
  act_embedGen := by
    intro b
    cases b <;> rfl
  step := stepP h2
  step_sound := by
    intro t a
    exact (eqvFig6_iff_monCong _ _).mp (stepP_law h2 t a)

/-- **Appendix A.3 Complete Presentation of `𝒫_N*` (PROVED with zero `sorry`s)**:
Given Theorem 4.4 (`CompletenessFig6 N`) and `N ≥ 2`, the Reidemeister–Schreier congruence
`RSCong (rsDataP h2)` is sound and complete for `𝒫_N*`! -/
theorem rs_complete_P {N : ℕ} (h2 : 2 ≤ N) (hComp : CompletenessFig6 N)
    (w1 w2 : WordP N) :
    evalWordP w1 = evalWordP w2 ↔ (rsDataP h2).RSCong w1 w2 := by
  have h1 : evalWordP w1 = evalWordP w2 ↔ EqvFig6 (GenP.embed w1) (GenP.embed w2) := by
    simpa [evalWordP, GenP.evalWord] using hComp (GenP.embed w1) (GenP.embed w2)
  have h2' : EqvFig6 (GenP.embed w1) (GenP.embed w2) ↔
      MonCong (rsDataP h2).R ((rsDataP h2).embed w1) ((rsDataP h2).embed w2) := by
    have hem : ∀ w : WordP N, (rsDataP h2).embed w = GenP.embed w := fun _ => rfl
    rw [hem w1, hem w2]
    exact eqvFig6_iff_monCong _ _
  have hCancel : ∀ (t : CosetP) (x y : WordG N),
      MonCong (rsDataP h2).R (x ++ (rsDataP h2).toWord t) (y ++ (rsDataP h2).toWord t) →
      MonCong (rsDataP h2).R x y := by
    intro t x y hxy
    have hxy' : EqvFig6 (x ++ transversalP h2 t) (y ++ transversalP h2 t) :=
      (eqvFig6_iff_monCong _ _).mpr hxy
    apply (eqvFig6_iff_monCong _ _).mp
    rcases t with ⟨hp, zp⟩
    cases hp <;> cases zp
    · simpa [transversalP] using hxy'
    · have hinv : EqvFig6 (transversalP h2 (false, true) ++ [.neg (f0P h2)]) [] := .a1 (f0P h2)
      exact .trans (by simpa [List.append_assoc] using EqvFig6.cong_left x hinv.symm)
        (.trans (by simpa [List.append_assoc] using EqvFig6.cong_right hxy' [.neg (f0P h2)])
          (by simpa [List.append_assoc] using EqvFig6.cong_left y hinv))
    · have hinv : EqvFig6 (transversalP h2 (true, false) ++ [.H (f0P h2) (f1P h2) (h01P h2)]) [] :=
        .a3 (f0P h2) (f1P h2) (h01P h2)
      exact .trans (by simpa [List.append_assoc] using EqvFig6.cong_left x hinv.symm)
        (.trans (by simpa [List.append_assoc] using EqvFig6.cong_right hxy' [.H (f0P h2) (f1P h2) (h01P h2)])
          (by simpa [List.append_assoc] using EqvFig6.cong_left y hinv))
    · have hinv : EqvFig6 (transversalP h2 (true, true) ++ [.H (f0P h2) (f1P h2) (h01P h2), .neg (f0P h2)]) [] :=
        .trans (by simpa [transversalP, List.append_assoc] using
            EqvFig6.cong_mid [.neg (f0P h2)] (.a3 (f0P h2) (f1P h2) (h01P h2)) [.neg (f0P h2)])
          (.a1 (f0P h2))
      exact .trans (by simpa [List.append_assoc] using EqvFig6.cong_left x hinv.symm)
        (.trans (by simpa [List.append_assoc] using EqvFig6.cong_right hxy' [.H (f0P h2) (f1P h2) (h01P h2), .neg (f0P h2)])
          (by simpa [List.append_assoc] using EqvFig6.cong_left y hinv))
  exact h1.trans (h2'.trans ((rsDataP h2).sound_and_complete hCancel w1 w2))

/-! ### Figure 8 Equational Theory (`EqvFig8`, Equations (20)–(46)) and Theorem 4.10 -/

/-- Lift a `GenP k` generator into `GenP N` when `k ≤ N`. -/
def liftGenP {k N : ℕ} (hk : k ≤ N) : GenP k → GenP N
  | .negNeg a c => .negNeg (Fin.castLE hk a) (Fin.castLE hk c)
  | .negX a c d hcd => .negX (Fin.castLE hk a) (Fin.castLE hk c) (Fin.castLE hk d)
      (fun heq => hcd (Fin.castLE_injective hk heq))
  | .XX a b c d hab hcd => .XX (Fin.castLE hk a) (Fin.castLE hk b) (Fin.castLE hk c) (Fin.castLE hk d)
      (fun heq => hab (Fin.castLE_injective hk heq)) (fun heq => hcd (Fin.castLE_injective hk heq))
  | .HH a b c d hab hcd => .HH (Fin.castLE hk a) (Fin.castLE hk b) (Fin.castLE hk c) (Fin.castLE hk d)
      (fun heq => hab (Fin.castLE_injective hk heq)) (fun heq => hcd (Fin.castLE_injective hk heq))

lemma embed_liftGenP {k N : ℕ} (hk : k ≤ N) (w : WordP k) :
    GenP.embed (w.map (liftGenP hk)) = (GenP.embed w).map (liftGen hk) := by
  induction w with
  | nil => rfl
  | cons g ws ih =>
    cases g <;> simp [liftGenP, liftGen, GenP.embed_cons, GenP.toWordG, ih]

lemma evalWordP_block_eq {k N : ℕ} (hk : k ≤ N) (w1 w2 : WordP k)
    (h : evalWordP w1 = evalWordP w2) :
    evalWordP (w1.map (liftGenP hk)) = evalWordP (w2.map (liftGenP hk)) := by
  simp only [evalWordP, GenP.evalWord, embed_liftGenP]
  exact evalWord_block_eq hk _ _ h

abbrev eight_le_two_pow {n : ℕ} (hn : 3 ≤ n) : 8 ≤ 2 ^ n :=
  RealCliffordCH.eight_le_two_pow hn

/-- The standard generator `(H_[0,1] H_[3,2])` lifted into `𝒫_{2^n}` for `n ≥ 3`. -/
def genH0132 {n : ℕ} (hn : 3 ≤ n) : GenP (2 ^ n) :=
  liftGenP (eight_le_two_pow hn) (.HH (0 : Fin 8) 1 3 2 (by decide) (by decide))

/-- Helper: `((-1)_[u] X_[a,b])` from natural indices with bounds. -/
def mkNegX {N : ℕ} (u a b : ℕ) (hu : u < N) (ha : a < N) (hb : b < N) (hab : a ≠ b) : GenP N :=
  .negX ⟨u, hu⟩ ⟨a, ha⟩ ⟨b, hb⟩ (fin_ne_of_val_ne hab)

/-- Helper: `((-1)_[u] (-1)_[v])` from natural indices with bounds. -/
def mkNegNeg {N : ℕ} (u v : ℕ) (hu : u < N) (hv : v < N) : GenP N :=
  .negNeg ⟨u, hu⟩ ⟨v, hv⟩

/-- Concrete dimension-8 words for Equations (39)–(46). -/
def eq39Lhs8 : WordP 8 := [.negNeg 0 1, .HH 0 1 3 2 (by decide) (by decide)]
def eq39Rhs8 : WordP 8 := [.HH 0 1 3 2 (by decide) (by decide), .negNeg 0 1]
def eq40Lhs8 : WordP 8 := [.negNeg 3 4, .HH 0 1 3 2 (by decide) (by decide)]
def eq40Rhs8 : WordP 8 := [.HH 0 1 3 2 (by decide) (by decide), .negNeg 3 4, .negX 2 2 3 (by decide)]
def eq41Lhs8 : WordP 8 := [.HH 0 1 3 2 (by decide) (by decide), .HH 0 1 3 2 (by decide) (by decide)]
def eq43Lhs8 : WordP 8 := [.HH 0 1 3 2 (by decide) (by decide), .HH 3 2 4 5 (by decide) (by decide)]
def eq43Rhs8 : WordP 8 := [.XX 0 3 1 2 (by decide) (by decide), .HH 3 2 4 5 (by decide) (by decide),
                           .XX 0 3 1 2 (by decide) (by decide)]
def eq44Lhs8 : WordP 8 := [.XX 0 3 1 2 (by decide) (by decide), .HH 0 1 3 2 (by decide) (by decide)]
def eq44Rhs8 : WordP 8 := [.HH 0 1 3 2 (by decide) (by decide), .XX 0 3 1 2 (by decide) (by decide)]
def eq45Lhs8 : WordP 8 :=
  [.HH 0 1 7 6 (by decide) (by decide), .HH 0 3 1 2 (by decide) (by decide),
   .HH 0 1 7 6 (by decide) (by decide), .negNeg 0 1, .HH 0 3 1 2 (by decide) (by decide)]
def eq45Rhs8 : WordP 8 :=
  [.HH 0 3 1 2 (by decide) (by decide), .negNeg 0 1,
   .HH 0 1 7 6 (by decide) (by decide), .HH 0 3 1 2 (by decide) (by decide),
   .HH 0 1 7 6 (by decide) (by decide)]
def eq46Lhs8 : WordP 8 :=
  [.HH 0 1 7 6 (by decide) (by decide), .HH 0 3 1 2 (by decide) (by decide),
   .HH 3 4 2 5 (by decide) (by decide), .HH 3 2 4 5 (by decide) (by decide),
   .HH 7 6 4 5 (by decide) (by decide), .negNeg 2 3,
   .HH 3 4 2 5 (by decide) (by decide), .HH 0 3 1 2 (by decide) (by decide)]
def eq46Rhs8 : WordP 8 :=
  [.HH 0 3 1 2 (by decide) (by decide), .HH 3 4 2 5 (by decide) (by decide),
   .negNeg 2 3, .HH 7 6 4 5 (by decide) (by decide),
   .HH 3 2 4 5 (by decide) (by decide), .HH 3 4 2 5 (by decide) (by decide),
   .HH 0 3 1 2 (by decide) (by decide), .HH 0 1 7 6 (by decide) (by decide)]

/-- The macro words `Σ_{a,b,c,d}`, `Σ'_{a,b,c,d}` (Definition 8.3 & Appendix E.1) and
`W_1`, `W_2` (Equations (36)–(37) & Appendix A.4.1), together with their exact structural and
semantic invariants:
- `sigma_no_HH` / `sigma'_no_HH`: neither `Σ_{a,b,c,d}` nor `Σ'_{a,b,c,d}` contains any `(H H)`
  generator (required by Definition 8.3, p. 12, for `DnNoHH` to be semantically faithful!),
- `W1_sound` / `W2_sound`: scoped strictly to Gray-box 1 / Gray-box 2 tuples matching Figure 8
  caption (p. 9) and Appendix A.4.1. -/
structure Fig8Macros (n : ℕ) (hn : 3 ≤ n) where
  sigma : (a b c d : Fin (2 ^ n)) → WordP (2 ^ n)
  sigma' : (a b c d : Fin (2 ^ n)) → WordP (2 ^ n)
  sigma_no_HH : ∀ a b c d : Fin (2 ^ n), ∀ g ∈ sigma a b c d, g.isHH = false
  sigma'_no_HH : ∀ a b c d : Fin (2 ^ n), ∀ g ∈ sigma' a b c d, g.isHH = false
  sigma_sound : ∀ a b c d : Fin (2 ^ n),
    ∀ (hab : a ≠ b) (_hac : a ≠ c) (_had : a ≠ d) (_hbc : b ≠ c) (_hbd : b ≠ d) (hcd : c ≠ d),
    evalWordP (sigma a b c d ++ [genH0132 hn] ++ sigma' a b c d) =
    evalWordP [.HH a b c d hab hcd]
  W1 : (a b c d : Fin (2 ^ n)) → WordP (2 ^ n)
  W2 : (a b c d : Fin (2 ^ n)) → WordP (2 ^ n)
  W1_sound : ∀ a b c d : Fin (2 ^ n), ∀ (hab : a ≠ b) (hcd : c ≠ d),
    (findGrayBox1 n a b c d).isSome = true →
    evalWordP (W1 a b c d) = evalWordP [.HH a b c d hab hcd]
  W2_sound : ∀ a b c d : Fin (2 ^ n), ∀ (hab : a ≠ b) (hcd : c ≠ d),
    (findGrayBox2 n a b c d).isSome = true →
    evalWordP (W2 a b c d) = evalWordP [.HH a b c d hab hcd]

/-- **Figure 8 Equational Theory (`EqvFig8`)** on `𝒫_{2^n}^*` for `n ≥ 3` (`N = 2^n ≥ 8`):
all 27 equation schemas `(20)–(46)` from Figure 8 (page 9), with ALL Figure 8 caption side
conditions enforced on `(35)`, `(36)`, `(37)`, and `(42)`. -/
inductive EqvFig8 {n : ℕ} (hn : 3 ≤ n) (M : Fig8Macros n hn) :
    WordP (2 ^ n) → WordP (2 ^ n) → Prop where
  | refl (w : WordP (2 ^ n)) : EqvFig8 hn M w w
  | symm {u v} : EqvFig8 hn M u v → EqvFig8 hn M v u
  | trans {u v w} : EqvFig8 hn M u v → EqvFig8 hn M v w → EqvFig8 hn M u w
  | cong {u1 u2 v1 v2} :
      EqvFig8 hn M u1 u2 → EqvFig8 hn M v1 v2 → EqvFig8 hn M (u1 ++ v1) (u2 ++ v2)
  | eq20 (a : Fin (2 ^ n)) : EqvFig8 hn M [.negNeg a a] []
  | eq21 (a b : Fin (2 ^ n)) : EqvFig8 hn M [.negNeg a b] [.negNeg b a]
  | eq22 (a b c : Fin (2 ^ n)) : EqvFig8 hn M [.negNeg a b, .negNeg b c] [.negNeg a c]
  | eq23 (a : ℕ) (ha : a + 1 < 2 ^ n) :
      EqvFig8 hn M
        [mkNegNeg a (a + 1) (by omega) ha]
        [mkNegX a a (a + 1) (by omega) (by omega) ha (by omega),
         mkNegX a a (a + 1) (by omega) (by omega) ha (by omega)]
  | eq24 (a : ℕ) (ha : a + 2 < 2 ^ n) :
      EqvFig8 hn M
        [mkNegX a a (a + 1) (by omega) (by omega) (by omega) (by omega),
         mkNegX (a + 1) (a + 1) (a + 2) (by omega) (by omega) ha (by omega),
         mkNegX a a (a + 1) (by omega) (by omega) (by omega) (by omega)]
        [mkNegX (a + 1) (a + 1) (a + 2) (by omega) (by omega) ha (by omega),
         mkNegX a a (a + 1) (by omega) (by omega) (by omega) (by omega),
         mkNegX (a + 1) (a + 1) (a + 2) (by omega) (by omega) ha (by omega)]
  | eq25 (a c : ℕ) (hc : c < 2 ^ n) (hlt : a + 1 < c) (hodd : (c - a) % 2 = 1) :
      EqvFig8 hn M
        [mkNegX a a c (by omega) (by omega) hc (by omega)]
        [mkNegX (a + 1) a (a + 1) (by omega) (by omega) (by omega) (by omega),
         mkNegX (a + 1) (a + 1) c (by omega) (by omega) hc (by omega),
         mkNegX a a (a + 1) (by omega) (by omega) (by omega) (by omega)]
  | eq26 (a c : ℕ) (hc : c < 2 ^ n) (hlt : a + 1 < c) (hodd : (c - a) % 2 = 1) :
      EqvFig8 hn M
        [mkNegX c a c hc (by omega) hc (by omega)]
        [mkNegX (a + 1) a (a + 1) (by omega) (by omega) (by omega) (by omega),
         mkNegX c (a + 1) c hc (by omega) hc (by omega),
         mkNegX a a (a + 1) (by omega) (by omega) (by omega) (by omega)]
  | eq27 (a c : ℕ) (hc : c < 2 ^ n) (hlt : a + 1 < c) (heven : (c - a) % 2 = 0) :
      EqvFig8 hn M
        [mkNegX a a c (by omega) (by omega) hc (by omega)]
        [mkNegX (c - 1) (c - 1) c (by omega) (by omega) hc (by omega),
         mkNegX a a (c - 1) (by omega) (by omega) (by omega) (by omega),
         mkNegX c (c - 1) c hc (by omega) hc (by omega)]
  | eq28 (a c : ℕ) (hc : c < 2 ^ n) (hlt : a + 1 < c) (heven : (c - a) % 2 = 0) :
      EqvFig8 hn M
        [mkNegX c a c hc (by omega) hc (by omega)]
        [mkNegX (c - 1) (c - 1) c (by omega) (by omega) hc (by omega),
         mkNegX (c - 1) a (c - 1) (by omega) (by omega) (by omega) (by omega),
         mkNegX c (c - 1) c hc (by omega) hc (by omega)]
  | eq29 (a : ℕ) (ha : a + 1 < 2 ^ n) :
      EqvFig8 hn M
        [mkNegX a a (a + 1) (by omega) (by omega) ha (by omega),
         mkNegX (a + 1) a (a + 1) ha (by omega) ha (by omega)] []
  | eq30 (a b c : Fin (2 ^ n)) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
      EqvFig8 hn M [.negX c a b hab] [.negNeg c a, .negX a a b hab]
  | eq31 (a : ℕ) (ha : a + 1 < 2 ^ n) (c : Fin (2 ^ n))
      (hca : c.val ≠ a) (hca1 : c.val ≠ a + 1) :
      EqvFig8 hn M
        [.negNeg ⟨a + 1, ha⟩ c, mkNegX a a (a + 1) (by omega) (by omega) ha (by omega)]
        [mkNegX a a (a + 1) (by omega) (by omega) ha (by omega), .negNeg ⟨a, by omega⟩ c]
  | eq32 (a b : ℕ) (hb : b + 1 < 2 ^ n) (hlt : a + 1 < b) :
      EqvFig8 hn M
        [mkNegX a a (a + 1) (by omega) (by omega) (by omega) (by omega),
         mkNegX b b (b + 1) (by omega) (by omega) hb (by omega)]
        [mkNegX b b (b + 1) (by omega) (by omega) hb (by omega),
         mkNegX a a (a + 1) (by omega) (by omega) (by omega) (by omega)]
  | eq33 (a b : Fin (2 ^ n)) (hab : a ≠ b) :
      EqvFig8 hn M [.negX b a b hab] [.negX b b a hab.symm]
  | eq34 (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
      EqvFig8 hn M [.XX a b c d hab hcd] [.negX a a b hab, .negX b c d hcd]
  -- (35): distinct a, b, c, d NOT in Gray-box 1 or Gray-box 2 (Figure 8 caption, p. 9)
  | eq35 (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (hgb1 : findGrayBox1 n a b c d = none) (hgb2 : findGrayBox2 n a b c d = none) :
      EqvFig8 hn M [.HH a b c d hab hcd]
        (M.sigma a b c d ++ [genH0132 hn] ++ M.sigma' a b c d)
  -- (36): Gray-box 1 tuples only (Figure 8 caption, p. 9)
  | eq36 (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d)
      (hgb1 : (findGrayBox1 n a b c d).isSome = true) :
      EqvFig8 hn M [.HH a b c d hab hcd] (M.W1 a b c d)
  -- (37): Gray-box 2 tuples only (Figure 8 caption, p. 9)
  | eq37 (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d)
      (hgb2 : (findGrayBox2 n a b c d).isSome = true) :
      EqvFig8 hn M [.HH a b c d hab hcd] (M.W2 a b c d)
  | eq38 (a : ℕ) (ha4 : 4 ≤ a) (ha : a + 1 < 2 ^ n) :
      EqvFig8 hn M
        [mkNegX a a (a + 1) (by omega) (by omega) ha (by omega), genH0132 hn]
        [genH0132 hn, mkNegX a a (a + 1) (by omega) (by omega) ha (by omega)]
  | eq39 : EqvFig8 hn M (eq39Lhs8.map (liftGenP (eight_le_two_pow hn)))
                        (eq39Rhs8.map (liftGenP (eight_le_two_pow hn)))
  | eq40 : EqvFig8 hn M (eq40Lhs8.map (liftGenP (eight_le_two_pow hn)))
                        (eq40Rhs8.map (liftGenP (eight_le_two_pow hn)))
  | eq41 : EqvFig8 hn M (eq41Lhs8.map (liftGenP (eight_le_two_pow hn))) []
  -- (42): |{a,b,c,d}| ≤ 3 and (e, f) are the two smallest elements outside {a,b,c,d} (Figure 8 caption, p. 9)
  | eq42 (a b c d e f : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
      (hndist : ¬ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d))
      (hef_eq : (e, f) = twoSmallestOutside n hn a b c d) :
      EqvFig8 hn M [.HH a b e f hab hef, .HH e f c d hef hcd] [.HH a b c d hab hcd]
  | eq43 : EqvFig8 hn M (eq43Lhs8.map (liftGenP (eight_le_two_pow hn)))
                        (eq43Rhs8.map (liftGenP (eight_le_two_pow hn)))
  | eq44 : EqvFig8 hn M (eq44Lhs8.map (liftGenP (eight_le_two_pow hn)))
                        (eq44Rhs8.map (liftGenP (eight_le_two_pow hn)))
  | eq45 : EqvFig8 hn M (eq45Lhs8.map (liftGenP (eight_le_two_pow hn)))
                        (eq45Rhs8.map (liftGenP (eight_le_two_pow hn)))
  | eq46 : EqvFig8 hn M (eq46Lhs8.map (liftGenP (eight_le_two_pow hn)))
                        (eq46Rhs8.map (liftGenP (eight_le_two_pow hn)))

/-- Exact 8×8 verification lemmas for Equations (39)–(46), lifted to all `N = 2^n ≥ 8`! -/
lemma sound_eq39_8 : evalWordP eq39Lhs8 = evalWordP eq39Rhs8 :=
  MatRepresents.eq_of_matBeq (evalWordL_represents _) (evalWordL_represents _) (by decide)
lemma sound_eq40_8 : evalWordP eq40Lhs8 = evalWordP eq40Rhs8 :=
  MatRepresents.eq_of_matBeq (evalWordL_represents _) (evalWordL_represents _) (by decide)
lemma sound_eq41_8 : evalWordP eq41Lhs8 = evalWordP ([] : WordP 8) :=
  MatRepresents.eq_of_matBeq (evalWordL_represents _) (evalWordL_represents _) (by decide)
lemma sound_eq43_8 : evalWordP eq43Lhs8 = evalWordP eq43Rhs8 :=
  MatRepresents.eq_of_matBeq (evalWordL_represents _) (evalWordL_represents _) (by decide)
lemma sound_eq44_8 : evalWordP eq44Lhs8 = evalWordP eq44Rhs8 :=
  MatRepresents.eq_of_matBeq (evalWordL_represents _) (evalWordL_represents _) (by decide)
lemma sound_eq45_8 : evalWordP eq45Lhs8 = evalWordP eq45Rhs8 :=
  MatRepresents.eq_of_matBeq (evalWordL_represents _) (evalWordL_represents _) (by decide)
lemma sound_eq46_8 : evalWordP eq46Lhs8 = evalWordP eq46Rhs8 :=
  MatRepresents.eq_of_matBeq (evalWordL_represents _) (evalWordL_represents _) (by decide)

set_option linter.unusedSimpArgs false in
/-- **Soundness of Figure 8** (first half of Theorem 4.10 — PROVED with zero `sorry`s):
Every equation of Figure 8 (`(20)–(46)`) preserves exact `ℚ(√2)` matrix semantics! -/
theorem EqvFig8.sound {n : ℕ} {hn : 3 ≤ n} {M : Fig8Macros n hn} {w1 w2 : WordP (2 ^ n)}
    (h : EqvFig8 hn M w1 w2) : evalWordP w1 = evalWordP w2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => simp [evalWordP_append, ih1, ih2]
  | eq20 a =>
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      GenG.evalWord, matNeg_mul_apply, Matrix.one_apply]
    split_ifs <;> simp
  | eq21 a b =>
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      GenG.evalWord, matNeg_mul_apply, Matrix.one_apply]
    split_ifs <;> simp
  | eq22 a b c =>
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply, Matrix.one_apply]
    split_ifs <;> simp
  | eq23 a ha =>
    apply Matrix.ext; intro i j
    simp only [mkNegNeg, mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, List.cons_append, List.nil_append, GenG.evalWord,
      matNeg_mul_apply, matX_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩
    set fa1 : Fin (2 ^ n) := ⟨a + 1, ha⟩
    have hne : fa ≠ fa1 := fin_ne_of_val_ne (by omega)
    by_cases h1 : i = fa
    · subst h1; simp [hne, hne.symm]
    · by_cases h2 : i = fa1
      · subst h2; simp [hne, hne.symm]
      · simp [h1, h2]
  | eq24 a ha =>
    apply Matrix.ext; intro i j
    simp only [mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩
    set fa1 : Fin (2 ^ n) := ⟨a + 1, by omega⟩
    set fa2 : Fin (2 ^ n) := ⟨a + 2, ha⟩
    have h01 : fa ≠ fa1 := fin_ne_of_val_ne (by omega)
    have h02 : fa ≠ fa2 := fin_ne_of_val_ne (by omega)
    have h12 : fa1 ≠ fa2 := fin_ne_of_val_ne (by omega)
    by_cases hi0 : i = fa
    · subst hi0; simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]
    · by_cases hi1 : i = fa1
      · subst hi1; simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]
      · by_cases hi2 : i = fa2
        · subst hi2; simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]
        · simp [hi0, hi1, hi2]
  | eq25 a c hc hlt _ =>
    apply Matrix.ext; intro i j
    simp only [mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩
    set fa1 : Fin (2 ^ n) := ⟨a + 1, by omega⟩
    set fc : Fin (2 ^ n) := ⟨c, hc⟩
    have h01 : fa ≠ fa1 := fin_ne_of_val_ne (by omega)
    have h0c : fa ≠ fc := fin_ne_of_val_ne (by omega)
    have h1c : fa1 ≠ fc := fin_ne_of_val_ne (by omega)
    by_cases hi0 : i = fa
    · subst hi0; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
    · by_cases hi1 : i = fa1
      · subst hi1; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
      · by_cases hic : i = fc
        · subst hic; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
        · simp [hi0, hi1, hic]
  | eq26 a c hc hlt _ =>
    apply Matrix.ext; intro i j
    simp only [mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩
    set fa1 : Fin (2 ^ n) := ⟨a + 1, by omega⟩
    set fc : Fin (2 ^ n) := ⟨c, hc⟩
    have h01 : fa ≠ fa1 := fin_ne_of_val_ne (by omega)
    have h0c : fa ≠ fc := fin_ne_of_val_ne (by omega)
    have h1c : fa1 ≠ fc := fin_ne_of_val_ne (by omega)
    by_cases hi0 : i = fa
    · subst hi0; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
    · by_cases hi1 : i = fa1
      · subst hi1; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
      · by_cases hic : i = fc
        · subst hic; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
        · simp [hi0, hi1, hic]
  | eq27 a c hc hlt _ =>
    apply Matrix.ext; intro i j
    simp only [mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩
    set fc1 : Fin (2 ^ n) := ⟨c - 1, by omega⟩
    set fc : Fin (2 ^ n) := ⟨c, hc⟩
    have h01 : fa ≠ fc1 := fin_ne_of_val_ne (by omega)
    have h0c : fa ≠ fc := fin_ne_of_val_ne (by omega)
    have h1c : fc1 ≠ fc := fin_ne_of_val_ne (by omega)
    by_cases hi0 : i = fa
    · subst hi0; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
    · by_cases hi1 : i = fc1
      · subst hi1; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
      · by_cases hic : i = fc
        · subst hic; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
        · simp [hi0, hi1, hic]
  | eq28 a c hc hlt _ =>
    apply Matrix.ext; intro i j
    simp only [mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩
    set fc1 : Fin (2 ^ n) := ⟨c - 1, by omega⟩
    set fc : Fin (2 ^ n) := ⟨c, hc⟩
    have h01 : fa ≠ fc1 := fin_ne_of_val_ne (by omega)
    have h0c : fa ≠ fc := fin_ne_of_val_ne (by omega)
    have h1c : fc1 ≠ fc := fin_ne_of_val_ne (by omega)
    by_cases hi0 : i = fa
    · subst hi0; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
    · by_cases hi1 : i = fc1
      · subst hi1; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
      · by_cases hic : i = fc
        · subst hic; simp [h01, h0c, h1c, h01.symm, h0c.symm, h1c.symm]
        · simp [hi0, hi1, hic]
  | eq29 a ha =>
    apply Matrix.ext; intro i j
    simp only [mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩
    set fa1 : Fin (2 ^ n) := ⟨a + 1, ha⟩
    have hne : fa ≠ fa1 := fin_ne_of_val_ne (by omega)
    by_cases h1 : i = fa
    · subst h1; simp [hne, hne.symm]
    · by_cases h2 : i = fa1
      · subst h2; simp [hne, hne.symm]
      · simp [h1, h2]
  | eq30 a b c hab hca hcb =>
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    by_cases h1 : i = a
    · subst h1; simp [hab, hca.symm, hcb.symm]
    · by_cases h2 : i = b
      · subst h2; simp [hab.symm, hca.symm, hcb.symm]
      · by_cases h3 : i = c
        · subst h3; simp [hca, hcb]
        · simp [h1, h2, h3]
  | eq31 a ha c hca hca1 =>
    apply Matrix.ext; intro i j
    simp only [mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩
    set fa1 : Fin (2 ^ n) := ⟨a + 1, ha⟩
    have hne : fa ≠ fa1 := fin_ne_of_val_ne (by omega)
    have hca' : c ≠ fa := by intro h; exact hca (congrArg Fin.val h)
    have hca1' : c ≠ fa1 := by intro h; exact hca1 (congrArg Fin.val h)
    by_cases h1 : i = fa
    · subst h1; simp [hne, hne.symm, hca'.symm, hca1'.symm]
    · by_cases h2 : i = fa1
      · subst h2; simp [hne, hne.symm, hca'.symm, hca1'.symm]
      · by_cases h3 : i = c
        · subst h3; simp [hca', hca1']
        · simp [h1, h2, h3]
  | eq32 a b hb hlt =>
    apply Matrix.ext; intro i j
    simp only [mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩; set fa1 : Fin (2 ^ n) := ⟨a + 1, by omega⟩
    set fb : Fin (2 ^ n) := ⟨b, by omega⟩; set fb1 : Fin (2 ^ n) := ⟨b + 1, hb⟩
    have h01 : fa ≠ fa1 := fin_ne_of_val_ne (by omega)
    have h02 : fa ≠ fb := fin_ne_of_val_ne (by omega)
    have h03 : fa ≠ fb1 := fin_ne_of_val_ne (by omega)
    have h12 : fa1 ≠ fb := fin_ne_of_val_ne (by omega)
    have h13 : fa1 ≠ fb1 := fin_ne_of_val_ne (by omega)
    have h23 : fb ≠ fb1 := fin_ne_of_val_ne (by omega)
    by_cases hi0 : i = fa
    · subst hi0; simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
    · by_cases hi1 : i = fa1
      · subst hi1; simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      · by_cases hi2 : i = fb
        · subst hi2; simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
        · by_cases hi3 : i = fb1
          · subst hi3; simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
          · simp [hi0, hi1, hi2, hi3]
  | eq33 a b hab =>
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      GenG.evalWord, matNeg_mul_apply, matX_mul_apply, Matrix.one_apply]
    by_cases h1 : i = a
    · subst h1; simp [hab]
    · by_cases h2 : i = b
      · subst h2; simp [hab.symm]
      · simp [h1, h2]
  | eq34 a b c d hab hcd =>
    apply Matrix.ext; intro i j
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply,
      matX_mul_apply, Matrix.one_apply]
    by_cases h1 : i = a
    · subst h1; simp [hab, hab.symm]
    · by_cases h2 : i = b
      · subst h2; simp [hab, hab.symm]
      · simp [h1, h2]
  | eq35 a b c d hab hac had hbc hbd hcd _ _ =>
    exact (M.sigma_sound a b c d hab hac had hbc hbd hcd).symm
  | eq36 a b c d hab hcd hgb1 => exact (M.W1_sound a b c d hab hcd hgb1).symm
  | eq37 a b c d hab hcd hgb2 => exact (M.W2_sound a b c d hab hcd hgb2).symm
  | eq38 a ha4 ha =>
    apply Matrix.ext; intro i j
    simp only [mkNegX, genH0132, liftGenP, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil,
      GenP.toWordG, List.append_nil, List.cons_append, List.nil_append, GenG.evalWord,
      matNeg_mul_apply, matX_mul_apply, matH_mul_apply, Matrix.one_apply]
    set fa : Fin (2 ^ n) := ⟨a, by omega⟩
    set fa1 : Fin (2 ^ n) := ⟨a + 1, ha⟩
    set f0 : Fin (2 ^ n) := Fin.castLE (eight_le_two_pow hn) (0 : Fin 8)
    set f1 : Fin (2 ^ n) := Fin.castLE (eight_le_two_pow hn) (1 : Fin 8)
    set f2 : Fin (2 ^ n) := Fin.castLE (eight_le_two_pow hn) (2 : Fin 8)
    set f3 : Fin (2 ^ n) := Fin.castLE (eight_le_two_pow hn) (3 : Fin 8)
    have h0a : f0 ≠ fa := fin_ne_of_val_ne (by simp [f0, fa]; omega)
    have h1a : f1 ≠ fa := fin_ne_of_val_ne (by simp [f1, fa]; omega)
    have h2a : f2 ≠ fa := fin_ne_of_val_ne (by simp [f2, fa]; omega)
    have h3a : f3 ≠ fa := fin_ne_of_val_ne (by simp [f3, fa]; omega)
    have h0a1 : f0 ≠ fa1 := fin_ne_of_val_ne (by simp [f0, fa1])
    have h1a1 : f1 ≠ fa1 := fin_ne_of_val_ne (by simp [f1, fa1]; omega)
    have h2a1 : f2 ≠ fa1 := fin_ne_of_val_ne (by simp [f2, fa1]; omega)
    have h3a1 : f3 ≠ fa1 := fin_ne_of_val_ne (by simp [f3, fa1]; omega)
    have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by simp [f0, f1])
    have h02 : f0 ≠ f2 := fin_ne_of_val_ne (by simp [f0, f2])
    have h03 : f0 ≠ f3 := fin_ne_of_val_ne (by simp [f0, f3])
    have h12 : f1 ≠ f2 := fin_ne_of_val_ne (by simp [f1, f2])
    have h13 : f1 ≠ f3 := fin_ne_of_val_ne (by simp [f1, f3])
    have h23 : f2 ≠ f3 := fin_ne_of_val_ne (by simp [f2, f3])
    have haa1 : fa ≠ fa1 := fin_ne_of_val_ne (by simp [fa, fa1])
    by_cases hi0 : i = f0
    · subst hi0; simp [h0a, h1a, h2a, h3a, h0a1, h1a1, h2a1, h3a1, h01, h02, h03, h12, h13, h23,
        h0a.symm, h1a.symm, h2a.symm, h3a.symm, h0a1.symm, h1a1.symm, h2a1.symm, h3a1.symm,
        h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, haa1, haa1.symm]
    · by_cases hi1 : i = f1
      · subst hi1; simp [h0a, h1a, h2a, h3a, h0a1, h1a1, h2a1, h3a1, h01, h02, h03, h12, h13, h23,
          h0a.symm, h1a.symm, h2a.symm, h3a.symm, h0a1.symm, h1a1.symm, h2a1.symm, h3a1.symm,
          h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, haa1, haa1.symm]
      · by_cases hi2 : i = f2
        · subst hi2; simp [h0a, h1a, h2a, h3a, h0a1, h1a1, h2a1, h3a1, h01, h02, h03, h12, h13, h23,
            h0a.symm, h1a.symm, h2a.symm, h3a.symm, h0a1.symm, h1a1.symm, h2a1.symm, h3a1.symm,
            h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, haa1, haa1.symm]
        · by_cases hi3 : i = f3
          · subst hi3; simp [h0a, h1a, h2a, h3a, h0a1, h1a1, h2a1, h3a1, h01, h02, h03, h12, h13, h23,
              h0a.symm, h1a.symm, h2a.symm, h3a.symm, h0a1.symm, h1a1.symm, h2a1.symm, h3a1.symm,
              h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, haa1, haa1.symm]
          · by_cases hia : i = fa
            · subst hia; simp [h0a, h1a, h2a, h3a, h0a1, h1a1, h2a1, h3a1, haa1, haa1.symm,
                h0a.symm, h1a.symm, h2a.symm, h3a.symm, h0a1.symm, h1a1.symm, h2a1.symm, h3a1.symm]
            · by_cases hia1 : i = fa1
              · subst hia1; simp [h0a, h1a, h2a, h3a, h0a1, h1a1, h2a1, h3a1, haa1, haa1.symm,
                  h0a.symm, h1a.symm, h2a.symm, h3a.symm, h0a1.symm, h1a1.symm, h2a1.symm, h3a1.symm]
              · simp [hi0, hi1, hi2, hi3, hia, hia1]
  | eq39 => exact evalWordP_block_eq (eight_le_two_pow hn) eq39Lhs8 eq39Rhs8 sound_eq39_8
  | eq40 => exact evalWordP_block_eq (eight_le_two_pow hn) eq40Lhs8 eq40Rhs8 sound_eq40_8
  | eq41 => simpa using evalWordP_block_eq (eight_le_two_pow hn) eq41Lhs8 [] sound_eq41_8
  | eq42 a b c d e f hab hcd hef _ _ =>
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG, List.append_nil,
      List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one]
    have hsq : (GenG.H e f hef).toMat * (GenG.H e f hef).toMat = 1 := by
      simpa [GenG.evalWord, Matrix.mul_one] using (EqvFig7.a3 e f hef).sound
    calc
      (GenG.H a b hab).toMat * ((GenG.H e f hef).toMat * ((GenG.H e f hef).toMat * (GenG.H c d hcd).toMat))
        = (GenG.H a b hab).toMat * (((GenG.H e f hef).toMat * (GenG.H e f hef).toMat) * (GenG.H c d hcd).toMat) := by
          simp only [Matrix.mul_assoc]
      _ = (GenG.H a b hab).toMat * (GenG.H c d hcd).toMat := by rw [hsq, Matrix.one_mul]
  | eq43 => exact evalWordP_block_eq (eight_le_two_pow hn) eq43Lhs8 eq43Rhs8 sound_eq43_8
  | eq44 => exact evalWordP_block_eq (eight_le_two_pow hn) eq44Lhs8 eq44Rhs8 sound_eq44_8
  | eq45 => exact evalWordP_block_eq (eight_le_two_pow hn) eq45Lhs8 eq45Rhs8 sound_eq45_8
  | eq46 => exact evalWordP_block_eq (eight_le_two_pow hn) eq46Lhs8 eq46Rhs8 sound_eq46_8

/-- **Theorem 4.10 (Completeness Predicate for Figure 8, `N = 2^n ≥ 8`)**:
States that `EqvFig8 hn M` is sound and complete for `𝒫_{2^n}^*` (matching Theorem 4.10,
whose soundness is proved above in `EqvFig8.sound` and whose completeness is proved in
Appendix A.4 by simplifying the complete Reidemeister–Schreier presentation `rs_complete_P`). -/
def CompletenessFig8 {n : ℕ} (hn : 3 ≤ n) (M : Fig8Macros n hn) : Prop :=
  ∀ w1 w2 : WordP (2 ^ n), evalWordP w1 = evalWordP w2 ↔ EqvFig8 hn M w1 w2

end GenP

end RealCliffordCH

end
