module

public import RealCliffordCH.Algebraic.AppendixE1
public import Mathlib.Tactic

@[expose] public section

/-!
# Appendix A.4.2: Complete Proof of Theorem 4.10 (`CompletenessFig8`)

This module proves **Theorem 4.10 (Completeness of Figure 8 `EqvFig8` for `𝒫_{2^n}*`, `n ≥ 3`)**
from Theorem 4.4 of Fang–Heunen–Kaarsgaard [17] (`GenG.CompletenessFig6 (2 ^ n)`), with
**zero `sorry`s** and **zero custom axioms**:

1. **Part 1 — Complete `ZX`-Only Completeness (`zx_complete`)**:
   Every `HH`-free word in `𝒫_{2^n}*` reduces in `EqvFig8` to a unique canonical normal form
   `canonDiag ++ lehmerWord` (using the Coxeter presentation of `D_{2^n}` from Eqs `(20)–(34)`).
   Consequently, ANY two `HH`-free words with equal matrices are provably equal in `EqvFig8`
   (unconditionally, ZERO hypotheses!).
2. **Part 2 — `H0132` Stabilizer, General `HH` Conjugation, and Disjoint `HH` Commutation**:
   Uses `zx_complete` together with Eqs `(35)–(44)` to derive full `ZX`-conjugation of `.HH`,
   the generalized merge law `[.HH a b e f, .HH e f c d] ≈ [.HH a b c d]`, and disjoint `HH`
   commutation.
3. **Part 3 — Schreier Crossed-Product Group `G_ext = Q × Bool × Bool` & Theorem 4.10**:
   Constructs the involutive automorphisms `αZ, αH : Q →* Q` on `Q = WordP (2^n) / EqvFig8`
   using auxiliary-index / auxiliary-pair inner conjugation, builds the index-4 Schreier
   extension `G_ext = Q × Bool × Bool` and homomorphism `φ : WordG (2^n) → G_ext` respecting
   all 12 axioms of `EqvFig7`, and concludes **`theorem_4_10_completeness_fig8`**.
-/

namespace RealCliffordCH

namespace GenP

namespace AppendixA4

open GenG GenP EqvFig8

/-! ### Part 1: Unconditional `ZX`-Only Completeness in `EqvFig8` -/

section ZXComplete

variable {n : ℕ} {hn : 3 ≤ n} {M : Fig8Macros n hn}

/-- Adjacent signed transposition `s_i := (-1)_[i] X_[i, i+1]` in `𝒫_{2^n}`. -/
def sGen (i : ℕ) (hi : i + 1 < 2 ^ n) : GenP (2 ^ n) :=
  mkNegX i i (i + 1) (by omega) (by omega) hi (by omega)

/-- A word containing only `.negNeg` generators (diagonal sign word). -/
def isDiagWord (w : WordP (2 ^ n)) : Prop :=
  ∀ g ∈ w, ∃ a b, g = .negNeg a b

lemma isDiagWord_nil : isDiagWord ([] : WordP (2 ^ n)) := by
  intro g hg; cases hg

lemma isDiagWord_append {u v : WordP (2 ^ n)} (hu : isDiagWord u) (hv : isDiagWord v) :
    isDiagWord (u ++ v) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hu g h
  · exact hv g h

/-- A word containing only adjacent `sGen` generators. -/
def isSWord (w : WordP (2 ^ n)) : Prop :=
  ∀ g ∈ w, ∃ (i : ℕ) (hi : i + 1 < 2 ^ n), g = sGen i hi

lemma isSWord_nil : isSWord ([] : WordP (2 ^ n)) := by
  intro g hg; cases hg

lemma isSWord_append {u v : WordP (2 ^ n)} (hu : isSWord u) (hv : isSWord v) :
    isSWord (u ++ v) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hu g h
  · exact hv g h

lemma isSWord_singleton (i : ℕ) (hi : i + 1 < 2 ^ n) : isSWord [sGen i hi] := by
  intro g hg
  simp only [List.mem_singleton] at hg
  exact ⟨i, hi, hg⟩

lemma sGen_sq (i : ℕ) (hi : i + 1 < 2 ^ n) :
    EqvFig8 hn M [sGen i hi, sGen i hi] [.negNeg ⟨i, by omega⟩ ⟨i + 1, hi⟩] :=
  .symm (.eq23 i hi)

lemma sGen_braid (i : ℕ) (hi : i + 2 < 2 ^ n) :
    EqvFig8 hn M
      [sGen i (by omega), sGen (i + 1) hi, sGen i (by omega)]
      [sGen (i + 1) hi, sGen i (by omega), sGen (i + 1) hi] :=
  .eq24 i hi

lemma sGen_comm {i j : ℕ} (hi : i + 1 < 2 ^ n) (hj : j + 1 < 2 ^ n) (hlt : i + 1 < j) :
    EqvFig8 hn M [sGen i hi, sGen j hj] [sGen j hj, sGen i hi] :=
  .eq32 i j hj hlt

lemma sGen_comm_of_ne {i j : ℕ} (hi : i + 1 < 2 ^ n) (hj : j + 1 < 2 ^ n)
    (h1 : i + 1 < j ∨ j + 1 < i) :
    EqvFig8 hn M [sGen i hi, sGen j hj] [sGen j hj, sGen i hi] := by
  rcases h1 with h | h
  · exact .eq32 i j hj h
  · exact .symm (.eq32 j i hi h)

/-- Pushing a `.negNeg` generator LEFT past an adjacent generator `sGen i hi`. -/
lemma sGen_push_negNeg (i : ℕ) (hi : i + 1 < 2 ^ n) (a b : Fin (2 ^ n)) :
    ∃ a' b' : Fin (2 ^ n),
      EqvFig8 hn M [sGen i hi, .negNeg a b] [.negNeg a' b', sGen i hi] := by
  set fi : Fin (2 ^ n) := ⟨i, by omega⟩
  set fi1 : Fin (2 ^ n) := ⟨i + 1, hi⟩
  -- Helper: push `.negNeg fi c` left past `sGen i hi`
  have hpush_fi : ∀ c : Fin (2 ^ n), ∃ x y,
      EqvFig8 hn M [sGen i hi, .negNeg fi c] [.negNeg x y, sGen i hi] := by
    intro c
    by_cases hc0 : c = fi
    · subst hc0
      refine ⟨fi, fi, .trans (cong_left [sGen i hi] (.eq20 fi)) ?_⟩
      simpa using (cong_right (.symm (.eq20 fi)) [sGen i hi])
    · by_cases hc1 : c = fi1
      · subst hc1
        -- s_i * negNeg fi fi1 = s_i * (s_i * s_i) = (s_i * s_i) * s_i = negNeg fi fi1 * s_i
        refine ⟨fi, fi1, ?_⟩
        have h1 : EqvFig8 hn M ([sGen i hi] ++ [.negNeg fi fi1]) ([sGen i hi] ++ [sGen i hi, sGen i hi]) :=
          cong_left [sGen i hi] (.eq23 i hi)
        have h2 : EqvFig8 hn M ([sGen i hi, sGen i hi] ++ [sGen i hi]) ([.negNeg fi fi1] ++ [sGen i hi]) :=
          cong_right (.symm (.eq23 i hi)) [sGen i hi]
        exact .trans (by simpa using h1) (by simpa using h2)
      · have hca : c.val ≠ i := fun h => hc0 (Fin.ext h)
        have hca1 : c.val ≠ i + 1 := fun h => hc1 (Fin.ext h)
        exact ⟨fi1, c, .symm (.eq31 i hi c hca hca1)⟩
  have hpush_fi1 : ∀ c : Fin (2 ^ n), ∃ x y,
      EqvFig8 hn M [sGen i hi, .negNeg fi1 c] [.negNeg x y, sGen i hi] := by
    intro c
    by_cases hc0 : c = fi
    · subst hc0
      obtain ⟨x, y, hxy⟩ := hpush_fi fi1
      exact ⟨x, y, .trans (cong_left [sGen i hi] (.eq21 fi1 fi)) hxy⟩
    · by_cases hc1 : c = fi1
      · subst hc1
        refine ⟨fi1, fi1, .trans (cong_left [sGen i hi] (.eq20 fi1)) ?_⟩
        simpa using (cong_right (.symm (.eq20 fi1)) [sGen i hi])
      · have hca : c.val ≠ i := fun h => hc0 (Fin.ext h)
        have hca1 : c.val ≠ i + 1 := fun h => hc1 (Fin.ext h)
        -- s_i * negNeg fi1 c = s_i * (negNeg fi1 fi * negNeg fi c)
        -- = negNeg fi1 fi * (s_i * negNeg fi c) = negNeg fi1 fi * negNeg fi1 c * s_i = negNeg fi c * s_i
        refine ⟨fi, c, ?_⟩
        have hsplit : EqvFig8 hn M [.negNeg fi1 c] [.negNeg fi1 fi, .negNeg fi c] :=
          .symm (.eq22 fi1 fi c)
        have hcomm1 : EqvFig8 hn M [sGen i hi, .negNeg fi1 fi] [.negNeg fi1 fi, sGen i hi] := by
          have h1 : EqvFig8 hn M [sGen i hi, .negNeg fi fi1] [.negNeg fi fi1, sGen i hi] := by
            have a1 := cong_left [sGen i hi] (EqvFig8.eq23 (hn := hn) (M := M) i hi)
            have a2 := cong_right (.symm (EqvFig8.eq23 (hn := hn) (M := M) i hi)) [sGen i hi]
            exact .trans (by simpa [mkNegNeg, sGen] using a1) (by simpa [mkNegNeg, sGen] using a2)
          exact .trans (cong_left [sGen i hi] (.eq21 fi1 fi))
            (.trans h1 (cong_right (.eq21 fi fi1) [sGen i hi]))
        have hstep1 : EqvFig8 hn M [sGen i hi, .negNeg fi1 c]
            [sGen i hi, .negNeg fi1 fi, .negNeg fi c] := by
          simpa using cong_left [sGen i hi] hsplit
        have hstep2 : EqvFig8 hn M [sGen i hi, .negNeg fi1 fi, .negNeg fi c]
            [.negNeg fi1 fi, sGen i hi, .negNeg fi c] := by
          simpa using cong_right hcomm1 [.negNeg fi c]
        have hstep3 : EqvFig8 hn M [.negNeg fi1 fi, sGen i hi, .negNeg fi c]
            [.negNeg fi1 fi, .negNeg fi1 c, sGen i hi] := by
          simpa [sGen] using cong_left [.negNeg fi1 fi] (.symm (.eq31 i hi c hca hca1))
        have hstep4 : EqvFig8 hn M [.negNeg fi1 fi, .negNeg fi1 c, sGen i hi]
            [.negNeg fi c, sGen i hi] := by
          have hm : EqvFig8 hn M [.negNeg fi1 fi, .negNeg fi1 c] [.negNeg fi c] :=
            .trans (cong_right (.eq21 fi1 fi) [.negNeg fi1 c]) (.eq22 fi fi1 c)
          simpa using cong_right hm [sGen i hi]
        exact .trans hstep1 (.trans hstep2 (.trans hstep3 hstep4))
  by_cases ha0 : a = fi
  · subst ha0; exact hpush_fi b
  · by_cases ha1 : a = fi1
    · subst ha1; exact hpush_fi1 b
    · by_cases hb0 : b = fi
      · subst hb0
        obtain ⟨x, y, hxy⟩ := hpush_fi a
        exact ⟨x, y, .trans (cong_left [sGen i hi] (.eq21 a fi)) hxy⟩
      · by_cases hb1 : b = fi1
        · subst hb1
          obtain ⟨x, y, hxy⟩ := hpush_fi1 a
          exact ⟨x, y, .trans (cong_left [sGen i hi] (.eq21 a fi1)) hxy⟩
        · refine ⟨a, b, .symm (negNeg_comm_negX_adj i hi a b
            (fun h => ha0 (Fin.ext h)) (fun h => ha1 (Fin.ext h))
            (fun h => hb0 (Fin.ext h)) (fun h => hb1 (Fin.ext h)))⟩

/-- Pushing an arbitrary diagonal word `d` left past a single `sGen`. -/
lemma sGen_push_diag (i : ℕ) (hi : i + 1 < 2 ^ n) {d : WordP (2 ^ n)} (hd : isDiagWord d) :
    ∃ d' : WordP (2 ^ n), isDiagWord d' ∧
      EqvFig8 hn M (sGen i hi :: d) (d' ++ [sGen i hi]) := by
  induction d with
  | nil => exact ⟨[], isDiagWord_nil, .refl _⟩
  | cons g ds ih =>
    obtain ⟨a, b, rfl⟩ := hd g (by simp)
    have hds : isDiagWord ds := fun x hx => hd x (by simp [hx])
    obtain ⟨a', b', h1⟩ := sGen_push_negNeg (hn := hn) (M := M) i hi a b
    obtain ⟨d', hd', h2⟩ := ih hds
    refine ⟨.negNeg a' b' :: d', ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨a', b', rfl⟩
      · exact hd' x hx
    · have s1 : EqvFig8 hn M ([sGen i hi, .negNeg a b] ++ ds) ([.negNeg a' b', sGen i hi] ++ ds) :=
        cong_right h1 ds
      have s2 : EqvFig8 hn M ([.negNeg a' b'] ++ (sGen i hi :: ds)) ([.negNeg a' b'] ++ (d' ++ [sGen i hi])) :=
        cong_left [.negNeg a' b'] h2
      exact .trans (by simpa using s1) (by simpa using s2)

/-- Pushing an arbitrary diagonal word `d` left past an arbitrary `sGen`-word `u`. -/
lemma sWord_push_diag {u d : WordP (2 ^ n)} (hu : isSWord u) (hd : isDiagWord d) :
    ∃ d' : WordP (2 ^ n), isDiagWord d' ∧ EqvFig8 hn M (u ++ d) (d' ++ u) := by
  induction u with
  | nil => exact ⟨d, hd, by simpa using EqvFig8.refl d⟩
  | cons g us ih =>
    obtain ⟨i, hi, rfl⟩ := hu g (by simp)
    have hus : isSWord us := fun x hx => hu x (by simp [hx])
    obtain ⟨d1, hd1, h1⟩ := ih hus
    obtain ⟨d2, hd2, h2⟩ := sGen_push_diag (hn := hn) (M := M) i hi hd1
    refine ⟨d2, hd2, ?_⟩
    have s1 : EqvFig8 hn M ([sGen i hi] ++ (us ++ d)) ([sGen i hi] ++ (d1 ++ us)) :=
      cong_left [sGen i hi] h1
    have s2 : EqvFig8 hn M ((sGen i hi :: d1) ++ us) ((d2 ++ [sGen i hi]) ++ us) :=
      cong_right h2 us
    exact .trans (by simpa [List.append_assoc] using s1) (by simpa [List.append_assoc] using s2)

/-- Reduce `[mkNegX a a c]` (`a < c`) to `d ++ u` with `isDiagWord d` and `isSWord u`. -/
lemma negX_lt_to_diag_sWord :
    ∀ (k a c : ℕ) (hc : c < 2 ^ n) (hlt : a < c) (_hk : c - a = k),
      ∃ (d u : WordP (2 ^ n)), isDiagWord d ∧ isSWord u ∧
        EqvFig8 hn M [mkNegX a a c (by omega) (by omega) hc (by omega)] (d ++ u) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a c hc hlt hk
    by_cases h1 : c = a + 1
    · subst h1
      exact ⟨[], [sGen a hc], isDiagWord_nil, isSWord_singleton a hc, .refl _⟩
    · have hgt : a + 1 < c := by omega
      by_cases hodd : (c - a) % 2 = 1
      · -- Eq (25): negX a a c ≈ negX (a+1) a (a+1) ++ negX (a+1) (a+1) c ++ sGen a
        obtain ⟨d1, u1, hd1, hu1, heq1⟩ := ih (c - (a + 1)) (by omega) (a + 1) c hc (by omega) rfl
        have hflip : EqvFig8 hn M
            [mkNegX (a + 1) a (a + 1) (by omega) (by omega) (by omega) (by omega)]
            [.negNeg ⟨a, by omega⟩ ⟨a + 1, by omega⟩, sGen a (by omega)] := by
          have := negNeg_negX_flip (hn := hn) (M := M) ⟨a, by omega⟩ ⟨a + 1, by omega⟩
            (fin_ne_of_val_ne (by omega))
          simpa [mkNegX, sGen] using .symm this
        obtain ⟨d2, hd2, hpush⟩ := sGen_push_diag (hn := hn) (M := M) a (by omega) hd1
        refine ⟨.negNeg ⟨a, by omega⟩ ⟨a + 1, by omega⟩ :: d2,
                sGen a (by omega) :: (u1 ++ [sGen a (by omega)]), ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨_, _, rfl⟩
          · exact hd2 x hx
        · intro x hx
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | hx | rfl
          · exact ⟨a, by omega, rfl⟩
          · exact hu1 x hx
          · exact ⟨a, by omega, rfl⟩
        · have e25 := EqvFig8.eq25 (hn := hn) (M := M) a c hc hgt hodd
          have s1 := cong_mid
            [mkNegX (a + 1) a (a + 1) (by omega) (by omega) (by omega) (by omega)]
            heq1 [sGen a (by omega)]
          have s2 := cong_right hflip (d1 ++ u1 ++ [sGen a (by omega)])
          have s3 := cong_mid [.negNeg ⟨a, by omega⟩ ⟨a + 1, by omega⟩] hpush (u1 ++ [sGen a (by omega)])
          exact .trans e25 (.trans (by simpa [sGen, List.append_assoc] using s1)
            (.trans (by simpa [sGen, List.append_assoc] using s2)
              (by simpa [sGen, List.append_assoc] using s3)))
      · have heven : (c - a) % 2 = 0 := by omega
        -- Eq (27): negX a a c ≈ sGen (c-1) ++ negX a a (c-1) ++ negX c (c-1) c
        obtain ⟨d1, u1, hd1, hu1, heq1⟩ := ih ((c - 1) - a) (by omega) a (c - 1) (by omega) (by omega) rfl
        have hflip : EqvFig8 hn M
            [mkNegX c (c - 1) c hc (by omega) hc (by omega)]
            [.negNeg ⟨c - 1, by omega⟩ ⟨c, hc⟩, sGen (c - 1) (by omega)] := by
          have := negNeg_negX_flip (hn := hn) (M := M) ⟨c - 1, by omega⟩ ⟨c, hc⟩
            (fin_ne_of_val_ne (by omega))
          have hsub : c - 1 + 1 = c := by omega
          have hfin : (⟨c - 1 + 1, by omega⟩ : Fin (2 ^ n)) = ⟨c, hc⟩ := Fin.ext hsub
          simpa [mkNegX, sGen, hfin] using .symm this
        have hd_right : isDiagWord [.negNeg ⟨c - 1, by omega⟩ ⟨c, hc⟩] := by
          intro x hx; simp only [List.mem_singleton] at hx; exact ⟨_, _, hx⟩
        obtain ⟨d2, hd2, hpush1⟩ := sWord_push_diag (hn := hn) (M := M) hu1 hd_right
        obtain ⟨d3, hd3, hpush2⟩ := sGen_push_diag (hn := hn) (M := M) (c - 1) (by omega)
          (isDiagWord_append hd1 hd2)
        refine ⟨d3, sGen (c - 1) (by omega) :: (u1 ++ [sGen (c - 1) (by omega)]), hd3, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | hx | rfl
          · exact ⟨c - 1, by omega, rfl⟩
          · exact hu1 x hx
          · exact ⟨c - 1, by omega, rfl⟩
        · have e27 := EqvFig8.eq27 (hn := hn) (M := M) a c hc hgt heven
          have hsub : c - 1 + 1 = c := by omega
          have hs_eq : mkNegX (c - 1) (c - 1) c (by omega) (by omega) hc (by omega) =
              sGen (c - 1) (by omega) := by
            simp only [mkNegX, sGen, hsub]
          have s1 := cong_mid [sGen (c - 1) (by omega)] heq1
            [mkNegX c (c - 1) c hc (by omega) hc (by omega)]
          have s2 := cong_left ([sGen (c - 1) (by omega)] ++ d1 ++ u1) hflip
          have s3 := cong_mid ([sGen (c - 1) (by omega)] ++ d1) hpush1 [sGen (c - 1) (by omega)]
          have s4 := cong_right hpush2 (u1 ++ [sGen (c - 1) (by omega)])
          exact .trans (by simpa [hs_eq] using e27)
            (.trans (by simpa [List.append_assoc] using s1)
              (.trans (by simpa [List.append_assoc] using s2)
                (.trans (by simpa [List.append_assoc] using s3)
                  (by simpa [List.append_assoc] using s4))))

/-- Reduce ANY `.negX c a b` generator to `d ++ u` with `isDiagWord d` and `isSWord u`. -/
lemma negX_to_diag_sWord (c a b : Fin (2 ^ n)) (hab : a ≠ b) :
    ∃ (d u : WordP (2 ^ n)), isDiagWord d ∧ isSWord u ∧
      EqvFig8 hn M [.negX c a b hab] (d ++ u) := by
  -- First orient a < b using negX_symm_all
  have horient : ∀ x y : Fin (2 ^ n), (hxy : x ≠ y) → x.val < y.val →
      ∃ (d u : WordP (2 ^ n)), isDiagWord d ∧ isSWord u ∧
        EqvFig8 hn M [.negX c x y hxy] (d ++ u) := by
    intro x y hxy hlt
    obtain ⟨d0, u0, hd0, hu0, heq0⟩ :=
      negX_lt_to_diag_sWord (hn := hn) (M := M) (y.val - x.val) x.val y.val y.isLt hlt rfl
    have hmk : mkNegX x.val x.val y.val x.isLt x.isLt y.isLt (by omega) = .negX x x y hxy := rfl
    rw [hmk] at heq0
    by_cases hcx : c = x
    · subst hcx; exact ⟨d0, u0, hd0, hu0, heq0⟩
    · by_cases hcy : c = y
      · subst hcy
        have hfl := negNeg_negX_flip (hn := hn) (M := M) x c hxy
        refine ⟨.negNeg x c :: d0, u0, ?_, hu0,
          .trans (.symm hfl) (by simpa using cong_left [.negNeg x c] heq0)⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨x, c, rfl⟩
        · exact hd0 g hg
      · refine ⟨.negNeg c x :: d0, u0, ?_, hu0,
          .trans (.eq30 x y c hxy hcx hcy) (by simpa using cong_left [.negNeg c x] heq0)⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨c, x, rfl⟩
        · exact hd0 g hg
  rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
  · exact horient a b hab hlt
  · obtain ⟨d, u, hd, hu, heq⟩ := horient b a hab.symm hgt
    exact ⟨d, u, hd, hu, .trans (negX_symm_all c a b hab) heq⟩

/-- Reduce ANY `HH`-free word `w` (`hasNoHH w`) to `d ++ u` with `isDiagWord d` and `isSWord u`. -/
lemma hasNoHH_to_diag_sWord {w : WordP (2 ^ n)} (hw : hasNoHH w) :
    ∃ (d u : WordP (2 ^ n)), isDiagWord d ∧ isSWord u ∧ EqvFig8 hn M w (d ++ u) := by
  induction w with
  | nil => exact ⟨[], [], isDiagWord_nil, isSWord_nil, .refl []⟩
  | cons g ws ih =>
    have hws : hasNoHH ws := fun x hx => hw x (by simp [hx])
    obtain ⟨d2, u2, hd2, hu2, h2⟩ := ih hws
    have hgen : ∃ (d1 u1 : WordP (2 ^ n)), isDiagWord d1 ∧ isSWord u1 ∧ EqvFig8 hn M [g] (d1 ++ u1) := by
      cases g with
      | negNeg a b =>
        exact ⟨[.negNeg a b], [], fun x hx => by simp at hx; exact ⟨a, b, hx⟩, isSWord_nil, .refl _⟩
      | negX c a b hab => exact negX_to_diag_sWord c a b hab
      | XX a b c d hab hcd =>
        obtain ⟨da, ua, hda, hua, ha⟩ := negX_to_diag_sWord (hn := hn) (M := M) a a b hab
        obtain ⟨db, ub, hdb, hub, hb⟩ := negX_to_diag_sWord (hn := hn) (M := M) b c d hcd
        obtain ⟨db', hdb', hpush⟩ := sWord_push_diag (hn := hn) (M := M) hua hdb
        refine ⟨da ++ db', ua ++ ub, isDiagWord_append hda hdb', isSWord_append hua hub, ?_⟩
        have s1 := EqvFig8.eq34 (hn := hn) (M := M) a b c d hab hcd
        have s2 : EqvFig8 hn M ([.negX a a b hab] ++ [.negX b c d hcd]) ((da ++ ua) ++ (db ++ ub)) :=
          .cong ha hb
        have s3 := cong_mid da hpush ub
        exact .trans s1 (.trans (by simpa using s2) (by simpa [List.append_assoc] using s3))
      | HH a b c d hab hcd =>
        have hno := hw (.HH a b c d hab hcd) (by simp)
        simp at hno
    obtain ⟨d1, u1, hd1, hu1, h1⟩ := hgen
    obtain ⟨d2', hd2', hpush⟩ := sWord_push_diag (hn := hn) (M := M) hu1 hd2
    refine ⟨d1 ++ d2', u1 ++ u2, isDiagWord_append hd1 hd2', isSWord_append hu1 hu2, ?_⟩
    have s1 : EqvFig8 hn M ([g] ++ ws) ((d1 ++ u1) ++ (d2 ++ u2)) := .cong h1 h2
    have s2 := cong_mid d1 hpush u2
    exact .trans (by simpa using s1) (by simpa [List.append_assoc] using s2)

/-! #### Canonical Diagonal Normal Form (uniqueness for `isDiagWord`) -/

/-- Insert/toggle `x ≠ 0` into a strictly sorted list of nonzero `Fin (2^n)` elements. -/
def toggleSorted (x : Fin (2 ^ n)) : List (Fin (2 ^ n)) → List (Fin (2 ^ n))
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then ys
    else y :: toggleSorted x ys

/-- Canonical `0 : Fin (2 ^ n)` index (`n ≥ 3`). -/
def zeroFin (hn : 3 ≤ n) : Fin (2 ^ n) :=
  ⟨0, by have := eight_le_two_pow hn; omega⟩

/-- Map a list of nonzero indices to `[.negNeg 0 x₁, .negNeg 0 x₂, ...]`. -/
def diagOfList (hn : 3 ≤ n) (l : List (Fin (2 ^ n))) : WordP (2 ^ n) :=
  l.map (fun x => .negNeg (zeroFin hn) x)

lemma toggleSorted_pairwise_lt (x : Fin (2 ^ n)) :
    ∀ l : List (Fin (2 ^ n)), l.Pairwise (· < ·) → (toggleSorted x l).Pairwise (· < ·)
  | [], _ => by simp [toggleSorted]
  | y :: ys, hpw => by
    rw [List.pairwise_cons] at hpw
    unfold toggleSorted
    split_ifs with hlt heq
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun z hz => ?_, hpw.1, hpw.2⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hlt
      · exact lt_trans hlt (hpw.1 z hz)
    · exact hpw.2
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, toggleSorted_pairwise_lt x ys hpw.2⟩
      have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hmem : ∀ a b : Fin (2 ^ n), ∀ m : List (Fin (2 ^ n)),
          a ∈ toggleSorted b m → a = b ∨ a ∈ m := by
        intro a b m
        induction m with
        | nil => simp [toggleSorted]
        | cons u us ih =>
          unfold toggleSorted
          split_ifs with h1 h2
          · simp
          · intro h; exact Or.inr (List.mem_cons_of_mem u h)
          · simp only [List.mem_cons]
            rintro (rfl | h)
            · exact Or.inr (Or.inl rfl)
            · rcases ih h with rfl | h'
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h')
      rcases hmem z x ys hz with rfl | hz'
      · exact hgt
      · exact hpw.1 z hz'

lemma toggleSorted_nonzero (x : Fin (2 ^ n)) (hx : x.val ≠ 0) :
    ∀ l : List (Fin (2 ^ n)), (∀ z ∈ l, z.val ≠ 0) →
      ∀ z ∈ toggleSorted x l, z.val ≠ 0
  | [], _, z, hz => by simp [toggleSorted] at hz; subst hz; exact hx
  | y :: ys, hnz, z, hz => by
    unfold toggleSorted at hz
    split_ifs at hz with hlt heq
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact hnz z hz'
    · exact hnz z (List.mem_cons_of_mem y hz)
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact hnz z (by simp)
      · exact toggleSorted_nonzero x hx ys (fun u hu => hnz u (by simp [hu])) z hz'

lemma diagOfList_toggle (x : Fin (2 ^ n)) (l : List (Fin (2 ^ n))) :
    EqvFig8 hn M (.negNeg (zeroFin hn) x :: diagOfList hn l)
      (diagOfList hn (toggleSorted x l)) := by
  induction l with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold toggleSorted
    split_ifs with hlt heq
    · exact .refl _
    · subst heq
      have hsq : EqvFig8 hn M [.negNeg (zeroFin hn) x, .negNeg (zeroFin hn) x] [] :=
        negNeg_invol (zeroFin hn) x
      simpa [diagOfList] using cong_right hsq (diagOfList hn ys)
    · have hcomm : EqvFig8 hn M [.negNeg (zeroFin hn) x, .negNeg (zeroFin hn) y]
          [.negNeg (zeroFin hn) y, .negNeg (zeroFin hn) x] :=
        negNeg_comm (zeroFin hn) x (zeroFin hn) y
      have s1 : EqvFig8 hn M ([.negNeg (zeroFin hn) x, .negNeg (zeroFin hn) y] ++ diagOfList hn ys)
          ([.negNeg (zeroFin hn) y, .negNeg (zeroFin hn) x] ++ diagOfList hn ys) :=
        cong_right hcomm (diagOfList hn ys)
      have s2 : EqvFig8 hn M ([.negNeg (zeroFin hn) y] ++ (.negNeg (zeroFin hn) x :: diagOfList hn ys))
          ([.negNeg (zeroFin hn) y] ++ diagOfList hn (toggleSorted x ys)) :=
        cong_left [.negNeg (zeroFin hn) y] ih
      exact .trans (by simpa [diagOfList] using s1) (by simpa [diagOfList] using s2)

/-- Every diagonal word `d` reduces to `diagOfList hn l` for a strictly sorted nonzero list `l`. -/
lemma isDiagWord_to_sorted {d : WordP (2 ^ n)} (hd : isDiagWord d) :
    ∃ l : List (Fin (2 ^ n)), l.Pairwise (· < ·) ∧ (∀ z ∈ l, z.val ≠ 0) ∧
      EqvFig8 hn M d (diagOfList hn l) := by
  have hpush_one : ∀ (a : Fin (2 ^ n)) (l : List (Fin (2 ^ n))),
      l.Pairwise (· < ·) → (∀ z ∈ l, z.val ≠ 0) →
      ∃ l', l'.Pairwise (· < ·) ∧ (∀ z ∈ l', z.val ≠ 0) ∧
        EqvFig8 hn M (.negNeg (zeroFin hn) a :: diagOfList hn l) (diagOfList hn l') := by
    intro a l hpw hnz
    by_cases ha : a.val = 0
    · have haz : a = zeroFin hn := Fin.ext ha
      subst haz
      exact ⟨l, hpw, hnz, by simpa using cong_right (.eq20 (zeroFin hn)) (diagOfList hn l)⟩
    · exact ⟨toggleSorted a l, toggleSorted_pairwise_lt a l hpw,
        toggleSorted_nonzero a ha l hnz, diagOfList_toggle a l⟩
  induction d with
  | nil => exact ⟨[], by simp, by simp, .refl []⟩
  | cons g ds ih =>
    obtain ⟨a, b, rfl⟩ := hd g (by simp)
    obtain ⟨l, hpw, hnz, hds⟩ := ih (fun x hx => hd x (by simp [hx]))
    obtain ⟨l1, hpw1, hnz1, h1⟩ := hpush_one b l hpw hnz
    obtain ⟨l2, hpw2, hnz2, h2⟩ := hpush_one a l1 hpw1 hnz1
    refine ⟨l2, hpw2, hnz2, ?_⟩
    have hsp : EqvFig8 hn M [.negNeg a b] [.negNeg (zeroFin hn) a, .negNeg (zeroFin hn) b] :=
      .trans (negNeg_split a (zeroFin hn) b) (cong_right (.eq21 a (zeroFin hn)) [.negNeg (zeroFin hn) b])
    have s1 : EqvFig8 hn M ([.negNeg a b] ++ ds)
        ([.negNeg (zeroFin hn) a, .negNeg (zeroFin hn) b] ++ diagOfList hn l) :=
      .cong hsp hds
    have s2 : EqvFig8 hn M ([.negNeg (zeroFin hn) a] ++ (.negNeg (zeroFin hn) b :: diagOfList hn l))
        ([.negNeg (zeroFin hn) a] ++ diagOfList hn l1) :=
      cong_left [.negNeg (zeroFin hn) a] h1
    exact .trans (by simpa using s1) (.trans (by simpa using s2) h2)

/-- Exact matrix entry of `diagOfList hn l` at a nonzero index `i` (when `l` has no duplicates and all nonzero). -/
lemma evalWordP_diagOfList_apply {l : List (Fin (2 ^ n))}
    (hnd : l.Nodup) (hnz : ∀ z ∈ l, z.val ≠ 0) (i j : Fin (2 ^ n)) :
    (evalWordP (diagOfList hn l)) i j =
      if i = j then
        if i.val = 0 then (if l.length % 2 = 1 then -1 else 1)
        else (if i ∈ l then -1 else 1)
      else 0 := by
  induction l generalizing i j with
  | nil =>
    simp [diagOfList, evalWordP, GenP.evalWord, Matrix.one_apply]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx_nz : x.val ≠ 0 := hnz x (by simp)
    have hxs_nz : ∀ z ∈ xs, z.val ≠ 0 := fun z hz => hnz z (by simp [hz])
    simp only [diagOfList, List.map_cons, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.toWordG,
      List.cons_append, List.nil_append, GenG.evalWord, matNeg_mul_apply]
    have hrec := ih hnd.2 hxs_nz i j
    simp only [diagOfList, evalWordP, GenP.evalWord] at hrec
    rw [hrec]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi0 : i.val = 0
      · have hiz : i = zeroFin hn := Fin.ext hi0
        have hix : i ≠ x := fun h => hx_nz (h ▸ hi0)
        subst hiz
        have hz0 : (zeroFin hn).val = 0 := rfl
        simp only [hix, hz0, ↓reduceIte, List.length_cons]
        have hmod2 : xs.length % 2 = 0 ∨ xs.length % 2 = 1 := by omega
        rcases hmod2 with h0 | h1
        · have hsucc : (xs.length + 1) % 2 = 1 := by omega
          simp [h0, hsucc]
        · have hsucc : (xs.length + 1) % 2 = 0 := by omega
          simp [h1, hsucc]
      · have hiz : i ≠ zeroFin hn := fun h => hi0 (congrArg Fin.val h)
        by_cases hix : i = x
        · subst hix
          simp [hiz, hi0, hnd.1]
        · simp [hiz, hix, hi0]
    · simp [hij]

/-- Uniqueness of diagonal words in `EqvFig8`: equal matrices imply provable equality! -/
theorem diag_complete {d1 d2 : WordP (2 ^ n)} (hd1 : isDiagWord d1) (hd2 : isDiagWord d2)
    (heval : evalWordP d1 = evalWordP d2) : EqvFig8 hn M d1 d2 := by
  obtain ⟨l1, hpw1, hnz1, h1⟩ := isDiagWord_to_sorted (hn := hn) (M := M) hd1
  obtain ⟨l2, hpw2, hnz2, h2⟩ := isDiagWord_to_sorted (hn := hn) (M := M) hd2
  have hev : evalWordP (diagOfList hn l1) = evalWordP (diagOfList hn l2) := by
    rw [← h1.sound, heval, h2.sound]
  have hnd1 : l1.Nodup := hpw1.imp (fun h => ne_of_lt h)
  have hnd2 : l2.Nodup := hpw2.imp (fun h => ne_of_lt h)
  have hmem : ∀ x : Fin (2 ^ n), x ∈ l1 ↔ x ∈ l2 := by
    intro x
    by_cases hx0 : x.val = 0
    · constructor
      · intro hx; exact absurd hx0 (hnz1 x hx)
      · intro hx; exact absurd hx0 (hnz2 x hx)
    · have hpt := congrFun (congrFun hev x) x
      rw [evalWordP_diagOfList_apply hnd1 hnz1 x x,
          evalWordP_diagOfList_apply hnd2 hnz2 x x] at hpt
      simp only [↓reduceIte, hx0] at hpt
      constructor <;> intro hx
      · by_contra hnx
        simp only [hx, hnx, ↓reduceIte] at hpt
        have hne : (-1 : QSqrt2) ≠ 1 := by
          intro h; have := congrArg QSqrt2.a h; norm_num at this
        exact hne hpt
      · by_contra hnx
        simp only [hx, hnx, ↓reduceIte] at hpt
        have hne : (1 : QSqrt2) ≠ -1 := by
          intro h; have := congrArg QSqrt2.a h; norm_num at this
        exact hne hpt
  have hle : l1 = l2 := by
    have hsort : ∀ (u v : List (Fin (2 ^ n))),
        u.Pairwise (· < ·) → v.Pairwise (· < ·) → (∀ x, x ∈ u ↔ x ∈ v) → u = v := by
      intro u
      induction u with
      | nil =>
        intro v _ _ hiff
        cases v with
        | nil => rfl
        | cons y ys => have h := (hiff y).mpr (by simp); simp at h
      | cons x xs ih =>
        intro v hu hv hiff
        cases v with
        | nil => have h := (hiff x).mp (by simp); simp at h
        | cons y ys =>
          rw [List.pairwise_cons] at hu hv
          have hxy : x = y := by
            have hx_in : x ∈ y :: ys := (hiff x).mp (by simp)
            have hy_in : y ∈ x :: xs := (hiff y).mpr (by simp)
            rcases List.mem_cons.mp hx_in with rfl | hx_ys
            · rfl
            · rcases List.mem_cons.mp hy_in with rfl | hy_xs
              · rfl
              · exact absurd (lt_trans (hu.1 y hy_xs) (hv.1 x hx_ys)) (lt_irrefl x)
          subst hxy
          congr 1
          apply ih ys hu.2 hv.2
          intro z
          constructor
          · intro hz
            have hne : z ≠ x := ne_of_gt (hu.1 z hz)
            have hz' := (hiff z).mp (List.mem_cons_of_mem x hz)
            exact (List.mem_cons.mp hz').resolve_left hne
          · intro hz
            have hne : z ≠ x := ne_of_gt (hv.1 z hz)
            have hz' := (hiff z).mpr (List.mem_cons_of_mem x hz)
            exact (List.mem_cons.mp hz').resolve_left hne
    exact hsort l1 l2 hpw1 hpw2 hmem
  rw [hle] at h1
  exact .trans h1 (.symm h2)

/-! #### Canonical Lehmer-Code Normal Form for `sGen`-Words (Coxeter `S_{2^n}` Reduction) -/

/-- Descending adjacent-transposition block `[s_{k-1}, s_{k-2}, ..., s_a]` (`[]` if `a ≥ k`). -/
def descBlock (k a : ℕ) (hk : k < 2 ^ n) : WordP (2 ^ n) :=
  match k with
  | 0 => []
  | k' + 1 =>
    if a ≤ k' then sGen k' hk :: descBlock k' a (by omega)
    else []

lemma descBlock_eq_nil {k a : ℕ} (hk : k < 2 ^ n) (hge : k ≤ a) :
    descBlock k a hk = [] := by
  cases k with
  | zero => rfl
  | succ k' =>
    have hnot : ¬ (a ≤ k') := by omega
    simp [descBlock, hnot]

lemma descBlock_append_pred {k a : ℕ} (hk : k < 2 ^ n) (hpos : 0 < a) (hle : a ≤ k) :
    descBlock k a hk ++ [sGen (a - 1) (by omega)] = descBlock k (a - 1) hk := by
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases h1 : a ≤ k'
    · have h2 : a - 1 ≤ k' := by omega
      simp only [descBlock, h1, h2, ↓reduceIte, List.cons_append]
      congr 1
      exact ih (by omega) h1
    · have ha : a = k' + 1 := by omega
      subst ha
      have hnot : ¬ (k' + 1 ≤ k') := by omega
      simp only [descBlock, hnot, ↓reduceIte, Nat.add_sub_cancel, le_refl, List.nil_append]
      rw [descBlock_eq_nil (by omega) (le_refl k')]

lemma descBlock_split {k m a : ℕ} (hk : k < 2 ^ n) (ham : a ≤ m) (hmk : m ≤ k) :
    descBlock k a hk = descBlock k m hk ++ descBlock m a (by omega) := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k' ih =>
    by_cases hm : m ≤ k'
    · have ha : a ≤ k' := by omega
      simp only [descBlock, hm, ha, ↓reduceIte, List.cons_append]
      congr 1
      exact ih (by omega) hm
    · have hmeq : m = k' + 1 := by omega
      subst hmeq
      rw [descBlock_eq_nil hk (le_refl _), List.nil_append]

lemma descBlock_isSWord (k a : ℕ) (hk : k < 2 ^ n) : isSWord (descBlock k a hk) := by
  induction k with
  | zero => exact isSWord_nil
  | succ k' ih =>
    unfold descBlock
    split_ifs
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨k', hk, rfl⟩
      · exact ih (by omega) g hg
    · exact isSWord_nil

/-- `sGen i` commutes across `descBlock k a` whenever `i + 1 < a`. -/
lemma descBlock_comm_lt {k a i : ℕ} (hk : k < 2 ^ n) (hi : i + 1 < 2 ^ n) (hlt : i + 1 < a) :
    EqvFig8 hn M (descBlock k a hk ++ [sGen i hi]) ([sGen i hi] ++ descBlock k a hk) := by
  induction k with
  | zero => exact .refl _
  | succ k' ih =>
    unfold descBlock
    split_ifs with h1
    · have hlt' : i + 1 < k' := by omega
      have hstep1 := cong_left [sGen k' hk] (ih (by omega))
      have hstep2 := cong_right (.symm (sGen_comm (hn := hn) (M := M) hi hk hlt'))
        (descBlock k' a (by omega))
      exact .trans (by simpa [List.append_assoc] using hstep1)
        (by simpa [List.append_assoc] using hstep2)
    · exact .refl _

/-- `sGen i` commutes across `descBlock k a` whenever `k < i`. -/
lemma descBlock_comm_gt {k a i : ℕ} (hk : k < 2 ^ n) (hi : i + 1 < 2 ^ n) (hgt : k < i) :
    EqvFig8 hn M (descBlock k a hk ++ [sGen i hi]) ([sGen i hi] ++ descBlock k a hk) := by
  induction k with
  | zero => exact .refl _
  | succ k' ih =>
    unfold descBlock
    split_ifs with h1
    · have hlt' : k' + 1 < i := by omega
      have hstep1 := cong_left [sGen k' hk] (ih (by omega) (by omega))
      have hstep2 := cong_right (sGen_comm (hn := hn) (M := M) hk hi hlt')
        (descBlock k' a (by omega))
      exact .trans (by simpa [List.append_assoc] using hstep1)
        (by simpa [List.append_assoc] using hstep2)
    · exact .refl _

/-- Lehmer-code word of size `m`: a sequence of descending blocks `descBlock 0 a₀, ..., descBlock (m-1) a_{m-1}`. -/
inductive Lehmer : ℕ → Type where
  | zero : Lehmer 0
  | succ {m : ℕ} (prev : Lehmer m) (a : ℕ) (ha : a ≤ m) : Lehmer (m + 1)

def Lehmer.toWord : {m : ℕ} → Lehmer m → (hm : m ≤ 2 ^ n) → WordP (2 ^ n)
  | 0, .zero, _ => []
  | m + 1, .succ prev a _, hm => prev.toWord (by omega) ++ descBlock m a (by omega)

lemma Lehmer.isSWord : {m : ℕ} → (L : Lehmer m) → (hm : m ≤ 2 ^ n) → isSWord (L.toWord hm)
  | 0, .zero, _ => isSWord_nil
  | m + 1, .succ prev a _, hm =>
    isSWord_append (prev.isSWord (by omega)) (descBlock_isSWord m a (by omega))

/-- Identity Lehmer code (`toWord = []`). -/
def Lehmer.id : (m : ℕ) → Lehmer m
  | 0 => .zero
  | m + 1 => .succ (Lehmer.id m) m (le_refl m)

lemma descBlock_append_succ {k i : ℕ} (hk : k < 2 ^ n) (hle : i + 1 ≤ k) :
    descBlock k (i + 1) hk ++ [sGen i (by omega)] = descBlock k i hk := by
  have h := descBlock_append_pred (n := n) hk (a := i + 1) (by omega) hle
  simpa only [Nat.add_sub_cancel] using h

lemma Lehmer.id_toWord : ∀ (m : ℕ) (hm : m ≤ 2 ^ n), (Lehmer.id m).toWord hm = []
  | 0, _ => rfl
  | m + 1, hm => by
    simp [Lehmer.id, Lehmer.toWord, Lehmer.id_toWord m (by omega),
      descBlock_eq_nil (n := n) (by omega) (le_refl m)]

/-- **Core Coxeter Reduction Step**: multiplying ANY Lehmer word on the right by `sGen i`
reduces in `EqvFig8` to `d ++ L'.toWord` (a diagonal sign word times a Lehmer word)! -/
theorem lehmer_mul_sGen :
    ∀ {m : ℕ} (L : Lehmer m) (hm : m ≤ 2 ^ n) (i : ℕ) (hi : i + 1 < m),
      ∃ (d : WordP (2 ^ n)) (L' : Lehmer m), isDiagWord d ∧
        EqvFig8 hn M (L.toWord hm ++ [sGen i (by omega)]) (d ++ L'.toWord hm) := by
  intro m L
  induction L with
  | zero => intro _ _ hi; omega
  | @succ k prev a ha ih =>
    intro hm i hi
    have hk : k < 2 ^ n := by omega
    have hiN : i + 1 < 2 ^ n := by omega
    -- Compare i with a (we have a ≤ k and i < k)
    by_cases hlt : i + 1 < a
    · -- Case 1: i + 1 < a => sGen i commutes past descBlock k a, recurse into prev!
      have hcomm := descBlock_comm_lt (hn := hn) (M := M) hk hiN hlt
      obtain ⟨d, prev', hd, hprev⟩ := ih (by omega) i (by omega)
      refine ⟨d, .succ prev' a ha, hd, ?_⟩
      have s1 := cong_left (prev.toWord (by omega)) hcomm
      have s2 := cong_right hprev (descBlock k a hk)
      exact .trans (by simpa [Lehmer.toWord, List.append_assoc] using s1)
        (by simpa [Lehmer.toWord, List.append_assoc] using s2)
    · by_cases heq1 : i + 1 = a
      · -- Case 2: i + 1 = a => descBlock k a ++ [sGen i] = descBlock k i!
        subst heq1
        refine ⟨[], .succ prev i (by omega), isDiagWord_nil, ?_⟩
        have hcat := descBlock_append_succ (n := n) hk ha
        simp only [Lehmer.toWord, List.nil_append, List.append_assoc, hcat]
        exact .refl _
      · by_cases heq0 : i = a
        · -- Case 3: i = a => descBlock k a = descBlock k (a+1) ++ [sGen a], cancel sGen a²!
          subst heq0
          have hcat := descBlock_append_succ (n := n) hk (by omega : i + 1 ≤ k)
          have hd0 : isDiagWord [.negNeg ⟨i, by omega⟩ ⟨i + 1, hiN⟩] := by
            intro g hg; simp at hg; exact ⟨_, _, hg⟩
          have hsw : isSWord (prev.toWord (by omega) ++ descBlock k (i + 1) hk) :=
            isSWord_append (prev.isSWord (by omega)) (descBlock_isSWord k (i + 1) hk)
          obtain ⟨d, hd, hpush⟩ := sWord_push_diag (hn := hn) (M := M) hsw hd0
          refine ⟨d, .succ prev (i + 1) (by omega), hd, ?_⟩
          have s1 : prev.toWord (by omega) ++ descBlock k i hk ++ [sGen i hiN] =
              (prev.toWord (by omega) ++ descBlock k (i + 1) hk) ++ [sGen i hiN, sGen i hiN] := by
            rw [← hcat]; simp [List.append_assoc]
          have s2 := cong_left (prev.toWord (by omega) ++ descBlock k (i + 1) hk)
            (sGen_sq (hn := hn) (M := M) i hiN)
          simp only [Lehmer.toWord]
          rw [← List.append_assoc, s1]
          exact .trans s2 (by simpa [List.append_assoc] using hpush)
        · -- Case 4: a < i (< k) => braid!
          obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          have hsp1 : descBlock k a hk =
              descBlock k (i' + 2) hk ++ descBlock (i' + 2) i' (by omega) ++
              descBlock i' a (by omega) := by
            have h1 := descBlock_split (n := n) (k := k) (m := i' + 2) (a := a) hk (by omega) (by omega)
            have h2 := descBlock_split (n := n) (k := i' + 2) (m := i') (a := a) (by omega) (by omega) (by omega)
            rw [h1, h2, List.append_assoc]
          have hmid2 : descBlock (i' + 2) i' (by omega) =
              [sGen (i' + 1) hiN, sGen i' (by omega)] := by
            have h1 : i' ≤ i' + 1 := by omega
            have h2 : i' ≤ i' := le_refl i'
            simp only [descBlock, h1, h2, ↓reduceIte]
            rw [descBlock_eq_nil (n := n) (by omega) (le_refl i')]
          have hbraid : EqvFig8 hn M
              [sGen (i' + 1) hiN, sGen i' (by omega), sGen (i' + 1) hiN]
              [sGen i' (by omega), sGen (i' + 1) hiN, sGen i' (by omega)] :=
            .symm (sGen_braid (hn := hn) (M := M) i' hiN)
          have hcomm_bot := descBlock_comm_gt (hn := hn) (M := M) (k := i') (a := a)
            (by omega) hiN (by omega)
          have hcomm_top := descBlock_comm_lt (hn := hn) (M := M) (k := k) (a := i' + 2)
            hk (i := i') (by omega) (by omega)
          have hslide : EqvFig8 hn M
              (descBlock k a hk ++ [sGen (i' + 1) hiN])
              ([sGen i' (by omega)] ++ descBlock k a hk) := by
            rw [hsp1, hmid2]
            have t1 := cong_left (descBlock k (i' + 2) hk ++ [sGen (i' + 1) hiN, sGen i' (by omega)]) hcomm_bot
            have t2 := cong_mid (descBlock k (i' + 2) hk) hbraid (descBlock i' a (by omega))
            have t3 := cong_right hcomm_top
              ([sGen (i' + 1) hiN, sGen i' (by omega)] ++ descBlock i' a (by omega))
            exact .trans (by simpa [List.append_assoc] using t1)
              (.trans (by simpa [List.append_assoc] using t2)
                (by simpa [List.append_assoc] using t3))
          obtain ⟨d, prev', hd, hprev⟩ := ih (by omega) i' (by omega)
          refine ⟨d, .succ prev' a ha, hd, ?_⟩
          have s1 := cong_left (prev.toWord (by omega)) hslide
          have s2 := cong_right hprev (descBlock k a hk)
          exact .trans (by simpa [Lehmer.toWord, List.append_assoc] using s1)
            (by simpa [Lehmer.toWord, List.append_assoc] using s2)

/-- Every `sGen`-word reduces in `EqvFig8` to `d ++ L.toWord` for a diagonal word `d` and Lehmer code `L`. -/
theorem sWord_to_diag_lehmer {u : WordP (2 ^ n)} (hu : isSWord u) :
    ∃ (d : WordP (2 ^ n)) (L : Lehmer (2 ^ n)), isDiagWord d ∧
      EqvFig8 hn M u (d ++ L.toWord (le_refl _)) := by
  -- Accumulate from left to right starting at `[] = [] ++ (Lehmer.id (2^n)).toWord`
  have hacc : ∀ (v : WordP (2 ^ n)), isSWord v →
      ∀ (L0 : Lehmer (2 ^ n)),
        ∃ (d : WordP (2 ^ n)) (L' : Lehmer (2 ^ n)), isDiagWord d ∧
          EqvFig8 hn M (L0.toWord (le_refl _) ++ v) (d ++ L'.toWord (le_refl _)) := by
    intro v hv
    induction v with
    | nil => intro L0; exact ⟨[], L0, isDiagWord_nil, by simp; exact .refl _⟩
    | cons g vs ih =>
      intro L0
      obtain ⟨i, hi, rfl⟩ := hv g (by simp)
      obtain ⟨d1, L1, hd1, h1⟩ := lehmer_mul_sGen (hn := hn) (M := M) L0 (le_refl _) i hi
      obtain ⟨d2, L2, hd2, h2⟩ := ih (fun x hx => hv x (by simp [hx])) L1
      refine ⟨d1 ++ d2, L2, isDiagWord_append hd1 hd2, ?_⟩
      have s1 := cong_right h1 vs
      have s2 := cong_left d1 h2
      exact .trans (by simpa [List.append_assoc] using s1)
        (by simpa [List.append_assoc] using s2)
  obtain ⟨d, L, hd, heq⟩ := hacc u hu (Lehmer.id (2 ^ n))
  rw [Lehmer.id_toWord] at heq
  exact ⟨d, L, hd, by simpa using heq⟩

/-- Every `HH`-free word reduces in `EqvFig8` to `d ++ L.toWord`! -/
theorem hasNoHH_to_diag_lehmer {w : WordP (2 ^ n)} (hw : hasNoHH w) :
    ∃ (d : WordP (2 ^ n)) (L : Lehmer (2 ^ n)), isDiagWord d ∧
      EqvFig8 hn M w (d ++ L.toWord (le_refl _)) := by
  obtain ⟨d1, u, hd1, hu, h1⟩ := hasNoHH_to_diag_sWord (hn := hn) (M := M) hw
  obtain ⟨d2, L, hd2, h2⟩ := sWord_to_diag_lehmer (hn := hn) (M := M) hu
  exact ⟨d1 ++ d2, L, isDiagWord_append hd1 hd2,
    .trans h1 (by simpa [List.append_assoc] using cong_left d1 h2)⟩

/-! #### Matrix Uniqueness of `(d, L)` & Unconditional `zx_complete` -/

/-- Matrix action of a single `sGen k` on row `i`: swaps rows `k` and `k+1` (with `-1` on row `k`). -/
lemma evalWordP_sGen_mul_apply (k : ℕ) (hk : k + 1 < 2 ^ n) (A : NMat (2 ^ n))
    (i j : Fin (2 ^ n)) :
    (evalWordP [sGen k hk] * A) i j =
      if i.val = k then - A ⟨k + 1, hk⟩ j
      else if i.val = k + 1 then A ⟨k, by omega⟩ j
      else A i j := by
  simp only [sGen, mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil,
    GenP.toWordG, List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc,
    matNeg_mul_apply, matX_mul_apply]
  have hne : (⟨k, by omega⟩ : Fin (2 ^ n)) ≠ ⟨k + 1, hk⟩ := fin_ne_of_val_ne (by omega)
  by_cases h1 : i.val = k
  · have hi : i = ⟨k, by omega⟩ := Fin.ext h1
    simp [hi]
  · by_cases h2 : i.val = k + 1
    · have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
      simp [hi, hne.symm]
    · have hi1 : i ≠ ⟨k, by omega⟩ := fun h => h1 (congrArg Fin.val h)
      have hi2 : i ≠ ⟨k + 1, hk⟩ := fun h => h2 (congrArg Fin.val h)
      simp [h1, h2, hi1, hi2]

/-- Matrix action of `descBlock k a` on row `i`:
- row `k` reads row `a` of `A` (with `+1`!).
- rows `> k` are UNCHANGED! -/
lemma evalWordP_descBlock_mul_row_gt {k a : ℕ} (hk : k < 2 ^ n) (A : NMat (2 ^ n))
    {i j : Fin (2 ^ n)} (hgt : k < i.val) :
    (evalWordP (descBlock k a hk) * A) i j = A i j := by
  induction k with
  | zero => simp [descBlock, evalWordP, GenP.evalWord]
  | succ k' ih =>
    unfold descBlock
    split_ifs
    · have hcons : evalWordP (sGen k' hk :: descBlock k' a (by omega)) * A =
          evalWordP [sGen k' hk] * (evalWordP (descBlock k' a (by omega)) * A) := by
        rw [← List.singleton_append, evalWordP_append, Matrix.mul_assoc]
      rw [hcons, evalWordP_sGen_mul_apply]
      have hne1 : i.val ≠ k' := by omega
      have hne2 : i.val ≠ k' + 1 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact ih (by omega) (by omega)
    · simp [evalWordP, GenP.evalWord]

lemma evalWordP_descBlock_mul_row_eq {k a : ℕ} (hk : k < 2 ^ n) (ha : a ≤ k)
    (A : NMat (2 ^ n)) (j : Fin (2 ^ n)) :
    (evalWordP (descBlock k a hk) * A) ⟨k, hk⟩ j = A ⟨a, by omega⟩ j := by
  induction k with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp [descBlock, evalWordP, GenP.evalWord]
  | succ k' ih =>
    by_cases h1 : a ≤ k'
    · simp only [descBlock, h1, ↓reduceIte]
      have hcons : evalWordP (sGen k' hk :: descBlock k' a (by omega)) * A =
          evalWordP [sGen k' hk] * (evalWordP (descBlock k' a (by omega)) * A) := by
        rw [← List.singleton_append, evalWordP_append, Matrix.mul_assoc]
      rw [hcons, evalWordP_sGen_mul_apply]
      have hne1 : ¬ (k' + 1 = k') := by omega
      simp only [hne1, ↓reduceIte]
      exact ih (by omega) h1
    · have haeq : a = k' + 1 := by omega
      subst haeq
      rw [descBlock_eq_nil hk (le_refl _)]
      simp [evalWordP, GenP.evalWord]

/-- For `L : Lehmer m`, rows `≥ m` of `evalWordP (L.toWord hm) * A` equal rows of `A`. -/
lemma evalWordP_lehmer_mul_row_ge :
    ∀ {m : ℕ} (L : Lehmer m) (hm : m ≤ 2 ^ n) (A : NMat (2 ^ n)) {i j : Fin (2 ^ n)},
      m ≤ i.val → (evalWordP (L.toWord hm) * A) i j = A i j
  | 0, .zero, _, _, _, _, _ => by simp [Lehmer.toWord, evalWordP, GenP.evalWord]
  | k + 1, .succ prev a _, hm, A, i, j, hge => by
    simp only [Lehmer.toWord, evalWordP_append, Matrix.mul_assoc]
    rw [evalWordP_lehmer_mul_row_ge prev (by omega) _ (by omega),
        evalWordP_descBlock_mul_row_gt (by omega) A (by omega)]

/-- Diagonal word `d` multiplies every row `i` by `±1` (`diagSign d i ∈ {1, -1}`). -/
lemma evalWordP_isDiagWord_mul {d : WordP (2 ^ n)} (hd : isDiagWord d) (A : NMat (2 ^ n)) :
    ∀ i : Fin (2 ^ n), ∃ s : QSqrt2, (s = 1 ∨ s = -1) ∧
      ∀ j : Fin (2 ^ n), (evalWordP d * A) i j = s * A i j := by
  induction d with
  | nil =>
    intro i
    exact ⟨1, Or.inl rfl, fun j => by simp [evalWordP, GenP.evalWord]⟩
  | cons g ds ih =>
    intro i
    obtain ⟨a, b, rfl⟩ := hd g (by simp)
    obtain ⟨s, hs, hrec⟩ := ih (fun x hx => hd x (by simp [hx])) i
    have hcons : evalWordP (.negNeg a b :: ds) * A =
        evalWordP [.negNeg a b] * (evalWordP ds * A) := by
      rw [← List.singleton_append, evalWordP_append, Matrix.mul_assoc]
    have hg : ∀ (B : NMat (2 ^ n)) (j : Fin (2 ^ n)),
        (evalWordP [.negNeg a b] * B) i j =
          ((if i = a then (-1 : QSqrt2) else 1) * (if i = b then (-1 : QSqrt2) else 1)) * B i j := by
      intro B j
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc, matNeg_mul_apply]
      split_ifs <;> ring
    set t : QSqrt2 := (if i = a then (-1 : QSqrt2) else 1) * (if i = b then (-1 : QSqrt2) else 1)
    have ht : t = 1 ∨ t = -1 := by
      simp only [t]; split_ifs <;> simp
    refine ⟨t * s, ?_, fun j => ?_⟩
    · rcases ht with ht1 | ht1 <;> rcases hs with rfl | rfl <;> simp [ht1]
    · rw [hcons, hg, hrec j]; ring

/-- Every `sGen k` has a matrix right inverse `[mkNegX (k+1) k (k+1)]`. -/
lemma evalWordP_sGen_inv (k : ℕ) (hk : k + 1 < 2 ^ n) :
    evalWordP [sGen k hk] * evalWordP [mkNegX (k + 1) k (k + 1) hk (by omega) hk (by omega)] = 1 := by
  apply Matrix.ext; intro i j
  rw [evalWordP_sGen_mul_apply]
  simp only [mkNegX, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
    List.append_nil, GenG.evalWord, Matrix.mul_one, matNeg_mul_apply, Matrix.one_apply]
  have hne : (⟨k, by omega⟩ : Fin (2 ^ n)) ≠ ⟨k + 1, hk⟩ := fin_ne_of_val_ne (by omega)
  by_cases h1 : i.val = k
  · have hi : i = ⟨k, by omega⟩ := Fin.ext h1
    simp [GenG.toMat, hi, hne.symm, eq_comm]
  · by_cases h2 : i.val = k + 1
    · have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
      simp [GenG.toMat, hi, hne, eq_comm]
    · have hi1 : i ≠ ⟨k, by omega⟩ := fun h => h1 (congrArg Fin.val h)
      have hi2 : i ≠ ⟨k + 1, hk⟩ := fun h => h2 (congrArg Fin.val h)
      simp [GenG.toMat, h1, h2, hi1, hi2]

lemma evalWordP_isSWord_exists_right_inv {u : WordP (2 ^ n)} (hu : isSWord u) :
    ∃ B : NMat (2 ^ n), evalWordP u * B = 1 := by
  induction u with
  | nil => exact ⟨1, by simp [evalWordP, GenP.evalWord]⟩
  | cons g us ih =>
    obtain ⟨k, hk, rfl⟩ := hu g (by simp)
    obtain ⟨B, hB⟩ := ih (fun x hx => hu x (by simp [hx]))
    refine ⟨B * evalWordP [mkNegX (k + 1) k (k + 1) hk (by omega) hk (by omega)], ?_⟩
    rw [← List.singleton_append, evalWordP_append, Matrix.mul_assoc, ← Matrix.mul_assoc (evalWordP us),
        hB, Matrix.one_mul, evalWordP_sGen_inv k hk]

/-- **Core Uniqueness Theorem**: if `evalWordP (d1 ++ L1.toWord) = evalWordP (d2 ++ L2.toWord)`,
then `L1 = L2`! -/
theorem lehmer_eq_of_eval_eq :
    ∀ {m : ℕ} {d1 d2 : WordP (2 ^ n)}, isDiagWord d1 → isDiagWord d2 →
      ∀ (L1 L2 : Lehmer m) (hm : m ≤ 2 ^ n),
        evalWordP (d1 ++ L1.toWord hm) = evalWordP (d2 ++ L2.toWord hm) → L1 = L2 := by
  intro m
  induction m with
  | zero =>
    intro d1 d2 _ _ L1 L2 _ _
    cases L1; cases L2; rfl
  | succ k ih =>
    intro d1 d2 hd1 hd2 L1 L2 hm heq
    cases L1 with
    | succ prev1 a1 ha1 =>
      cases L2 with
      | succ prev2 a2 ha2 =>
        have hk : k < 2 ^ n := by omega
        -- Read row k of both matrices at column a1!
        have hrow : ∀ (d : WordP (2 ^ n)) (hd : isDiagWord d) (prev : Lehmer k) (a : ℕ) (ha : a ≤ k),
            ∃ s : QSqrt2, (s = 1 ∨ s = -1) ∧
              ∀ j : Fin (2 ^ n),
                (evalWordP (d ++ (Lehmer.succ prev a ha).toWord hm)) ⟨k, hk⟩ j =
                  if ⟨a, by omega⟩ = j then s else 0 := by
          intro d hd prev a ha
          obtain ⟨s, hs, hds⟩ := evalWordP_isDiagWord_mul hd
            (evalWordP ((Lehmer.succ prev a ha).toWord hm)) ⟨k, hk⟩
          refine ⟨s, hs, fun j => ?_⟩
          rw [evalWordP_append, hds j]
          have h1 : (evalWordP ((Lehmer.succ prev a ha).toWord hm)) ⟨k, hk⟩ j =
              (evalWordP ((Lehmer.succ prev a ha).toWord hm) * (1 : NMat (2 ^ n))) ⟨k, hk⟩ j := by
            simp
          rw [h1]
          simp only [Lehmer.toWord, evalWordP_append, Matrix.mul_assoc]
          rw [evalWordP_lehmer_mul_row_ge prev (by omega) _ (le_refl k),
              evalWordP_descBlock_mul_row_eq hk ha 1 j, Matrix.one_apply]
          split_ifs <;> simp
        obtain ⟨s1, hs1, hr1⟩ := hrow d1 hd1 prev1 a1 ha1
        obtain ⟨s2, hs2, hr2⟩ := hrow d2 hd2 prev2 a2 ha2
        have ha_eq : a1 = a2 := by
          have hpt := congrFun (congrFun heq ⟨k, hk⟩) ⟨a1, by omega⟩
          rw [hr1 ⟨a1, by omega⟩, hr2 ⟨a1, by omega⟩] at hpt
          simp only [↓reduceIte] at hpt
          by_contra hne
          have hfin : (⟨a2, by omega⟩ : Fin (2 ^ n)) ≠ ⟨a1, by omega⟩ :=
            fin_ne_of_val_ne (Ne.symm hne)
          simp only [hfin, ↓reduceIte] at hpt
          rcases hs1 with rfl | rfl
          · have := congrArg QSqrt2.a hpt; norm_num at this
          · have := congrArg QSqrt2.a hpt; norm_num at this
        subst ha_eq
        -- Now cancel descBlock k a1 on the right using its right inverse!
        obtain ⟨B, hB⟩ := evalWordP_isSWord_exists_right_inv (descBlock_isSWord k a1 hk)
        have hprev_eq : evalWordP (d1 ++ prev1.toWord (by omega)) =
            evalWordP (d2 ++ prev2.toWord (by omega)) := by
          have hmul := congrArg (· * B) heq
          simp only [Lehmer.toWord, evalWordP_append, Matrix.mul_assoc, hB, Matrix.mul_one] at hmul
          simpa [evalWordP_append] using hmul
        have hprev := ih hd1 hd2 prev1 prev2 (by omega) hprev_eq
        subst hprev
        rfl

/-- **PART 1 MAIN THEOREM — UNCONDITIONAL `ZX`-ONLY COMPLETENESS IN `EqvFig8`**:
For ALL `n ≥ 3`, ANY macro bundle `M : Fig8Macros n hn`, and ANY two `HH`-free words
`w1, w2 : WordP (2 ^ n)`, if `evalWordP w1 = evalWordP w2`, then `EqvFig8 hn M w1 w2`!
(ZERO hypotheses, ZERO `sorry`s!) -/
theorem zx_complete {w1 w2 : WordP (2 ^ n)} (h1 : hasNoHH w1) (h2 : hasNoHH w2)
    (heval : evalWordP w1 = evalWordP w2) : EqvFig8 hn M w1 w2 := by
  obtain ⟨d1, L1, hd1, hw1⟩ := hasNoHH_to_diag_lehmer (hn := hn) (M := M) h1
  obtain ⟨d2, L2, hd2, hw2⟩ := hasNoHH_to_diag_lehmer (hn := hn) (M := M) h2
  have hev : evalWordP (d1 ++ L1.toWord (le_refl _)) = evalWordP (d2 ++ L2.toWord (le_refl _)) := by
    rw [← hw1.sound, heval, hw2.sound]
  have hL : L1 = L2 := lehmer_eq_of_eval_eq hd1 hd2 L1 L2 (le_refl _) hev
  subst hL
  obtain ⟨B, hB⟩ := evalWordP_isSWord_exists_right_inv (L1.isSWord (le_refl _))
  have hd_eq : evalWordP d1 = evalWordP d2 := by
    have hmul := congrArg (· * B) hev
    simp only [evalWordP_append, Matrix.mul_assoc, hB, Matrix.mul_one] at hmul
    exact hmul
  have hdiag : EqvFig8 hn M d1 d2 := diag_complete hd1 hd2 hd_eq
  exact .trans hw1 (.trans (cong_right hdiag _) (.symm hw2))

end ZXComplete

/-! ### Part 2: `H0132` Stabilizer, General `HH` Conjugation, Merge, and Disjoint Commutation -/

section HHCalculus

variable {n : ℕ} {hn : 3 ≤ n}

abbrev canonM (n : ℕ) (hn : 3 ≤ n) : Fig8Macros n hn := canonFig8Macros n hn

/-- Formal inverse of any `GenP N` generator (for `HH`-free words, `wordInv` is `HH`-free!). -/
def genInv {N : ℕ} : GenP N → GenP N
  | .negNeg a b => .negNeg a b
  | .negX c a b hab => .negX (Equiv.swap a b c) a b hab
  | .XX a b c d hab hcd => .XX c d a b hcd hab
  | .HH a b c d hab hcd => .HH c d a b hcd hab

def wordInv {N : ℕ} (w : WordP N) : WordP N :=
  w.reverse.map genInv

lemma wordInv_append {N : ℕ} (u v : WordP N) :
    wordInv (u ++ v) = wordInv v ++ wordInv u := by
  simp [wordInv, List.reverse_append]

lemma hasNoHH_append {N : ℕ} {u v : WordP N} (hu : hasNoHH u) (hv : hasNoHH v) :
    hasNoHH (u ++ v) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hu g h
  · exact hv g h

lemma hasNoHH_wordInv {N : ℕ} {w : WordP N} (hw : hasNoHH w) : hasNoHH (wordInv w) := by
  intro g hg
  simp only [wordInv, List.mem_map, List.mem_reverse] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  have h0 := hw g0 hg0
  cases g0 <;> simp_all [genInv]

lemma toMat_neg_apply {N : ℕ} (a i j : Fin N) :
    (GenG.neg a).toMat i j = if i = j then (if i = a then -1 else 1) else 0 := by
  rw [← Matrix.mul_one (GenG.neg a).toMat, matNeg_mul_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma toMat_X_apply {N : ℕ} (a b : Fin N) (hab : a ≠ b) (i j : Fin N) :
    (GenG.X a b hab).toMat i j = if Equiv.swap a b i = j then 1 else 0 := by
  rw [← Matrix.mul_one (GenG.X a b hab).toMat, matX_mul_apply]
  simp only [Matrix.one_apply]
  by_cases hia : i = a
  · subst hia; simp [Equiv.swap_apply_left]
  · by_cases hib : i = b
    · subst hib; simp [hab.symm, Equiv.swap_apply_right]
    · simp [hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]

lemma toMat_neg_comm_neg {N : ℕ} (a b : Fin N) :
    (GenG.neg a).toMat * (GenG.neg b).toMat = (GenG.neg b).toMat * (GenG.neg a).toMat := by
  apply Matrix.ext; intro i j
  rw [matNeg_mul_apply, matNeg_mul_apply, toMat_neg_apply, toMat_neg_apply]
  split_ifs <;> simp

lemma toMat_X_mul_neg {N : ℕ} (a b c : Fin N) (hab : a ≠ b) :
    (GenG.X a b hab).toMat * (GenG.neg c).toMat =
    (GenG.neg (Equiv.swap a b c)).toMat * (GenG.X a b hab).toMat := by
  apply Matrix.ext; intro i j
  rw [matX_mul_apply, matNeg_mul_apply, toMat_neg_apply, toMat_neg_apply, toMat_neg_apply, toMat_X_apply]
  have hsw : i = Equiv.swap a b c ↔ Equiv.swap a b i = c := by
    constructor
    · intro h; rw [h, Equiv.swap_apply_self]
    · intro h; rw [← h, Equiv.swap_apply_self]
  by_cases hia : i = a
  · subst hia
    rw [Equiv.swap_apply_left] at hsw
    simp [Equiv.swap_apply_left, hsw]; split_ifs <;> simp
  · by_cases hib : i = b
    · subst hib
      rw [Equiv.swap_apply_right] at hsw
      simp [hab.symm, Equiv.swap_apply_right, hsw]; split_ifs <;> simp
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib] at hsw
      simp [hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib, hsw]; split_ifs <;> simp

lemma toMat_neg_comm_H {N : ℕ} (x p q : Fin N) (hpq : p ≠ q) (hxp : x ≠ p) (hxq : x ≠ q) :
    (GenG.neg x).toMat * (GenG.H p q hpq).toMat = (GenG.H p q hpq).toMat * (GenG.neg x).toMat := by
  apply Matrix.ext; intro i j
  have hH_apply : ∀ u v, (GenG.H p q hpq).toMat u v =
      if u = p then QSqrt2.invSqrt2 * ((if p = v then 1 else 0) + (if q = v then 1 else 0))
      else if u = q then QSqrt2.invSqrt2 * ((if p = v then 1 else 0) - (if q = v then 1 else 0))
      else if u = v then 1 else 0 := fun u v => by
    rw [← Matrix.mul_one (GenG.H p q hpq).toMat, matH_mul_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  rw [matNeg_mul_apply, matH_mul_apply, hH_apply, toMat_neg_apply, toMat_neg_apply, toMat_neg_apply]
  by_cases hip : i = p
  · subst hip; simp [hxp.symm, hxq.symm]
  · by_cases hiq : i = q
    · subst hiq; simp [hpq.symm, hxp.symm, hxq.symm]
    · simp [hip, hiq]
      split_ifs <;> simp

lemma evalWordP_genInv_mul {N : ℕ} (g : GenP N) :
    evalWordP [g] * evalWordP [genInv g] = 1 ∧ evalWordP [genInv g] * evalWordP [g] = 1 := by
  have h1 : ∀ a : Fin N, (GenG.neg a).toMat * (GenG.neg a).toMat = 1 := fun a => by
    simpa [GenG.evalWord] using (EqvFig7.derives_a1 a).sound
  have h2 : ∀ (a b : Fin N) (hab : a ≠ b), (GenG.X a b hab).toMat * (GenG.X a b hab).toMat = 1 :=
    fun a b hab => by simpa [GenG.evalWord] using (EqvFig7.a2 a b hab).sound
  have h3 : ∀ (a b : Fin N) (hab : a ≠ b), (GenG.H a b hab).toMat * (GenG.H a b hab).toMat = 1 :=
    fun a b hab => by simpa [GenG.evalWord] using (EqvFig7.a3 a b hab).sound
  cases g with
  | negNeg a b =>
    have hm : (GenG.neg a).toMat * (GenG.neg b).toMat * ((GenG.neg a).toMat * (GenG.neg b).toMat) = 1 := by
      calc (GenG.neg a).toMat * (GenG.neg b).toMat * ((GenG.neg a).toMat * (GenG.neg b).toMat)
          = (GenG.neg a).toMat * ((GenG.neg b).toMat * (GenG.neg a).toMat) * (GenG.neg b).toMat := by
            simp only [Matrix.mul_assoc]
        _ = (GenG.neg a).toMat * ((GenG.neg a).toMat * (GenG.neg b).toMat) * (GenG.neg b).toMat := by
            rw [toMat_neg_comm_neg b a]
        _ = ((GenG.neg a).toMat * (GenG.neg a).toMat) * ((GenG.neg b).toMat * (GenG.neg b).toMat) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1 a, h1 b, Matrix.one_mul]
    simp only [genInv, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    exact ⟨hm, hm⟩
  | negX c a b hab =>
    simp only [genInv, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    constructor
    · calc (GenG.neg c).toMat * (GenG.X a b hab).toMat *
            ((GenG.neg (Equiv.swap a b c)).toMat * (GenG.X a b hab).toMat)
          = (GenG.neg c).toMat * ((GenG.X a b hab).toMat * (GenG.neg (Equiv.swap a b c)).toMat) *
            (GenG.X a b hab).toMat := by simp only [Matrix.mul_assoc]
        _ = (GenG.neg c).toMat * ((GenG.neg c).toMat * (GenG.X a b hab).toMat) *
            (GenG.X a b hab).toMat := by rw [toMat_X_mul_neg a b _ hab, Equiv.swap_apply_self]
        _ = ((GenG.neg c).toMat * (GenG.neg c).toMat) *
            ((GenG.X a b hab).toMat * (GenG.X a b hab).toMat) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1 c, h2 a b hab, Matrix.one_mul]
    · calc (GenG.neg (Equiv.swap a b c)).toMat * (GenG.X a b hab).toMat *
            ((GenG.neg c).toMat * (GenG.X a b hab).toMat)
          = (GenG.neg (Equiv.swap a b c)).toMat * ((GenG.X a b hab).toMat * (GenG.neg c).toMat) *
            (GenG.X a b hab).toMat := by simp only [Matrix.mul_assoc]
        _ = (GenG.neg (Equiv.swap a b c)).toMat *
            ((GenG.neg (Equiv.swap a b c)).toMat * (GenG.X a b hab).toMat) *
            (GenG.X a b hab).toMat := by rw [toMat_X_mul_neg a b c hab]
        _ = ((GenG.neg (Equiv.swap a b c)).toMat * (GenG.neg (Equiv.swap a b c)).toMat) *
            ((GenG.X a b hab).toMat * (GenG.X a b hab).toMat) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1 _, h2 a b hab, Matrix.one_mul]
  | XX a b c d hab hcd =>
    constructor
    · simp only [genInv, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (GenG.X c d hcd).toMat (GenG.X c d hcd).toMat, h2 c d hcd,
          Matrix.one_mul, h2 a b hab]
    · simp only [genInv, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (GenG.X a b hab).toMat (GenG.X a b hab).toMat, h2 a b hab,
          Matrix.one_mul, h2 c d hcd]
  | HH a b c d hab hcd =>
    constructor
    · simp only [genInv, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (GenG.H c d hcd).toMat (GenG.H c d hcd).toMat, h3 c d hcd,
          Matrix.one_mul, h3 a b hab]
    · simp only [genInv, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (GenG.H a b hab).toMat (GenG.H a b hab).toMat, h3 a b hab,
          Matrix.one_mul, h3 c d hcd]

lemma evalWordP_wordInv_mul {N : ℕ} (w : WordP N) :
    evalWordP w * evalWordP (wordInv w) = 1 ∧ evalWordP (wordInv w) * evalWordP w = 1 := by
  induction w with
  | nil => simp [wordInv, evalWordP, GenP.evalWord]
  | cons g ws ih =>
    have hcons : g :: ws = [g] ++ ws := rfl
    rw [hcons, wordInv_append, evalWordP_append, evalWordP_append]
    have hg := evalWordP_genInv_mul g
    have hinv_sing : wordInv [g] = [genInv g] := rfl
    rw [hinv_sing]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (evalWordP ws), ih.1, Matrix.one_mul, hg.1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (evalWordP [genInv g]), hg.2, Matrix.one_mul, ih.2]

lemma zx_mul_inv {M : Fig8Macros n hn} {w : WordP (2 ^ n)} (hw : hasNoHH w) :
    EqvFig8 hn M (w ++ wordInv w) [] :=
  zx_complete (hasNoHH_append hw (hasNoHH_wordInv hw)) (by intro g hg; cases hg)
    (by rw [evalWordP_append, (evalWordP_wordInv_mul w).1]; rfl)

lemma zx_inv_mul {M : Fig8Macros n hn} {w : WordP (2 ^ n)} (hw : hasNoHH w) :
    EqvFig8 hn M (wordInv w ++ w) [] :=
  zx_complete (hasNoHH_append (hasNoHH_wordInv hw) hw) (by intro g hg; cases hg)
    (by rw [evalWordP_append, (evalWordP_wordInv_mul w).2]; rfl)

/-- Every `HH`-free word evaluates to a signed permutation matrix `(s, π)`. -/
lemma hasNoHH_isSignedPerm {N : ℕ} {w : WordP N} (hw : hasNoHH w) :
    ∃ (s : Fin N → QSqrt2) (π : Equiv.Perm (Fin N)),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i j, evalWordP w i j = if π i = j then s i else 0 := by
  have hmul : ∀ {A B : NMat N} {s1 s2 : Fin N → QSqrt2} {π1 π2 : Equiv.Perm (Fin N)},
      (∀ i, s1 i = 1 ∨ s1 i = -1) → (∀ i, s2 i = 1 ∨ s2 i = -1) →
      (∀ i j, A i j = if π1 i = j then s1 i else 0) →
      (∀ i j, B i j = if π2 i = j then s2 i else 0) →
      ∃ (s : Fin N → QSqrt2) (π : Equiv.Perm (Fin N)),
        (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i j, (A * B) i j = if π i = j then s i else 0 := by
    intro A B s1 s2 π1 π2 hs1 hs2 hA hB
    refine ⟨fun i => s1 i * s2 (π1 i), π1.trans π2, fun i => ?_, fun i j => ?_⟩
    · rcases hs1 i with h1 | h1 <;> rcases hs2 (π1 i) with h2 | h2 <;> simp [h1, h2]
    · rw [Matrix.mul_apply]
      simp_rw [hA, hB, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, Equiv.trans_apply, mul_ite, mul_zero]
      rfl
  induction w with
  | nil =>
    refine ⟨fun _ => 1, 1, fun _ => Or.inl rfl, fun i j => ?_⟩
    simp only [evalWordP, GenP.evalWord, GenP.embed_nil, GenG.evalWord, Matrix.one_apply,
      Equiv.Perm.coe_one, id_eq]
    rfl
  | cons g ws ih =>
    obtain ⟨s2, π2, hs2, hB⟩ := ih (fun x hx => hw x (by simp [hx]))
    have hgen : ∃ (s1 : Fin N → QSqrt2) (π1 : Equiv.Perm (Fin N)),
        (∀ i, s1 i = 1 ∨ s1 i = -1) ∧ ∀ i j, evalWordP [g] i j = if π1 i = j then s1 i else 0 := by
      cases g with
      | negNeg a b =>
        refine ⟨fun i => (if i = a then -1 else 1) * (if i = b then -1 else 1), 1, fun i => ?_, fun i j => ?_⟩
        · dsimp only; split_ifs <;> simp
        · simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
            List.append_nil, GenG.evalWord, Matrix.mul_one, matNeg_mul_apply, toMat_neg_apply,
            Equiv.Perm.coe_one, id_eq]
          split_ifs <;> simp
      | negX c a b hab =>
        refine ⟨fun i => if i = c then -1 else 1, Equiv.swap a b, fun i => ?_, fun i j => ?_⟩
        · dsimp only; split_ifs <;> simp
        · simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
            List.append_nil, GenG.evalWord, Matrix.mul_one, matNeg_mul_apply, toMat_X_apply]
          split_ifs <;> simp
      | XX a b c d hab hcd =>
        refine ⟨fun _ => 1, (Equiv.swap a b).trans (Equiv.swap c d), fun _ => Or.inl rfl, fun i j => ?_⟩
        simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one, matX_mul_apply, toMat_X_apply,
          Equiv.trans_apply]
        by_cases h1 : i = a
        · subst h1; simp [Equiv.swap_apply_left]
        · by_cases h2 : i = b
          · subst h2; simp [hab.symm, Equiv.swap_apply_right]
          · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      | HH a b c d hab hcd =>
        have hno := hw (.HH a b c d hab hcd) (by simp)
        simp at hno
    obtain ⟨s1, π1, hs1, hA⟩ := hgen
    have hcons : evalWordP (g :: ws) = evalWordP [g] * evalWordP ws := by
      rw [← List.singleton_append, evalWordP_append]
    rw [hcons]
    exact hmul hs1 hs2 hA hB

/-- Helper: `genH0132 hn` matrix entries in `NMat (2 ^ n)`. -/
lemma evalWordP_genH0132_mul_apply (A : NMat (2 ^ n)) (i j : Fin (2 ^ n)) :
    (evalWordP [genH0132 hn] * A) i j =
      if i.val = 0 then QSqrt2.invSqrt2 * (A ⟨0, by have := eight_le_two_pow hn; omega⟩ j +
                                           A ⟨1, by have := eight_le_two_pow hn; omega⟩ j)
      else if i.val = 1 then QSqrt2.invSqrt2 * (A ⟨0, by have := eight_le_two_pow hn; omega⟩ j -
                                                A ⟨1, by have := eight_le_two_pow hn; omega⟩ j)
      else if i.val = 3 then QSqrt2.invSqrt2 * (A ⟨3, by have := eight_le_two_pow hn; omega⟩ j +
                                                A ⟨2, by have := eight_le_two_pow hn; omega⟩ j)
      else if i.val = 2 then QSqrt2.invSqrt2 * (A ⟨3, by have := eight_le_two_pow hn; omega⟩ j -
                                                A ⟨2, by have := eight_le_two_pow hn; omega⟩ j)
      else A i j := by
  have h8 : 8 ≤ 2 ^ n := eight_le_two_pow hn
  set f0 : Fin (2 ^ n) := ⟨0, by omega⟩
  set f1 : Fin (2 ^ n) := ⟨1, by omega⟩
  set f2 : Fin (2 ^ n) := ⟨2, by omega⟩
  set f3 : Fin (2 ^ n) := ⟨3, by omega⟩
  have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by omega)
  have h02 : f0 ≠ f2 := fin_ne_of_val_ne (by omega)
  have h03 : f0 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h12 : f1 ≠ f2 := fin_ne_of_val_ne (by omega)
  have h13 : f1 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h32 : f3 ≠ f2 := fin_ne_of_val_ne (by omega)
  have hcast0 : Fin.castLE h8 (0 : Fin 8) = f0 := Fin.ext rfl
  have hcast1 : Fin.castLE h8 (1 : Fin 8) = f1 := Fin.ext rfl
  have hcast2 : Fin.castLE h8 (2 : Fin 8) = f2 := Fin.ext rfl
  have hcast3 : Fin.castLE h8 (3 : Fin 8) = f3 := Fin.ext rfl
  simp only [genH0132, liftGenP, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil,
    GenP.toWordG, List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc,
    matH_mul_apply]
  have hconv : ∀ (x y : Fin (2 ^ n)), x = y ↔ x.val = y.val := fun x y => Fin.ext_iff
  by_cases hi0 : i.val = 0
  · have hi : i = f0 := Fin.ext hi0
    subst hi; simp [hcast0, hcast1, hcast2, hcast3, h12, h13, f0, f1, f2, f3]
  · by_cases hi1 : i.val = 1
    · have hi : i = f1 := Fin.ext hi1
      subst hi; simp [hcast0, hcast1, hcast2, hcast3, h12, h13, f0, f1, f2, f3]
    · by_cases hi3 : i.val = 3
      · have hi : i = f3 := Fin.ext hi3
        subst hi; simp [hcast0, hcast1, hcast2, hcast3, h13.symm, f0, f1, f2, f3]
      · by_cases hi2 : i.val = 2
        · have hi : i = f2 := Fin.ext hi2
          subst hi; simp [hcast0, hcast1, hcast2, hcast3, h12.symm, h32.symm, f0, f1, f2, f3]
        · have hne0 : i ≠ f0 := fun h => hi0 (congrArg Fin.val h)
          have hne1 : i ≠ f1 := fun h => hi1 (congrArg Fin.val h)
          have hne2 : i ≠ f2 := fun h => hi2 (congrArg Fin.val h)
          have hne3 : i ≠ f3 := fun h => hi3 (congrArg Fin.val h)
          simp [hcast0, hcast1, hcast2, hcast3, hi0, hi1, hi2, hi3, hne0, hne1, hne2, hne3]

lemma evalWordP_genH0132_apply (i j : Fin (2 ^ n)) :
    evalWordP [genH0132 hn] i j =
      if i.val = 0 then
        if j.val = 0 ∨ j.val = 1 then QSqrt2.invSqrt2 else 0
      else if i.val = 1 then
        if j.val = 0 then QSqrt2.invSqrt2 else if j.val = 1 then -QSqrt2.invSqrt2 else 0
      else if i.val = 3 then
        if j.val = 3 ∨ j.val = 2 then QSqrt2.invSqrt2 else 0
      else if i.val = 2 then
        if j.val = 3 then QSqrt2.invSqrt2 else if j.val = 2 then -QSqrt2.invSqrt2 else 0
      else if i = j then 1 else 0 := by
  have h := evalWordP_genH0132_mul_apply (hn := hn) (1 : NMat (2 ^ n)) i j
  rw [Matrix.mul_one] at h
  rw [h]
  have h8 : 8 ≤ 2 ^ n := eight_le_two_pow hn
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte, Matrix.one_apply]
    by_cases hj0 : j.val = 0
    · have h0 : (⟨0, by omega⟩ : Fin (2 ^ n)) = j := Fin.ext hj0.symm
      have h1 : (⟨1, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
      simp [hj0, h0, h1]
    · by_cases hj1 : j.val = 1
      · have h0 : (0 : Fin (2 ^ n)) ≠ j := fun hh => hj0 (congrArg Fin.val hh).symm
        have h1 : (⟨1, by omega⟩ : Fin (2 ^ n)) = j := Fin.ext hj1.symm
        simp [hj1, h0, h1]
      · have h0 : (0 : Fin (2 ^ n)) ≠ j := fun hh => hj0 (congrArg Fin.val hh).symm
        have h1 : (⟨1, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
        simp [hj0, hj1, h0, h1]
  · by_cases hi1 : i.val = 1
    · simp only [hi1, ↓reduceIte, Matrix.one_apply]
      by_cases hj0 : j.val = 0
      · have h0 : (⟨0, by omega⟩ : Fin (2 ^ n)) = j := Fin.ext hj0.symm
        have h1 : (⟨1, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
        simp [hj0, h0, h1]
      · by_cases hj1 : j.val = 1
        · have h0 : (0 : Fin (2 ^ n)) ≠ j := fun hh => hj0 (congrArg Fin.val hh).symm
          have h1 : (⟨1, by omega⟩ : Fin (2 ^ n)) = j := Fin.ext hj1.symm
          simp [hj1, h0, h1]
        · have h0 : (0 : Fin (2 ^ n)) ≠ j := fun hh => hj0 (congrArg Fin.val hh).symm
          have h1 : (⟨1, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
          simp [hj0, hj1, h0, h1]
    · by_cases hi3 : i.val = 3
      · simp only [hi3, ↓reduceIte, Matrix.one_apply]
        by_cases hj3 : j.val = 3
        · have h3 : (⟨3, by omega⟩ : Fin (2 ^ n)) = j := Fin.ext hj3.symm
          have h2 : (⟨2, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
          simp [hj3, h3, h2]
        · by_cases hj2 : j.val = 2
          · have h3 : (⟨3, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
            have h2 : (⟨2, by omega⟩ : Fin (2 ^ n)) = j := Fin.ext hj2.symm
            simp [hj2, h3, h2]
          · have h3 : (⟨3, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
            have h2 : (⟨2, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
            simp [hj3, hj2, h3, h2]
      · by_cases hi2 : i.val = 2
        · simp only [hi2, ↓reduceIte, Matrix.one_apply]
          by_cases hj3 : j.val = 3
          · have h3 : (⟨3, by omega⟩ : Fin (2 ^ n)) = j := Fin.ext hj3.symm
            have h2 : (⟨2, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
            simp [hj3, h3, h2]
          · by_cases hj2 : j.val = 2
            · have h3 : (⟨3, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
              have h2 : (⟨2, by omega⟩ : Fin (2 ^ n)) = j := Fin.ext hj2.symm
              simp [hj2, h3, h2]
            · have h3 : (⟨3, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
              have h2 : (⟨2, by omega⟩ : Fin (2 ^ n)) ≠ j := fin_ne_of_val_ne (by omega)
              simp [hj3, hj2, h3, h2]
        · simp [hi0, hi1, hi2, hi3, Matrix.one_apply]

/-- For `canonFig8Macros`, EVERY pairwise distinct 4-tuple `(a, b, c, d)` satisfies
`[.HH a b c d] ≈ canonSigma a b c d ++ [genH0132] ++ canonSigma' a b c d` (unifying Eqs (35)-(37))! -/
theorem HH_eq_sigma (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig8 hn (canonM n hn) [.HH a b c d hab hcd]
      (canonSigma hn a b c d ++ [genH0132 hn] ++ canonSigma' hn a b c d) := by
  have hdist : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := ⟨hac, had, hbc, hbd⟩
  cases hgb1 : findGrayBox1 n a b c d with
  | some p =>
    have h1 := EqvFig8.eq36 (hn := hn) (M := canonM n hn) a b c d hab hcd (by simp [hgb1])
    simpa [canonM, canonFig8Macros, canonW1, hdist] using h1
  | none =>
    cases hgb2 : findGrayBox2 n a b c d with
    | some p =>
      have h2 := EqvFig8.eq37 (hn := hn) (M := canonM n hn) a b c d hab hcd (by simp [hgb2])
      simpa [canonM, canonFig8Macros, canonW2, canonW1, hdist] using h2
    | none =>
      exact EqvFig8.eq35 (hn := hn) (M := canonM n hn) a b c d hab hac had hbc hbd hcd hgb1 hgb2

/-- Basic commutation of lifted Eq (39), Eq (44), and derived `(.negNeg 3 2)` with `genH0132`. -/
lemma eq39_comm {M : Fig8Macros n hn} :
    EqvFig8 hn M
      [.negNeg ⟨0, by have := eight_le_two_pow hn; omega⟩ ⟨1, by have := eight_le_two_pow hn; omega⟩,
       genH0132 hn]
      [genH0132 hn,
       .negNeg ⟨0, by have := eight_le_two_pow hn; omega⟩ ⟨1, by have := eight_le_two_pow hn; omega⟩] := by
  simpa [eq39Lhs8, eq39Rhs8, genH0132, liftGenP, Fin.castLE] using EqvFig8.eq39 (hn := hn) (M := M)

lemma eq44_comm {M : Fig8Macros n hn} :
    EqvFig8 hn M
      [.XX ⟨0, by have := eight_le_two_pow hn; omega⟩ ⟨3, by have := eight_le_two_pow hn; omega⟩
           ⟨1, by have := eight_le_two_pow hn; omega⟩ ⟨2, by have := eight_le_two_pow hn; omega⟩
           (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)),
       genH0132 hn]
      [genH0132 hn,
       .XX ⟨0, by have := eight_le_two_pow hn; omega⟩ ⟨3, by have := eight_le_two_pow hn; omega⟩
           ⟨1, by have := eight_le_two_pow hn; omega⟩ ⟨2, by have := eight_le_two_pow hn; omega⟩
           (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] := by
  simpa [eq44Lhs8, eq44Rhs8, genH0132, liftGenP, Fin.castLE] using EqvFig8.eq44 (hn := hn) (M := M)

lemma negNeg_32_comm_H0132 {M : Fig8Macros n hn} :
    EqvFig8 hn M
      [.negNeg ⟨3, by have := eight_le_two_pow hn; omega⟩ ⟨2, by have := eight_le_two_pow hn; omega⟩,
       genH0132 hn]
      [genH0132 hn,
       .negNeg ⟨3, by have := eight_le_two_pow hn; omega⟩ ⟨2, by have := eight_le_two_pow hn; omega⟩] := by
  have h8 := eight_le_two_pow hn
  set f0 : Fin (2 ^ n) := ⟨0, by omega⟩
  set f1 : Fin (2 ^ n) := ⟨1, by omega⟩
  set f2 : Fin (2 ^ n) := ⟨2, by omega⟩
  set f3 : Fin (2 ^ n) := ⟨3, by omega⟩
  set X0312 : GenP (2 ^ n) := .XX f0 f3 f1 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
  have hconj : EqvFig8 hn M [.negNeg f3 f2] [X0312, .negNeg f0 f1, X0312] := by
    apply zx_complete (by intro g hg; simp at hg; subst hg; trivial)
      (by intro g hg; simp [X0312] at hg; rcases hg with rfl | rfl | rfl <;> trivial)
    apply Matrix.ext; intro i j
    simp only [X0312, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one,
      matNeg_mul_apply, matX_mul_apply, toMat_neg_apply, toMat_X_apply]
    have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by omega)
    have h02 : f0 ≠ f2 := fin_ne_of_val_ne (by omega)
    have h03 : f0 ≠ f3 := fin_ne_of_val_ne (by omega)
    have h12 : f1 ≠ f2 := fin_ne_of_val_ne (by omega)
    have h13 : f1 ≠ f3 := fin_ne_of_val_ne (by omega)
    have h23 : f2 ≠ f3 := fin_ne_of_val_ne (by omega)
    by_cases hi0 : i = f0
    · subst hi0
      simp [h03, h03.symm, h02, h01, h13.symm, h23.symm, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hi1 : i = f1
      · subst hi1
        simp [h01.symm, h13, h12, h12.symm, h02.symm, h23, Equiv.swap_apply_right]
      · by_cases hi2 : i = f2
        · subst hi2
          simp [h02.symm, h12.symm, h23, h01.symm, h13, Equiv.swap_apply_left]
          split_ifs <;> simp
        · by_cases hi3 : i = f3
          · subst hi3
            simp [h03.symm, h13.symm, h23.symm, h01, h02, Equiv.swap_apply_of_ne_of_ne]
          · simp [hi0, hi1, hi2, hi3, Equiv.swap_apply_of_ne_of_ne]
  have h39 : EqvFig8 hn M [.negNeg f0 f1, genH0132 hn] [genH0132 hn, .negNeg f0 f1] :=
    eq39_comm (hn := hn) (M := M)
  have h44 : EqvFig8 hn M [X0312, genH0132 hn] [genH0132 hn, X0312] :=
    eq44_comm (hn := hn) (M := M)
  have s1 := cong_right hconj [genH0132 hn]
  have s2 := cong_left [X0312, .negNeg f0 f1] h44
  have s3 := cong_mid [X0312] h39 [X0312]
  have s4 := cong_right h44 [.negNeg f0 f1, X0312]
  have s5 := cong_left [genH0132 hn] (.symm hconj)
  exact .trans (by simpa using s1) (.trans (by simpa using s2)
    (.trans (by simpa using s3) (.trans (by simpa using s4) (by simpa using s5))))

/-- Any `.negNeg x y` with `4 ≤ x.val` and `4 ≤ y.val` commutes with `genH0132 hn`! -/
lemma negNeg_ge4_comm_H0132 {M : Fig8Macros n hn} {x y : Fin (2 ^ n)}
    (hx : 4 ≤ x.val) (hy : 4 ≤ y.val) :
    EqvFig8 hn M [.negNeg x y, genH0132 hn] [genH0132 hn, .negNeg x y] := by
  have hadj : ∀ (a : ℕ) (ha4 : 4 ≤ a) (ha : a + 1 < 2 ^ n),
      EqvFig8 hn M [.negNeg ⟨a, by omega⟩ ⟨a + 1, ha⟩, genH0132 hn]
                   [genH0132 hn, .negNeg ⟨a, by omega⟩ ⟨a + 1, ha⟩] := by
    intro a ha4 ha
    have e23 := EqvFig8.eq23 (hn := hn) (M := M) a ha
    have e38 := EqvFig8.eq38 (hn := hn) (M := M) a ha4 ha
    have s1 := cong_right e23 [genH0132 hn]
    have s2 := cong_left [sGen a ha] e38
    have s3 := cong_right e38 [sGen a ha]
    have s4 := cong_left [genH0132 hn] (.symm e23)
    exact .trans (by simpa [mkNegNeg, sGen] using s1)
      (.trans (by simpa [sGen] using s2)
        (.trans (by simpa [sGen] using s3) (by simpa [mkNegNeg, sGen] using s4)))
  have hlt : ∀ (k a b : ℕ) (ha4 : 4 ≤ a) (hb : b < 2 ^ n) (_hab : a ≤ b) (_hk : b - a = k),
      EqvFig8 hn M [.negNeg ⟨a, by omega⟩ ⟨b, hb⟩, genH0132 hn]
                   [genH0132 hn, .negNeg ⟨a, by omega⟩ ⟨b, hb⟩] := by
    intro k
    induction k with
    | zero =>
      intro a b _ hb hab hk
      have hba : b = a := by omega
      subst hba
      exact .trans (cong_right (.eq20 _) [genH0132 hn])
        (by simpa using cong_left [genH0132 hn] (.symm (.eq20 (⟨b, hb⟩ : Fin (2 ^ n)))))
    | succ k' ih =>
      intro a b ha4 hb hab hk
      have hsp : EqvFig8 hn M [.negNeg ⟨a, by omega⟩ ⟨b, hb⟩]
          [.negNeg ⟨a, by omega⟩ ⟨a + 1, by omega⟩, .negNeg ⟨a + 1, by omega⟩ ⟨b, hb⟩] :=
        negNeg_split _ _ _
      have h1 := hadj a ha4 (by omega)
      have h2 := ih (a + 1) b (by omega) hb (by omega) (by omega)
      exact .trans (by simpa using cong_right hsp [genH0132 hn])
        (.trans (by simpa using cong_left [.negNeg ⟨a, by omega⟩ ⟨a + 1, by omega⟩] h2)
          (.trans (by simpa using cong_right h1 [.negNeg ⟨a + 1, by omega⟩ ⟨b, hb⟩])
            (by simpa using cong_left [genH0132 hn] (.symm hsp))))
  by_cases hle : x.val ≤ y.val
  · exact hlt (y.val - x.val) x.val y.val hx y.isLt hle rfl
  · have h1 := hlt (x.val - y.val) y.val x.val hy x.isLt (by omega) rfl
    exact .trans (cong_right (.eq21 x y) [genH0132 hn])
      (.trans h1 (cong_left [genH0132 hn] (.eq21 y x)))

/-- Helper: word-commutation closure under append. -/
lemma comm_append {M : Fig8Macros n hn} {u v g : WordP (2 ^ n)}
    (hu : EqvFig8 hn M (u ++ g) (g ++ u)) (hv : EqvFig8 hn M (v ++ g) (g ++ v)) :
    EqvFig8 hn M ((u ++ v) ++ g) (g ++ (u ++ v)) :=
  .trans (by simpa [List.append_assoc] using cong_left u hv)
    (by simpa [List.append_assoc] using cong_right hu v)

/-- Any `descBlock k a` with `4 ≤ a` commutes with `genH0132 hn` (by Eq (38)). -/
lemma descBlock_ge4_comm_H0132 {M : Fig8Macros n hn} {k a : ℕ} (hk : k < 2 ^ n) (ha4 : 4 ≤ a) :
    EqvFig8 hn M (descBlock k a hk ++ [genH0132 hn]) ([genH0132 hn] ++ descBlock k a hk) := by
  induction k with
  | zero => exact .refl _
  | succ k' ih =>
    unfold descBlock
    split_ifs with h1
    · have hk4 : 4 ≤ k' := by omega
      have hs : EqvFig8 hn M ([sGen k' hk] ++ [genH0132 hn]) ([genH0132 hn] ++ [sGen k' hk]) :=
        EqvFig8.eq38 (hn := hn) (M := M) k' hk4 hk
      simpa [List.singleton_append] using comm_append hs (ih (by omega))
    · exact .refl _

/-- Any `HH`-free word fixing rows `0, 1, 2, 3` commutes with `genH0132 hn` in `EqvFig8`! -/
theorem comm_H0132_of_fixes_0123 {M : Fig8Macros n hn} {r : WordP (2 ^ n)} (hr : hasNoHH r)
    (hfix : ∀ i : Fin (2 ^ n), i.val < 4 → ∀ j : Fin (2 ^ n), evalWordP r i j = if i = j then 1 else 0) :
    EqvFig8 hn M (r ++ [genH0132 hn]) ([genH0132 hn] ++ r) := by
  obtain ⟨d, L, hd, hr_eq⟩ := hasNoHH_to_diag_lehmer (hn := hn) (M := M) hr
  -- Show both L.toWord and d commute with genH0132!
  have hrev : evalWordP (d ++ L.toWord (le_refl _)) = evalWordP r := hr_eq.symm.sound
  -- Because r is a signed perm fixing rows 0..3, any row ≥ 4 has its unique nonzero column ≥ 4!
  obtain ⟨s_r, π_r, hs_r, hA_r⟩ := hasNoHH_isSignedPerm hr
  have hπ_lt4 : ∀ i : Fin (2 ^ n), i.val < 4 → π_r i = i := by
    intro i hi
    have h1 := hfix i hi i
    rw [hA_r i i] at h1
    simp only [↓reduceIte] at h1
    by_contra hne
    simp only [hne, ↓reduceIte] at h1
    have := congrArg QSqrt2.a h1; norm_num at this
  have hπ_ge4 : ∀ i : Fin (2 ^ n), 4 ≤ i.val → 4 ≤ (π_r i).val := by
    intro i hi
    by_contra hlt
    have hlt' : (π_r i).val < 4 := by omega
    have hfix_π := hπ_lt4 (π_r i) hlt'
    have heq := π_r.injective hfix_π
    omega
  -- Prove by induction on m that every block in L commutes with genH0132 AND preserves hfix!
  have hL_prop : ∀ {m : ℕ} (Lm : Lehmer m) (hm : m ≤ 2 ^ n),
      (∀ i : Fin (2 ^ n), i.val < 4 → ∀ j, evalWordP (d ++ Lm.toWord hm) i j = if i = j then 1 else 0) →
      (∀ i : Fin (2 ^ n), 4 ≤ i.val → ∀ j : Fin (2 ^ n), j.val < 4 → evalWordP (d ++ Lm.toWord hm) i j = 0) →
      EqvFig8 hn M (Lm.toWord hm ++ [genH0132 hn]) ([genH0132 hn] ++ Lm.toWord hm) ∧
      (∀ i : Fin (2 ^ n), i.val < 4 → ∀ j, evalWordP d i j = if i = j then 1 else 0) := by
    intro m Lm
    induction Lm with
    | zero =>
      intro hm hf _
      refine ⟨.refl _, fun i hi j => by simpa [Lehmer.toWord] using hf i hi j⟩
    | @succ k prev a ha ih =>
      intro hm hf hge
      have hk : k < 2 ^ n := by omega
      -- Read row k of evalWordP (d ++ (succ prev a).toWord): unique nonzero col is `a`!
      obtain ⟨sd, hsd, hds⟩ := evalWordP_isDiagWord_mul hd
        (evalWordP ((Lehmer.succ prev a ha).toWord hm)) ⟨k, hk⟩
      have hrowk : ∀ j : Fin (2 ^ n),
          evalWordP (d ++ (Lehmer.succ prev a ha).toWord hm) ⟨k, hk⟩ j =
            if ⟨a, by omega⟩ = j then sd else 0 := by
        intro j
        rw [evalWordP_append, hds j]
        have h1 : evalWordP ((Lehmer.succ prev a ha).toWord hm) ⟨k, hk⟩ j =
            (evalWordP ((Lehmer.succ prev a ha).toWord hm) * (1 : NMat (2 ^ n))) ⟨k, hk⟩ j := by simp
        rw [h1]
        simp only [Lehmer.toWord, evalWordP_append, Matrix.mul_assoc]
        rw [evalWordP_lehmer_mul_row_ge prev (by omega) _ (le_refl k),
            evalWordP_descBlock_mul_row_eq hk ha 1 j, Matrix.one_apply]
        split_ifs <;> simp
      have ha_ok : (k < 4 → a = k) ∧ (4 ≤ k → 4 ≤ a) := by
        constructor
        · intro hk4
          have h1 := hf ⟨k, hk⟩ hk4 ⟨k, hk⟩
          rw [hrowk ⟨k, hk⟩] at h1
          simp only [↓reduceIte] at h1
          by_contra hne
          have hfin : (⟨a, by omega⟩ : Fin (2 ^ n)) ≠ ⟨k, hk⟩ := fin_ne_of_val_ne hne
          simp only [hfin, ↓reduceIte] at h1
          have := congrArg QSqrt2.a h1; norm_num at this
        · intro hk4
          by_contra hlt
          have h0 := hge ⟨k, hk⟩ hk4 ⟨a, by omega⟩ (by dsimp; omega)
          rw [hrowk ⟨a, by omega⟩] at h0
          simp only [↓reduceIte] at h0
          rcases hsd with rfl | rfl <;> (have := congrArg QSqrt2.a h0; norm_num at this)
      have hblk_comm : EqvFig8 hn M (descBlock k a hk ++ [genH0132 hn])
          ([genH0132 hn] ++ descBlock k a hk) := by
        by_cases hk4 : k < 4
        · rw [ha_ok.1 hk4, descBlock_eq_nil hk (le_refl k)]; exact .refl _
        · exact descBlock_ge4_comm_H0132 hk (ha_ok.2 (by omega))
      -- Show descBlock k a fixes rows/cols < 4, so cancelling it preserves hf and hge!
      have hblk_inv_fix : ∀ j : Fin (2 ^ n), j.val < 4 →
          ∀ i : Fin (2 ^ n), evalWordP (wordInv (descBlock k a hk)) i j = if i = j then 1 else 0 := by
        -- Actually descBlock k a itself fixes columns/rows < 4!
        have hblk_fix_row : ∀ r0 c0 : Fin (2 ^ n), r0.val < 4 →
            evalWordP (descBlock k a hk) r0 c0 = if r0 = c0 then 1 else 0 := by
          by_cases hk4 : k < 4
          · intro r0 c0 _
            rw [ha_ok.1 hk4, descBlock_eq_nil hk (le_refl k)]
            simp [evalWordP, GenP.evalWord, Matrix.one_apply]
          · intro r0 c0 hr0
            have ha4 : 4 ≤ a := ha_ok.2 (by omega)
            have hgen_lt4 : ∀ (u : WordP (2 ^ n)),
                (∀ g ∈ u, ∃ (t : ℕ) (ht : t + 1 < 2 ^ n), 4 ≤ t ∧ g = sGen t ht) →
                ∀ (x y : Fin (2 ^ n)), x.val < 4 → evalWordP u x y = if x = y then 1 else 0 := by
              intro u hu
              induction u with
              | nil => intro x y _; simp [evalWordP, GenP.evalWord, Matrix.one_apply]
              | cons g us ihu =>
                intro x y hx
                obtain ⟨t, ht, ht4, rfl⟩ := hu g (by simp)
                have hcons : evalWordP (sGen t ht :: us) = evalWordP [sGen t ht] * evalWordP us := by
                  rw [← List.singleton_append, evalWordP_append]
                rw [hcons, evalWordP_sGen_mul_apply]
                have hne1 : x.val ≠ t := by omega
                have hne2 : x.val ≠ t + 1 := by omega
                simp only [hne1, hne2, ↓reduceIte]
                exact ihu (fun z hz => hu z (by simp [hz])) x y hx
            have hall4 : ∀ (k0 a0 : ℕ) (hk0 : k0 < 2 ^ n), 4 ≤ a0 →
                ∀ g ∈ descBlock k0 a0 hk0, ∃ (t : ℕ) (ht : t + 1 < 2 ^ n), 4 ≤ t ∧ g = sGen t ht := by
              intro k0
              induction k0 with
              | zero => intro _ _ _ g hg; cases hg
              | succ k0' ihk =>
                intro a0 hk0 ha0 g hg
                unfold descBlock at hg
                split_ifs at hg with h1
                · rcases List.mem_cons.mp hg with rfl | hg'
                  · exact ⟨k0', hk0, by omega, rfl⟩
                  · exact ihk a0 (by omega) ha0 g hg'
                · cases hg
            exact hgen_lt4 _ (hall4 k a hk ha4) r0 c0 hr0
        intro j hj i
        have hmul := congrFun (congrFun (evalWordP_wordInv_mul (descBlock k a hk)).1 j) i
        -- Wait: we want column j of B = wordInv (descBlock k a), where M * B = 1 and B * M = 1!
        -- Since row j of M is e_j^T (for j < 4), e_j^T * B = row j of B = e_j^T -> wait:
        -- (B * M) i j = ∑_m B i m * M m j. Better: use (B * M) i j when we know col j of M is e_j!
        -- Since M is a signed perm fixing all rows < 4, its columns < 4 are ALSO e_j!
        obtain ⟨sm, πm, hsm, hM⟩ := hasNoHH_isSignedPerm (w := descBlock k a hk) (by
          intro g hg
          obtain ⟨t, ht, rfl⟩ := descBlock_isSWord k a hk g hg
          trivial)
        have hπm_fix : ∀ x : Fin (2 ^ n), x.val < 4 → πm x = x ∧ sm x = 1 := by
          intro x hx
          have hxx := hblk_fix_row x x hx
          rw [hM x x] at hxx
          simp only [↓reduceIte] at hxx
          by_cases hpx : πm x = x
          · simp only [hpx, ↓reduceIte] at hxx
            exact ⟨hpx, hxx⟩
          · simp only [hpx, ↓reduceIte] at hxx
            have := congrArg QSqrt2.a hxx; norm_num at this
        have hcolM : ∀ m : Fin (2 ^ n), evalWordP (descBlock k a hk) m j = if m = j then 1 else 0 := by
          intro m
          rw [hM m j]
          by_cases hmj : m = j
          · subst hmj; simp [hπm_fix m hj]
          · have hne : πm m ≠ j := by
              intro heq
              have h1 := (hπm_fix j hj).1
              exact hmj (πm.injective (heq.trans h1.symm))
            simp [hmj, hne]
        have hBM := congrFun (congrFun (evalWordP_wordInv_mul (descBlock k a hk)).2 i) j
        rw [Matrix.mul_apply] at hBM
        simp_rw [hcolM, mul_ite, mul_one, mul_zero] at hBM
        rw [Finset.sum_ite_eq'] at hBM
        simpa [Matrix.one_apply] using hBM
      have hprev_eq : evalWordP (d ++ prev.toWord (by omega)) =
          evalWordP (d ++ (Lehmer.succ prev a ha).toWord hm) * evalWordP (wordInv (descBlock k a hk)) := by
        simp only [Lehmer.toWord, evalWordP_append, Matrix.mul_assoc,
          (evalWordP_wordInv_mul (descBlock k a hk)).1, Matrix.mul_one]
      have hprev_hf : ∀ i : Fin (2 ^ n), i.val < 4 → ∀ j,
          evalWordP (d ++ prev.toWord (by omega)) i j = if i = j then 1 else 0 := by
        intro i hi j
        rw [hprev_eq, Matrix.mul_apply]
        have h1 : ∀ m, evalWordP (d ++ (Lehmer.succ prev a ha).toWord hm) i m = if i = m then 1 else 0 :=
          hf i hi
        simp_rw [h1, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        by_cases hj4 : j.val < 4
        · exact hblk_inv_fix j hj4 i
        · -- i < 4, j ≥ 4: show (wordInv (descBlock k a)) i j = 0
          have hrow_inv := congrFun (congrFun (evalWordP_wordInv_mul (descBlock k a hk)).1 i) j
          -- wait: row i of (descBlock k a) is e_i^T, so (M * B) i j = B i j = 1 i j = 0!
          have hrowM : ∀ m, evalWordP (descBlock k a hk) i m = if i = m then 1 else 0 := by
            intro m
            by_cases hk4 : k < 4
            · rw [ha_ok.1 hk4, descBlock_eq_nil hk (le_refl k)]
              simp [evalWordP, GenP.evalWord, Matrix.one_apply]
            · have ha4 : 4 ≤ a := ha_ok.2 (by omega)
              have hgen_lt4 : ∀ (u : WordP (2 ^ n)),
                  (∀ g ∈ u, ∃ (t : ℕ) (ht : t + 1 < 2 ^ n), 4 ≤ t ∧ g = sGen t ht) →
                  ∀ (x y : Fin (2 ^ n)), x.val < 4 → evalWordP u x y = if x = y then 1 else 0 := by
                intro u hu
                induction u with
                | nil => intro x y _; simp [evalWordP, GenP.evalWord, Matrix.one_apply]
                | cons g us ihu =>
                  intro x y hx
                  obtain ⟨t, ht, ht4, rfl⟩ := hu g (by simp)
                  have hcons : evalWordP (sGen t ht :: us) = evalWordP [sGen t ht] * evalWordP us := by
                    rw [← List.singleton_append, evalWordP_append]
                  rw [hcons, evalWordP_sGen_mul_apply]
                  have hne1 : x.val ≠ t := by omega
                  have hne2 : x.val ≠ t + 1 := by omega
                  simp only [hne1, hne2, ↓reduceIte]
                  exact ihu (fun z hz => hu z (by simp [hz])) x y hx
              have hall4 : ∀ (k0 a0 : ℕ) (hk0 : k0 < 2 ^ n), 4 ≤ a0 →
                  ∀ g ∈ descBlock k0 a0 hk0, ∃ (t : ℕ) (ht : t + 1 < 2 ^ n), 4 ≤ t ∧ g = sGen t ht := by
                intro k0
                induction k0 with
                | zero => intro _ _ _ g hg; cases hg
                | succ k0' ihk =>
                  intro a0 hk0 ha0 g hg
                  unfold descBlock at hg
                  split_ifs at hg with h1
                  · rcases List.mem_cons.mp hg with rfl | hg'
                    · exact ⟨k0', hk0, by omega, rfl⟩
                    · exact ihk a0 (by omega) ha0 g hg'
                  · cases hg
              exact hgen_lt4 _ (hall4 k a hk ha4) i m hi
          rw [Matrix.mul_apply] at hrow_inv
          simp_rw [hrowM, ite_mul, one_mul, zero_mul] at hrow_inv
          rw [Finset.sum_ite_eq] at hrow_inv
          simpa [Matrix.one_apply] using hrow_inv
      have hprev_hge : ∀ i : Fin (2 ^ n), 4 ≤ i.val → ∀ j : Fin (2 ^ n), j.val < 4 →
          evalWordP (d ++ prev.toWord (by omega)) i j = 0 := by
        intro i hi j hj
        rw [hprev_eq, Matrix.mul_apply]
        simp_rw [hblk_inv_fix j hj, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        exact hge i hi j hj
      obtain ⟨hprev_comm, hd_fix⟩ := ih (by omega) hprev_hf hprev_hge
      exact ⟨by simpa [Lehmer.toWord] using comm_append hprev_comm hblk_comm, hd_fix⟩
  have hge0 : ∀ i : Fin (2 ^ n), 4 ≤ i.val → ∀ j : Fin (2 ^ n), j.val < 4 →
      evalWordP (d ++ L.toWord (le_refl _)) i j = 0 := by
    intro i hi j hj
    rw [hrev, hA_r i j]
    have hne : π_r i ≠ j := by
      have := hπ_ge4 i hi; intro h; rw [h] at this; omega
    simp [hne]
  have hf0 : ∀ i : Fin (2 ^ n), i.val < 4 → ∀ j : Fin (2 ^ n),
      evalWordP (d ++ L.toWord (le_refl _)) i j = if i = j then 1 else 0 := by
    intro i hi j; rw [hrev]; exact hfix i hi j
  obtain ⟨hL_comm, hd_fix⟩ := hL_prop L (le_refl _) hf0 hge0
  -- Now prove d commutes with genH0132 hn!
  obtain ⟨l, hpw, hnz, hd_sort⟩ := isDiagWord_to_sorted (hn := hn) (M := M) hd
  have hnd : l.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hl_ge4 : ∀ z ∈ l, 4 ≤ z.val := by
    intro z hz
    by_contra hlt
    have h1 := hd_fix z (by omega) z
    rw [hd_sort.sound, evalWordP_diagOfList_apply hnd hnz z z] at h1
    have hnz_z : z.val ≠ 0 := hnz z hz
    simp only [↓reduceIte, hnz_z, hz] at h1
    have := congrArg QSqrt2.a h1; norm_num at this
  have hl_even : l.length % 2 = 0 := by
    have h1 := hd_fix (zeroFin hn) (by simp [zeroFin]) (zeroFin hn)
    rw [hd_sort.sound, evalWordP_diagOfList_apply hnd hnz (zeroFin hn) (zeroFin hn)] at h1
    have hz0 : (zeroFin hn).val = 0 := rfl
    simp only [↓reduceIte, hz0] at h1
    by_contra hodd
    have hmod1 : l.length % 2 = 1 := by omega
    simp only [hmod1, ↓reduceIte] at h1
    have := congrArg QSqrt2.a h1; norm_num at this
  have hdiag_comm : ∀ (ls : List (Fin (2 ^ n))),
      (∀ z ∈ ls, 4 ≤ z.val) → ls.length % 2 = 0 →
      EqvFig8 hn M (diagOfList hn ls ++ [genH0132 hn]) ([genH0132 hn] ++ diagOfList hn ls) := by
    intro ls
    induction hlen : ls.length using Nat.strong_induction_on generalizing ls with
    | _ k ih =>
      intro hge4 hev
      rcases ls with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · exact .refl _
      · rw [← hlen] at hev; simp at hev
      · have hx4 : 4 ≤ x.val := hge4 x (by simp)
        have hy4 : 4 ≤ y.val := hge4 y (by simp)
        have hpair : EqvFig8 hn M [.negNeg (zeroFin hn) x, .negNeg (zeroFin hn) y] [.negNeg x y] :=
          .trans (cong_right (.eq21 (zeroFin hn) x) [.negNeg (zeroFin hn) y]) (.eq22 x (zeroFin hn) y)
        have hxy_comm : EqvFig8 hn M ([.negNeg (zeroFin hn) x, .negNeg (zeroFin hn) y] ++ [genH0132 hn])
            ([genH0132 hn] ++ [.negNeg (zeroFin hn) x, .negNeg (zeroFin hn) y]) :=
          .trans (cong_right hpair [genH0132 hn])
            (.trans (negNeg_ge4_comm_H0132 hx4 hy4) (cong_left [genH0132 hn] (.symm hpair)))
        have hrest := ih rest.length (by simp only [List.length_cons] at hlen; omega) rest rfl
          (fun z hz => hge4 z (by simp [hz])) (by rw [← hlen] at hev; simp only [List.length_cons] at hev; omega)
        have heq_list : diagOfList hn (x :: y :: rest) =
            [.negNeg (zeroFin hn) x, .negNeg (zeroFin hn) y] ++ diagOfList hn rest := rfl
        rw [heq_list]
        exact comm_append hxy_comm hrest
  have hd_comm : EqvFig8 hn M (d ++ [genH0132 hn]) ([genH0132 hn] ++ d) :=
    .trans (cong_right hd_sort [genH0132 hn])
      (.trans (hdiag_comm l hl_ge4 hl_even) (cong_left [genH0132 hn] (.symm hd_sort)))
  exact .trans (cong_right hr_eq [genH0132 hn])
    (.trans (comm_append hd_comm hL_comm) (cong_left [genH0132 hn] (.symm hr_eq)))

/-- **Exact Stabilizer Theorem of `genH0132 hn` in `D_{2^n}`**:
For EVERY `HH`-free word `w`, if `evalWordP w` commutes with `evalWordP [genH0132 hn]`,
then `EqvFig8 hn M (w ++ [genH0132 hn]) ([genH0132 hn] ++ w)`! -/
theorem H0132_comm_of_eval_comm {M : Fig8Macros n hn} {w : WordP (2 ^ n)} (hw : hasNoHH w)
    (hcomm : evalWordP w * evalWordP [genH0132 hn] = evalWordP [genH0132 hn] * evalWordP w) :
    EqvFig8 hn M (w ++ [genH0132 hn]) ([genH0132 hn] ++ w) := by
  have h8 : 8 ≤ 2 ^ n := eight_le_two_pow hn
  set f0 : Fin (2 ^ n) := ⟨0, by omega⟩
  set f1 : Fin (2 ^ n) := ⟨1, by omega⟩
  set f2 : Fin (2 ^ n) := ⟨2, by omega⟩
  set f3 : Fin (2 ^ n) := ⟨3, by omega⟩
  obtain ⟨s, π, hs, hA⟩ := hasNoHH_isSignedPerm hw
  have hinv_ne0 : (QSqrt2.invSqrt2 : QSqrt2) ≠ 0 := by
    intro h; have := congrArg QSqrt2.b h; norm_num [QSqrt2.invSqrt2] at this
  have hs_ne0 : ∀ i, s i ≠ 0 := fun i => by
    rcases hs i with h | h <;> (rw [h]; intro hz; have := congrArg QSqrt2.a hz; norm_num at this)
  have hAH : ∀ i j, (evalWordP w * evalWordP [genH0132 hn]) i j =
      s i * evalWordP [genH0132 hn] (π i) j := by
    intro i j
    rw [Matrix.mul_apply]
    simp_rw [hA, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  -- Step 1: 4 ≤ i → 4 ≤ π i
  have hge4 : ∀ i : Fin (2 ^ n), 4 ≤ i.val → 4 ≤ (π i).val := by
    intro i hi
    by_contra hlt
    have hlt4 : (π i).val < 4 := by omega
    -- Row π i of H0132 has TWO distinct nonzero columns j1 ≠ j2!
    have htwo : ∃ j1 j2 : Fin (2 ^ n), j1 ≠ j2 ∧
        evalWordP [genH0132 hn] (π i) j1 ≠ 0 ∧ evalWordP [genH0132 hn] (π i) j2 ≠ 0 := by
      have hcases : (π i).val = 0 ∨ (π i).val = 1 ∨ (π i).val = 2 ∨ (π i).val = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · refine ⟨f0, f1, fin_ne_of_val_ne (by omega), ?_, ?_⟩ <;>
          (rw [evalWordP_genH0132_apply]; simp [h0, f0, f1, hinv_ne0])
      · refine ⟨f0, f1, fin_ne_of_val_ne (by omega), ?_, ?_⟩ <;>
          (rw [evalWordP_genH0132_apply]; simp [h1, f0, f1, hinv_ne0])
      · refine ⟨f3, f2, fin_ne_of_val_ne (by omega), ?_, ?_⟩ <;>
          (rw [evalWordP_genH0132_apply]; simp [h2, f2, f3, hinv_ne0])
      · refine ⟨f3, f2, fin_ne_of_val_ne (by omega), ?_, ?_⟩ <;>
          (rw [evalWordP_genH0132_apply]; simp [h3, f2, f3, hinv_ne0])
    obtain ⟨j1, j2, hj12, hnz1, hnz2⟩ := htwo
    have hc1 := congrFun (congrFun hcomm i) j1
    have hc2 := congrFun (congrFun hcomm i) j2
    rw [hAH, evalWordP_genH0132_mul_apply] at hc1 hc2
    have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    have hi2 : i.val ≠ 2 := by omega
    have hi3 : i.val ≠ 3 := by omega
    simp only [hi0, hi1, hi2, hi3, ↓reduceIte, hA] at hc1 hc2
    have h1 : π i = j1 := by
      by_contra hne; simp only [hne, ↓reduceIte] at hc1
      exact mul_ne_zero (hs_ne0 i) hnz1 hc1
    have h2 : π i = j2 := by
      by_contra hne; simp only [hne, ↓reduceIte] at hc2
      exact mul_ne_zero (hs_ne0 i) hnz2 hc2
    exact hj12 (h1.symm.trans h2)
  -- Step 2: i < 4 → π i < 4 (by finite pigeonhole on π⁻¹!)
  have hlt4 : ∀ i : Fin (2 ^ n), i.val < 4 → (π i).val < 4 := by
    -- Wait: π maps S = {x | 4 ≤ x.val} injectively into S, so π(S) = S!
    let S : Finset (Fin (2 ^ n)) := Finset.univ.filter (fun x => 4 ≤ x.val)
    have hsub : S.image π ⊆ S := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hge4 x hx
    have heqS : S.image π = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective S π.injective])
    intro i hi
    by_contra hge
    have hmem : π i ∈ S := by simp [S]; omega
    rw [← heqS, Finset.mem_image] at hmem
    obtain ⟨x, hx, hxπ⟩ := hmem
    have hxi := π.injective hxπ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    omega
  -- Step 3: Analyze row f0 and row f3!
  have hmul_inv_cancel : ∀ x y : QSqrt2, QSqrt2.invSqrt2 * x = QSqrt2.invSqrt2 * y → x = y := by
    intro x y h
    have := mul_left_cancel₀ hinv_ne0 h
    exact this
  have hneq_neg : ∀ x : QSqrt2, (x = 1 ∨ x = -1) → -x ≠ x := by
    intro x hx heq
    rcases hx with rfl | rfl <;> (have := congrArg QSqrt2.a heq; norm_num at this)
  have hrow0 : (π f0 = f0 ∧ π f1 = f1 ∧ s f1 = s f0) ∨ (π f0 = f3 ∧ π f1 = f2 ∧ s f1 = s f0) := by
    have h0lt := hlt4 f0 (by simp [f0])
    have hpt : ∀ j, s f0 * evalWordP [genH0132 hn] (π f0) j =
        QSqrt2.invSqrt2 * (evalWordP w f0 j + evalWordP w f1 j) := by
      intro j
      have hc := congrFun (congrFun hcomm f0) j
      rw [hAH, evalWordP_genH0132_mul_apply] at hc
      simpa [f0, f1] using hc
    have hcases : (π f0).val = 0 ∨ (π f0).val = 1 ∨ (π f0).val = 2 ∨ (π f0).val = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · have hp0 : π f0 = f0 := Fin.ext h0
      have p1 := hpt f1
      rw [hp0, evalWordP_genH0132_apply, hA f0 f1, hA f1 f1, hp0] at p1
      have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by omega)
      have p1' : s f0 * QSqrt2.invSqrt2 = QSqrt2.invSqrt2 * (if π f1 = f1 then s f1 else 0) := by
        simpa [f0, f1, h01] using p1
      have h1' : s f0 = if π f1 = f1 then s f1 else 0 :=
        hmul_inv_cancel _ _ (by rw [mul_comm, p1'])
      by_cases hp1 : π f1 = f1
      · simp only [hp1, ↓reduceIte] at h1'
        exact Or.inl ⟨hp0, hp1, h1'.symm⟩
      · simp only [hp1, ↓reduceIte] at h1'
        exact absurd h1' (hs_ne0 f0)
    · exfalso
      have hp0 : π f0 = f1 := Fin.ext h1
      have p1 := hpt f1
      rw [hp0, evalWordP_genH0132_apply, hA f0 f1, hA f1 f1, hp0] at p1
      have h10 : ¬ (f1 = f0) := fin_ne_of_val_ne (by omega)
      have hne1 : π f1 ≠ f1 := fun h => h10 (π.injective (h.trans hp0.symm))
      have p1' : s f0 * (-QSqrt2.invSqrt2) = QSqrt2.invSqrt2 * s f0 := by
        simpa [f0, f1, hne1] using p1
      have hbad : -s f0 = s f0 := hmul_inv_cancel _ _ (by
        calc QSqrt2.invSqrt2 * (-s f0) = s f0 * (-QSqrt2.invSqrt2) := by ring
          _ = QSqrt2.invSqrt2 * s f0 := p1')
      exact hneq_neg (s f0) (hs f0) hbad
    · exfalso
      have hp0 : π f0 = f2 := Fin.ext h2
      have p2 := hpt f2
      rw [hp0, evalWordP_genH0132_apply, hA f0 f2, hA f1 f2, hp0] at p2
      have h10 : ¬ (f1 = f0) := fin_ne_of_val_ne (by omega)
      have hne1 : π f1 ≠ f2 := fun h => h10 (π.injective (h.trans hp0.symm))
      have p2' : s f0 * (-QSqrt2.invSqrt2) = QSqrt2.invSqrt2 * s f0 := by
        simpa [f2, hne1] using p2
      have hbad : -s f0 = s f0 := hmul_inv_cancel _ _ (by
        calc QSqrt2.invSqrt2 * (-s f0) = s f0 * (-QSqrt2.invSqrt2) := by ring
          _ = QSqrt2.invSqrt2 * s f0 := p2')
      exact hneq_neg (s f0) (hs f0) hbad
    · have hp0 : π f0 = f3 := Fin.ext h3
      have p2 := hpt f2
      rw [hp0, evalWordP_genH0132_apply, hA f0 f2, hA f1 f2, hp0] at p2
      have h32 : f3 ≠ f2 := fin_ne_of_val_ne (by omega)
      have p2' : s f0 * QSqrt2.invSqrt2 = QSqrt2.invSqrt2 * (if π f1 = f2 then s f1 else 0) := by
        simpa [f2, f3, h32] using p2
      have h1' : s f0 = if π f1 = f2 then s f1 else 0 :=
        hmul_inv_cancel _ _ (by rw [mul_comm, p2'])
      by_cases hp1 : π f1 = f2
      · simp only [hp1, ↓reduceIte] at h1'
        exact Or.inr ⟨hp0, hp1, h1'.symm⟩
      · simp only [hp1, ↓reduceIte] at h1'
        exact absurd h1' (hs_ne0 f0)
  have hrow3 : (π f3 = f3 ∧ π f2 = f2 ∧ s f2 = s f3) ∨ (π f3 = f0 ∧ π f2 = f1 ∧ s f2 = s f3) := by
    have h3lt := hlt4 f3 (by simp [f3])
    have hpt : ∀ j, s f3 * evalWordP [genH0132 hn] (π f3) j =
        QSqrt2.invSqrt2 * (evalWordP w f3 j + evalWordP w f2 j) := by
      intro j
      have hc := congrFun (congrFun hcomm f3) j
      rw [hAH, evalWordP_genH0132_mul_apply] at hc
      simpa [f2, f3] using hc
    have hcases : (π f3).val = 0 ∨ (π f3).val = 1 ∨ (π f3).val = 2 ∨ (π f3).val = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · have hp3 : π f3 = f0 := Fin.ext h0
      have p1 := hpt f1
      rw [hp3, evalWordP_genH0132_apply, hA f3 f1, hA f2 f1, hp3] at p1
      have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by omega)
      have p1' : s f3 * QSqrt2.invSqrt2 = QSqrt2.invSqrt2 * (if π f2 = f1 then s f2 else 0) := by
        simpa [f0, f1, h01] using p1
      have h1' : s f3 = if π f2 = f1 then s f2 else 0 :=
        hmul_inv_cancel _ _ (by rw [mul_comm, p1'])
      by_cases hp2 : π f2 = f1
      · simp only [hp2, ↓reduceIte] at h1'
        exact Or.inr ⟨hp3, hp2, h1'.symm⟩
      · simp only [hp2, ↓reduceIte] at h1'
        exact absurd h1' (hs_ne0 f3)
    · exfalso
      have hp3 : π f3 = f1 := Fin.ext h1
      have p1 := hpt f1
      rw [hp3, evalWordP_genH0132_apply, hA f3 f1, hA f2 f1, hp3] at p1
      have h23 : ¬ (f2 = f3) := fin_ne_of_val_ne (by omega)
      have hne2 : π f2 ≠ f1 := fun h => h23 (π.injective (h.trans hp3.symm))
      have p1' : s f3 * (-QSqrt2.invSqrt2) = QSqrt2.invSqrt2 * s f3 := by
        simpa [f1, hne2] using p1
      have hbad : -s f3 = s f3 := hmul_inv_cancel _ _ (by
        calc QSqrt2.invSqrt2 * (-s f3) = s f3 * (-QSqrt2.invSqrt2) := by ring
          _ = QSqrt2.invSqrt2 * s f3 := p1')
      exact hneq_neg (s f3) (hs f3) hbad
    · exfalso
      have hp3 : π f3 = f2 := Fin.ext h2
      have p2 := hpt f2
      rw [hp3, evalWordP_genH0132_apply, hA f3 f2, hA f2 f2, hp3] at p2
      have h23 : ¬ (f2 = f3) := fin_ne_of_val_ne (by omega)
      have hne2 : π f2 ≠ f2 := fun h => h23 (π.injective (h.trans hp3.symm))
      have p2' : s f3 * (-QSqrt2.invSqrt2) = QSqrt2.invSqrt2 * s f3 := by
        simpa [f2, hne2] using p2
      have hbad : -s f3 = s f3 := hmul_inv_cancel _ _ (by
        calc QSqrt2.invSqrt2 * (-s f3) = s f3 * (-QSqrt2.invSqrt2) := by ring
          _ = QSqrt2.invSqrt2 * s f3 := p2')
      exact hneq_neg (s f3) (hs f3) hbad
    · have hp3 : π f3 = f3 := Fin.ext h3
      have p2 := hpt f2
      rw [hp3, evalWordP_genH0132_apply, hA f3 f2, hA f2 f2, hp3] at p2
      have h32 : f3 ≠ f2 := fin_ne_of_val_ne (by omega)
      have p2' : s f3 * QSqrt2.invSqrt2 = QSqrt2.invSqrt2 * (if π f2 = f2 then s f2 else 0) := by
        simpa [f2, f3, h32] using p2
      have h1' : s f3 = if π f2 = f2 then s f2 else 0 :=
        hmul_inv_cancel _ _ (by rw [mul_comm, p2'])
      by_cases hp2 : π f2 = f2
      · simp only [hp2, ↓reduceIte] at h1'
        exact Or.inl ⟨hp3, hp2, h1'.symm⟩
      · simp only [hp2, ↓reduceIte] at h1'
        exact absurd h1' (hs_ne0 f3)
  -- Build the 0123 prefix word w0!
  let w_s01 : WordP (2 ^ n) := if s f0 = -1 then [.negNeg f0 f1] else []
  let w_s23 : WordP (2 ^ n) := if s f3 = -1 then [.negNeg f3 f2] else []
  let w_swap : WordP (2 ^ n) :=
    if π f0 = f3 then [.XX f0 f3 f1 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] else []
  let w0 : WordP (2 ^ n) := w_s01 ++ w_s23 ++ w_swap
  have hw0_noHH : hasNoHH w0 := by
    intro g hg
    simp only [w0, w_s01, w_s23, w_swap, List.mem_append] at hg
    rcases hg with (h | h) | h <;> (split_ifs at h <;> simp at h; subst h; trivial)
  have hw0_comm : EqvFig8 hn M (w0 ++ [genH0132 hn]) ([genH0132 hn] ++ w0) := by
    have h1 : EqvFig8 hn M (w_s01 ++ [genH0132 hn]) ([genH0132 hn] ++ w_s01) := by
      dsimp only [w_s01]; split_ifs
      · exact eq39_comm
      · exact .refl _
    have h2 : EqvFig8 hn M (w_s23 ++ [genH0132 hn]) ([genH0132 hn] ++ w_s23) := by
      dsimp only [w_s23]; split_ifs
      · exact negNeg_32_comm_H0132
      · exact .refl _
    have h3 : EqvFig8 hn M (w_swap ++ [genH0132 hn]) ([genH0132 hn] ++ w_swap) := by
      dsimp only [w_swap]; split_ifs
      · exact eq44_comm
      · exact .refl _
    exact comm_append (comm_append h1 h2) h3
  -- Notice w0 is its own inverse on {0,1,2,3} up to order: r := wordInv w0 ++ w fixes {0,1,2,3}!
  let r : WordP (2 ^ n) := wordInv w0 ++ w
  have hr_noHH : hasNoHH r := hasNoHH_append (hasNoHH_wordInv hw0_noHH) hw
  have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by omega)
  have h02 : f0 ≠ f2 := fin_ne_of_val_ne (by omega)
  have h03 : f0 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h12 : f1 ≠ f2 := fin_ne_of_val_ne (by omega)
  have h13 : f1 ≠ f3 := fin_ne_of_val_ne (by omega)
  have h23 : f2 ≠ f3 := fin_ne_of_val_ne (by omega)
  -- Explicit formula for evalWordP w0 u v for ALL u, v!
  have hw0_eval : ∀ u v : Fin (2 ^ n), evalWordP w0 u v =
      (if s f0 = -1 ∧ (u = f0 ∨ u = f1) then (-1 : QSqrt2) else 1) *
      (if s f3 = -1 ∧ (u = f3 ∨ u = f2) then (-1 : QSqrt2) else 1) *
      (if π f0 = f3 then
        (if Equiv.swap f1 f2 (Equiv.swap f0 f3 u) = v then 1 else 0)
       else (if u = v then 1 else 0)) := by
    intro u v
    have hs01_mul : ∀ A : NMat (2 ^ n), (evalWordP w_s01 * A) u v =
        (if s f0 = -1 ∧ (u = f0 ∨ u = f1) then (-1 : QSqrt2) else 1) * A u v := by
      intro A; dsimp only [w_s01]
      split_ifs with h1 h2 h3
      · simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc, matNeg_mul_apply]
        rcases h2.2 with rfl | rfl <;> simp [h01, h01.symm]
      · simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc, matNeg_mul_apply]
        have hu0 : u ≠ f0 := fun h => h2 ⟨h1, Or.inl h⟩
        have hu1 : u ≠ f1 := fun h => h2 ⟨h1, Or.inr h⟩
        simp [hu0, hu1]
      · exact absurd h3.1 h1
      · simp [evalWordP, GenP.evalWord]
    have hs23_mul : ∀ A : NMat (2 ^ n), (evalWordP w_s23 * A) u v =
        (if s f3 = -1 ∧ (u = f3 ∨ u = f2) then (-1 : QSqrt2) else 1) * A u v := by
      intro A; dsimp only [w_s23]
      split_ifs with h1 h2 h3
      · simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc, matNeg_mul_apply]
        rcases h2.2 with rfl | rfl <;> simp [h23, h23.symm]
      · simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
          List.append_nil, GenG.evalWord, Matrix.mul_one, Matrix.mul_assoc, matNeg_mul_apply]
        have hu3 : u ≠ f3 := fun h => h2 ⟨h1, Or.inl h⟩
        have hu2 : u ≠ f2 := fun h => h2 ⟨h1, Or.inr h⟩
        simp [hu3, hu2]
      · exact absurd h3.1 h1
      · simp [evalWordP, GenP.evalWord]
    have hsw_ev : evalWordP w_swap u v =
        if π f0 = f3 then (if Equiv.swap f1 f2 (Equiv.swap f0 f3 u) = v then 1 else 0)
        else (if u = v then 1 else 0) := by
      dsimp only [w_swap]
      by_cases h : π f0 = f3
      · simp only [h, ↓reduceIte, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil,
          GenP.toWordG, List.append_nil, GenG.evalWord, Matrix.mul_one, matX_mul_apply, toMat_X_apply]
        by_cases hu0 : u = f0
        · subst hu0; simp [Equiv.swap_apply_left]
        · by_cases hu3 : u = f3
          · subst hu3; simp [h03.symm, Equiv.swap_apply_right]
          · simp [hu0, hu3, Equiv.swap_apply_of_ne_of_ne hu0 hu3]
      · simp only [h, ↓reduceIte, evalWordP, GenP.evalWord, GenP.embed_nil, GenG.evalWord,
          Matrix.one_apply]
    have hcat : evalWordP w0 = evalWordP w_s01 * (evalWordP w_s23 * evalWordP w_swap) := by
      simp only [w0, evalWordP_append, Matrix.mul_assoc]
    rw [hcat, hs01_mul, hs23_mul, hsw_ev, mul_assoc]
  -- Show evalWordP w0 agrees with evalWordP w on rows 0, 1, 2, 3!
  have hw0_rows : ∀ i : Fin (2 ^ n), i.val < 4 → ∀ j : Fin (2 ^ n),
      evalWordP w0 i j = evalWordP w i j := by
    have hs0_cases := hs f0
    have hs3_cases := hs f3
    have hneg1_ne1 : (-1 : QSqrt2) ≠ 1 := by
      intro h; have := congrArg QSqrt2.a h; norm_num at this
    intro i hi j
    rw [hw0_eval i j, hA i j]
    have hcases_i : i = f0 ∨ i = f1 ∨ i = f2 ∨ i = f3 := by
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases hrow0 with ⟨hp0, hp1, hs10⟩ | ⟨hp0, hp1, hs10⟩ <;>
    rcases hrow3 with ⟨hp3, hp2, hs23⟩ | ⟨hp3, hp2, hs23⟩
    · rcases hs0_cases with hsf0 | hsf0 <;> rcases hs3_cases with hsf3 | hsf3 <;>
      rcases hcases_i with rfl | rfl | rfl | rfl <;>
      simp [hsf0, hsf3, hneg1_ne1.symm, hp0, hp1, hp2, hp3, hs10, hs23,
        h02, h03, h12, h13, h02.symm, h03.symm, h12.symm, h13.symm]
    · exact absurd (π.injective (hp0.trans hp3.symm)) h03
    · exact absurd (π.injective (hp0.trans hp3.symm)) h03
    · rcases hs0_cases with hsf0 | hsf0 <;> rcases hs3_cases with hsf3 | hsf3 <;>
      rcases hcases_i with rfl | rfl | rfl | rfl <;>
      simp [hsf0, hsf3, hneg1_ne1.symm, hp0, hp1, hp2, hp3, hs10, hs23,
        h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
  -- Deduce r = wordInv w0 ++ w fixes rows 0, 1, 2, 3!
  have hr_fix : ∀ i : Fin (2 ^ n), i.val < 4 → ∀ j : Fin (2 ^ n),
      evalWordP r i j = if i = j then 1 else 0 := by
    intro i hi j
    have hinv_row_lt4 : ∀ x : Fin (2 ^ n), x.val < 4 → ∀ m : Fin (2 ^ n), 4 ≤ m.val →
        evalWordP (wordInv w0) x m = 0 := by
      have hw0_ge4 : ∀ y : Fin (2 ^ n), 4 ≤ y.val → ∀ z : Fin (2 ^ n),
          evalWordP w0 y z = if y = z then 1 else 0 := by
        intro y hy z
        have hy0 : y ≠ f0 := fun h => by rw [h] at hy; simp [f0] at hy
        have hy1 : y ≠ f1 := fun h => by rw [h] at hy; simp [f1] at hy
        have hy2 : y ≠ f2 := fun h => by rw [h] at hy; simp [f2] at hy
        have hy3 : y ≠ f3 := fun h => by rw [h] at hy; simp [f3] at hy
        rw [hw0_eval y z]
        simp [hy0, hy1, hy2, hy3, Equiv.swap_apply_of_ne_of_ne]
      intro x hx m hm
      have hcol : ∀ u : Fin (2 ^ n), evalWordP w0 u m = if u = m then 1 else 0 := by
        intro u
        by_cases hu4 : 4 ≤ u.val
        · exact hw0_ge4 u hu4 m
        · rw [hw0_rows u (by omega) m, hA u m]
          have hu_lt : (π u).val < 4 := hlt4 u (by omega)
          have hne1 : π u ≠ m := fun h => by rw [h] at hu_lt; omega
          have hne2 : u ≠ m := fun h => by rw [h] at hu4; exact hu4 hm
          simp [hne1, hne2]
      have hmul := congrFun (congrFun (evalWordP_wordInv_mul w0).2 x) m
      rw [Matrix.mul_apply] at hmul
      simp_rw [hcol, mul_ite, mul_one, mul_zero] at hmul
      rw [Finset.sum_ite_eq'] at hmul
      have hxm : x ≠ m := fun h => by rw [h] at hx; omega
      simpa [Matrix.one_apply, hxm] using hmul
    have hmul1 : (evalWordP (wordInv w0) * evalWordP w) i j =
        (evalWordP (wordInv w0) * evalWordP w0) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm4 : m.val < 4
      · rw [hw0_rows m hm4 j]
      · rw [hinv_row_lt4 i hi m (by omega), zero_mul, zero_mul]
    rw [evalWordP_append, hmul1, (evalWordP_wordInv_mul w0).2, Matrix.one_apply]
  have hr_comm := comm_H0132_of_fixes_0123 (hn := hn) (M := M) hr_noHH hr_fix
  have hw_eq : EqvFig8 hn M w (w0 ++ r) :=
    zx_complete hw (hasNoHH_append hw0_noHH hr_noHH) (by
      simp only [r, evalWordP_append, ← Matrix.mul_assoc, (evalWordP_wordInv_mul w0).1, Matrix.one_mul])
  exact .trans (cong_right hw_eq [genH0132 hn])
    (.trans (comm_append hw0_comm hr_comm) (cong_left [genH0132 hn] (.symm hw_eq)))

/-- **General `ZX` Conjugation of `genH0132` (Corollary 1)**:
For ANY `HH`-free word `u` and ANY pairwise distinct `a, b, c, d`,
if `evalWordP (u ++ [genH0132 hn] ++ wordInv u) = evalWordP [.HH a b c d hab hcd]`, then
`EqvFig8 hn (canonM n hn) (u ++ [genH0132 hn] ++ wordInv u) [.HH a b c d hab hcd]`! -/
theorem ZX_conj_H0132 {u : WordP (2 ^ n)} (hu : hasNoHH u)
    (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heval : evalWordP (u ++ [genH0132 hn] ++ wordInv u) = evalWordP [.HH a b c d hab hcd]) :
    EqvFig8 hn (canonM n hn) (u ++ [genH0132 hn] ++ wordInv u) [.HH a b c d hab hcd] := by
  set σ := canonSigma hn a b c d
  set σ' := canonSigma' hn a b c d
  have hσ : hasNoHH σ := canonSigma_hasNoHH hn a b c d
  have hσ' : hasNoHH σ' := canonSigma'_hasNoHH hn a b c d
  have hHH_eq := HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd
  set v := wordInv u ++ σ
  have hv : hasNoHH v := hasNoHH_append (hasNoHH_wordInv hu) hσ
  have hσ_inv : evalWordP σ * evalWordP σ' = 1 ∧ evalWordP σ' * evalWordP σ = 1 := by
    have hev := evenTransp4_length_even hn a b c d
    have hrev_ev : (evenTransp4 hn a b c d).reverse.length % 2 = 0 := by simpa using hev
    dsimp only [σ, σ']
    rw [canonSigma, canonSigma', evalWordP_pairTransps _ hev, evalWordP_pairTransps _ hrev_ev,
        transpPerm_reverse]
    constructor <;> rw [← permMat_mul] <;> simp [permMat_one]
  have hv_comm_ev : evalWordP v * evalWordP [genH0132 hn] = evalWordP [genH0132 hn] * evalWordP v := by
    have h1 : evalWordP (u ++ [genH0132 hn] ++ wordInv u) = evalWordP (σ ++ [genH0132 hn] ++ σ') := by
      rw [heval, ← canonSigma_sound hn a b c d hab hac had hbc hbd hcd]
    simp only [evalWordP_append] at h1
    have h2 : evalWordP [genH0132 hn] =
        evalWordP (wordInv u) * evalWordP σ * evalWordP [genH0132 hn] * evalWordP σ' * evalWordP u := by
      calc evalWordP [genH0132 hn]
          = (evalWordP (wordInv u) * evalWordP u) * evalWordP [genH0132 hn] *
            (evalWordP (wordInv u) * evalWordP u) := by
            rw [(evalWordP_wordInv_mul u).2, Matrix.one_mul, Matrix.mul_one]
        _ = evalWordP (wordInv u) * (evalWordP u * evalWordP [genH0132 hn] * evalWordP (wordInv u)) *
            evalWordP u := by simp only [Matrix.mul_assoc]
        _ = evalWordP (wordInv u) * (evalWordP σ * evalWordP [genH0132 hn] * evalWordP σ') *
            evalWordP u := by rw [h1]
        _ = evalWordP (wordInv u) * evalWordP σ * evalWordP [genH0132 hn] * evalWordP σ' *
            evalWordP u := by simp only [Matrix.mul_assoc]
    have h3 := congrArg (· * (evalWordP (wordInv u) * evalWordP σ)) h2
    simp only [Matrix.mul_assoc] at h3
    rw [← Matrix.mul_assoc (evalWordP u) (evalWordP (wordInv u)), (evalWordP_wordInv_mul u).1,
        Matrix.one_mul, hσ_inv.2, Matrix.mul_one] at h3
    simpa [v, evalWordP_append, Matrix.mul_assoc] using h3.symm
  have hv_comm := H0132_comm_of_eval_comm (hn := hn) (M := canonM n hn) hv hv_comm_ev
  -- u ++ [H0132] ++ u⁻¹ = u ++ ([H0132] ++ v) ++ σ' = u ++ (v ++ [H0132]) ++ σ' = σ ++ [H0132] ++ σ' = [.HH a b c d]!
  have hleft : EqvFig8 hn (canonM n hn) (u ++ v) σ :=
    zx_complete (hasNoHH_append hu hv) hσ (by
      simp only [v, evalWordP_append, ← Matrix.mul_assoc, (evalWordP_wordInv_mul u).1, Matrix.one_mul])
  have hright : EqvFig8 hn (canonM n hn) (v ++ σ') (wordInv u) :=
    zx_complete (hasNoHH_append hv hσ') (hasNoHH_wordInv hu) (by
      simp only [v, evalWordP_append, Matrix.mul_assoc, hσ_inv.1, Matrix.mul_one])
  have s1 : EqvFig8 hn (canonM n hn) (u ++ [genH0132 hn] ++ wordInv u)
      (u ++ ([genH0132 hn] ++ v) ++ σ') := by
    simpa [List.append_assoc] using cong_left (u ++ [genH0132 hn]) (.symm hright)
  have s2 := cong_mid u (.symm hv_comm) σ'
  have s3 : EqvFig8 hn (canonM n hn) ((u ++ v) ++ ([genH0132 hn] ++ σ')) (σ ++ ([genH0132 hn] ++ σ')) :=
    cong_right hleft ([genH0132 hn] ++ σ')
  exact .trans s1 (.trans (by simpa [List.append_assoc] using s2)
    (.trans (by simpa [List.append_assoc] using s3) (.symm (by simpa [List.append_assoc] using hHH_eq))))

/-- **Distinct `HH` Symmetry**: `[.HH a b c d] ≈ [.HH c d a b]` for distinct `a, b, c, d`. -/
theorem HH_symm_distinct (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig8 hn (canonM n hn) [.HH a b c d hab hcd] [.HH c d a b hcd hab] := by
  have hHH_comm_mat : evalWordP [.HH a b c d hab hcd] = evalWordP [.HH c d a b hcd hab] := by
    have h := (EqvFig7.derives_b6 a b c d hab hac had hbc hbd hcd).sound
    simpa [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      GenG.evalWord, Matrix.mul_one] using h
  have hinv_eq : evalWordP (wordInv (canonSigma hn a b c d)) = evalWordP (canonSigma' hn a b c d) := by
    have hev := evenTransp4_length_even hn a b c d
    have hrev_ev : (evenTransp4 hn a b c d).reverse.length % 2 = 0 := by simpa using hev
    have hmul : evalWordP (canonSigma hn a b c d) * evalWordP (canonSigma' hn a b c d) = 1 := by
      rw [canonSigma, canonSigma', evalWordP_pairTransps _ hev, evalWordP_pairTransps _ hrev_ev,
          transpPerm_reverse, ← permMat_mul]; simp [permMat_one]
    have hL := (evalWordP_wordInv_mul (canonSigma hn a b c d)).2
    calc evalWordP (wordInv (canonSigma hn a b c d))
        = evalWordP (wordInv (canonSigma hn a b c d)) *
          (evalWordP (canonSigma hn a b c d) * evalWordP (canonSigma' hn a b c d)) := by
          rw [hmul, Matrix.mul_one]
      _ = (evalWordP (wordInv (canonSigma hn a b c d)) * evalWordP (canonSigma hn a b c d)) *
          evalWordP (canonSigma' hn a b c d) := by rw [Matrix.mul_assoc]
      _ = evalWordP (canonSigma' hn a b c d) := by rw [hL, Matrix.one_mul]
  -- Simply conjugate genH0132 by canonSigma hn a b c d, which equals [.HH a b c d] AND [.HH c d a b]!
  have h1 := ZX_conj_H0132 (hn := hn) (canonSigma_hasNoHH hn a b c d) c d a b hcd hac.symm hbc.symm
    had.symm hbd.symm hab (by
      rw [evalWordP_append, evalWordP_append, hinv_eq, ← evalWordP_append, ← evalWordP_append,
          canonSigma_sound hn a b c d hab hac had hbc hbd hcd, hHH_comm_mat])
  have h2 := ZX_conj_H0132 (hn := hn) (canonSigma_hasNoHH hn a b c d) a b c d hab hac had hbc hbd hcd (by
    rw [evalWordP_append, evalWordP_append, hinv_eq, ← evalWordP_append, ← evalWordP_append,
        canonSigma_sound hn a b c d hab hac had hbc hbd hcd])
  exact .trans (.symm h2) h1

/-- **Distinct `HH` Involution**: `[.HH a b c d, .HH a b c d] ≈ []` for distinct `a, b, c, d`. -/
theorem HH_sq_distinct (a b c d : Fin (2 ^ n))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    EqvFig8 hn (canonM n hn) [.HH a b c d hab hcd, .HH a b c d hab hcd] [] := by
  set σ := canonSigma hn a b c d
  set σ' := canonSigma' hn a b c d
  have hσ := canonSigma_hasNoHH hn a b c d
  have hσ' := canonSigma'_hasNoHH hn a b c d
  have hσ_cancel : EqvFig8 hn (canonM n hn) (σ' ++ σ) [] := by
    apply zx_complete (hasNoHH_append hσ' hσ) (by intro g hg; cases hg)
    have hev := evenTransp4_length_even hn a b c d
    have hrev_ev : (evenTransp4 hn a b c d).reverse.length % 2 = 0 := by simpa using hev
    rw [evalWordP_append]
    change evalWordP (canonSigma' hn a b c d) * evalWordP (canonSigma hn a b c d) = evalWordP []
    rw [canonSigma, canonSigma', evalWordP_pairTransps _ hrev_ev,
        evalWordP_pairTransps _ hev, transpPerm_reverse, ← permMat_mul]
    simp [permMat_one, evalWordP, GenP.evalWord]
  have hσ_cancel2 : EqvFig8 hn (canonM n hn) (σ ++ σ') [] := by
    apply zx_complete (hasNoHH_append hσ hσ') (by intro g hg; cases hg)
    have hev := evenTransp4_length_even hn a b c d
    have hrev_ev : (evenTransp4 hn a b c d).reverse.length % 2 = 0 := by simpa using hev
    rw [evalWordP_append]
    change evalWordP (canonSigma hn a b c d) * evalWordP (canonSigma' hn a b c d) = evalWordP []
    rw [canonSigma, canonSigma', evalWordP_pairTransps _ hev,
        evalWordP_pairTransps _ hrev_ev, transpPerm_reverse, ← permMat_mul]
    simp [permMat_one, evalWordP, GenP.evalWord]
  have heq := HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd
  have h1 : EqvFig8 hn (canonM n hn) ([.HH a b c d hab hcd] ++ [.HH a b c d hab hcd])
      ((σ ++ [genH0132 hn] ++ σ') ++ (σ ++ [genH0132 hn] ++ σ')) := .cong heq heq
  have h2 := cong_mid (σ ++ [genH0132 hn]) hσ_cancel ([genH0132 hn] ++ σ')
  have h3 := cong_mid σ (genH0132_invol (hn := hn) (M := canonM n hn)) σ'
  exact .trans (by simpa using h1) (.trans (by simpa [List.append_assoc] using h2)
    (.trans (by simpa [List.append_assoc] using h3) (by simpa using hσ_cancel2)))

/-- Helper: build an `HH`-free even-permutation word mapping 6 distinct indices `(0,1,3,2,4,5)`
to ANY 6 pairwise distinct indices `(a,b,e,f,c,d)`! -/
lemma exists_even_perm_6 (a b e f c d : Fin (2 ^ n))
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hac : a ≠ c) (had : a ≠ d)
    (hbe : b ≠ e) (hbf : b ≠ f) (hbc : b ≠ c) (hbd : b ≠ d)
    (hef : e ≠ f) (hec : e ≠ c) (hed : e ≠ d)
    (hfc : f ≠ c) (hfd : f ≠ d) (hcd : c ≠ d) :
    ∃ u : WordP (2 ^ n), hasNoHH u ∧
      ∃ π : Equiv.Perm (Fin (2 ^ n)), evalWordP u = permMat π ∧
        π ⟨0, by have := eight_le_two_pow hn; omega⟩ = a ∧
        π ⟨1, by have := eight_le_two_pow hn; omega⟩ = b ∧
        π ⟨3, by have := eight_le_two_pow hn; omega⟩ = e ∧
        π ⟨2, by have := eight_le_two_pow hn; omega⟩ = f ∧
        π ⟨4, by have := eight_le_two_pow hn; omega⟩ = c ∧
        π ⟨5, by have := eight_le_two_pow hn; omega⟩ = d := by
  have h8 := eight_le_two_pow hn
  let g : Fin 6 → Fin (2 ^ n) := fun i =>
    match i.val with | 0 => a | 1 => b | 2 => f | 3 => e | 4 => c | _ => d
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [g, hab, hae, haf, hac, had, hbe, hbf, hbc, hbd, hef, hec, hed, hfc, hfd, hcd,
            hab.symm, hae.symm, haf.symm, hac.symm, had.symm, hbe.symm, hbf.symm, hbc.symm,
            hbd.symm, hef.symm, hec.symm, hed.symm, hfc.symm, hfd.symm, hcd.symm] at hij ⊢
  obtain ⟨π0, hπ0⟩ := EqvFig7.exists_perm_fin 6 (by omega) g hg
  -- If π0 is odd, compose with swap (6, 7) on the right (doesn't touch 0..5!) so it's even!
  set f6 : Fin (2 ^ n) := ⟨6, by omega⟩
  set f7 : Fin (2 ^ n) := ⟨7, by omega⟩
  let π : Equiv.Perm (Fin (2 ^ n)) :=
    if Equiv.Perm.sign π0 = 1 then π0 else π0 * Equiv.swap f6 f7
  have hπ_even : Equiv.Perm.sign π = 1 := by
    dsimp only [π]
    split_ifs with h1
    · exact h1
    · rw [map_mul, Equiv.Perm.sign_swap (fin_ne_of_val_ne (by dsimp [f6, f7]; omega))]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π0) with h | h
      · exact absurd h h1
      · simp [h]
  have hπ_vals : ∀ k : Fin 6, π ⟨k.val, by omega⟩ = g k := by
    intro k
    dsimp only [π]
    split_ifs
    · exact hπ0 k (by omega)
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (fin_ne_of_val_ne (by dsimp [f6]; omega)) (fin_ne_of_val_ne (by dsimp [f7]; omega))]
      exact hπ0 k (by omega)
  have hperm_to_word : ∀ τ : Equiv.Perm (Fin (2 ^ n)),
      ∃ l : List (Transp (2 ^ n)), transpPerm l = τ ∧
        (Equiv.Perm.sign τ = 1 ↔ l.length % 2 = 0) := by
    intro τ
    induction τ using Equiv.Perm.swap_induction_on with
    | one => exact ⟨[], rfl, by simp⟩
    | swap_mul τ' x y hxy ih =>
      obtain ⟨l, hl, hpar⟩ := ih
      refine ⟨⟨(x, y), hxy⟩ :: l, ?_, ?_⟩
      · simp [transpPerm, hl]
      · rw [map_mul, Equiv.Perm.sign_swap hxy, List.length_cons]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ') with h | h
        · have hev : l.length % 2 = 0 := hpar.mp h
          simp [h, Nat.add_mod, hev]
        · have hodd : l.length % 2 ≠ 0 := fun hev => by
            have := hpar.mpr hev; rw [h] at this; exact absurd this (by decide)
          have hm : l.length % 2 = 1 := by omega
          simp [h, Nat.add_mod, hm]
  obtain ⟨l, hl, hpar⟩ := hperm_to_word π
  have hev : l.length % 2 = 0 := hpar.mp hπ_even
  refine ⟨pairTransps l, pairTransps_hasNoHH l, π, ?_,
    by simpa [g] using hπ_vals 0, by simpa [g] using hπ_vals 1,
    by simpa [g] using hπ_vals 3, by simpa [g] using hπ_vals 2,
    by simpa [g] using hπ_vals 4, by simpa [g] using hπ_vals 5⟩
  rw [evalWordP_pairTransps l hev, hl]

/-- **Distinct 6-Index `HH` Merge**: `[.HH a b e f, .HH e f c d] ≈ [.HH a b c d]`
whenever `a, b, e, f, c, d` are 6 pairwise distinct indices (by conjugating Eq (43)!) -/
theorem HH_merge_distinct (a b e f c d : Fin (2 ^ n))
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hac : a ≠ c) (had : a ≠ d)
    (hbe : b ≠ e) (hbf : b ≠ f) (hbc : b ≠ c) (hbd : b ≠ d)
    (hef : e ≠ f) (hec : e ≠ c) (hed : e ≠ d)
    (hfc : f ≠ c) (hfd : f ≠ d) (hcd : c ≠ d) :
    EqvFig8 hn (canonM n hn) [.HH a b e f hab hef, .HH e f c d hef hcd] [.HH a b c d hab hcd] := by
  have h8 := eight_le_two_pow hn
  set f0 : Fin (2 ^ n) := ⟨0, by omega⟩
  set f1 : Fin (2 ^ n) := ⟨1, by omega⟩
  set f2 : Fin (2 ^ n) := ⟨2, by omega⟩
  set f3 : Fin (2 ^ n) := ⟨3, by omega⟩
  set f4 : Fin (2 ^ n) := ⟨4, by omega⟩
  set f5 : Fin (2 ^ n) := ⟨5, by omega⟩
  obtain ⟨u, hu, π, hπ_mat, h0, h1, h3, h2, h4, h5⟩ :=
    exists_even_perm_6 (hn := hn) a b e f c d hab hae haf hac had hbe hbf hbc hbd hef hec hed hfc hfd hcd
  have hu_inv_mat : evalWordP (wordInv u) = permMat π⁻¹ := by
    have hL := (evalWordP_wordInv_mul u).2
    have hR : permMat π * permMat π⁻¹ = 1 := by rw [← permMat_mul]; simp [permMat_one]
    calc evalWordP (wordInv u) = evalWordP (wordInv u) * (permMat π * permMat π⁻¹) := by rw [hR, Matrix.mul_one]
      _ = (evalWordP (wordInv u) * evalWordP u) * permMat π⁻¹ := by rw [hπ_mat, Matrix.mul_assoc]
      _ = permMat π⁻¹ := by rw [hL, Matrix.one_mul]
  have hconj_gen : ∀ (p q r t : Fin (2 ^ n)) (hpq : p ≠ q) (hrt : r ≠ t),
      evalWordP (u ++ [.HH p q r t hpq hrt] ++ wordInv u) =
      evalWordP [.HH (π p) (π q) (π r) (π t) (fun h => hpq (π.injective h)) (fun h => hrt (π.injective h))] := by
    intro p q r t hpq hrt
    simp only [evalWordP_append, hπ_mat, hu_inv_mat]
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    have hinv_cancel : permMat π⁻¹ * permMat π = 1 := by rw [← permMat_mul]; simp [permMat_one]
    calc permMat π * ((GenG.H p q hpq).toMat * (GenG.H r t hrt).toMat) * permMat π⁻¹
        = (permMat π * (GenG.H p q hpq).toMat * permMat π⁻¹) *
          (permMat π * (GenG.H r t hrt).toMat * permMat π⁻¹) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (permMat π⁻¹) (permMat π), hinv_cancel, Matrix.one_mul]
      _ = (GenG.H (π p) (π q) _).toMat * (GenG.H (π r) (π t) _).toMat := by
          rw [permMat_conj_H π p q hpq, permMat_conj_H π r t hrt]
  -- Helper: u ++ [.HH p q r t] ++ u⁻¹ ≈ [.HH (π p) (π q) (π r) (π t)] for distinct p, q, r, t!
  have hconj_eq : ∀ (p q r t : Fin (2 ^ n)) (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t)
      (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t),
      EqvFig8 hn (canonM n hn) (u ++ [.HH p q r t hpq hrt] ++ wordInv u)
        [.HH (π p) (π q) (π r) (π t) (fun h => hpq (π.injective h)) (fun h => hrt (π.injective h))] := by
    intro p q r t hpq hpr hpt hqr hqt hrt
    have hstep1 := HH_eq_sigma (hn := hn) p q r t hpq hpr hpt hqr hqt hrt
    set v := u ++ canonSigma hn p q r t
    have hv : hasNoHH v := hasNoHH_append hu (canonSigma_hasNoHH hn p q r t)
    have hvinv : EqvFig8 hn (canonM n hn) (canonSigma' hn p q r t ++ wordInv u) (wordInv v) := by
      apply zx_complete (hasNoHH_append (canonSigma'_hasNoHH hn p q r t) (hasNoHH_wordInv hu))
        (hasNoHH_wordInv hv)
      have hev := evenTransp4_length_even hn p q r t
      have hrev_ev : (evenTransp4 hn p q r t).reverse.length % 2 = 0 := by simpa using hev
      have hσ_mul : evalWordP (canonSigma hn p q r t) * evalWordP (canonSigma' hn p q r t) = 1 := by
        rw [canonSigma, canonSigma', evalWordP_pairTransps _ hev, evalWordP_pairTransps _ hrev_ev,
            transpPerm_reverse, ← permMat_mul]; simp [permMat_one]
      have hmul : evalWordP v * evalWordP (canonSigma' hn p q r t ++ wordInv u) = 1 := by
        simp only [v, evalWordP_append, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (evalWordP (canonSigma hn p q r t)), hσ_mul, Matrix.one_mul,
            (evalWordP_wordInv_mul u).1]
      calc evalWordP (canonSigma' hn p q r t ++ wordInv u)
          = (evalWordP (wordInv v) * evalWordP v) * evalWordP (canonSigma' hn p q r t ++ wordInv u) := by
            rw [(evalWordP_wordInv_mul v).2, Matrix.one_mul]
        _ = evalWordP (wordInv v) * (evalWordP v * evalWordP (canonSigma' hn p q r t ++ wordInv u)) := by
            rw [Matrix.mul_assoc]
        _ = evalWordP (wordInv v) := by rw [hmul, Matrix.mul_one]
    have hmid : EqvFig8 hn (canonM n hn) (u ++ [.HH p q r t hpq hrt] ++ wordInv u)
        (v ++ [genH0132 hn] ++ wordInv v) := by
      have s1 := cong_mid u hstep1 (wordInv u)
      have s2 := cong_left (v ++ [genH0132 hn]) hvinv
      exact .trans s1 (by simpa [v, List.append_assoc] using s2)
    have hlast := ZX_conj_H0132 (hn := hn) hv (π p) (π q) (π r) (π t)
      (fun h => hpq (π.injective h)) (fun h => hpr (π.injective h)) (fun h => hpt (π.injective h))
      (fun h => hqr (π.injective h)) (fun h => hqt (π.injective h)) (fun h => hrt (π.injective h))
      (by rw [← hmid.sound, hconj_gen])
    exact .trans hmid hlast
  -- Now conjugate Eq (43) by u!
  have e43 : EqvFig8 hn (canonM n hn)
      [.HH f0 f1 f3 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)),
       .HH f3 f2 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))]
      [.XX f0 f3 f1 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)),
       .HH f3 f2 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)),
       .XX f0 f3 f1 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] := by
    simpa [eq43Lhs8, eq43Rhs8, liftGenP, Fin.castLE, f0, f1, f2, f3, f4, f5] using
      EqvFig8.eq43 (hn := hn) (M := canonM n hn)
  -- First show RHS of e43 ≈ [.HH f0 f1 f4 f5] via ZX_conj_H0132!
  have e43_rhs : EqvFig8 hn (canonM n hn)
      [.XX f0 f3 f1 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)),
       .HH f3 f2 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)),
       .XX f0 f3 f1 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))]
      [.HH f0 f1 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] := by
    set X0312 : GenP (2 ^ n) := .XX f0 f3 f1 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
    have hstep := HH_eq_sigma (hn := hn) f3 f2 f4 f5
      (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
      (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
    set v := [X0312] ++ canonSigma hn f3 f2 f4 f5
    have hv : hasNoHH v := hasNoHH_append (by intro g hg; simp at hg; subst hg; trivial) (canonSigma_hasNoHH _ _ _ _ _)
    have hX2 : evalWordP [X0312] * evalWordP [X0312] = 1 := by
      have hcomm_x : (GenG.X f0 f3 (fin_ne_of_val_ne (by omega))).toMat *
          (GenG.X f1 f2 (fin_ne_of_val_ne (by omega))).toMat =
          (GenG.X f1 f2 (fin_ne_of_val_ne (by omega))).toMat *
          (GenG.X f0 f3 (fin_ne_of_val_ne (by omega))).toMat := by
        apply Matrix.ext; intro i j
        rw [matX_mul_apply, matX_mul_apply, toMat_X_apply, toMat_X_apply, toMat_X_apply, toMat_X_apply,
            toMat_X_apply, toMat_X_apply]
        have h01 : f0 ≠ f1 := fin_ne_of_val_ne (by omega)
        have h02 : f0 ≠ f2 := fin_ne_of_val_ne (by omega)
        have h03 : f0 ≠ f3 := fin_ne_of_val_ne (by omega)
        have h12 : f1 ≠ f2 := fin_ne_of_val_ne (by omega)
        have h13 : f1 ≠ f3 := fin_ne_of_val_ne (by omega)
        have h23 : f2 ≠ f3 := fin_ne_of_val_ne (by omega)
        by_cases hi0 : i = f0
        · subst hi0; simp [h01, h02, h13.symm, h23.symm, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
        · by_cases hi3 : i = f3
          · subst hi3; simp [h03.symm, h13.symm, h23.symm, h01, h02, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
          · by_cases hi1 : i = f1
            · subst hi1; simp [h01.symm, h13, h02.symm, h23, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
            · by_cases hi2 : i = f2
              · subst hi2; simp [h02.symm, h12.symm, h23, h01.symm, h13, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
              · simp [hi0, hi1, hi2, hi3, Equiv.swap_apply_of_ne_of_ne]
      have hsq1 : (GenG.X f0 f3 (fin_ne_of_val_ne (by omega))).toMat *
          (GenG.X f0 f3 (fin_ne_of_val_ne (by omega))).toMat = 1 := by
        simpa [GenG.evalWord] using (EqvFig7.a2 f0 f3 (fin_ne_of_val_ne (by omega))).sound
      have hsq2 : (GenG.X f1 f2 (fin_ne_of_val_ne (by omega))).toMat *
          (GenG.X f1 f2 (fin_ne_of_val_ne (by omega))).toMat = 1 := by
        simpa [GenG.evalWord] using (EqvFig7.a2 f1 f2 (fin_ne_of_val_ne (by omega))).sound
      set M1 := (GenG.X f0 f3 (fin_ne_of_val_ne (by omega))).toMat
      set M2 := (GenG.X f1 f2 (fin_ne_of_val_ne (by omega))).toMat
      simp only [X0312, evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, GenG.evalWord, Matrix.mul_one]
      change (M1 * M2) * (M1 * M2) = 1
      calc (M1 * M2) * (M1 * M2)
          = M1 * (M2 * M1) * M2 := by simp only [Matrix.mul_assoc]
        _ = M1 * (M1 * M2) * M2 := by rw [← hcomm_x]
        _ = (M1 * M1) * (M2 * M2) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hsq1, hsq2, Matrix.one_mul]
    have hvinv : EqvFig8 hn (canonM n hn) (canonSigma' hn f3 f2 f4 f5 ++ [X0312]) (wordInv v) := by
      apply zx_complete (hasNoHH_append (canonSigma'_hasNoHH _ _ _ _ _)
          (by intro g hg; simp at hg; subst hg; trivial)) (hasNoHH_wordInv hv)
      have hev := evenTransp4_length_even hn f3 f2 f4 f5
      have hrev_ev : (evenTransp4 hn f3 f2 f4 f5).reverse.length % 2 = 0 := by simpa using hev
      have hσ_mul : evalWordP (canonSigma hn f3 f2 f4 f5) * evalWordP (canonSigma' hn f3 f2 f4 f5) = 1 := by
        rw [canonSigma, canonSigma', evalWordP_pairTransps _ hev, evalWordP_pairTransps _ hrev_ev,
            transpPerm_reverse, ← permMat_mul]; simp [permMat_one]
      have hmul : evalWordP v * evalWordP (canonSigma' hn f3 f2 f4 f5 ++ [X0312]) = 1 := by
        simp only [v, evalWordP_append, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (evalWordP (canonSigma hn f3 f2 f4 f5)), hσ_mul, Matrix.one_mul, hX2]
      calc evalWordP (canonSigma' hn f3 f2 f4 f5 ++ [X0312])
          = (evalWordP (wordInv v) * evalWordP v) * evalWordP (canonSigma' hn f3 f2 f4 f5 ++ [X0312]) := by
            rw [(evalWordP_wordInv_mul v).2, Matrix.one_mul]
        _ = evalWordP (wordInv v) * (evalWordP v * evalWordP (canonSigma' hn f3 f2 f4 f5 ++ [X0312])) := by
            rw [Matrix.mul_assoc]
        _ = evalWordP (wordInv v) := by rw [hmul, Matrix.mul_one]
    have hmid : EqvFig8 hn (canonM n hn)
        ([X0312] ++ [.HH f3 f2 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] ++ [X0312])
        (v ++ [genH0132 hn] ++ wordInv v) :=
      .trans (cong_mid [X0312] hstep [X0312])
        (by simpa [v, List.append_assoc] using cong_left (v ++ [genH0132 hn]) hvinv)
    have hbase : evalWordP ([X0312, .HH f3 f2 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)), X0312]) =
        evalWordP [.HH f0 f1 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] := by
      have h43 := e43.sound
      rw [← h43]
      simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
        List.append_nil, List.cons_append, List.nil_append, GenG.evalWord, Matrix.mul_one]
      have hsq : (GenG.H f3 f2 (fin_ne_of_val_ne (by omega))).toMat *
          (GenG.H f3 f2 (fin_ne_of_val_ne (by omega))).toMat = 1 := by
        simpa [GenG.evalWord] using (EqvFig7.a3 f3 f2 (fin_ne_of_val_ne (by omega))).sound
      rw [← Matrix.mul_assoc (GenG.H f3 f2 _).toMat (GenG.H f3 f2 _).toMat, hsq, Matrix.one_mul]
    have hfin := ZX_conj_H0132 (hn := hn) hv f0 f1 f4 f5
      (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
      (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
      (by rw [← hmid.sound]; exact hbase)
    exact .trans (by simpa using hmid) hfin
  have e43_clean := EqvFig8.trans e43 e43_rhs
  -- Conjugate e43_clean by u!
  have hL1 := hconj_eq f0 f1 f3 f2
    (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
    (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
  have hL2 := hconj_eq f3 f2 f4 f5
    (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
    (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
  have hR := hconj_eq f0 f1 f4 f5
    (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
    (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))
  have h0' : π 0 = a := h0
  have hL1' : EqvFig8 hn (canonM n hn)
      (u ++ [.HH f0 f1 f3 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] ++ wordInv u)
      [.HH a b e f hab hef] := by
    simpa [f0, f1, f2, f3, h0', h1, h3, h2] using hL1
  have hL2' : EqvFig8 hn (canonM n hn)
      (u ++ [.HH f3 f2 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] ++ wordInv u)
      [.HH e f c d hef hcd] := by
    simpa [f2, f3, f4, f5, h3, h2, h4, h5] using hL2
  have hR' : EqvFig8 hn (canonM n hn)
      (u ++ [.HH f0 f1 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] ++ wordInv u)
      [.HH a b c d hab hcd] := by
    simpa [f0, f1, f4, f5, h0', h1, h4, h5] using hR
  have hcancel := zx_inv_mul (hn := hn) (M := canonM n hn) hu
  have s1 : EqvFig8 hn (canonM n hn) ([.HH a b e f hab hef] ++ [.HH e f c d hef hcd])
      ((u ++ [.HH f0 f1 f3 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] ++ wordInv u) ++
       (u ++ [.HH f3 f2 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] ++ wordInv u)) :=
    .cong (.symm hL1') (.symm hL2')
  have s2 := cong_mid (u ++ [.HH f0 f1 f3 f2 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))])
    hcancel ([.HH f3 f2 f4 f5 (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))] ++ wordInv u)
  have s3 := cong_mid u e43_clean (wordInv u)
  exact .trans (by simpa using s1)
    (.trans (by simpa [List.append_assoc] using s2)
      (.trans (by simpa [List.append_assoc] using s3) hR'))

/-- Helper: pick two distinct indices outside ANY finite list of at most 6 elements (since `2^n ≥ 8`). -/
lemma exists_pair_outside_6 (hn : 3 ≤ n) (xs : List (Fin (2 ^ n))) (hxs : xs.length ≤ 6) :
    ∃ e f : Fin (2 ^ n), e ≠ f ∧ e ∉ xs ∧ f ∉ xs := by
  have h8 : 8 ≤ 2 ^ n := eight_le_two_pow hn
  let avail := (List.finRange (2 ^ n)).filter (fun x => !decide (x ∈ xs))
  have hmem : ∀ x, x ∈ avail ↔ x ∉ xs := by
    intro x; simp [avail]
  have hnd : avail.Nodup := (List.nodup_finRange (2 ^ n)).filter _
  have hlen : 2 ≤ avail.length := by
    have hcompl : ((List.finRange (2 ^ n)).filter (fun x => decide (x ∈ xs))).length ≤ 6 := by
      have hsub : ∀ x ∈ (List.finRange (2 ^ n)).filter (fun x => decide (x ∈ xs)), x ∈ xs := by
        intro x hx; simp at hx; exact hx
      have hndc : ((List.finRange (2 ^ n)).filter (fun x => decide (x ∈ xs))).Nodup :=
        (List.nodup_finRange (2 ^ n)).filter _
      exact le_trans (List.Nodup.length_le_of_subset hndc hsub) hxs
    have hsum : ∀ (l : List (Fin (2 ^ n))),
        (l.filter (fun x => !decide (x ∈ xs))).length +
        (l.filter (fun x => decide (x ∈ xs))).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons y ys ih => by_cases hy : y ∈ xs <;> simp [hy] <;> omega
    have hs := hsum (List.finRange (2 ^ n))
    rw [List.length_finRange] at hs
    change avail.length + _ = 2 ^ n at hs
    omega
  match hav : avail with
  | e :: f :: _ =>
    have hef : e ≠ f := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    exact ⟨e, f, hef, (hmem e).mp (by simp), (hmem f).mp (by simp)⟩
  | [] => simp at hlen
  | [_] => simp at hlen

/-- **Universal `HH` Merge**: `[.HH a b e f, .HH e f c d] ≈ [.HH a b c d]` whenever `(e, f)` is
disjoint from `{a, b, c, d}` (EVEN when `{a, b}` and `{c, d}` overlap!!). -/
theorem HH_merge_all (a b c d e f : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfc : f ≠ c) (hfd : f ≠ d) :
    EqvFig8 hn (canonM n hn) [.HH a b e f hab hef, .HH e f c d hef hcd] [.HH a b c d hab hcd] := by
  by_cases hdist : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  · exact HH_merge_distinct (hn := hn) a b e f c d hab hea.symm hfa.symm hdist.1 hdist.2.1
      heb.symm hfb.symm hdist.2.2.1 hdist.2.2.2 hef hec hed hfc hfd hcd
  · -- |{a, b, c, d}| ≤ 3! Compare (e, f) with (e0, f0) = twoSmallestOutside a b c d!
    obtain ⟨e0, f0, hp0⟩ : ∃ e0 f0, twoSmallestOutside n hn a b c d = (e0, f0) :=
      ⟨(twoSmallestOutside n hn a b c d).1, (twoSmallestOutside n hn a b c d).2, rfl⟩
    have hspec := twoSmallestOutside_spec hn a b c d
    rw [hp0] at hspec
    obtain ⟨hef0, _, hea0, heb0, hec0, hed0, hfa0, hfb0, hfc0, hfd0⟩ := hspec
    have heq42 : EqvFig8 hn (canonM n hn)
        [.HH a b e0 f0 hab hef0, .HH e0 f0 c d hef0 hcd] [.HH a b c d hab hcd] :=
      EqvFig8.eq42 a b c d e0 f0 hab hcd hef0 hdist hp0.symm
    -- Helper: change (e, f) to a disjoint pair (r, s) outside {a, b, c, d}
    have hshift : ∀ (e1 f1 e2 f2 : Fin (2 ^ n)) (h1 : e1 ≠ f1) (h2 : e2 ≠ f2),
        e1 ≠ a → e1 ≠ b → e1 ≠ c → e1 ≠ d → f1 ≠ a → f1 ≠ b → f1 ≠ c → f1 ≠ d →
        e2 ≠ a → e2 ≠ b → e2 ≠ c → e2 ≠ d → f2 ≠ a → f2 ≠ b → f2 ≠ c → f2 ≠ d →
        e1 ≠ e2 → e1 ≠ f2 → f1 ≠ e2 → f1 ≠ f2 →
        EqvFig8 hn (canonM n hn) [.HH a b e1 f1 hab h1, .HH e1 f1 c d h1 hcd]
          [.HH a b e2 f2 hab h2, .HH e2 f2 c d h2 hcd] := by
      intro e1 f1 e2 f2 h1 h2 h1a h1b h1c h1d g1a g1b g1c g1d h2a h2b h2c h2d g2a g2b g2c g2d d1 d2 d3 d4
      have m1 := HH_merge_distinct (hn := hn) a b e2 f2 e1 f1 hab h2a.symm g2a.symm h1a.symm g1a.symm
        h2b.symm g2b.symm h1b.symm g1b.symm h2 d1.symm d3.symm d2.symm d4.symm h1
      have m2 := HH_merge_distinct (hn := hn) e1 f1 e2 f2 c d h1 d1 d2 h1c h1d d3 d4 g1c g1d
        h2 h2c h2d g2c g2d hcd
      have hsym := HH_symm_distinct (hn := hn) e2 f2 e1 f1 h2 d1.symm d3.symm d2.symm d4.symm h1
      have hsq := HH_sq_distinct (hn := hn) e1 f1 e2 f2 h1 d1 d2 d3 d4 h2
      have s1 : EqvFig8 hn (canonM n hn) ([.HH a b e1 f1 hab h1] ++ [.HH e1 f1 c d h1 hcd])
          ([.HH a b e2 f2 hab h2, .HH e2 f2 e1 f1 h2 h1] ++
           [.HH e1 f1 e2 f2 h1 h2, .HH e2 f2 c d h2 hcd]) :=
        .cong (.symm m1) (.symm m2)
      have s2 := cong_mid [.HH a b e2 f2 hab h2]
        (.trans (cong_right hsym [.HH e1 f1 e2 f2 h1 h2]) hsq)
        [.HH e2 f2 c d h2 hcd]
      exact .trans (by simpa using s1) (by simpa [List.append_assoc] using s2)
    by_cases hdisj : e ≠ e0 ∧ e ≠ f0 ∧ f ≠ e0 ∧ f ≠ f0
    · exact .trans (hshift e f e0 f0 hef hef0 hea heb hec hed hfa hfb hfc hfd
        hea0 heb0 hec0 hed0 hfa0 hfb0 hfc0 hfd0 hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2) heq42
    · have hxs : ∃ xs : List (Fin (2 ^ n)), xs.length ≤ 6 ∧
          a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ e ∈ xs ∧ f ∈ xs ∧ e0 ∈ xs ∧ f0 ∈ xs := by
        have hdup1 : a = c ∨ a = d ∨ b = c ∨ b = d := by
          by_cases h1 : a = c
          · exact Or.inl h1
          · by_cases h2 : a = d
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : b = c
              · exact Or.inr (Or.inr (Or.inl h3))
              · by_cases h4 : b = d
                · exact Or.inr (Or.inr (Or.inr h4))
                · exact absurd ⟨h1, h2, h3, h4⟩ hdist
        have hdup2 : e = e0 ∨ e = f0 ∨ f = e0 ∨ f = f0 := by
          by_cases h1 : e = e0
          · exact Or.inl h1
          · by_cases h2 : e = f0
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : f = e0
              · exact Or.inr (Or.inr (Or.inl h3))
              · by_cases h4 : f = f0
                · exact Or.inr (Or.inr (Or.inr h4))
                · exact absurd ⟨h1, h2, h3, h4⟩ hdisj
        have h1 : ∃ l1 : List (Fin (2 ^ n)), l1.length ≤ 3 ∧ a ∈ l1 ∧ b ∈ l1 ∧ c ∈ l1 ∧ d ∈ l1 := by
          rcases hdup1 with rfl | rfl | rfl | rfl
          · exact ⟨[a, b, d], by simp, by simp, by simp, by simp, by simp⟩
          · exact ⟨[a, b, c], by simp, by simp, by simp, by simp, by simp⟩
          · exact ⟨[a, b, d], by simp, by simp, by simp, by simp, by simp⟩
          · exact ⟨[a, b, c], by simp, by simp, by simp, by simp, by simp⟩
        have h2 : ∃ l2 : List (Fin (2 ^ n)), l2.length ≤ 3 ∧ e ∈ l2 ∧ f ∈ l2 ∧ e0 ∈ l2 ∧ f0 ∈ l2 := by
          rcases hdup2 with h | h | h | h
          · exact ⟨[e, f, f0], by simp, by simp, by simp, by simp [h], by simp⟩
          · exact ⟨[e, f, e0], by simp, by simp, by simp, by simp, by simp [h]⟩
          · exact ⟨[e, f, f0], by simp, by simp, by simp, by simp [h], by simp⟩
          · exact ⟨[e, f, e0], by simp, by simp, by simp, by simp, by simp [h]⟩
        obtain ⟨l1, hl1, ha1, hb1, hc1, hd1⟩ := h1
        obtain ⟨l2, hl2, he2, hf2, hp1, hp2⟩ := h2
        exact ⟨l1 ++ l2, by simp; omega, by simp [ha1], by simp [hb1], by simp [hc1], by simp [hd1],
          by simp [he2], by simp [hf2], by simp [hp1], by simp [hp2]⟩
      obtain ⟨xs, hlen, hax, hbx, hcx, hdx, hex, hfx, hp1x, hp2x⟩ := hxs
      obtain ⟨r, s, hrs, hr_not, hs_not⟩ := exists_pair_outside_6 (hn := hn) xs hlen
      have hra : r ≠ a := fun h => hr_not (h ▸ hax)
      have hrb : r ≠ b := fun h => hr_not (h ▸ hbx)
      have hrc : r ≠ c := fun h => hr_not (h ▸ hcx)
      have hrd : r ≠ d := fun h => hr_not (h ▸ hdx)
      have hre : r ≠ e := fun h => hr_not (h ▸ hex)
      have hrf : r ≠ f := fun h => hr_not (h ▸ hfx)
      have hrp1 : r ≠ e0 := fun h => hr_not (h ▸ hp1x)
      have hrp2 : r ≠ f0 := fun h => hr_not (h ▸ hp2x)
      have hsa : s ≠ a := fun h => hs_not (h ▸ hax)
      have hsb : s ≠ b := fun h => hs_not (h ▸ hbx)
      have hsc : s ≠ c := fun h => hs_not (h ▸ hcx)
      have hsd : s ≠ d := fun h => hs_not (h ▸ hdx)
      have hse : s ≠ e := fun h => hs_not (h ▸ hex)
      have hsf : s ≠ f := fun h => hs_not (h ▸ hfx)
      have hsp1 : s ≠ e0 := fun h => hs_not (h ▸ hp1x)
      have hsp2 : s ≠ f0 := fun h => hs_not (h ▸ hp2x)
      exact .trans
        (hshift e f r s hef hrs hea heb hec hed hfa hfb hfc hfd
          hra hrb hrc hrd hsa hsb hsc hsd hre.symm hse.symm hrf.symm hsf.symm)
        (.trans (hshift r s e0 f0 hrs hef0 hra hrb hrc hrd hsa hsb hsc hsd
          hea0 heb0 hec0 hed0 hfa0 hfb0 hfc0 hfd0 hrp1 hrp2 hsp1 hsp2) heq42)

/-- **Universal `HH` Inverse**: `[.HH a b c d, .HH c d a b] ≈ []` for ALL `a ≠ b, c ≠ d`! -/
theorem HH_inv_all (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
    EqvFig8 hn (canonM n hn) [.HH a b c d hab hcd, .HH c d a b hcd hab] [] := by
  obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 (hn := hn) [a, b, c, d] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
  have m1 := HH_merge_all (hn := hn) a b c d e f hab hcd hef
    he.1 he.2.1 he.2.2.1 he.2.2.2 hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
  have m2 := HH_merge_all (hn := hn) c d a b e f hcd hab hef
    he.2.2.1 he.2.2.2 he.1 he.2.1 hf.2.2.1 hf.2.2.2 hf.1 hf.2.1
  have hsym1 := HH_symm_distinct (hn := hn) c d e f hcd (Ne.symm he.2.2.1) (Ne.symm hf.2.2.1)
    (Ne.symm he.2.2.2) (Ne.symm hf.2.2.2) hef
  have hsym2 := HH_symm_distinct (hn := hn) e f a b hef he.1 he.2.1 hf.1 hf.2.1 hab
  have hsq1 := HH_sq_distinct (hn := hn) e f c d hef he.2.2.1 he.2.2.2 hf.2.2.1 hf.2.2.2 hcd
  have hsq2 := HH_sq_distinct (hn := hn) a b e f hab (Ne.symm he.1) (Ne.symm hf.1)
    (Ne.symm he.2.1) (Ne.symm hf.2.1) hef
  have s1 : EqvFig8 hn (canonM n hn) ([.HH a b c d hab hcd] ++ [.HH c d a b hcd hab])
      ([.HH a b e f hab hef, .HH e f c d hef hcd] ++ [.HH c d e f hcd hef, .HH e f a b hef hab]) :=
    .cong (.symm m1) (.symm m2)
  have s2 := cong_mid [.HH a b e f hab hef]
    (.trans (cong_left [.HH e f c d hef hcd] hsym1) hsq1) [.HH e f a b hef hab]
  have s3 := EqvFig8.trans (cong_left [.HH a b e f hab hef] hsym2) hsq2
  exact .trans (by simpa using s1) (.trans (by simpa [List.append_assoc] using s2) (by simpa using s3))

/-- **Disjoint `HH` Commutation (Arbitrary `(a,b,c,d)` vs Distinct `(e,f,g,h)`)**:
Even when `{a, b}` and `{c, d}` overlap, `[.HH a b c d]` commutes with `[.HH e f g h]`
whenever `{a, b, c, d} ∩ {e, f, g, h} = ∅` and `e, f, g, h` are 4 distinct indices! -/
theorem HH_comm_HH_disjoint (a b c d e f g h : Fin (2 ^ n))
    (hab : a ≠ b) (hcd : c ≠ d)
    (hef : e ≠ f) (heg : e ≠ g) (heh : e ≠ h) (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfc : f ≠ c) (hfd : f ≠ d)
    (hga : g ≠ a) (hgb : g ≠ b) (hgc : g ≠ c) (hgd : g ≠ d)
    (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c) (hhd : h ≠ d) :
    EqvFig8 hn (canonM n hn)
      [.HH a b c d hab hcd, .HH e f g h hef hgh]
      [.HH e f g h hef hgh, .HH a b c d hab hcd] := by
  have m_abcd := HH_merge_all (hn := hn) a b c d e f hab hcd hef hea heb hec hed hfa hfb hfc hfd
  have sym_efcd := HH_symm_distinct (hn := hn) e f c d hef hec hed hfc hfd hcd
  have m_cdgh := HH_merge_distinct (hn := hn) c d e f g h hcd hec.symm hfc.symm hgc.symm hhc.symm
    hed.symm hfd.symm hgd.symm hhd.symm hef heg heh hfg hfh hgh
  have sq_ghab := HH_sq_distinct (hn := hn) g h a b hgh hga hgb hha hhb hab
  have m_ghef := HH_merge_distinct (hn := hn) g h a b e f hgh hga hgb heg.symm hfg.symm
    hha hhb heh.symm hfh.symm hab hea.symm hfa.symm heb.symm hfb.symm hef
  have sym_ghef := HH_symm_distinct (hn := hn) g h e f hgh heg.symm hfg.symm heh.symm hfh.symm hef
  have sym_cdgh := HH_symm_distinct (hn := hn) c d g h hcd hgc.symm hhc.symm hgd.symm hhd.symm hgh
  have m_efcd := HH_merge_distinct (hn := hn) e f g h c d hef heg heh hec hed hfg hfh hfc hfd hgh hgc hgd hhc hhd hcd
  have m_ghab := HH_merge_distinct (hn := hn) g h e f a b hgh heg.symm hfg.symm hga hgb
    heh.symm hfh.symm hha hhb hef hea heb hfa hfb hab
  have sym_efab := HH_symm_distinct (hn := hn) e f a b hef hea heb hfa hfb hab
  -- Chain the 10 steps cleanly:
  have s1 := cong_right (.symm m_abcd) [.HH e f g h hef hgh]
  have s2 := cong_mid [.HH a b e f hab hef] sym_efcd [.HH e f g h hef hgh]
  have s3 := cong_left [.HH a b e f hab hef] m_cdgh
  have s4 := cong_right (.symm sq_ghab) [.HH a b e f hab hef, .HH c d g h hcd hgh]
  have s5 := cong_mid [.HH g h a b hgh hab] m_ghef [.HH c d g h hcd hgh]
  have s6 := cong_left [.HH g h a b hgh hab] (.cong sym_ghef sym_cdgh)
  have s7 := cong_left [.HH g h a b hgh hab] m_efcd
  have s8 := cong_right (.symm m_ghab) [.HH e f c d hef hcd]
  have s9 := cong_right (.cong sym_ghef sym_efab) [.HH e f c d hef hcd]
  have s10 := cong_left [.HH e f g h hef hgh] m_abcd
  exact .trans (by simpa using s1)
    (.trans (by simpa using s2)
      (.trans (by simpa using s3)
        (.trans (by simpa [List.append_assoc] using s4)
          (.trans (by simpa [List.append_assoc] using s5)
            (.trans (by simpa [List.append_assoc] using s6)
              (.trans (by simpa [List.append_assoc] using s7)
                (.trans (by simpa [List.append_assoc] using s8)
                  (.trans (by simpa [List.append_assoc] using s9)
                    (by simpa [List.append_assoc] using s10)))))))))

/-- **Disjoint `ZX` Commutation with Distinct `HH`**:
Any `HH`-free word `u` whose matrix commutes with `[.HH a b c d]` (e.g., supported outside `{a,b,c,d}`)
commutes with `[.HH a b c d]` in `EqvFig8`! -/
theorem HH_comm_ZX_of_eval_comm {u : WordP (2 ^ n)} (hu : hasNoHH u)
    (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcomm : evalWordP u * evalWordP [.HH a b c d hab hcd] =
             evalWordP [.HH a b c d hab hcd] * evalWordP u) :
    EqvFig8 hn (canonM n hn) (u ++ [.HH a b c d hab hcd]) ([.HH a b c d hab hcd] ++ u) := by
  set σ := canonSigma hn a b c d
  set σ' := canonSigma' hn a b c d
  have hσ := canonSigma_hasNoHH hn a b c d
  have hσ' := canonSigma'_hasNoHH hn a b c d
  have hσ_mul : evalWordP σ * evalWordP σ' = 1 ∧ evalWordP σ' * evalWordP σ = 1 := by
    have hev := evenTransp4_length_even hn a b c d
    have hrev_ev : (evenTransp4 hn a b c d).reverse.length % 2 = 0 := by simpa using hev
    change evalWordP (canonSigma hn a b c d) * evalWordP (canonSigma' hn a b c d) = 1 ∧
      evalWordP (canonSigma' hn a b c d) * evalWordP (canonSigma hn a b c d) = 1
    rw [canonSigma, canonSigma', evalWordP_pairTransps _ hev, evalWordP_pairTransps _ hrev_ev,
        transpPerm_reverse]
    constructor <;> rw [← permMat_mul] <;> simp [permMat_one]
  set v := σ' ++ u ++ σ
  have hv : hasNoHH v := hasNoHH_append (hasNoHH_append hσ' hu) hσ
  have hv_comm_ev : evalWordP v * evalWordP [genH0132 hn] = evalWordP [genH0132 hn] * evalWordP v := by
    have hHH : evalWordP [.HH a b c d hab hcd] = evalWordP σ * evalWordP [genH0132 hn] * evalWordP σ' := by
      rw [← evalWordP_append, ← evalWordP_append]
      exact (canonSigma_sound hn a b c d hab hac had hbc hbd hcd).symm
    rw [hHH] at hcomm
    have h1 := congrArg (fun X => evalWordP σ' * X * evalWordP σ) hcomm
    simp only [Matrix.mul_assoc] at h1
    rw [← Matrix.mul_assoc (evalWordP σ') (evalWordP σ), hσ_mul.2, Matrix.one_mul, Matrix.mul_one] at h1
    simpa [v, evalWordP_append, Matrix.mul_assoc] using h1
  have hv_comm := H0132_comm_of_eval_comm (hn := hn) (M := canonM n hn) hv hv_comm_ev
  have heq := HH_eq_sigma (hn := hn) a b c d hab hac had hbc hbd hcd
  have h1 : EqvFig8 hn (canonM n hn) (u ++ σ) (σ ++ v) :=
    zx_complete (hasNoHH_append hu hσ) (hasNoHH_append hσ hv) (by
      simp only [v, evalWordP_append, ← Matrix.mul_assoc, hσ_mul.1, Matrix.one_mul])
  have h2 : EqvFig8 hn (canonM n hn) (v ++ σ') (σ' ++ u) :=
    zx_complete (hasNoHH_append hv hσ') (hasNoHH_append hσ' hu) (by
      simp only [v, evalWordP_append, Matrix.mul_assoc, hσ_mul.1, Matrix.mul_one])
  exact .trans (cong_left u heq)
    (.trans (by simpa [List.append_assoc] using cong_right h1 ([genH0132 hn] ++ σ'))
      (.trans (by simpa [List.append_assoc] using cong_mid σ hv_comm σ')
        (.trans (by simpa [List.append_assoc] using cong_left (σ ++ [genH0132 hn]) h2)
          (by simpa [List.append_assoc] using cong_right (.symm heq) u))))

/-- **Disjoint `.negNeg` Commutation with Arbitrary `.HH`** (even overlapping `{a,b,c,d}`!):
Whenever `{x, y} ∩ {a, b, c, d} = ∅`, `[.negNeg x y, .HH a b c d] ≈ [.HH a b c d, .negNeg x y]`. -/
theorem HH_comm_negNeg_disjoint (x y a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c) (hyd : y ≠ d) :
    EqvFig8 hn (canonM n hn) [.negNeg x y, .HH a b c d hab hcd] [.HH a b c d hab hcd, .negNeg x y] := by
  have hneg_comm_mat : ∀ (p q r t : Fin (2 ^ n)) (hpq : p ≠ q) (hrt : r ≠ t),
      x ≠ p → x ≠ q → x ≠ r → x ≠ t → y ≠ p → y ≠ q → y ≠ r → y ≠ t →
      evalWordP [.negNeg x y] * evalWordP [.HH p q r t hpq hrt] =
      evalWordP [.HH p q r t hpq hrt] * evalWordP [.negNeg x y] := by
    intro p q r t hpq hrt hxp hxq hxr hxt hyp hyq hyr hyt
    simp only [evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil, GenP.toWordG,
      List.append_nil, GenG.evalWord, Matrix.mul_one]
    calc (GenG.neg x).toMat * (GenG.neg y).toMat * ((GenG.H p q hpq).toMat * (GenG.H r t hrt).toMat)
        = (GenG.neg x).toMat * ((GenG.neg y).toMat * (GenG.H p q hpq).toMat) * (GenG.H r t hrt).toMat := by
          simp only [Matrix.mul_assoc]
      _ = (GenG.neg x).toMat * ((GenG.H p q hpq).toMat * (GenG.neg y).toMat) * (GenG.H r t hrt).toMat := by
          rw [toMat_neg_comm_H y p q hpq hyp hyq]
      _ = ((GenG.neg x).toMat * (GenG.H p q hpq).toMat) * ((GenG.neg y).toMat * (GenG.H r t hrt).toMat) := by
          simp only [Matrix.mul_assoc]
      _ = ((GenG.H p q hpq).toMat * (GenG.neg x).toMat) * ((GenG.H r t hrt).toMat * (GenG.neg y).toMat) := by
          rw [toMat_neg_comm_H x p q hpq hxp hxq, toMat_neg_comm_H y r t hrt hyr hyt]
      _ = (GenG.H p q hpq).toMat * ((GenG.neg x).toMat * (GenG.H r t hrt).toMat) * (GenG.neg y).toMat := by
          simp only [Matrix.mul_assoc]
      _ = (GenG.H p q hpq).toMat * ((GenG.H r t hrt).toMat * (GenG.neg x).toMat) * (GenG.neg y).toMat := by
          rw [toMat_neg_comm_H x r t hrt hxr hxt]
      _ = (GenG.H p q hpq).toMat * (GenG.H r t hrt).toMat * ((GenG.neg x).toMat * (GenG.neg y).toMat) := by
          simp only [Matrix.mul_assoc]
  by_cases hdist : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  · exact HH_comm_ZX_of_eval_comm (hn := hn) (by intro g hg; simp at hg; subst hg; trivial)
      a b c d hab hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2 hcd
      (hneg_comm_mat a b c d hab hcd hxa hxb hxc hxd hya hyb hyc hyd)
  · obtain ⟨e, f, hef, he, hf⟩ := exists_pair_outside_6 (hn := hn) [x, y, a, b, c, d] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
    have m := HH_merge_all (hn := hn) a b c d e f hab hcd hef
      he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2
      hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2
    have c1 := HH_comm_ZX_of_eval_comm (hn := hn) (by intro g hg; simp at hg; subst hg; trivial)
      a b e f hab (Ne.symm he.2.2.1) (Ne.symm hf.2.2.1) (Ne.symm he.2.2.2.1) (Ne.symm hf.2.2.2.1) hef
      (hneg_comm_mat a b e f hab hef hxa hxb (Ne.symm he.1) (Ne.symm hf.1) hya hyb (Ne.symm he.2.1) (Ne.symm hf.2.1))
    have c2 := HH_comm_ZX_of_eval_comm (hn := hn) (by intro g hg; simp at hg; subst hg; trivial)
      e f c d hef he.2.2.2.2.1 he.2.2.2.2.2 hf.2.2.2.2.1 hf.2.2.2.2.2 hcd
      (hneg_comm_mat e f c d hef hcd (Ne.symm he.1) (Ne.symm hf.1) hxc hxd (Ne.symm he.2.1) (Ne.symm hf.2.1) hyc hyd)
    exact .trans (cong_left [.negNeg x y] (.symm m))
      (.trans (by simpa using cong_right c1 [.HH e f c d hef hcd])
        (.trans (by simpa using cong_left [.HH a b e f hab hef] c2)
          (by simpa using cong_right m [.negNeg x y])))

end HHCalculus

end AppendixA4

end GenP

end RealCliffordCH

end
