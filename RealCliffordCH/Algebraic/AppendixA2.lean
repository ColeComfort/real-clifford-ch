module

public import RealCliffordCH.Algebraic.EquationalG

@[expose] public section

/-!
# Appendix A.2: Re-export Facade for Lemma A.1 & Proposition 4.8 (`EqvFig6 ↔ EqvFig7`)

The full, unconditional, zero-`sorry` proof of **Appendix A.2** (Lemma A.1 and Proposition 4.8
of Clément 2026) lives in `RealCliffordCH.Algebraic.EquationalG` (`GenG.EqvFig7.lemma_A_1`,
`GenG.EqvFig7.eqv_permWord`, `GenG.EqvFig7.derives_b1`..`derives_b6`, `GenG.EqvFig7.derives_d1`,
`GenG.EqvFig7.derives_d3`, `GenG.EqvFig7.derives_d4`, `GenG.EqvFig7.proposition_4_8_equiv`,
and `GenG.EqvFig7.proposition_4_8_complete`).

This module preserves the `RealCliffordCH.GenG.EqvFig7.AppendixA2` namespace as a deduplicated
re-export facade without duplicating the 1,200-line proof body.
-/

namespace RealCliffordCH

namespace GenG

namespace EqvFig7

namespace AppendixA2

abbrev renameGen {N : ℕ} := @EqvFig7.permGen N
abbrev renameWord {N : ℕ} := @EqvFig7.permWord N
abbrev rename_perm {N : ℕ} := @EqvFig7.eqv_permWord N

abbrev derives_b1 {N : ℕ} := @EqvFig7.derives_b1 N
abbrev derives_b2 {N : ℕ} := @EqvFig7.derives_b2 N
abbrev derives_b3 {N : ℕ} := @EqvFig7.derives_b3 N
abbrev derives_b4 {N : ℕ} := @EqvFig7.derives_b4 N
abbrev derives_b5 {N : ℕ} := @EqvFig7.derives_b5 N
abbrev derives_b6 {N : ℕ} := @EqvFig7.derives_b6 N
abbrev derives_d1 {N : ℕ} := @EqvFig7.derives_d1 N
abbrev derives_d3 {N : ℕ} := @EqvFig7.derives_d3 N
abbrev derives_d4 {N : ℕ} := @EqvFig7.derives_d4 N

/-- **Lemma A.1 (Appendix A.2 — unconditional, zero `sorry`s)**. -/
theorem lemma_A_1 {N : ℕ} {w1 w2 : WordG N} (h : EqvFig6 w1 w2) : EqvFig7 w1 w2 :=
  EqvFig7.lemma_A_1 h

/-- **Proposition 4.8 (Equivalence of Figures 6 and 7, Appendix A.2)**. -/
theorem proposition_4_8_iff_fig6 {N : ℕ} (hComp : CompletenessFig6 N) (w1 w2 : WordG N) :
    EqvFig6 w1 w2 ↔ EqvFig7 w1 w2 :=
  EqvFig7.proposition_4_8_equiv hComp w1 w2

/-- **Proposition 4.8 (Completeness of Figure 7 from Completeness of Figure 6)**. -/
theorem proposition_4_8 {N : ℕ} (hComp : CompletenessFig6 N) (w1 w2 : WordG N) :
    evalWord w1 = evalWord w2 ↔ EqvFig7 w1 w2 :=
  EqvFig7.proposition_4_8_complete hComp w1 w2

end AppendixA2

end EqvFig7

end GenG

end RealCliffordCH

end
