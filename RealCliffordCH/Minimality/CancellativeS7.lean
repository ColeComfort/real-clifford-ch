module

public import RealCliffordCH.Completeness.GeneralCompleteness
public import RealCliffordCH.Circuits.AppendixD
public import Mathlib.Tactic

@[expose] public section

/-!
# 7-Axiom Finite Complete Cancellative Presentation `S7 + (Canc)` of Real-Clifford+CH

This module formalizes the **7-axiom finite complete cancellative presentation** `S7 + (Canc)`
of universal Real-Clifford+CH quantum circuits:

  `S7 = {(1), (6), (7), (8), (15), (17), (18)} + PROP + (Canc)`

eliminating **11 of Clément's 18 finite axioms** (`(2), (3), (4), (5), (9), (10), (11), (12),
(13), (14), (16)`) **plus the entire infinite schema `(19)_k` (`k ≥ 4`)**, with zero `sorry`,
zero `admit`, zero `native_decide`, and zero custom axioms!

## Structure
1. **`QCEqvS7` & Soundness**: Definition of `QCEqvS7`, right/left wire cancellation (`canc`,
   `canc_left`), `QMat.kron_right_id1_cancel`, and exact/complex soundness (`QCEqvS7.sound`,
   `QCEqvS7.sound_complex`).
2. **Core `QCEqvS7` Algebra**: Two-sided inverse calculus, involution/conjugation combinators,
   and PROP wire-lifting lemmas.
3. **Cycle-Free Derivation of `(1)–(11)`, `(12)`, `(13)`**:
   Topologically ordered derivation of `(9)`, `CZ_inv`, `CH_inv`, `X0_inv`, `PP_inv`,
   `(2)`, `(4)`, `(5)`, `(13)`, `(12)`, `(3)`, `(10)`, `(11)` without ever using `(14)` or `(16)`.
4. **Derivation of `(14)` and `(16)` & Arity `≤ 4` Lifting (`s7_of_qcEqv_le4`)**:
   Lifting 2-qubit completeness via `s7_of_qcEqv_le2` to obtain `PP² = id2` and `swap = CZ ∘ C ∘ D ∘ C`,
   deriving `(14)` and `(16)`, and lifting all of `QCEqv` at arity `≤ 4` into `QCEqvS7`.
5. **5-Qubit `W`-Identity, Inductive Elimination of ALL `(19)_k` (`k ≥ 4`), & Main Completeness**:
   Direct arity-`≤ 4` proof of the 5-qubit `W`-decomposition via centrality/order-2 of `β_5`,
   well-founded strong induction on `n` proving `swap-anc(m) → CZ-anc(m) → eq19(m+1)` via `(Canc)`,
   yielding `s7_derives_eq19`, `s7_of_qcEqv`, and `s7_sound_and_complete_iff`.
-/

namespace RealCliffordCH.Circ.Minimality

open RealCliffordCH.Circ
open RealCliffordCH.Circ.AppendixB (conj hasType_conj)
open RealCliffordCH.Circ.AppendixD (prop_idN_add prop_sigma_two)

/-! ### Section 1: Definition of `QCEqvS7`, Wire Cancellation, and Soundness -/

/-- The 7-axiom finite cancellative equational theory `S7 + (Canc)` for Real-Clifford+CH:
PROP axioms `(a)–(g)`, wire cancellation `(Canc)`, and ONLY the 7 finite axioms
`(1), (6), (7), (8), (15), (17), (18)` of Figure 4. -/
inductive QCEqvS7 : ℕ → Circ → Circ → Prop where
  | prop {n c1 c2} : PROPEqv n c1 c2 → QCEqvS7 n c1 c2
  | symm {n c1 c2} : QCEqvS7 n c1 c2 → QCEqvS7 n c2 c1
  | trans {n c1 c2 c3} : QCEqvS7 n c1 c2 → QCEqvS7 n c2 c3 → QCEqvS7 n c1 c3
  | seq_cong {n c1 c1' c2 c2'} :
      QCEqvS7 n c1 c1' → QCEqvS7 n c2 c2' → QCEqvS7 n (.seq c2 c1) (.seq c2' c1')
  | par_cong {n1 n2 c1 c1' c2 c2'} :
      QCEqvS7 n1 c1 c1' → QCEqvS7 n2 c2 c2' → QCEqvS7 (n1 + n2) (.par c1 c2) (.par c1' c2')
  /-- Wire cancellation `(Canc)`: `c1 ⊗ id1 = c2 ⊗ id1 → c1 = c2`. -/
  | canc {n c1 c2} : HasType c1 n → HasType c2 n →
      QCEqvS7 (n + 1) (.par c1 .id1) (.par c2 .id1) → QCEqvS7 n c1 c2
  -- Equation (1): H ∘ H = id1
  | eq1 : QCEqvS7 1 (chain 1 [.H, .H]) .id1
  -- Equation (6): CZ_top_white ∘ CZ = id1 ⊗ Z
  | eq6 : QCEqvS7 2 (chain 2 [.CZ, CZ_top_white]) (.par .id1 .Z)
  -- Equation (7): CH_top_white ∘ CH = id1 ⊗ H
  | eq7 : QCEqvS7 2 (chain 2 [.CH, CH_top_white]) (.par .id1 .H)
  -- Equation (8): swap = [CZ, H⊗H, CZ, H⊗H, CZ, H⊗H]
  | eq8 : QCEqvS7 2 .swap (chain 2 [.CZ, .par .H .H, .CZ, .par .H .H, .CZ, .par .H .H])
  -- Equation (15): (C²(ZX))² = CZ ⊗ id1
  | eq15 : QCEqvS7 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (.par .CZ .id1)
  -- Equation (17): CZ_W02 commutes with [I⊗CH, CH⊗I, I⊗CH]
  | eq17 : QCEqvS7 3
      (chain 3 [CZ_W02, .par .id1 .CH, .par .CH .id1, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, .par .CH .id1, .par .id1 .CH, CZ_W02])
  -- Equation (18): (I ⊗ PP) ∘ (CZ ⊗ I) = (CH ⊗ I) ∘ (I ⊗ PP)
  | eq18 : QCEqvS7 3
      (chain 3 [.par .CZ .id1, .par .id1 PP])
      (chain 3 [.par .id1 PP, .par .CH .id1])

lemma QCEqvS7.refl {n : ℕ} {c : Circ} (hc : HasType c n) : QCEqvS7 n c c :=
  .prop (.refl hc)

lemma QCEqvS7.hasType_both {n c1 c2} (h : QCEqvS7 n c1 c2) : HasType c1 n ∧ HasType c2 n := by
  induction h with
  | prop hp => exact hp.hasType_both
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | seq_cong _ _ ih1 ih2 => exact ⟨.seq ih2.1 ih1.1, .seq ih2.2 ih1.2⟩
  | par_cong _ _ ih1 ih2 => exact ⟨.par ih1.1 ih2.1, .par ih1.2 ih2.2⟩
  | canc h1 h2 _ => exact ⟨h1, h2⟩
  | eq1 => exact ⟨by unfold chain; exact .seq .H .H, .id1⟩
  | eq6 => exact ⟨by unfold chain; exact .seq hasType_CZ_top_white .CZ, .par .id1 .Z⟩
  | eq7 => exact ⟨by unfold chain; exact .seq hasType_CH_top_white .CH, .par .id1 .H⟩
  | eq8 =>
    refine ⟨.swap, ?_⟩
    unfold chain
    exact .seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))))
  | eq15 =>
    refine ⟨?_, .par .CZ .id1⟩
    unfold chain
    exact .seq hasType_CZ_02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.seq (.par .id1 .CH)
      (.seq hasType_CZ_02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH)))))))
  | eq17 =>
    exact ⟨by unfold chain; exact .seq (.par .id1 .CH) (.seq (.par .CH .id1) (.seq (.par .id1 .CH) hasType_CZ_W02)),
           by unfold chain; exact .seq hasType_CZ_W02 (.seq (.par .id1 .CH) (.seq (.par .CH .id1) (.par .id1 .CH)))⟩
  | eq18 =>
    exact ⟨by unfold chain; exact .seq (.par .id1 hasType_PP) (.par .CZ .id1),
           by unfold chain; exact .seq (.par .CH .id1) (.par .id1 hasType_PP)⟩

/-- Right Kronecker cancellation by `I₁ = (1 : QMat 1)`:
if `A ⊗ I₁ = B ⊗ I₁` in `QMat (n + 1)`, then `A = B` in `QMat n`. -/
lemma kron_right_id1_cancel {n : ℕ} {A B : QMat n}
    (h : QMat.kron A (1 : QMat 1) = QMat.kron B (1 : QMat 1)) : A = B := by
  apply Matrix.ext
  intro i j
  let z0 : Fin (2 ^ 1) := ⟨0, by norm_num⟩
  have hij := congrFun (congrFun h (QMat.splitEquiv n 1 (i, z0))) (QMat.splitEquiv n 1 (j, z0))
  rw [QMat.kron_apply, QMat.kron_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hij
  simpa only [Matrix.one_apply_eq, mul_one] using hij

/-- **Soundness of `QCEqvS7`** (exact `ℚ(√2)` matrix form):
every equation derivable in `S7 + (Canc)` preserves `evalMat`. -/
theorem QCEqvS7.sound {n : ℕ} {c1 c2 : Circ} (h : QCEqvS7 n c1 c2) :
    evalMat c1 n = evalMat c2 n := by
  induction h with
  | prop hp => exact hp.evalMat_eq
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_cong _ _ ih1 ih2 => simp [evalMat_seq, ih1, ih2]
  | par_cong h1 h2 ih1 ih2 =>
    rw [evalMat_par h1.hasType_both.1 h2.hasType_both.1,
        evalMat_par h1.hasType_both.2 h2.hasType_both.2, ih1, ih2]
  | canc h1 h2 _ ih =>
    rw [evalMat_par h1 .id1, evalMat_par h2 .id1] at ih
    simp only [evalMat, QMat.ofArity_self, QMat.matId1] at ih
    exact kron_right_id1_cancel ih
  | eq1 => exact sound_eq1
  | eq6 => exact sound_eq6
  | eq7 => exact sound_eq7
  | eq8 => exact sound_eq8
  | eq15 => exact sound_eq15
  | eq17 => exact sound_eq17
  | eq18 => exact sound_eq18

/-- **Soundness of `QCEqvS7`** (complex `ℂ^{2^n} → ℂ^{2^n}` form). -/
theorem QCEqvS7.sound_complex {n : ℕ} {c1 c2 : Circ} (h : QCEqvS7 n c1 c2) :
    evalComplex c1 n = evalComplex c2 n :=
  evalComplex_eq_iff.mpr h.sound

/-! ### Section 2: Core `QCEqvS7` Combinators, Left Cancellation, and Inverse Calculus -/

lemma s7_cast {n1 n2 : ℕ} (h : n1 = n2) {c1 c2 : Circ} (heqv : QCEqvS7 n1 c1 c2) :
    QCEqvS7 n2 c1 c2 := h ▸ heqv

lemma s7_cast_idN {n1 n2 : ℕ} (h : n1 = n2) {c1 : Circ} (heqv : QCEqvS7 n1 c1 (idN n1)) :
    QCEqvS7 n2 c1 (idN n2) := h ▸ heqv

lemma s7_seq_left {n : ℕ} {a b1 b2 : Circ} (ha : HasType a n) (hb : QCEqvS7 n b1 b2) :
    QCEqvS7 n (.seq b1 a) (.seq b2 a) :=
  .seq_cong (.refl ha) hb

lemma s7_seq_right {n : ℕ} {a1 a2 b : Circ} (hb : HasType b n) (ha : QCEqvS7 n a1 a2) :
    QCEqvS7 n (.seq b a1) (.seq b a2) :=
  .seq_cong ha (.refl hb)

lemma s7_seq_assoc {n : ℕ} {c1 c2 c3 : Circ}
    (h1 : HasType c1 n) (h2 : HasType c2 n) (h3 : HasType c3 n) :
    QCEqvS7 n (.seq (.seq c3 c2) c1) (.seq c3 (.seq c2 c1)) :=
  .prop (.seq_assoc h1 h2 h3)

lemma s7_id_left {n : ℕ} {c : Circ} (hc : HasType c n) : QCEqvS7 n (.seq (idN n) c) c :=
  .prop (.id_left hc)

lemma s7_id_right {n : ℕ} {c : Circ} (hc : HasType c n) : QCEqvS7 n (.seq c (idN n)) c :=
  .prop (.id_right hc)

lemma hasType_seq_left' {n : ℕ} {a b : Circ} (h : HasType (.seq a b) n) : HasType b n := by
  cases h; assumption

lemma hasType_seq_right' {n : ℕ} {a b : Circ} (h : HasType (.seq a b) n) : HasType a n := by
  cases h; assumption

/-- Two-sided inverse predicate in `QCEqvS7 n`. -/
def HasInvS7 (n : ℕ) (c cinv : Circ) : Prop :=
  QCEqvS7 n (.seq cinv c) (idN n) ∧ QCEqvS7 n (.seq c cinv) (idN n)

lemma HasInvS7.hasType_c {n c cinv} (h : HasInvS7 n c cinv) : HasType c n :=
  hasType_seq_left' h.1.hasType_both.1

lemma HasInvS7.hasType_inv {n c cinv} (h : HasInvS7 n c cinv) : HasType cinv n :=
  hasType_seq_right' h.1.hasType_both.1

lemma HasInvS7.symm {n c cinv} (h : HasInvS7 n c cinv) : HasInvS7 n cinv c :=
  ⟨h.2, h.1⟩

lemma HasInvS7.of_invol {n c} (h : QCEqvS7 n (.seq c c) (idN n)) : HasInvS7 n c c :=
  ⟨h, h⟩

lemma s7_inv_unique {n : ℕ} {c cL cR : Circ}
    (hL : QCEqvS7 n (.seq cL c) (idN n)) (hR : QCEqvS7 n (.seq c cR) (idN n)) :
    QCEqvS7 n cL cR := by
  have hcL := hasType_seq_right' hL.hasType_both.1
  have hc := hasType_seq_left' hL.hasType_both.1
  have hcR := hasType_seq_left' hR.hasType_both.1
  exact .trans (s7_id_right hcL).symm
    (.trans (s7_seq_right hcL hR.symm)
      (.trans (s7_seq_assoc hcR hc hcL).symm
        (.trans (s7_seq_left hcR hL) (s7_id_left hcR))))

lemma HasInvS7.of_left_right {n : ℕ} {c cL cR : Circ}
    (hL : QCEqvS7 n (.seq cL c) (idN n)) (hR : QCEqvS7 n (.seq c cR) (idN n)) :
    HasInvS7 n c cL := by
  have heq := s7_inv_unique hL hR
  exact ⟨hL, .trans (s7_seq_right (hasType_seq_left' hL.hasType_both.1) heq) hR⟩

lemma s7_cancel_left_inv {n : ℕ} {x xinv a b : Circ}
    (hx : QCEqvS7 n (.seq xinv x) (idN n)) (h : QCEqvS7 n (.seq x a) (.seq x b)) :
    QCEqvS7 n a b := by
  have hxinv := hasType_seq_right' hx.hasType_both.1
  have hxT := hasType_seq_left' hx.hasType_both.1
  have ha := hasType_seq_left' h.hasType_both.1
  have hb := hasType_seq_left' h.hasType_both.2
  exact .trans (s7_id_left ha).symm
    (.trans (s7_seq_left ha hx.symm)
      (.trans (s7_seq_assoc ha hxT hxinv)
        (.trans (s7_seq_right hxinv h)
          (.trans (s7_seq_assoc hb hxT hxinv).symm
            (.trans (s7_seq_left hb hx) (s7_id_left hb))))))

lemma s7_cancel_right_inv {n : ℕ} {x xinv a b : Circ}
    (hx : QCEqvS7 n (.seq x xinv) (idN n)) (h : QCEqvS7 n (.seq a x) (.seq b x)) :
    QCEqvS7 n a b := by
  have hxT := hasType_seq_right' hx.hasType_both.1
  have hxinv := hasType_seq_left' hx.hasType_both.1
  have ha := hasType_seq_right' h.hasType_both.1
  have hb := hasType_seq_right' h.hasType_both.2
  exact .trans (s7_id_right ha).symm
    (.trans (s7_seq_right ha hx.symm)
      (.trans (s7_seq_assoc hxinv hxT ha).symm
        (.trans (s7_seq_left hxinv h)
          (.trans (s7_seq_assoc hxinv hxT hb)
            (.trans (s7_seq_right hb hx) (s7_id_right hb))))))

lemma s7_inv_cancel_left {n : ℕ} {x xinv a : Circ} (ha : HasType a n)
    (hx : QCEqvS7 n (.seq xinv x) (idN n)) :
    QCEqvS7 n (.seq xinv (.seq x a)) a := by
  have hxinv := hasType_seq_right' hx.hasType_both.1
  have hxT := hasType_seq_left' hx.hasType_both.1
  exact .trans (s7_seq_assoc ha hxT hxinv).symm (.trans (s7_seq_left ha hx) (s7_id_left ha))

lemma s7_inv_cancel_right {n : ℕ} {x xinv a : Circ} (ha : HasType a n)
    (hx : QCEqvS7 n (.seq x xinv) (idN n)) :
    QCEqvS7 n (.seq (.seq a x) xinv) a := by
  have hxT := hasType_seq_right' hx.hasType_both.1
  have hxinv := hasType_seq_left' hx.hasType_both.1
  exact .trans (s7_seq_assoc hxinv hxT ha) (.trans (s7_seq_right ha hx) (s7_id_right ha))

lemma HasInvS7.seq {n : ℕ} {a ainv b binv : Circ}
    (ha : HasInvS7 n a ainv) (hb : HasInvS7 n b binv) :
    HasInvS7 n (.seq a b) (.seq binv ainv) := by
  have haT := ha.hasType_c; have hai := ha.hasType_inv
  have hbT := hb.hasType_c; have hbi := hb.hasType_inv
  constructor
  · exact .trans (s7_seq_assoc (.seq haT hbT) hai hbi)
      (.trans (s7_seq_right hbi (s7_inv_cancel_left hbT ha.1)) hb.1)
  · exact .trans (s7_seq_assoc (.seq hbi hai) hbT haT)
      (.trans (s7_seq_right haT (s7_inv_cancel_left hai hb.2)) ha.2)

lemma HasInvS7.par {n1 n2 : ℕ} {a ainv b binv : Circ}
    (ha : HasInvS7 n1 a ainv) (hb : HasInvS7 n2 b binv) :
    HasInvS7 (n1 + n2) (.par a b) (.par ainv binv) := by
  have haT := ha.hasType_c; have hai := ha.hasType_inv
  have hbT := hb.hasType_c; have hbi := hb.hasType_inv
  constructor
  · exact .trans (.prop (.symm (.interchange haT hai hbT hbi)))
      (.trans (.par_cong ha.1 hb.1) (.prop (prop_idN_add n1 n2)))
  · exact .trans (.prop (.symm (.interchange hai haT hbi hbT)))
      (.trans (.par_cong ha.2 hb.2) (.prop (prop_idN_add n1 n2)))

lemma HasInvS7.idN (n : ℕ) : HasInvS7 n (idN n) (idN n) :=
  .of_invol (s7_id_left (hasType_idN n))

lemma HasInvS7.id1 : HasInvS7 1 .id1 .id1 :=
  .of_invol (.prop (.trans (.seq_cong (.refl .id1) (.symm (.empty_left .id1)))
    (.trans (.id_left .id1) (.symm (.empty_left .id1)))))

lemma s7_swap_invol : QCEqvS7 2 (.seq .swap .swap) (idN 2) :=
  .prop (.trans .swap_invol (.par_cong (.symm (.empty_left .id1)) (.refl .id1)))

lemma HasInvS7.swap : HasInvS7 2 .swap .swap :=
  .of_invol s7_swap_invol

/-- General conjugation by an invertible element: `conjInv x xinv a := x ∘ a ∘ xinv`. -/
abbrev conjInv (x xinv a : Circ) : Circ := .seq x (.seq a xinv)

lemma hasType_conjInv {n : ℕ} {x xinv a : Circ}
    (hx : HasType x n) (hxinv : HasType xinv n) (ha : HasType a n) :
    HasType (conjInv x xinv a) n :=
  .seq hx (.seq ha hxinv)

lemma s7_conjInv_eq {n : ℕ} {x xinv a b : Circ}
    (hx : HasType x n) (hxinv : HasType xinv n) (hab : QCEqvS7 n a b) :
    QCEqvS7 n (conjInv x xinv a) (conjInv x xinv b) :=
  s7_seq_right hx (s7_seq_left hxinv hab)

lemma s7_conjInv_seq {n : ℕ} {x xinv a b : Circ}
    (ha : HasType a n) (hb : HasType b n) (hx : QCEqvS7 n (.seq xinv x) (idN n)) :
    QCEqvS7 n (.seq (conjInv x xinv a) (conjInv x xinv b)) (conjInv x xinv (.seq a b)) := by
  have hxinv := hasType_seq_right' hx.hasType_both.1
  have hxT := hasType_seq_left' hx.hasType_both.1
  have h1 := s7_seq_assoc (.seq hxT (.seq hb hxinv)) (.seq ha hxinv) hxT
  have h2 := s7_seq_assoc (.seq hxT (.seq hb hxinv)) hxinv ha
  have h3 := s7_inv_cancel_left (.seq hb hxinv) hx
  have h4 := (s7_seq_assoc hxinv hb ha).symm
  exact .trans h1 (s7_seq_right hxT (.trans h2 (.trans (s7_seq_right ha h3) h4)))

lemma s7_conjInv_inv {n : ℕ} {x xinv a ainv : Circ}
    (hx : HasInvS7 n x xinv) (ha : HasInvS7 n a ainv) :
    HasInvS7 n (conjInv x xinv a) (conjInv x xinv ainv) := by
  have hxT := hx.hasType_c; have hxi := hx.hasType_inv
  have haT := ha.hasType_c; have hai := ha.hasType_inv
  constructor
  · exact .trans (s7_conjInv_seq hai haT hx.1)
      (.trans (s7_conjInv_eq hxT hxi ha.1) (.trans (s7_seq_right hxT (s7_id_left hxi)) hx.2))
  · exact .trans (s7_conjInv_seq haT hai hx.1)
      (.trans (s7_conjInv_eq hxT hxi ha.2) (.trans (s7_seq_right hxT (s7_id_left hxi)) hx.2))

lemma s7_conjInv_comm {n : ℕ} {x xinv a b : Circ}
    (hx : QCEqvS7 n (.seq xinv x) (idN n)) (hab : QCEqvS7 n (.seq a b) (.seq b a)) :
    QCEqvS7 n (.seq (conjInv x xinv a) (conjInv x xinv b))
      (.seq (conjInv x xinv b) (conjInv x xinv a)) := by
  have hxinv := hasType_seq_right' hx.hasType_both.1
  have hxT := hasType_seq_left' hx.hasType_both.1
  have ha := hasType_seq_right' hab.hasType_both.1
  have hb := hasType_seq_left' hab.hasType_both.1
  exact .trans (s7_conjInv_seq ha hb hx)
    (.trans (s7_conjInv_eq hxT hxinv hab) (s7_conjInv_seq hb ha hx).symm)

lemma s7_conjInv_cancel {n : ℕ} {x xinv a : Circ} (ha : HasType a n) (hx : HasInvS7 n x xinv) :
    QCEqvS7 n (conjInv xinv x (conjInv x xinv a)) a := by
  have hxT := hx.hasType_c; have hxi := hx.hasType_inv
  exact .trans (s7_seq_right hxi (s7_seq_assoc hxT (.seq ha hxi) hxT))
    (.trans (s7_seq_right hxi (s7_seq_right hxT (s7_inv_cancel_right ha hx.1)))
      (s7_inv_cancel_left ha hx.1))

lemma s7_conj_eq {n : ℕ} {x a b : Circ} (hx : HasType x n) (hab : QCEqvS7 n a b) :
    QCEqvS7 n (conj x a) (conj x b) :=
  s7_conjInv_eq hx hx hab

lemma s7_conj_seq {n : ℕ} {x a b : Circ} (ha : HasType a n) (hb : HasType b n)
    (hx : QCEqvS7 n (.seq x x) (idN n)) :
    QCEqvS7 n (.seq (conj x a) (conj x b)) (conj x (.seq a b)) :=
  s7_conjInv_seq ha hb hx

lemma s7_conj_invol {n : ℕ} {x a : Circ}
    (hx : QCEqvS7 n (.seq x x) (idN n)) (ha : QCEqvS7 n (.seq a a) (idN n)) :
    QCEqvS7 n (.seq (conj x a) (conj x a)) (idN n) :=
  (s7_conjInv_inv (.of_invol hx) (.of_invol ha)).1

lemma s7_conj_comm {n : ℕ} {x a b : Circ}
    (hx : QCEqvS7 n (.seq x x) (idN n)) (hab : QCEqvS7 n (.seq a b) (.seq b a)) :
    QCEqvS7 n (.seq (conj x a) (conj x b)) (.seq (conj x b) (conj x a)) :=
  s7_conjInv_comm hx hab

lemma s7_conj_conj_self {n : ℕ} {x a : Circ} (ha : HasType a n)
    (hx : QCEqvS7 n (.seq x x) (idN n)) :
    QCEqvS7 n (conj x (conj x a)) a :=
  s7_conjInv_cancel ha (.of_invol hx)

lemma s7_conj_symm_invol {n : ℕ} {x a b : Circ}
    (hx : QCEqvS7 n (.seq x x) (idN n)) (h : QCEqvS7 n (conj x a) b) :
    QCEqvS7 n (conj x b) a := by
  have hx1 := hasType_seq_left' hx.hasType_both.1
  have ha1 := hasType_seq_right' (hasType_seq_left' h.hasType_both.1)
  exact .trans (s7_conj_eq hx1 h.symm) (s7_conj_conj_self ha1 hx)

lemma s7_comm_of_conj_invol {n : ℕ} {x a : Circ}
    (hx : QCEqvS7 n (.seq x x) (idN n)) (h : QCEqvS7 n (conj x a) a) :
    QCEqvS7 n (.seq a x) (.seq x a) := by
  have hx1 := hasType_seq_left' hx.hasType_both.1
  have ha1 := h.hasType_both.2
  have h1 := s7_seq_left hx1 h
  have h2 : QCEqvS7 n (.seq (conj x a) x) (.seq x a) :=
    .trans (s7_seq_assoc hx1 (.seq ha1 hx1) hx1) (s7_seq_right hx1 (s7_inv_cancel_right ha1 hx))
  exact .trans h1.symm h2

lemma s7_conj_of_comm_invol {n : ℕ} {x a : Circ}
    (hx : QCEqvS7 n (.seq x x) (idN n)) (h : QCEqvS7 n (.seq a x) (.seq x a)) :
    QCEqvS7 n (conj x a) a := by
  have hx1 := hasType_seq_left' hx.hasType_both.1
  have ha1 := hasType_seq_right' h.hasType_both.1
  exact .trans (s7_seq_right hx1 h) (s7_inv_cancel_left ha1 hx)

lemma s7_conj_by_conj {n : ℕ} {x y a : Circ}
    (hx : HasType x n) (hy : HasType y n) (ha : HasType a n) :
    QCEqvS7 n (conj (conj x y) a) (conj x (conj y (conj x a))) := by
  have hxy : HasType (conj x y) n := hasType_conj hx hy
  have h1 := s7_seq_assoc (.seq ha hxy) (.seq hy hx) hx
  have h2 := s7_seq_assoc (.seq ha hxy) hx hy
  have h3 : QCEqvS7 n (.seq a (conj x y)) (.seq (.seq (.seq a x) y) x) :=
    .trans (s7_seq_assoc (.seq hy hx) hx ha).symm (s7_seq_assoc hx hy (.seq ha hx)).symm
  have h4 : QCEqvS7 n (.seq x (.seq (.seq (.seq a x) y) x)) (.seq (.seq (conj x a) y) x) :=
    .trans (s7_seq_assoc hx (.seq (.seq ha hx) hy) hx).symm
      (s7_seq_left hx (s7_seq_assoc hy (.seq ha hx) hx).symm)
  have h5 : QCEqvS7 n (.seq y (.seq (.seq (conj x a) y) x)) (.seq (conj y (conj x a)) x) :=
    (s7_seq_assoc hx (.seq (hasType_conj hx ha) hy) hy).symm
  exact .trans h1 (s7_seq_right hx (.trans h2 (.trans (s7_seq_right hy (.trans (s7_seq_right hx h3) h4)) h5)))

/-- Explicit inverse `σ_k⁻¹` of the cyclic wire-shift `σ_k` in pure `PROPEqv (k + 1)`. -/
def sigmaInv : ℕ → Circ
  | 0 => .id1
  | k + 1 => .seq (.par .id1 (sigmaInv k)) (.par .swap (idN k))

lemma hasType_sigmaInv (k : ℕ) : HasType (sigmaInv k) (k + 1) := by
  induction k with
  | zero => exact .id1
  | succ k ih =>
    have h1 : HasType (.par .id1 (sigmaInv k)) (k + 2) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using HasType.par .id1 ih
    have h2 : HasType (.par .swap (idN k)) (k + 2) := by
      simpa [Nat.add_comm] using HasType.par .swap (hasType_idN k)
    exact .seq h1 h2

lemma s7_par_idN_left_seq {k m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 m) (h2 : HasType c2 m) :
    QCEqvS7 (k + m) (.seq (.par (idN k) c2) (.par (idN k) c1)) (.par (idN k) (.seq c2 c1)) :=
  .trans (.prop (.symm (.interchange (hasType_idN k) (hasType_idN k) h1 h2)))
    (.par_cong (.prop (.id_left (hasType_idN k))) (.refl (.seq h2 h1)))

lemma s7_par_idN_right_seq {k m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 k) (h2 : HasType c2 k) :
    QCEqvS7 (k + m) (.seq (.par c2 (idN m)) (.par c1 (idN m))) (.par (.seq c2 c1) (idN m)) :=
  .trans (.prop (.symm (.interchange h1 h2 (hasType_idN m) (hasType_idN m))))
    (.par_cong (.refl (.seq h2 h1)) (.prop (.id_left (hasType_idN m))))

lemma s7_par_idN_left_inv {k m : ℕ} {a b : Circ} (hab : QCEqvS7 m (.seq a b) (idN m)) :
    QCEqvS7 (k + m) (.seq (.par (idN k) a) (.par (idN k) b)) (idN (k + m)) := by
  have ha := hasType_seq_right' hab.hasType_both.1
  have hb := hasType_seq_left' hab.hasType_both.1
  exact .trans (s7_par_idN_left_seq hb ha)
    (.trans (.par_cong (.refl (hasType_idN k)) hab) (.prop (prop_idN_add k m)))

lemma s7_par_idN_right_inv {k m : ℕ} {a b : Circ} (hab : QCEqvS7 k (.seq a b) (idN k)) :
    QCEqvS7 (k + m) (.seq (.par a (idN m)) (.par b (idN m))) (idN (k + m)) := by
  have ha := hasType_seq_right' hab.hasType_both.1
  have hb := hasType_seq_left' hab.hasType_both.1
  exact .trans (s7_par_idN_right_seq hb ha)
    (.trans (.par_cong hab (.refl (hasType_idN m))) (.prop (prop_idN_add k m)))

lemma s7_par_id1_left_seq {m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 m) (h2 : HasType c2 m) :
    QCEqvS7 (1 + m) (.seq (.par .id1 c2) (.par .id1 c1)) (.par .id1 (.seq c2 c1)) := by
  have he : QCEqvS7 1 (idN 1) .id1 := .prop (.empty_left .id1)
  exact .trans (.seq_cong (.par_cong he.symm (.refl h1)) (.par_cong he.symm (.refl h2)))
    (.trans (s7_par_idN_left_seq (k := 1) h1 h2) (.par_cong he (.refl (.seq h2 h1))))

lemma s7_par_id1_right_seq {k : ℕ} {c1 c2 : Circ} (h1 : HasType c1 k) (h2 : HasType c2 k) :
    QCEqvS7 (k + 1) (.seq (.par c2 .id1) (.par c1 .id1)) (.par (.seq c2 c1) .id1) := by
  have he : QCEqvS7 1 (idN 1) .id1 := .prop (.empty_left .id1)
  exact .trans (.seq_cong (.par_cong (.refl h1) he.symm) (.par_cong (.refl h2) he.symm))
    (.trans (s7_par_idN_right_seq (m := 1) h1 h2) (.par_cong (.refl (.seq h2 h1)) he))

lemma s7_par_id1_left_inv {m : ℕ} {a b : Circ} (hab : QCEqvS7 m (.seq a b) (idN m)) :
    QCEqvS7 (1 + m) (.seq (.par .id1 a) (.par .id1 b)) (idN (1 + m)) := by
  have ha := hasType_seq_right' hab.hasType_both.1
  have hb := hasType_seq_left' hab.hasType_both.1
  have hid : QCEqvS7 (1 + m) (.par .id1 (idN m)) (idN (1 + m)) :=
    .trans (.par_cong (.prop (.symm (.empty_left .id1))) (.refl (hasType_idN m)))
      (.prop (prop_idN_add 1 m))
  exact .trans (s7_par_id1_left_seq hb ha) (.trans (.par_cong (.refl .id1) hab) hid)

lemma s7_par_id1_right_inv {k : ℕ} {a b : Circ} (hab : QCEqvS7 k (.seq a b) (idN k)) :
    QCEqvS7 (k + 1) (.seq (.par a .id1) (.par b .id1)) (idN (k + 1)) := by
  have ha := hasType_seq_right' hab.hasType_both.1
  have hb := hasType_seq_left' hab.hasType_both.1
  exact .trans (s7_par_id1_right_seq hb ha) (.par_cong hab (.refl .id1))

lemma s7_par_disjoint_comm {n1 n2 : ℕ} {a b : Circ} (ha : HasType a n1) (hb : HasType b n2) :
    QCEqvS7 (n1 + n2) (.seq (.par a (idN n2)) (.par (idN n1) b))
      (.seq (.par (idN n1) b) (.par a (idN n2))) := by
  have h1 : QCEqvS7 (n1 + n2) (.seq (.par a (idN n2)) (.par (idN n1) b)) (.par a b) :=
    .trans (.prop (.symm (.interchange (hasType_idN n1) ha hb (hasType_idN n2))))
      (.par_cong (.prop (.id_right ha)) (.prop (.id_left hb)))
  have h2 : QCEqvS7 (n1 + n2) (.seq (.par (idN n1) b) (.par a (idN n2))) (.par a b) :=
    .trans (.prop (.symm (.interchange ha (hasType_idN n1) (hasType_idN n2) hb)))
      (.par_cong (.prop (.id_left ha)) (.prop (.id_right hb)))
  exact .trans h1 h2.symm

lemma HasInvS7.cast {n1 n2 : ℕ} (h : n1 = n2) {c cinv : Circ} (hc : HasInvS7 n1 c cinv) :
    HasInvS7 n2 c cinv := h ▸ hc

lemma s7_sigma_hasInv (k : ℕ) : HasInvS7 (k + 1) (sigma k) (sigmaInv k) := by
  induction k with
  | zero => exact HasInvS7.id1
  | succ k ih =>
    have hsw : HasInvS7 (k + 2) (.par .swap (idN k)) (.par .swap (idN k)) :=
      (HasInvS7.swap.par (HasInvS7.idN k)).cast (by omega)
    have hsig : HasInvS7 (k + 2) (.par .id1 (sigma k)) (.par .id1 (sigmaInv k)) := by
      have h0 : HasInvS7 (1 + (k + 1)) (.par .id1 (sigma k)) (.par .id1 (sigmaInv k)) :=
        ⟨s7_par_id1_left_inv ih.1, s7_par_id1_left_inv ih.2⟩
      exact h0.cast (by omega)
    exact hsw.seq hsig

/-- Derived **left wire cancellation** (`id1 ⊗ c1 = id1 ⊗ c2 → c1 = c2`) from right cancellation
`canc` and PROP `swap_nat`! -/
theorem QCEqvS7.canc_left {n : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n) (h2 : HasType c2 n)
    (h : QCEqvS7 (1 + n) (.par .id1 c1) (.par .id1 c2)) : QCEqvS7 n c1 c2 := by
  have h' : QCEqvS7 (n + 1) (.par .id1 c1) (.par .id1 c2) := s7_cast (Nat.add_comm 1 n) h
  have hsig := s7_sigma_hasInv n
  have hL : QCEqvS7 (n + 1) (.seq (sigma n) (.par c1 .id1)) (.seq (sigma n) (.par c2 .id1)) :=
    .trans (.prop (.swap_nat h1))
      (.trans (s7_seq_left (hasType_sigma n) h') (.prop (.symm (.swap_nat h2))))
  exact .canc h1 h2 (s7_cancel_left_inv hsig.1 hL)

/-- Cancel `idN m` on the right (`c1 ⊗ idN m = c2 ⊗ idN m → c1 = c2`). -/
lemma QCEqvS7.canc_right_idN {n m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n) (h2 : HasType c2 n)
    (h : QCEqvS7 (n + m) (.par c1 (idN m)) (.par c2 (idN m))) : QCEqvS7 n c1 c2 := by
  induction m with
  | zero =>
    exact .trans (.prop (.symm (.empty_right h1))) (.trans h (.prop (.empty_right h2)))
  | succ m ih =>
    apply ih
    have h' : QCEqvS7 ((n + m) + 1) (.par (.par c1 (idN m)) .id1) (.par (.par c2 (idN m)) .id1) :=
      .trans (.prop (.par_assoc h1 (hasType_idN m) .id1))
        (.trans h (.prop (.symm (.par_assoc h2 (hasType_idN m) .id1))))
    exact .canc (.par h1 (hasType_idN m)) (.par h2 (hasType_idN m)) h'

/-- Cancel `idN m` on the left (`idN m ⊗ c1 = idN m ⊗ c2 → c1 = c2`). -/
lemma QCEqvS7.canc_left_idN {m n : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n) (h2 : HasType c2 n)
    (h : QCEqvS7 (m + n) (.par (idN m) c1) (.par (idN m) c2)) : QCEqvS7 n c1 c2 := by
  induction m generalizing n c1 c2 with
  | zero =>
    have h' : QCEqvS7 n (.par .empty c1) (.par .empty c2) := s7_cast (Nat.zero_add n) h
    exact .trans (.prop (.symm (.empty_left h1))) (.trans h' (.prop (.empty_left h2)))
  | succ m ih =>
    have hpar : QCEqvS7 ((m + 1) + n) (.par (idN m) (.par .id1 c1)) (.par (idN m) (.par .id1 c2)) :=
      .trans (.prop (.symm (.par_assoc (hasType_idN m) .id1 h1)))
        (.trans h (.prop (.par_assoc (hasType_idN m) .id1 h2)))
    have h' : QCEqvS7 (m + (1 + n)) (.par (idN m) (.par .id1 c1)) (.par (idN m) (.par .id1 c2)) :=
      s7_cast (by omega) hpar
    exact QCEqvS7.canc_left h1 h2 (ih (.par .id1 h1) (.par .id1 h2) h')

/-! ### Section 2B: Quotient Monoid `QCS7 n` for Clean Algebraic Proofs -/

def s7Setoid (n : ℕ) : Setoid { c : Circ // HasType c n } where
  r a b := QCEqvS7 n a.1 b.1
  iseqv := ⟨fun a => .refl a.2, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

abbrev QCS7 (n : ℕ) := Quotient (s7Setoid n)

def mkS7 {n : ℕ} (c : Circ) (hc : HasType c n) : QCS7 n :=
  Quotient.mk (s7Setoid n) ⟨c, hc⟩

lemma mkS7_eq_iff {n : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n) (h2 : HasType c2 n) :
    mkS7 c1 h1 = mkS7 c2 h2 ↔ QCEqvS7 n c1 c2 :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

instance (n : ℕ) : Monoid (QCS7 n) where
  one := mkS7 (idN n) (hasType_idN n)
  mul a b := Quotient.liftOn₂ a b (fun x y => mkS7 (.seq x.1 y.1) (.seq x.2 y.2)) (by
    intro a1 b1 a2 b2 ha hb
    exact Quotient.sound (.seq_cong hb ha))
  mul_assoc a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (.prop (.seq_assoc z.2 y.2 x.2)))
  one_mul a := Quotient.inductionOn a (fun x => Quotient.sound (.prop (.id_left x.2)))
  mul_one a := Quotient.inductionOn a (fun x => Quotient.sound (.prop (.id_right x.2)))

@[simp] lemma mkS7_idN (n : ℕ) : mkS7 (idN n) (hasType_idN n) = 1 := rfl

@[simp] lemma mkS7_id1 : mkS7 .id1 .id1 = (1 : QCS7 1) :=
  (mkS7_eq_iff .id1 (hasType_idN 1)).mpr (.prop (.symm (.empty_left .id1)))

@[simp] lemma mkS7_seq {n : ℕ} {c2 c1 : Circ} (h : HasType (.seq c2 c1) n) :
    mkS7 (.seq c2 c1) h = mkS7 c2 (hasType_seq_right' h) * mkS7 c1 (hasType_seq_left' h) := rfl

/-- Parallel product on the quotient monoids `QCS7`. -/
def parQ {n1 n2 : ℕ} (a : QCS7 n1) (b : QCS7 n2) : QCS7 (n1 + n2) :=
  Quotient.liftOn₂ a b (fun x y => mkS7 (.par x.1 y.1) (.par x.2 y.2)) (by
    intro a1 b1 a2 b2 ha hb
    exact Quotient.sound (.par_cong ha hb))

/-- 1+1 parallel product `QCS7 1 → QCS7 1 → QCS7 2` (fixes arities for typeclass inference). -/
abbrev parQ1 (a b : QCS7 1) : QCS7 2 := parQ a b

lemma parQ_mk {n1 n2 : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n1) (h2 : HasType c2 n2) :
    parQ (mkS7 c1 h1) (mkS7 c2 h2) = mkS7 (.par c1 c2) (.par h1 h2) := rfl

lemma parQ_mul {n1 n2 : ℕ} (a2 a1 : QCS7 n1) (b2 b1 : QCS7 n2) :
    parQ (a2 * a1) (b2 * b1) = parQ a2 b2 * parQ a1 b1 :=
  Quotient.inductionOn₂ a2 a1 (fun x2 x1 =>
    Quotient.inductionOn₂ b2 b1 (fun y2 y1 =>
      Quotient.sound (.prop (.interchange x1.2 x2.2 y1.2 y2.2))))

@[simp] lemma parQ_one_one (n1 n2 : ℕ) :
    parQ (1 : QCS7 n1) (1 : QCS7 n2) = (1 : QCS7 (n1 + n2)) :=
  Quotient.sound (.prop (prop_idN_add n1 n2))

lemma parQ_disjoint {n1 n2 : ℕ} (a : QCS7 n1) (b : QCS7 n2) :
    parQ a (1 : QCS7 n2) * parQ (1 : QCS7 n1) b = parQ (1 : QCS7 n1) b * parQ a (1 : QCS7 n2) := by
  rw [← parQ_mul, ← parQ_mul, mul_one, one_mul, mul_one, one_mul]

lemma parQ_eq_disjoint {n1 n2 : ℕ} (a : QCS7 n1) (b : QCS7 n2) :
    parQ a b = parQ a (1 : QCS7 n2) * parQ (1 : QCS7 n1) b := by
  rw [← parQ_mul, mul_one, one_mul]

lemma parQ1_mk {c1 c2 : Circ} (h1 : HasType c1 1) (h2 : HasType c2 1) :
    parQ1 (mkS7 c1 h1) (mkS7 c2 h2) = mkS7 (.par c1 c2) (.par h1 h2) := rfl

lemma parQ1_mul (a2 a1 b2 b1 : QCS7 1) :
    parQ1 (a2 * a1) (b2 * b1) = parQ1 a2 b2 * parQ1 a1 b1 :=
  parQ_mul a2 a1 b2 b1

@[simp] lemma parQ1_one_one : parQ1 1 1 = (1 : QCS7 2) :=
  parQ_one_one 1 1

lemma parQ1_disjoint (a b : QCS7 1) :
    parQ1 a 1 * parQ1 1 b = parQ1 1 b * parQ1 a 1 :=
  parQ_disjoint a b

lemma parQ1_eq_disjoint (a b : QCS7 1) :
    parQ1 a b = parQ1 a 1 * parQ1 1 b :=
  parQ_eq_disjoint a b

/-- Cast `QCS7 n1 ≃* QCS7 n2` along `h : n1 = n2`. -/
def castQ {n1 n2 : ℕ} (h : n1 = n2) : QCS7 n1 ≃* QCS7 n2 :=
  h ▸ MulEquiv.refl (QCS7 n1)

lemma castQ_mk {n1 n2 : ℕ} (h : n1 = n2) {c : Circ} (hc : HasType c n1) :
    castQ h (mkS7 c hc) = mkS7 c (h ▸ hc) := by
  subst h; rfl

/-- Tensor with `id1` on the right as a `MonoidHom`. -/
def parR1 (n : ℕ) : QCS7 n →* QCS7 (n + 1) where
  toFun a := parQ a (1 : QCS7 1)
  map_one' := parQ_one_one n 1
  map_mul' a b := by rw [← parQ_mul, mul_one]

/-- Tensor with `id1` on the left as a `MonoidHom`. -/
def parL1 (n : ℕ) : QCS7 n →* QCS7 (n + 1) where
  toFun a := castQ (Nat.add_comm 1 n) (parQ (1 : QCS7 1) a)
  map_one' := by simp [parQ_one_one]
  map_mul' a b := by rw [← map_mul, ← parQ_mul, mul_one]

lemma parR1_mk {n : ℕ} {c : Circ} (hc : HasType c n) :
    parR1 n (mkS7 c hc) = mkS7 (.par c .id1) (.par hc .id1) := by
  change parQ (mkS7 c hc) (1 : QCS7 1) = mkS7 (.par c .id1) (.par hc .id1)
  rw [← mkS7_id1, parQ_mk]

lemma parL1_mk {n : ℕ} {c : Circ} (hc : HasType c n) :
    parL1 n (mkS7 c hc) = mkS7 (.par .id1 c) (Nat.add_comm 1 n ▸ HasType.par .id1 hc) := by
  change castQ (Nat.add_comm 1 n) (parQ (1 : QCS7 1) (mkS7 c hc)) = _
  rw [← mkS7_id1, parQ_mk, castQ_mk]

lemma parR1_inj {n : ℕ} {a b : QCS7 n} (h : parR1 n a = parR1 n b) : a = b := by
  refine Quotient.inductionOn₂ a b ?_ h
  intro x y hxy
  change parR1 n (mkS7 x.1 x.2) = parR1 n (mkS7 y.1 y.2) at hxy
  rw [parR1_mk, parR1_mk, mkS7_eq_iff] at hxy
  exact Quotient.sound (.canc x.2 y.2 hxy)

lemma parL1_inj {n : ℕ} {a b : QCS7 n} (h : parL1 n a = parL1 n b) : a = b := by
  refine Quotient.inductionOn₂ a b ?_ h
  intro x y hxy
  change parL1 n (mkS7 x.1 x.2) = parL1 n (mkS7 y.1 y.2) at hxy
  rw [parL1_mk, parL1_mk, mkS7_eq_iff] at hxy
  exact Quotient.sound (QCEqvS7.canc_left x.2 y.2 (s7_cast (Nat.add_comm n 1) hxy))

lemma parQ_assoc {n1 n2 n3 : ℕ} (a : QCS7 n1) (b : QCS7 n2) (c : QCS7 n3) :
    castQ (Nat.add_assoc n1 n2 n3) (parQ (parQ a b) c) = parQ a (parQ b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro x y z
  change castQ (Nat.add_assoc n1 n2 n3) (mkS7 (.par (.par x.1 y.1) z.1) (.par (.par x.2 y.2) z.2)) =
    mkS7 (.par x.1 (.par y.1 z.1)) (.par x.2 (.par y.2 z.2))
  rw [castQ_mk, mkS7_eq_iff]
  exact s7_cast (Nat.add_assoc n1 n2 n3) (.prop (.par_assoc x.2 y.2 z.2))

lemma parR1_parL1_eq {n : ℕ} (a : QCS7 n) :
    parR1 (n + 1) (parL1 n a) = parL1 (n + 1) (parR1 n a) := by
  refine Quotient.inductionOn a ?_
  intro x
  change parR1 (n + 1) (parL1 n (mkS7 x.1 x.2)) = parL1 (n + 1) (parR1 n (mkS7 x.1 x.2))
  rw [parL1_mk, parR1_mk, parR1_mk, parL1_mk, mkS7_eq_iff]
  have h1 : QCEqvS7 (1 + n + 1) (.par (.par .id1 x.1) .id1) (.par .id1 (.par x.1 .id1)) :=
    .prop (.par_assoc .id1 x.2 .id1)
  exact s7_cast (by omega) h1

lemma parR1_parQ1_bot (a : QCS7 1) :
    parR1 2 (parQ1 1 a) = parL1 2 (parQ1 a 1) :=
  parR1_parL1_eq a

lemma parQ_comm_R1_L1 (a : QCS7 1) (b : QCS7 2) :
    parR1 2 (parR1 1 a) * parL1 2 b = parL1 2 b * parR1 2 (parR1 1 a) := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  change parR1 2 (parR1 1 (mkS7 x.1 x.2)) * parL1 2 (mkS7 y.1 y.2) =
    parL1 2 (mkS7 y.1 y.2) * parR1 2 (parR1 1 (mkS7 x.1 x.2))
  rw [parR1_mk, parR1_mk, parL1_mk]
  have hL : mkS7 (.par (.par x.1 .id1) .id1) (.par (.par x.2 .id1) .id1) =
      castQ (show 1 + 2 = 3 by omega) (parQ (mkS7 x.1 x.2) (1 : QCS7 2)) := by
    rw [← mkS7_idN 2, parQ_mk, castQ_mk, mkS7_eq_iff]
    exact s7_cast (show 1 + 2 = 3 by omega) (.trans (.prop (.par_assoc x.2 .id1 .id1))
      (.par_cong (.refl x.2) (.prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1)))))
  have hR : mkS7 (.par .id1 y.1) (show HasType (.par .id1 y.1) (2 + 1) from Nat.add_comm 1 2 ▸ HasType.par .id1 y.2) =
      castQ (show 1 + 2 = 3 by omega) (parQ (1 : QCS7 1) (mkS7 y.1 y.2)) := by
    rw [← mkS7_id1, parQ_mk, castQ_mk]
  rw [hL, hR, ← map_mul, ← map_mul, parQ_disjoint]

lemma parQ1_comm_R1_L1 (a : QCS7 1) (b : QCS7 2) :
    parR1 2 (parQ1 a 1) * parL1 2 b = parL1 2 b * parR1 2 (parQ1 a 1) :=
  parQ_comm_R1_L1 a b

lemma parQ_comm_R2_L2 (a : QCS7 2) (b : QCS7 1) :
    parR1 2 a * parL1 2 (parL1 1 b) = parL1 2 (parL1 1 b) * parR1 2 a := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  change parR1 2 (mkS7 x.1 x.2) * parL1 2 (parL1 1 (mkS7 y.1 y.2)) =
    parL1 2 (parL1 1 (mkS7 y.1 y.2)) * parR1 2 (mkS7 x.1 x.2)
  rw [parR1_mk, parL1_mk, parL1_mk]
  have hL : mkS7 (.par x.1 .id1) (.par x.2 .id1) = parQ (mkS7 x.1 x.2) (1 : QCS7 1) := by
    rw [← mkS7_id1, parQ_mk]
  have hy1 : HasType (.par .id1 y.1) (1 + 1) := Nat.add_comm 1 1 ▸ HasType.par .id1 y.2
  have hy2 : HasType (.par .id1 (.par .id1 y.1)) (2 + 1) := Nat.add_comm 1 2 ▸ HasType.par .id1 hy1
  have hR : mkS7 (.par .id1 (.par .id1 y.1)) hy2 =
      parQ (1 : QCS7 2) (mkS7 y.1 y.2) := by
    rw [← mkS7_idN 2, parQ_mk, mkS7_eq_iff]
    have h1 : QCEqvS7 3 (.par .id1 (.par .id1 y.1)) (.par (.par .id1 .id1) y.1) :=
      s7_cast (by omega) (.prop (.symm (.par_assoc .id1 .id1 y.2)))
    exact .trans h1 (.par_cong (.prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))) (.refl y.2))
  rw [hL, hR, parQ_disjoint]

lemma parQ1_comm_R2_L2 (a : QCS7 2) (b : QCS7 1) :
    parR1 2 a * parL1 2 (parQ1 1 b) = parL1 2 (parQ1 1 b) * parR1 2 a :=
  parQ_comm_R2_L2 a b

/-- Monoid conjugation helpers (clean 1-line conjugation of products!). -/
lemma conj_inv_mul {M : Type*} [Monoid M] {u v : M} (hvu : v * u = 1) (a b : M) :
    u * (a * b) * v = (u * a * v) * (u * b * v) := by
  calc u * (a * b) * v = u * a * (1 * b) * v := by simp only [one_mul, mul_assoc]
    _ = u * a * ((v * u) * b) * v := by rw [hvu]
    _ = (u * a * v) * (u * b * v) := by simp only [mul_assoc]

lemma conj_inv_mul3 {M : Type*} [Monoid M] {u v : M} (hvu : v * u = 1) (a b c : M) :
    u * (a * b * c) * v = (u * a * v) * (u * b * v) * (u * c * v) := by
  rw [conj_inv_mul hvu (a * b) c, conj_inv_mul hvu a b]

lemma conj_inv_mul4 {M : Type*} [Monoid M] {u v : M} (hvu : v * u = 1) (a b c d : M) :
    u * (a * b * c * d) * v = (u * a * v) * (u * b * v) * (u * c * v) * (u * d * v) := by
  rw [conj_inv_mul hvu (a * b * c) d, conj_inv_mul3 hvu a b c]

/-- Standard generator shorthands in `QCS7`. -/
def qH : QCS7 1 := mkS7 .H .H
def qZ : QCS7 1 := mkS7 .Z .Z
def qX : QCS7 1 := mkS7 X hasType_X
def qSwap : QCS7 2 := mkS7 .swap .swap
def qCZ : QCS7 2 := mkS7 .CZ .CZ
def qCH : QCS7 2 := mkS7 .CH .CH
def qCZW : QCS7 2 := mkS7 CZ_top_white hasType_CZ_top_white
def qCHW : QCS7 2 := mkS7 CH_top_white hasType_CH_top_white
def qPP : QCS7 2 := mkS7 PP hasType_PP
def qCZ02 : QCS7 3 := mkS7 CZ_02 hasType_CZ_02
def qCH02 : QCS7 3 := mkS7 CH_02 hasType_CH_02
def qCZW02 : QCS7 3 := mkS7 CZ_W02 hasType_CZ_W02
def qMcZX2 : QCS7 3 := mkS7 mcZX2 hasType_mcZX2
def qMcXZ2 : QCS7 3 := mkS7 mcXZ2 hasType_mcXZ2

lemma qX_def : qX = qH * qZ * qH := by
  change mkS7 (chain 1 [.H, .Z, .H]) hasType_X = _
  simp only [chain, List.foldl, mkS7_seq, qH, qZ, mul_assoc]

lemma qH_sq : qH * qH = 1 :=
  (mkS7_eq_iff (.seq .H .H) (hasType_idN 1)).mpr
    (.trans QCEqvS7.eq1 (.prop (.symm (.empty_left .id1))))

lemma qSwap_sq : qSwap * qSwap = 1 :=
  (mkS7_eq_iff (.seq .swap .swap) (hasType_idN 2)).mpr s7_swap_invol

lemma mkS7_mul {n : ℕ} {c2 c1 : Circ} (h2 : HasType c2 n) (h1 : HasType c1 n) :
    mkS7 c2 h2 * mkS7 c1 h1 = mkS7 (.seq c2 c1) (.seq h2 h1) := rfl

lemma qSwap_parQ_top (a : QCS7 1) : qSwap * parQ1 a 1 = parQ1 1 a * qSwap := by
  refine Quotient.inductionOn a ?_
  intro x
  change qSwap * parQ1 (mkS7 x.1 x.2) 1 = parQ1 1 (mkS7 x.1 x.2) * qSwap
  rw [← mkS7_id1, parQ1_mk, parQ1_mk, qSwap, mkS7_mul, mkS7_mul, mkS7_eq_iff]
  have hsig1 : QCEqvS7 2 (sigma 1) .swap :=
    .prop (.trans (.seq_cong (.par_cong (.symm (.empty_left .id1)) (.refl .id1)) (.empty_right .swap))
      (.id_right .swap))
  exact .trans (s7_seq_left (.par x.2 .id1) hsig1.symm)
    (.trans (.prop (.swap_nat x.2)) (s7_seq_right (.par .id1 x.2) hsig1))

lemma qSwap_conj_top (a : QCS7 1) : qSwap * parQ1 a 1 * qSwap = parQ1 1 a := by
  rw [qSwap_parQ_top, mul_assoc, qSwap_sq, mul_one]

lemma qSwap_conj_bot (a : QCS7 1) : qSwap * parQ1 1 a * qSwap = parQ1 a 1 := by
  rw [← qSwap_conj_top a, ← mul_assoc, ← mul_assoc, qSwap_sq, one_mul, mul_assoc, qSwap_sq, mul_one]

lemma qSwap_conj_par (a b : QCS7 1) : qSwap * parQ1 a b * qSwap = parQ1 b a := by
  calc qSwap * parQ1 a b * qSwap
      = qSwap * (parQ1 a 1 * parQ1 1 b) * qSwap := by rw [parQ1_eq_disjoint]
    _ = (qSwap * parQ1 a 1 * qSwap) * (qSwap * parQ1 1 b * qSwap) := conj_inv_mul qSwap_sq _ _
    _ = parQ1 1 a * parQ1 b 1 := by rw [qSwap_conj_top, qSwap_conj_bot]
    _ = parQ1 b a := by rw [← parQ1_disjoint, ← parQ1_eq_disjoint]

lemma qCZW_def : qCZW = parQ1 qX 1 * qCZ * parQ1 qX 1 := by
  rw [← mkS7_id1, qX, parQ1_mk, qCZ, qCZW]
  simp only [CZ_top_white, chain, List.foldl, mkS7_seq, mul_assoc]

lemma qCHW_def : qCHW = parQ1 qX 1 * qCH * parQ1 qX 1 := by
  rw [← mkS7_id1, qX, parQ1_mk, qCH, qCHW]
  simp only [CH_top_white, chain, List.foldl, mkS7_seq, mul_assoc]

lemma qEq6 : qCZW * qCZ = parQ1 1 qZ := by
  rw [← mkS7_id1, qZ, parQ1_mk, qCZW, qCZ, mkS7_mul]
  exact (mkS7_eq_iff _ _).mpr QCEqvS7.eq6

lemma qEq7 : qCHW * qCH = parQ1 1 qH := by
  rw [← mkS7_id1, qH, parQ1_mk, qCHW, qCH, mkS7_mul]
  exact (mkS7_eq_iff _ _).mpr QCEqvS7.eq7

lemma qEq8 : qSwap = (parQ1 qH qH * qCZ) * (parQ1 qH qH * qCZ) * (parQ1 qH qH * qCZ) := by
  rw [qH, parQ1_mk, qCZ, qSwap]
  have h := (mkS7_eq_iff .swap (QCEqvS7.eq8.hasType_both.2)).mpr QCEqvS7.eq8
  simpa only [chain, List.foldl, mkS7_seq, mul_assoc] using h

lemma qCZ02_def : qCZ02 = parL1 2 qSwap * parR1 2 qCZ * parL1 2 qSwap := by
  rw [qCZ02, qSwap, qCZ, parL1_mk, parR1_mk]
  simp only [CZ_02, chain, List.foldl, mkS7_seq, mul_assoc]

lemma qCH02_def : qCH02 = parL1 2 qSwap * parR1 2 qCH * parL1 2 qSwap := by
  rw [qCH02, qSwap, qCH, parL1_mk, parR1_mk]
  simp only [CH_02, chain, List.foldl, mkS7_seq, mul_assoc]

lemma qCZW02_def : qCZW02 = parL1 2 qSwap * parR1 2 qCZW * parL1 2 qSwap := by
  rw [qCZW02, qSwap, qCZW, parL1_mk, parR1_mk]
  simp only [CZ_W02, chain, List.foldl, mkS7_seq, mul_assoc]

lemma qMcZX2_def : qMcZX2 = qCZ02 * parL1 2 qCH * qCZ02 * parL1 2 qCH := by
  rw [qMcZX2, qCZ02, qCH, parL1_mk]
  simp only [mcZX2, chain, List.foldl, mkS7_seq, mul_assoc]

lemma qMcXZ2_def : qMcXZ2 = parL1 2 qCH * qCZ02 * parL1 2 qCH * qCZ02 := by
  rw [qMcXZ2, qCZ02, qCH, parL1_mk]
  simp only [mcXZ2, chain, List.foldl, mkS7_seq, mul_assoc]

lemma qEq15 : qMcZX2 * qMcZX2 = parR1 2 qCZ := by
  rw [qMcZX2_def, qCZ02, qCH, qCZ, parL1_mk, parR1_mk]
  have h := (mkS7_eq_iff QCEqvS7.eq15.hasType_both.1 (.par .CZ .id1)).mpr QCEqvS7.eq15
  simpa only [chain, List.foldl, mkS7_seq, mul_assoc] using h

lemma qEq17 :
    parL1 2 qCH * parR1 2 qCH * parL1 2 qCH * qCZW02 =
    qCZW02 * parL1 2 qCH * parR1 2 qCH * parL1 2 qCH := by
  rw [qCZW02, qCH, parL1_mk, parR1_mk]
  have h := (mkS7_eq_iff QCEqvS7.eq17.hasType_both.1 QCEqvS7.eq17.hasType_both.2).mpr QCEqvS7.eq17
  simpa only [chain, List.foldl, mkS7_seq, mul_assoc] using h

lemma qEq18 : parL1 2 qPP * parR1 2 qCZ = parR1 2 qCH * parL1 2 qPP := by
  rw [qPP, qCZ, qCH, parL1_mk, parR1_mk, parR1_mk]
  have h := (mkS7_eq_iff QCEqvS7.eq18.hasType_both.1 QCEqvS7.eq18.hasType_both.2).mpr QCEqvS7.eq18
  simpa only [chain, List.foldl, mkS7_seq, mul_assoc] using h

lemma qPP_def :
    qPP = qSwap * parQ1 qH qZ * qCH * parQ1 qH qZ * qCH * parQ1 qH qZ * qCH := by
  rw [qPP, qSwap, qH, qZ, qCH, parQ1_mk]
  simp only [PP, chain, List.foldl, mkS7_seq, mul_assoc]

/-- Pure PROP 3-qubit wire-shift naturality:
`(swap ⊗ id1) * (id1 ⊗ swap) * (g ⊗ id1) = (id1 ⊗ g) * (swap ⊗ id1) * (id1 ⊗ swap)`. -/
lemma qSigma2_nat (g : QCS7 2) :
    parR1 2 qSwap * parL1 2 qSwap * parR1 2 g = parL1 2 g * parR1 2 qSwap * parL1 2 qSwap := by
  refine Quotient.inductionOn g ?_
  intro x
  change parR1 2 qSwap * parL1 2 qSwap * parR1 2 (mkS7 x.1 x.2) =
    parL1 2 (mkS7 x.1 x.2) * parR1 2 qSwap * parL1 2 qSwap
  rw [qSwap, parR1_mk, parL1_mk, parR1_mk, parL1_mk, mkS7_mul, mkS7_mul, mkS7_mul, mkS7_mul,
    mkS7_eq_iff]
  have hsig : QCEqvS7 3 (sigma 2) (.seq (.par .swap .id1) (.par .id1 .swap)) := .prop prop_sigma_two
  exact .trans (s7_seq_left (.par x.2 .id1) hsig.symm)
    (.trans (.prop (.swap_nat x.2))
      (.trans (s7_seq_right (Nat.add_comm 1 2 ▸ HasType.par .id1 x.2) hsig)
        (s7_seq_assoc (Nat.add_comm 1 2 ▸ HasType.par .id1 .swap) (.par .swap .id1)
          (Nat.add_comm 1 2 ▸ HasType.par .id1 x.2)).symm))

/-- Pure PROP conjugation: `(swap ⊗ id1) * ((id1 ⊗ swap) * (g ⊗ id1) * (id1 ⊗ swap)) * (swap ⊗ id1) = id1 ⊗ g`. -/
lemma qSwap01_conj_g02 (g : QCS7 2) :
    parR1 2 qSwap * (parL1 2 qSwap * parR1 2 g * parL1 2 qSwap) * parR1 2 qSwap = parL1 2 g := by
  have hsw1 : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  have hsw2 : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  calc parR1 2 qSwap * (parL1 2 qSwap * parR1 2 g * parL1 2 qSwap) * parR1 2 qSwap
      = (parR1 2 qSwap * parL1 2 qSwap * parR1 2 g) * parL1 2 qSwap * parR1 2 qSwap := by
        simp only [mul_assoc]
    _ = (parL1 2 g * parR1 2 qSwap * parL1 2 qSwap) * parL1 2 qSwap * parR1 2 qSwap := by
        rw [qSigma2_nat]
    _ = parL1 2 g * parR1 2 qSwap * (parL1 2 qSwap * parL1 2 qSwap) * parR1 2 qSwap := by
        simp only [mul_assoc]
    _ = parL1 2 g * (parR1 2 qSwap * parR1 2 qSwap) := by
        rw [hsw2, mul_one, mul_assoc]
    _ = parL1 2 g := by rw [hsw1, mul_one]

lemma qSwap01_conj_CZ02 : parR1 2 qSwap * qCZ02 * parR1 2 qSwap = parL1 2 qCZ := by
  rw [qCZ02_def]; exact qSwap01_conj_g02 qCZ

lemma qSwap01_conj_CH02 : parR1 2 qSwap * qCH02 * parR1 2 qSwap = parL1 2 qCH := by
  rw [qCH02_def]; exact qSwap01_conj_g02 qCH

lemma qSwap01_conj_id1_CH : parR1 2 qSwap * parL1 2 qCH * parR1 2 qSwap = qCH02 := by
  have hsw1 : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  rw [← qSwap01_conj_CH02]
  calc parR1 2 qSwap * (parR1 2 qSwap * qCH02 * parR1 2 qSwap) * parR1 2 qSwap
      = (parR1 2 qSwap * parR1 2 qSwap) * qCH02 * (parR1 2 qSwap * parR1 2 qSwap) := by
        simp only [mul_assoc]
    _ = qCH02 := by rw [hsw1, one_mul, mul_one]

lemma qSwap01_conj_id1_CZ : parR1 2 qSwap * parL1 2 qCZ * parR1 2 qSwap = qCZ02 := by
  have hsw1 : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  rw [← qSwap01_conj_CZ02]
  calc parR1 2 qSwap * (parR1 2 qSwap * qCZ02 * parR1 2 qSwap) * parR1 2 qSwap
      = (parR1 2 qSwap * parR1 2 qSwap) * qCZ02 * (parR1 2 qSwap * parR1 2 qSwap) := by
        simp only [mul_assoc]
    _ = qCZ02 := by rw [hsw1, one_mul, mul_one]

/-! ### Section 3: Cycle-Free Derivation of `(9), (2), (4), (5), (13), (12), (3), (10), (11)` -/

/-- Helper: `H ⊗ H` is an involution from `(1)` + PROP. -/
lemma qHH_sq : parQ1 qH qH * parQ1 qH qH = 1 := by
  rw [← parQ_mul, qH_sq, parQ_one_one]

/-- Step 1: **Eq `(9)` (`swap ∘ CZ = CZ ∘ swap`)** in 1 line from `(1) + (8) + PROP`! -/
lemma qEq9 : qSwap * qCZ = qCZ * qSwap := by
  let A : QCS7 2 := parQ1 qH qH
  let U : QCS7 2 := A * qCZ
  have hA2 : A * A = 1 := qHH_sq
  have hAS : qSwap * A = A * qSwap := by
    have h := qSwap_conj_par qH qH
    calc qSwap * A = (qSwap * A * qSwap) * qSwap := by rw [mul_assoc, qSwap_sq, mul_one]
      _ = A * qSwap := by rw [h]
  have hU3 : U * U * U = qSwap := qEq8.symm
  have hU6 : U * U * U * U * U * U = 1 := by
    calc U * U * U * U * U * U = (U * U * U) * (U * U * U) := by simp only [mul_assoc]
      _ = qSwap * qSwap := by rw [hU3]
      _ = 1 := qSwap_sq
  have hconj : qSwap * qCZ * qSwap = qCZ := by
    calc qSwap * qCZ * qSwap
        = qSwap * (A * (A * qCZ)) * qSwap := by rw [← mul_assoc A A, hA2, one_mul]
      _ = (qSwap * A) * U * qSwap := by simp only [U, mul_assoc]
      _ = A * (qSwap * U * qSwap) := by rw [hAS]; simp only [mul_assoc]
      _ = A * ((U * U * U) * U * (U * U * U)) := by rw [← hU3]
      _ = A * ((U * U * U * U * U * U) * U) := by simp only [mul_assoc]
      _ = A * U := by rw [hU6, one_mul]
      _ = qCZ := by simp only [U, ← mul_assoc, hA2, one_mul]
  calc qSwap * qCZ = (qSwap * qCZ * qSwap) * qSwap := by rw [mul_assoc, qSwap_sq, mul_one]
    _ = qCZ * qSwap := by rw [hconj]

theorem s7_derives_eq9 :
    QCEqvS7 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ]) :=
  (mkS7_eq_iff (.seq .swap .CZ) (.seq .CZ .swap)).mp qEq9

/-- Step 2: Two-sided inverse of `CZ` from `(1) + (8) + PROP` (ZERO `(2), (4), (5)`!). -/
def qCZ_inv : QCS7 2 :=
  qSwap * (parQ1 qH qH * qCZ) * (parQ1 qH qH * qCZ) * parQ1 qH qH

lemma qCZ_inv_left : qCZ_inv * qCZ = 1 := by
  dsimp only [qCZ_inv]
  have h := qEq8
  calc qSwap * (parQ1 qH qH * qCZ) * (parQ1 qH qH * qCZ) * parQ1 qH qH * qCZ
      = qSwap * ((parQ1 qH qH * qCZ) * (parQ1 qH qH * qCZ) * (parQ1 qH qH * qCZ)) := by
        simp only [mul_assoc]
    _ = qSwap * qSwap := by rw [← h]
    _ = 1 := qSwap_sq

lemma qCZ_inv_right : qCZ * qCZ_inv = 1 := by
  let A : QCS7 2 := parQ1 qH qH
  let R : QCS7 2 := A * qCZ * A * qCZ * A * qSwap
  have hA2 : A * A = 1 := qHH_sq
  have hAS : A * qSwap = qSwap * A := by
    have h := qSwap_conj_par qH qH
    calc A * qSwap = (qSwap * A * qSwap) * qSwap := by rw [h]
      _ = qSwap * A := by rw [mul_assoc, qSwap_sq, mul_one]
  have hR : qCZ * R = 1 := by
    have hU3 : (A * qCZ) * (A * qCZ) * (A * qCZ) = qSwap := qEq8.symm
    calc qCZ * R
        = (A * A) * (qCZ * R) := by rw [hA2, one_mul]
      _ = A * ((A * qCZ) * (A * qCZ) * (A * qCZ)) * (A * qSwap) := by
          dsimp [R]; simp only [mul_assoc]
      _ = A * qSwap * (qSwap * A) := by rw [hU3, hAS]
      _ = A * (qSwap * qSwap) * A := by simp only [mul_assoc]
      _ = 1 := by rw [qSwap_sq, mul_one, hA2]
  have heq : qCZ_inv = R := by
    calc qCZ_inv = qCZ_inv * (qCZ * R) := by rw [hR, mul_one]
      _ = (qCZ_inv * qCZ) * R := by rw [mul_assoc]
      _ = R := by rw [qCZ_inv_left, one_mul]
  rw [heq]; exact hR

/-- Step 3: Two-sided inverse of `CH` from `(1) + (7) + (8) + (15) + (Canc)` (ZERO `(2), (4), (5)`!). -/
def qCH_inv : QCS7 2 := parQ1 1 qH * qCHW

lemma qCH_inv_left : qCH_inv * qCH = 1 := by
  calc qCH_inv * qCH = parQ1 1 qH * (qCHW * qCH) := by dsimp [qCH_inv]; rw [mul_assoc]
    _ = parQ1 1 qH * parQ1 1 qH := by rw [qEq7]
    _ = 1 := by rw [← parQ_mul, one_mul, qH_sq, parQ_one_one]

lemma qCH_inv_right : qCH * qCH_inv = 1 := by
  let A : QCS7 3 := qCZ02
  let B : QCS7 3 := parL1 2 qCH
  let Ainv : QCS7 3 := parL1 2 qSwap * parR1 2 qCZ_inv * parL1 2 qSwap
  have hsw2 : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  have hA_L : Ainv * A = 1 := by
    calc Ainv * A = parL1 2 qSwap * (parR1 2 qCZ_inv * parR1 2 qCZ) * parL1 2 qSwap := by
          dsimp [A, Ainv]; rw [qCZ02_def]; simp only [mul_assoc]
          rw [← mul_assoc (parL1 2 qSwap) (parL1 2 qSwap), hsw2, one_mul]
      _ = parL1 2 qSwap * parL1 2 qSwap := by rw [← map_mul, qCZ_inv_left, map_one, mul_one]
      _ = 1 := hsw2
  have hCZ01_R : parR1 2 qCZ * parR1 2 qCZ_inv = 1 := by rw [← map_mul, qCZ_inv_right, map_one]
  let RB : QCS7 3 := A * B * A * B * A * B * parR1 2 qCZ_inv * A
  have hB_R : B * RB = 1 := by
    have h15 : A * B * A * B * A * B * A * B = parR1 2 qCZ := by
      have h := qEq15
      rw [qMcZX2_def] at h
      simpa only [A, B, mul_assoc] using h
    calc B * RB
        = (Ainv * A) * (B * RB) := by rw [hA_L, one_mul]
      _ = Ainv * (A * B * A * B * A * B * A * B) * parR1 2 qCZ_inv * A := by
          dsimp [RB]; simp only [mul_assoc]
      _ = Ainv * (parR1 2 qCZ * parR1 2 qCZ_inv) * A := by rw [h15]; simp only [mul_assoc]
      _ = Ainv * A := by rw [hCZ01_R, mul_one]
      _ = 1 := hA_L
  have hB_L : parL1 2 qCH_inv * B = 1 := by rw [← map_mul, qCH_inv_left, map_one]
  have heq : parL1 2 qCH_inv = RB := by
    calc parL1 2 qCH_inv = parL1 2 qCH_inv * (B * RB) := by rw [hB_R, mul_one]
      _ = (parL1 2 qCH_inv * B) * RB := by rw [mul_assoc]
      _ = RB := by rw [hB_L, one_mul]
  have h1 : parL1 2 (qCH * qCH_inv) = parL1 2 1 := by
    rw [map_mul, map_one, heq]; exact hB_R
  exact parL1_inj h1

/-- Step 4: Two-sided inverses of `X ⊗ I`, `Z ⊗ I`, `I ⊗ Z`, and `PP` from `(1),(7),(8),(15),(Canc)`. -/
def qX0_inv : QCS7 2 := qCH * parQ1 1 qH * parQ1 qX 1 * qCH

lemma qX0_hasInv : qX0_inv * parQ1 qX 1 = 1 ∧ parQ1 qX 1 * qX0_inv = 1 := by
  have hH1 : parQ1 1 qH * parQ1 1 qH = 1 := by rw [← parQ_mul, one_mul, qH_sq, parQ_one_one]
  have hR : parQ1 qX 1 * (qCH * parQ1 qX 1 * qCH * parQ1 1 qH) = 1 := by
    calc parQ1 qX 1 * (qCH * parQ1 qX 1 * qCH * parQ1 1 qH)
        = (qCHW * qCH) * parQ1 1 qH := by rw [qCHW_def]; simp only [mul_assoc]
      _ = parQ1 1 qH * parQ1 1 qH := by rw [qEq7]
      _ = 1 := hH1
  have hCHW_eq : qCHW = parQ1 1 qH * qCH_inv := by
    calc qCHW = (qCHW * qCH) * qCH_inv := by rw [mul_assoc, qCH_inv_right, mul_one]
      _ = parQ1 1 qH * qCH_inv := by rw [qEq7]
  have hL : qX0_inv * parQ1 qX 1 = 1 := by
    calc qX0_inv * parQ1 qX 1
        = qCH * parQ1 1 qH * qCHW := by dsimp [qX0_inv]; rw [qCHW_def]; simp only [mul_assoc]
      _ = qCH * (parQ1 1 qH * parQ1 1 qH) * qCH_inv := by rw [hCHW_eq]; simp only [mul_assoc]
      _ = qCH * qCH_inv := by rw [hH1, mul_one]
      _ = 1 := qCH_inv_right
  have heq : qX0_inv = qCH * parQ1 qX 1 * qCH * parQ1 1 qH := by
    calc qX0_inv = qX0_inv * (parQ1 qX 1 * (qCH * parQ1 qX 1 * qCH * parQ1 1 qH)) := by rw [hR, mul_one]
      _ = (qX0_inv * parQ1 qX 1) * (qCH * parQ1 qX 1 * qCH * parQ1 1 qH) := by simp only [mul_assoc]
      _ = qCH * parQ1 qX 1 * qCH * parQ1 1 qH := by rw [hL, one_mul]
  exact ⟨hL, by rw [heq]; exact hR⟩

def qZ0_inv : QCS7 2 := parQ1 qH 1 * qX0_inv * parQ1 qH 1
def qZ1_inv : QCS7 2 := qSwap * qZ0_inv * qSwap
def qHZ_inv : QCS7 2 := qZ1_inv * parQ1 qH 1
def qPP_inv : QCS7 2 := qCH_inv * qHZ_inv * qCH_inv * qHZ_inv * qCH_inv * qHZ_inv * qSwap

lemma qZ0_hasInv : qZ0_inv * parQ1 qZ 1 = 1 ∧ parQ1 qZ 1 * qZ0_inv = 1 := by
  have hH0 : parQ1 qH 1 * parQ1 qH 1 = 1 := by rw [← parQ1_mul, qH_sq, one_mul, parQ1_one_one]
  have hZ0 : parQ1 qZ 1 = parQ1 qH 1 * parQ1 qX 1 * parQ1 qH 1 := by
    rw [qX_def, ← parQ1_mul, ← parQ1_mul, one_mul, one_mul]
    have h1 : qH * (qH * qZ * qH) * qH = qZ := by
      calc qH * (qH * qZ * qH) * qH = (qH * qH) * qZ * (qH * qH) := by simp only [mul_assoc]
        _ = qZ := by rw [qH_sq, one_mul, mul_one]
    rw [h1]
  constructor
  · calc qZ0_inv * parQ1 qZ 1
        = parQ1 qH 1 * qX0_inv * (parQ1 qH 1 * parQ1 qH 1) * parQ1 qX 1 * parQ1 qH 1 := by
          dsimp [qZ0_inv]; rw [hZ0]; simp only [mul_assoc]
      _ = parQ1 qH 1 * (qX0_inv * parQ1 qX 1) * parQ1 qH 1 := by rw [hH0, mul_one]; simp only [mul_assoc]
      _ = parQ1 qH 1 * parQ1 qH 1 := by rw [qX0_hasInv.1, mul_one]
      _ = 1 := hH0
  · calc parQ1 qZ 1 * qZ0_inv
        = parQ1 qH 1 * parQ1 qX 1 * (parQ1 qH 1 * parQ1 qH 1) * qX0_inv * parQ1 qH 1 := by
          dsimp [qZ0_inv]; rw [hZ0]; simp only [mul_assoc]
      _ = parQ1 qH 1 * (parQ1 qX 1 * qX0_inv) * parQ1 qH 1 := by rw [hH0, mul_one]; simp only [mul_assoc]
      _ = parQ1 qH 1 * parQ1 qH 1 := by rw [qX0_hasInv.2, mul_one]
      _ = 1 := hH0

lemma qHZ_hasInv : qHZ_inv * parQ1 qH qZ = 1 ∧ parQ1 qH qZ * qHZ_inv = 1 := by
  have hH0 : parQ1 qH 1 * parQ1 qH 1 = 1 := by rw [← parQ1_mul, qH_sq, one_mul, parQ1_one_one]
  have hZ1L : qZ1_inv * parQ1 1 qZ = 1 := by
    calc qZ1_inv * parQ1 1 qZ
        = qSwap * qZ0_inv * (qSwap * parQ1 1 qZ * qSwap) * qSwap := by
          dsimp [qZ1_inv]; simp only [mul_assoc, qSwap_sq, mul_one]
      _ = qSwap * (qZ0_inv * parQ1 qZ 1) * qSwap := by rw [qSwap_conj_bot]; simp only [mul_assoc]
      _ = qSwap * qSwap := by rw [qZ0_hasInv.1, mul_one]
      _ = 1 := qSwap_sq
  have hZ1R : parQ1 1 qZ * qZ1_inv = 1 := by
    calc parQ1 1 qZ * qZ1_inv
        = (qSwap * qSwap) * (parQ1 1 qZ * qZ1_inv) := by rw [qSwap_sq, one_mul]
      _ = qSwap * (qSwap * parQ1 1 qZ * qSwap) * qZ0_inv * qSwap := by
          dsimp [qZ1_inv]; simp only [mul_assoc]
      _ = qSwap * (parQ1 qZ 1 * qZ0_inv) * qSwap := by rw [qSwap_conj_bot]; simp only [mul_assoc]
      _ = qSwap * qSwap := by rw [qZ0_hasInv.2, mul_one]
      _ = 1 := qSwap_sq
  constructor
  · calc qHZ_inv * parQ1 qH qZ
        = qZ1_inv * (parQ1 qH 1 * parQ1 qH 1) * parQ1 1 qZ := by
          dsimp [qHZ_inv]; rw [parQ1_eq_disjoint qH qZ]; simp only [mul_assoc]
      _ = qZ1_inv * parQ1 1 qZ := by rw [hH0, mul_one]
      _ = 1 := hZ1L
  · calc parQ1 qH qZ * qHZ_inv
        = parQ1 qH 1 * (parQ1 1 qZ * qZ1_inv) * parQ1 qH 1 := by
          dsimp [qHZ_inv]; rw [parQ1_eq_disjoint qH qZ]; simp only [mul_assoc]
      _ = parQ1 qH 1 * parQ1 qH 1 := by rw [hZ1R, mul_one]
      _ = 1 := hH0

lemma qPP_hasInv : qPP_inv * qPP = 1 ∧ qPP * qPP_inv = 1 := by
  constructor
  · calc qPP_inv * qPP
        = qCH_inv * qHZ_inv * qCH_inv * qHZ_inv * qCH_inv * qHZ_inv *
          (qSwap * qSwap) * parQ1 qH qZ * qCH * parQ1 qH qZ * qCH * parQ1 qH qZ * qCH := by
          dsimp [qPP_inv]; rw [qPP_def]; simp only [mul_assoc]
      _ = qCH_inv * qHZ_inv * qCH_inv * qHZ_inv * qCH_inv *
          (qHZ_inv * parQ1 qH qZ) * qCH * parQ1 qH qZ * qCH * parQ1 qH qZ * qCH := by
          rw [qSwap_sq, mul_one]; simp only [mul_assoc]
      _ = qCH_inv * qHZ_inv * qCH_inv * qHZ_inv *
          (qCH_inv * qCH) * parQ1 qH qZ * qCH * parQ1 qH qZ * qCH := by
          rw [qHZ_hasInv.1, mul_one]; simp only [mul_assoc]
      _ = qCH_inv * qHZ_inv * qCH_inv *
          (qHZ_inv * parQ1 qH qZ) * qCH * parQ1 qH qZ * qCH := by
          rw [qCH_inv_left, mul_one]; simp only [mul_assoc]
      _ = qCH_inv * qHZ_inv * (qCH_inv * qCH) * parQ1 qH qZ * qCH := by
          rw [qHZ_hasInv.1, mul_one]; simp only [mul_assoc]
      _ = qCH_inv * (qHZ_inv * parQ1 qH qZ) * qCH := by
          rw [qCH_inv_left, mul_one]; simp only [mul_assoc]
      _ = qCH_inv * qCH := by rw [qHZ_hasInv.1, mul_one]
      _ = 1 := qCH_inv_left
  · calc qPP * qPP_inv
        = qSwap * parQ1 qH qZ * qCH * parQ1 qH qZ * qCH * parQ1 qH qZ *
          (qCH * qCH_inv) * qHZ_inv * qCH_inv * qHZ_inv * qCH_inv * qHZ_inv * qSwap := by
          dsimp [qPP_inv]; rw [qPP_def]; simp only [mul_assoc]
      _ = qSwap * parQ1 qH qZ * qCH * parQ1 qH qZ * qCH *
          (parQ1 qH qZ * qHZ_inv) * qCH_inv * qHZ_inv * qCH_inv * qHZ_inv * qSwap := by
          rw [qCH_inv_right, mul_one]; simp only [mul_assoc]
      _ = qSwap * parQ1 qH qZ * qCH * parQ1 qH qZ *
          (qCH * qCH_inv) * qHZ_inv * qCH_inv * qHZ_inv * qSwap := by
          rw [qHZ_hasInv.2, mul_one]; simp only [mul_assoc]
      _ = qSwap * parQ1 qH qZ * qCH *
          (parQ1 qH qZ * qHZ_inv) * qCH_inv * qHZ_inv * qSwap := by
          rw [qCH_inv_right, mul_one]; simp only [mul_assoc]
      _ = qSwap * parQ1 qH qZ * (qCH * qCH_inv) * qHZ_inv * qSwap := by
          rw [qHZ_hasInv.2, mul_one]; simp only [mul_assoc]
      _ = qSwap * (parQ1 qH qZ * qHZ_inv) * qSwap := by
          rw [qCH_inv_right, mul_one]; simp only [mul_assoc]
      _ = qSwap * qSwap := by rw [qHZ_hasInv.2, mul_one]
      _ = 1 := qSwap_sq

/-- Key `(18)`-conjugation lemma: `PP * (Z ⊗ I) = (H ⊗ I) * PP` (using `(6),(7),(18),(Canc)`). -/
lemma qPP_Z0_eq_H0_PP : qPP * parQ1 qZ 1 = parQ1 qH 1 * qPP := by
  have hXcomm : parL1 2 qPP * parR1 2 (parQ1 qX 1) = parR1 2 (parQ1 qX 1) * parL1 2 qPP :=
    (parQ1_comm_R1_L1 qX qPP).symm
  have h18W : parL1 2 qPP * parR1 2 qCZW = parR1 2 qCHW * parL1 2 qPP := by
    calc parL1 2 qPP * parR1 2 qCZW
        = parL1 2 qPP * parR1 2 (parQ1 qX 1) * parR1 2 qCZ * parR1 2 (parQ1 qX 1) := by
          rw [qCZW_def, map_mul, map_mul]; simp only [mul_assoc]
      _ = parR1 2 (parQ1 qX 1) * (parL1 2 qPP * parR1 2 qCZ) * parR1 2 (parQ1 qX 1) := by
          rw [hXcomm]; simp only [mul_assoc]
      _ = parR1 2 (parQ1 qX 1) * parR1 2 qCH * (parL1 2 qPP * parR1 2 (parQ1 qX 1)) := by
          rw [qEq18]; simp only [mul_assoc]
      _ = parR1 2 (parQ1 qX 1 * qCH * parQ1 qX 1) * parL1 2 qPP := by
          rw [hXcomm, map_mul, map_mul]; simp only [mul_assoc]
      _ = parR1 2 qCHW * parL1 2 qPP := by rw [qCHW_def]
  have hmid : parL1 2 qPP * parR1 2 (parQ1 1 qZ) = parR1 2 (parQ1 1 qH) * parL1 2 qPP := by
    calc parL1 2 qPP * parR1 2 (parQ1 1 qZ)
        = (parL1 2 qPP * parR1 2 qCZW) * parR1 2 qCZ := by
          rw [← qEq6, map_mul, mul_assoc]
      _ = parR1 2 qCHW * (parL1 2 qPP * parR1 2 qCZ) := by rw [h18W, mul_assoc]
      _ = parR1 2 (qCHW * qCH) * parL1 2 qPP := by rw [qEq18, ← mul_assoc, map_mul]
      _ = parR1 2 (parQ1 1 qH) * parL1 2 qPP := by rw [qEq7]
  have h3 : parL1 2 (qPP * parQ1 qZ 1) = parL1 2 (parQ1 qH 1 * qPP) := by
    rw [map_mul, map_mul]
    have hZ : parL1 2 (parQ1 qZ 1) = parR1 2 (parQ1 1 qZ) := (parR1_parQ1_bot qZ).symm
    have hH : parL1 2 (parQ1 qH 1) = parR1 2 (parQ1 1 qH) := (parR1_parQ1_bot qH).symm
    rw [hZ, hH, hmid]
  exact parL1_inj h3

/-- Step 5: **Eq `(2)` (`Z ∘ Z = id1`)** from `(1)+(6)+(7)+(18)+PP_inv+(Canc)` (ZERO `(4),(5)`!). -/
lemma qZ_sq : qZ * qZ = 1 := by
  have h2 : qPP * parQ1 (qZ * qZ) 1 = parQ1 (qH * qH) 1 * qPP := by
    calc qPP * parQ1 (qZ * qZ) 1
        = qPP * (parQ1 qZ 1 * parQ1 qZ 1) := by rw [← parQ1_mul, one_mul]
      _ = (qPP * parQ1 qZ 1) * parQ1 qZ 1 := (mul_assoc _ _ _).symm
      _ = (parQ1 qH 1 * qPP) * parQ1 qZ 1 := by rw [qPP_Z0_eq_H0_PP]
      _ = parQ1 qH 1 * (qPP * parQ1 qZ 1) := mul_assoc _ _ _
      _ = parQ1 qH 1 * (parQ1 qH 1 * qPP) := by rw [qPP_Z0_eq_H0_PP]
      _ = parQ1 (qH * qH) 1 * qPP := by rw [← mul_assoc, ← parQ1_mul, one_mul]
  rw [qH_sq, parQ1_one_one, one_mul] at h2
  have hZ2 : parQ1 (qZ * qZ) 1 = 1 := by
    calc parQ1 (qZ * qZ) 1 = (qPP_inv * qPP) * parQ1 (qZ * qZ) 1 := by rw [qPP_hasInv.1, one_mul]
      _ = qPP_inv * (qPP * parQ1 (qZ * qZ) 1) := by rw [mul_assoc]
      _ = qPP_inv * qPP := by rw [h2]
      _ = 1 := qPP_hasInv.1
  exact parR1_inj (by simpa [parR1] using hZ2)

theorem s7_derives_eq2 : QCEqvS7 1 (chain 1 [.Z, .Z]) .id1 := by
  have h := (mkS7_eq_iff (.seq .Z .Z) (hasType_idN 1)).mp qZ_sq
  exact .trans h (.prop (.empty_left .id1))

lemma qX_sq : qX * qX = 1 := by
  rw [qX_def]
  calc (qH * qZ * qH) * (qH * qZ * qH)
      = qH * qZ * (qH * qH) * qZ * qH := by simp only [mul_assoc]
    _ = qH * (qZ * qZ) * qH := by rw [qH_sq, mul_one]; simp only [mul_assoc]
    _ = qH * qH := by rw [qZ_sq, mul_one]
    _ = 1 := qH_sq

/-- Step 6: **6-Line Plain-PROP Proof of Eq `(4)` (`CZ ∘ CZ = id2`)** from `(1),(2),(6),(8),(9)`! -/
lemma qCZ_sq : qCZ * qCZ = 1 := by
  let A : QCS7 2 := parQ1 qH qH
  let B : QCS7 2 := qCZ
  let Binv : QCS7 2 := qCZ_inv
  let S : QCS7 2 := qSwap
  let X0 : QCS7 2 := parQ1 qX 1
  let Z1 : QCS7 2 := parQ1 1 qZ
  let D : QCS7 2 := A * B * A
  let Dinv : QCS7 2 := A * Binv * A
  let W : QCS7 2 := A * S
  have hA2 : A * A = 1 := qHH_sq
  have hS2 : S * S = 1 := qSwap_sq
  have hX2 : X0 * X0 = 1 := by rw [← parQ1_mul, qX_sq, one_mul, parQ1_one_one]
  have hZ2 : Z1 * Z1 = 1 := by rw [← parQ1_mul, one_mul, qZ_sq, parQ1_one_one]
  have hXZ : X0 * Z1 = Z1 * X0 := parQ1_disjoint qX qZ
  have hAS : A * S = S * A := by
    have h := qSwap_conj_par qH qH
    calc A * S = (S * A * S) * S := by rw [h]
      _ = S * A := by rw [mul_assoc, hS2, mul_one]
  have hW2 : W * W = 1 := by
    calc W * W = A * (S * A) * S := by dsimp [W]; simp only [mul_assoc]
      _ = (A * A) * (S * S) := by rw [← hAS]; simp only [mul_assoc]
      _ = 1 := by rw [hA2, hS2, mul_one]
  have hBL : Binv * B = 1 := qCZ_inv_left
  have hBR : B * Binv = 1 := qCZ_inv_right
  have hDL : Dinv * D = 1 := by
    calc Dinv * D = A * Binv * (A * A) * B * A := by dsimp [D, Dinv]; simp only [mul_assoc]
      _ = A * (Binv * B) * A := by rw [hA2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hBL, mul_one, hA2]
  have hDR : D * Dinv = 1 := by
    calc D * Dinv = A * B * (A * A) * Binv * A := by dsimp [D, Dinv]; simp only [mul_assoc]
      _ = A * (B * Binv) * A := by rw [hA2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hBR, mul_one, hA2]
  have h6 : X0 * B * X0 * B = Z1 := by rw [← qCZW_def]; exact qEq6
  have hBXB : B * X0 * B = X0 * Z1 := by
    calc B * X0 * B = (X0 * X0) * (B * X0 * B) := by rw [hX2, one_mul]
      _ = X0 * (X0 * B * X0 * B) := by simp only [mul_assoc]
      _ = X0 * Z1 := by rw [h6]
  have hBZ : B * Z1 = Z1 * B := by
    calc B * Z1 = B * (X0 * B * X0 * B) := by rw [← h6]
      _ = (B * X0 * B) * X0 * B := by simp only [mul_assoc]
      _ = (X0 * Z1) * X0 * B := by rw [hBXB]
      _ = Z1 * (X0 * X0) * B := by rw [hXZ]; simp only [mul_assoc]
      _ = Z1 * B := by rw [hX2, mul_one]
  have hBDB : B * D * B = W := by
    calc B * D * B = (A * A) * (B * D * B) := by rw [hA2, one_mul]
      _ = A * ((A * B) * (A * B) * (A * B)) := by dsimp [D]; simp only [mul_assoc]
      _ = W := by rw [← qEq8]
  have hDBD : D * B * D = W := by
    calc D * B * D = ((A * B) * (A * B) * (A * B)) * A := by dsimp [D]; simp only [mul_assoc]
      _ = S * A := by rw [← qEq8]
      _ = W := hAS.symm
  have hAX0A : A * X0 * A = parQ1 qZ 1 := by
    calc A * X0 * A = parQ1 (qH * qX * qH) (qH * 1 * qH) := by
          dsimp [A, X0]; rw [← parQ1_mul, ← parQ1_mul]
      _ = parQ1 qZ 1 := by
          rw [qX_def, mul_one, qH_sq]
          have h1 : qH * (qH * qZ * qH) * qH = qZ := by
            calc qH * (qH * qZ * qH) * qH = (qH * qH) * qZ * (qH * qH) := by simp only [mul_assoc]
              _ = qZ := by rw [qH_sq, one_mul, mul_one]
          rw [h1]
  have hAZ1A : A * Z1 * A = parQ1 1 qX := by
    calc A * Z1 * A = parQ1 (qH * 1 * qH) (qH * qZ * qH) := by
          dsimp [A, Z1]; rw [← parQ1_mul, ← parQ1_mul]
      _ = parQ1 1 qX := by rw [mul_one, qH_sq, qX_def]
  have hA_Z1 : A * parQ1 1 qX * A = Z1 := by
    rw [← hAZ1A]
    calc A * (A * Z1 * A) * A = (A * A) * Z1 * (A * A) := by simp only [mul_assoc]
      _ = Z1 := by rw [hA2, one_mul, mul_one]
  have hA_X0 : A * parQ1 qZ 1 * A = X0 := by
    rw [← hAX0A]
    calc A * (A * X0 * A) * A = (A * A) * X0 * (A * A) := by simp only [mul_assoc]
      _ = X0 := by rw [hA2, one_mul, mul_one]
  have hWX : W * X0 = Z1 * W := by
    calc W * X0 = A * (S * X0 * S) * S := by dsimp [W]; simp only [mul_assoc, hS2, mul_one]
      _ = A * parQ1 1 qX * S := by rw [qSwap_conj_top]
      _ = (A * parQ1 1 qX * A) * (A * S) := by simp only [mul_assoc]; rw [← mul_assoc A A, hA2, one_mul]
      _ = Z1 * W := by rw [hA_Z1]
  have hZDZD : Z1 * D * Z1 * D = X0 := by
    have hS6 : parQ1 1 qX * B * parQ1 1 qX * B = parQ1 qZ 1 := by
      have hBS : S * B * S = B := by rw [qEq9, mul_assoc, hS2, mul_one]
      calc parQ1 1 qX * B * parQ1 1 qX * B
          = (S * X0 * S) * (S * B * S) * (S * X0 * S) * (S * B * S) := by
            rw [qSwap_conj_top, hBS]
        _ = S * (X0 * B * X0 * B) * S := (conj_inv_mul4 hS2 X0 B X0 B).symm
        _ = S * Z1 * S := by rw [h6]
        _ = parQ1 qZ 1 := qSwap_conj_bot qZ
    calc Z1 * D * Z1 * D
        = (A * parQ1 1 qX * A) * (A * B * A) * (A * parQ1 1 qX * A) * (A * B * A) := by rw [hA_Z1]
      _ = A * (parQ1 1 qX * B * parQ1 1 qX * B) * A := (conj_inv_mul4 hA2 (parQ1 1 qX) B (parQ1 1 qX) B).symm
      _ = A * parQ1 qZ 1 * A := by rw [hS6]
      _ = X0 := hA_X0
  have hDZD : D * Z1 * D = Z1 * X0 := by
    calc D * Z1 * D = (Z1 * Z1) * (D * Z1 * D) := by rw [hZ2, one_mul]
      _ = Z1 * (Z1 * D * Z1 * D) := by simp only [mul_assoc]
      _ = Z1 * X0 := by rw [hZDZD]
  have hDX : D * X0 = X0 * D := by
    calc D * X0 = D * (Z1 * D * Z1 * D) := by rw [← hZDZD]
      _ = (D * Z1 * D) * Z1 * D := by simp only [mul_assoc]
      _ = (Z1 * X0) * Z1 * D := by rw [hDZD]
      _ = X0 * (Z1 * Z1) * D := by rw [← hXZ]; simp only [mul_assoc]
      _ = X0 * D := by rw [hZ2, mul_one]
  have hXDi : X0 * Dinv = Dinv * X0 := by
    calc X0 * Dinv = (Dinv * D) * (X0 * Dinv) := by rw [hDL, one_mul]
      _ = Dinv * (D * X0) * Dinv := by simp only [mul_assoc]
      _ = Dinv * (X0 * D) * Dinv := by rw [hDX]
      _ = Dinv * X0 := by simp only [mul_assoc, hDR, mul_one]
  have hDZ : D * Z1 = Z1 * Dinv * X0 := by
    calc D * Z1 = (D * Z1) * (D * Dinv) := by rw [hDR, mul_one]
      _ = (D * Z1 * D) * Dinv := by simp only [mul_assoc]
      _ = Z1 * (X0 * Dinv) := by rw [hDZD, mul_assoc]
      _ = Z1 * Dinv * X0 := by rw [hXDi, ← mul_assoc]
  have hDBX : D * B * X0 = Z1 * D * B := by
    have h1 : (D * B * X0) * D = (Z1 * D * B) * D := by
      calc (D * B * X0) * D = D * B * (X0 * D) := by simp only [mul_assoc]
        _ = (D * B * D) * X0 := by rw [← hDX]; simp only [mul_assoc]
        _ = W * X0 := by rw [hDBD]
        _ = Z1 * W := hWX
        _ = (Z1 * D * B) * D := by rw [← hDBD]; simp only [mul_assoc]
    calc D * B * X0 = (D * B * X0) * (D * Dinv) := by rw [hDR, mul_one]
      _ = ((D * B * X0) * D) * Dinv := by simp only [mul_assoc]
      _ = ((Z1 * D * B) * D) * Dinv := by rw [h1]
      _ = (Z1 * D * B) * (D * Dinv) := by simp only [mul_assoc]
      _ = Z1 * D * B := by rw [hDR, mul_one]
  have hD2_eq : D * D = Binv * Binv := by
    have hstep : Z1 * D * (B * B) = Z1 * Dinv := by
      calc Z1 * D * (B * B) = (Z1 * D * B) * B := by simp only [mul_assoc]
        _ = (D * B * X0) * B := by rw [← hDBX]
        _ = D * (B * X0 * B) := by simp only [mul_assoc]
        _ = (D * X0) * Z1 := by rw [hBXB]; simp only [mul_assoc]
        _ = X0 * (D * Z1) := by rw [hDX, mul_assoc]
        _ = X0 * (Z1 * Dinv * X0) := by rw [hDZ]
        _ = (X0 * Z1) * (Dinv * X0) := by simp only [mul_assoc]
        _ = Z1 * (X0 * X0) * Dinv := by rw [hXZ, ← hXDi]; simp only [mul_assoc]
        _ = Z1 * Dinv := by rw [hX2, mul_one]
    have hDB2 : D * (B * B) = Dinv := by
      calc D * (B * B) = (Z1 * Z1) * (D * (B * B)) := by rw [hZ2, one_mul]
        _ = Z1 * (Z1 * D * (B * B)) := by simp only [mul_assoc]
        _ = Z1 * (Z1 * Dinv) := by rw [hstep]
        _ = Dinv := by rw [← mul_assoc, hZ2, one_mul]
    calc D * D = D * (D * (B * B)) * (Binv * Binv) := by
          simp only [mul_assoc]; rw [← mul_assoc B Binv, hBR, one_mul, hBR, mul_one]
      _ = (D * Dinv) * (Binv * Binv) := by rw [hDB2]
      _ = Binv * Binv := by rw [hDR, one_mul]
  have hXBiX : X0 * Binv * X0 = B * Z1 := by
    calc X0 * Binv * X0 = (X0 * Binv * X0) * (Z1 * Z1) := by rw [hZ2, mul_one]
      _ = (X0 * Binv * X0) * (X0 * B * X0 * B) * Z1 := by rw [← h6]; simp only [mul_assoc]
      _ = X0 * (Binv * B) * X0 * B * Z1 := by
          simp only [mul_assoc]; rw [← mul_assoc X0 X0, hX2, one_mul]
      _ = (X0 * X0) * B * Z1 := by rw [hBL, mul_one, mul_assoc]
      _ = B * Z1 := by rw [hX2, one_mul]
  have hD2_B2 : D * D = B * B := by
    calc D * D = (X0 * X0) * (D * D) := by rw [hX2, one_mul]
      _ = X0 * (X0 * D) * D := by simp only [mul_assoc]
      _ = X0 * (D * X0) * D := by rw [← hDX]
      _ = X0 * D * (X0 * D) := by simp only [mul_assoc]
      _ = X0 * D * (D * X0) := by rw [← hDX]
      _ = X0 * (D * D) * X0 := by simp only [mul_assoc]
      _ = X0 * (Binv * Binv) * X0 := by rw [hD2_eq]
      _ = (X0 * Binv * X0) * (X0 * Binv * X0) := conj_inv_mul hX2 Binv Binv
      _ = (B * Z1) * (B * Z1) := by rw [hXBiX]
      _ = B * (Z1 * B) * Z1 := by simp only [mul_assoc]
      _ = B * (B * Z1) * Z1 := by rw [← hBZ]
      _ = B * B := by simp only [mul_assoc, hZ2, mul_one]
  have hD4 : D * D * D * D = 1 := by
    calc D * D * D * D = (D * D) * (D * D) := by simp only [mul_assoc]
      _ = (B * B) * (Binv * Binv) := congrArg₂ (· * ·) hD2_B2 hD2_eq
      _ = B * (B * Binv) * Binv := by simp only [mul_assoc]
      _ = 1 := by rw [hBR, mul_one, hBR]
  have hD6 : D * D * D * D * D * D = 1 := by
    have hBDB_inv : B * D * B = Binv * Dinv * Binv := by
      calc B * D * B = (B * D * B) * (B * D * B) * (Binv * Dinv * Binv) := by
            simp only [mul_assoc]
            rw [← mul_assoc B Binv, hBR, one_mul]
            rw [← mul_assoc D Dinv, hDR, one_mul, hBR, mul_one]
        _ = (W * W) * (Binv * Dinv * Binv) := by rw [hBDB]
        _ = Binv * Dinv * Binv := by rw [hW2, one_mul]
    have hB2DB2 : (B * B) * D * (B * B) = Dinv := by
      calc (B * B) * D * (B * B) = B * (B * D * B) * B := by simp only [mul_assoc]
        _ = B * (Binv * Dinv * Binv) * B := by rw [hBDB_inv]
        _ = (B * Binv) * Dinv * (Binv * B) := by simp only [mul_assoc]
        _ = Dinv := by rw [hBR, hBL, one_mul, mul_one]
    calc D * D * D * D * D * D
        = ((D * D) * D * (D * D)) * D := by simp only [mul_assoc]
      _ = ((B * B) * D * (B * B)) * D := by rw [hD2_B2]
      _ = Dinv * D := by rw [hB2DB2]
      _ = 1 := hDL
  calc B * B = D * D := hD2_B2.symm
    _ = (D * D * D * D) * (D * D) := by rw [hD4, one_mul]
    _ = D * D * D * D * D * D := by simp only [mul_assoc]
    _ = 1 := hD6

theorem s7_derives_eq4 : QCEqvS7 2 (chain 2 [.CZ, .CZ]) (idN 2) :=
  (mkS7_eq_iff (.seq .CZ .CZ) (hasType_idN 2)).mp qCZ_sq

/-- Step 7: **Eq `(5)` (`CH ∘ CH = id2`)** in 3 lines from `(4)+(18)+PP_inv+(Canc)`! -/
lemma qCH_sq : qCH * qCH = 1 := by
  have h1 : parR1 2 (qCH * qCH) * parL1 2 qPP = parL1 2 qPP := by
    calc parR1 2 (qCH * qCH) * parL1 2 qPP
        = parR1 2 qCH * (parR1 2 qCH * parL1 2 qPP) := by rw [map_mul, mul_assoc]
      _ = parR1 2 qCH * (parL1 2 qPP * parR1 2 qCZ) := congrArg (parR1 2 qCH * ·) qEq18.symm
      _ = (parR1 2 qCH * parL1 2 qPP) * parR1 2 qCZ := (mul_assoc _ _ _).symm
      _ = (parL1 2 qPP * parR1 2 qCZ) * parR1 2 qCZ := by rw [← qEq18]
      _ = parL1 2 qPP * parR1 2 (qCZ * qCZ) := by rw [mul_assoc, ← map_mul]
      _ = parL1 2 qPP := by rw [qCZ_sq, map_one, mul_one]
  have h2 : parR1 2 (qCH * qCH) = parR1 2 1 := by
    calc parR1 2 (qCH * qCH)
        = (parR1 2 (qCH * qCH) * parL1 2 qPP) * parL1 2 qPP_inv := by
          rw [mul_assoc, ← map_mul, qPP_hasInv.2, map_one, mul_one]
      _ = parL1 2 qPP * parL1 2 qPP_inv := by rw [h1]
      _ = parR1 2 1 := by rw [← map_mul, qPP_hasInv.2, map_one, map_one]
  exact parR1_inj h2

theorem s7_derives_eq5 : QCEqvS7 2 (chain 2 [.CH, .CH]) (idN 2) :=
  (mkS7_eq_iff (.seq .CH .CH) (hasType_idN 2)).mp qCH_sq

lemma qCZ02_sq : qCZ02 * qCZ02 = 1 := by
  have hsw : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  calc qCZ02 * qCZ02
      = parL1 2 qSwap * (parR1 2 qCZ * parR1 2 qCZ) * parL1 2 qSwap := by
        rw [qCZ02_def]; simp only [mul_assoc]
        rw [← mul_assoc (parL1 2 qSwap) (parL1 2 qSwap), hsw, one_mul]
    _ = 1 := by rw [← map_mul, qCZ_sq, map_one, mul_one, hsw]

lemma qCH02_sq : qCH02 * qCH02 = 1 := by
  have hsw : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  calc qCH02 * qCH02
      = parL1 2 qSwap * (parR1 2 qCH * parR1 2 qCH) * parL1 2 qSwap := by
        rw [qCH02_def]; simp only [mul_assoc]
        rw [← mul_assoc (parL1 2 qSwap) (parL1 2 qSwap), hsw, one_mul]
    _ = 1 := by rw [← map_mul, qCH_sq, map_one, mul_one, hsw]

lemma qMcXZ2_mcZX2_inv : qMcXZ2 * qMcZX2 = 1 := by
  have hA : qCZ02 * qCZ02 = 1 := qCZ02_sq
  have hB : parL1 2 qCH * parL1 2 qCH = 1 := by rw [← map_mul, qCH_sq, map_one]
  rw [qMcXZ2_def, qMcZX2_def]; simp only [mul_assoc]
  rw [← mul_assoc qCZ02 qCZ02, hA, one_mul, ← mul_assoc (parL1 2 qCH) (parL1 2 qCH), hB, one_mul,
      ← mul_assoc qCZ02 qCZ02, hA, one_mul, hB]

lemma qMcZX2_mcXZ2_inv : qMcZX2 * qMcXZ2 = 1 := by
  have hA : qCZ02 * qCZ02 = 1 := qCZ02_sq
  have hB : parL1 2 qCH * parL1 2 qCH = 1 := by rw [← map_mul, qCH_sq, map_one]
  rw [qMcXZ2_def, qMcZX2_def]; simp only [mul_assoc]
  rw [← mul_assoc (parL1 2 qCH) (parL1 2 qCH), hB, one_mul, ← mul_assoc qCZ02 qCZ02, hA, one_mul,
      ← mul_assoc (parL1 2 qCH) (parL1 2 qCH), hB, one_mul, hA]

lemma qMcXZ2_sq : qMcXZ2 * qMcXZ2 = parR1 2 qCZ := by
  have hCZ2 : parR1 2 qCZ * parR1 2 qCZ = 1 := by rw [← map_mul, qCZ_sq, map_one]
  calc qMcXZ2 * qMcXZ2
      = (qMcXZ2 * qMcXZ2) * (parR1 2 qCZ * parR1 2 qCZ) := by rw [hCZ2, mul_one]
    _ = ((qMcXZ2 * qMcXZ2) * parR1 2 qCZ) * parR1 2 qCZ := by rw [← mul_assoc]
    _ = ((qMcXZ2 * qMcXZ2) * (qMcZX2 * qMcZX2)) * parR1 2 qCZ := by rw [← qEq15]
    _ = (qMcXZ2 * (qMcXZ2 * qMcZX2) * qMcZX2) * parR1 2 qCZ := by simp only [mul_assoc]
    _ = parR1 2 qCZ := by rw [qMcXZ2_mcZX2_inv, mul_one, qMcXZ2_mcZX2_inv, one_mul]

/-- Step 8: **Eq `(13)` (`(I ⊗ CH) ∘ (CZ ⊗ I) = (CZ ⊗ I) ∘ (I ⊗ CH)`)** from `(4),(5),(15)` (Plain PROP!). -/
lemma qEq13 : parL1 2 qCH * parR1 2 qCZ = parR1 2 qCZ * parL1 2 qCH := by
  let B : QCS7 3 := parL1 2 qCH
  have hB2 : B * B = 1 := by rw [← map_mul, qCH_sq, map_one]
  have hconj1 : B * qMcZX2 * B = qMcXZ2 := by
    rw [qMcZX2_def, qMcXZ2_def]; simp only [B, mul_assoc, hB2, mul_one]
  have hconj : B * parR1 2 qCZ * B = parR1 2 qCZ := by
    calc B * parR1 2 qCZ * B = B * (qMcZX2 * qMcZX2) * B := by rw [← qEq15]
      _ = (B * qMcZX2 * B) * (B * qMcZX2 * B) := by
          simp only [mul_assoc]; rw [← mul_assoc B B, hB2, one_mul]
      _ = qMcXZ2 * qMcXZ2 := by rw [hconj1]
      _ = parR1 2 qCZ := qMcXZ2_sq
  calc B * parR1 2 qCZ = (B * parR1 2 qCZ * B) * B := by rw [mul_assoc, hB2, mul_one]
    _ = parR1 2 qCZ * B := by rw [hconj]

theorem s7_derives_eq13 :
    QCEqvS7 3 (chain 3 [.par .CZ .id1, .par .id1 .CH]) (chain 3 [.par .id1 .CH, .par .CZ .id1]) := by
  have h := qEq13
  rw [qCH, qCZ, parL1_mk, parR1_mk] at h
  exact (mkS7_eq_iff _ _).mp h

/-- Step 9: **`(14)`-Free Proof of Eq `(12)`** from `(4),(5),(9),(15)` (Plain PROP!). -/
lemma qEq12 : parL1 2 qCZ * parR1 2 qCZ = parR1 2 qCZ * parL1 2 qCZ := by
  let A : QCS7 3 := qCZ02
  have hA2 : A * A = 1 := qCZ02_sq
  have hconj1 : A * qMcZX2 * A = qMcXZ2 := by
    rw [qMcZX2_def, qMcXZ2_def]; simp only [A, ← mul_assoc, hA2, one_mul]
  have hA_conj : A * parR1 2 qCZ * A = parR1 2 qCZ := by
    calc A * parR1 2 qCZ * A = A * (qMcZX2 * qMcZX2) * A := by rw [← qEq15]
      _ = (A * qMcZX2 * A) * (A * qMcZX2 * A) := by
          simp only [mul_assoc]; rw [← mul_assoc A A, hA2, one_mul]
      _ = qMcXZ2 * qMcXZ2 := by rw [hconj1]
      _ = parR1 2 qCZ := qMcXZ2_sq
  have hACZ : A * parR1 2 qCZ = parR1 2 qCZ * A := by
    calc A * parR1 2 qCZ = (A * parR1 2 qCZ * A) * A := by rw [mul_assoc, hA2, mul_one]
      _ = parR1 2 qCZ * A := by rw [hA_conj]
  have hsw1 : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  have hcz_sw : parR1 2 qSwap * parR1 2 qCZ * parR1 2 qSwap = parR1 2 qCZ := by
    rw [← map_mul, ← map_mul, qEq9, mul_assoc, qSwap_sq, mul_one]
  calc parL1 2 qCZ * parR1 2 qCZ
      = (parR1 2 qSwap * A * parR1 2 qSwap) * (parR1 2 qSwap * parR1 2 qCZ * parR1 2 qSwap) := by
        rw [qSwap01_conj_CZ02, hcz_sw]
    _ = parR1 2 qSwap * (A * parR1 2 qCZ) * parR1 2 qSwap := by
        simp only [mul_assoc]; rw [← mul_assoc (parR1 2 qSwap) (parR1 2 qSwap), hsw1, one_mul]
    _ = parR1 2 qSwap * (parR1 2 qCZ * A) * parR1 2 qSwap := by rw [hACZ]
    _ = (parR1 2 qSwap * parR1 2 qCZ * parR1 2 qSwap) * (parR1 2 qSwap * A * parR1 2 qSwap) := by
        simp only [mul_assoc]; rw [← mul_assoc (parR1 2 qSwap) (parR1 2 qSwap), hsw1, one_mul]
    _ = parR1 2 qCZ * parL1 2 qCZ := by rw [qSwap01_conj_CZ02, hcz_sw]

theorem s7_derives_eq12 :
    QCEqvS7 3 (chain 3 [.par .CZ .id1, .par .id1 .CZ]) (chain 3 [.par .id1 .CZ, .par .CZ .id1]) := by
  have h := qEq12
  rw [qCZ, parL1_mk, parR1_mk] at h
  exact (mkS7_eq_iff _ _).mp h

/-- Step 10: **Eq `(3)` (`(Z ∘ H)^8 = id1`)** from `(1),(2),(4),(6),(9)+(Canc)`! -/
lemma qEq3 : (qZ * qH) ^ 8 = 1 := by
  have hCZ_X0 : qCZ * parQ1 qX 1 * qCZ = parQ1 qX qZ := by
    have h6 : parQ1 qX 1 * qCZ * parQ1 qX 1 * qCZ = parQ1 1 qZ := by rw [← qCZW_def]; exact qEq6
    have hX2 : parQ1 qX 1 * parQ1 qX 1 = 1 := by rw [← parQ1_mul, qX_sq, one_mul, parQ1_one_one]
    calc qCZ * parQ1 qX 1 * qCZ
        = (parQ1 qX 1 * parQ1 qX 1) * (qCZ * parQ1 qX 1 * qCZ) := by rw [hX2, one_mul]
      _ = parQ1 qX 1 * (parQ1 qX 1 * qCZ * parQ1 qX 1 * qCZ) := by simp only [mul_assoc]
      _ = parQ1 qX 1 * parQ1 1 qZ := by rw [h6]
      _ = parQ1 qX qZ := (parQ1_eq_disjoint qX qZ).symm
  have hCZ_X1 : qCZ * parQ1 1 qX * qCZ = parQ1 qZ qX := by
    have hS : qSwap * qCZ * qSwap = qCZ := by rw [qEq9, mul_assoc, qSwap_sq, mul_one]
    calc qCZ * parQ1 1 qX * qCZ
        = (qSwap * qCZ * qSwap) * (qSwap * parQ1 qX 1 * qSwap) * (qSwap * qCZ * qSwap) := by
          rw [hS, qSwap_conj_top]
      _ = qSwap * (qCZ * parQ1 qX 1 * qCZ) * qSwap := (conj_inv_mul3 qSwap_sq qCZ (parQ1 qX 1) qCZ).symm
      _ = qSwap * parQ1 qX qZ * qSwap := by rw [hCZ_X0]
      _ = parQ1 qZ qX := qSwap_conj_par qX qZ
  have hXX_comm : parQ1 (qX * qZ) (qZ * qX) = parQ1 (qZ * qX) (qX * qZ) := by
    have hL : qCZ * parQ1 qX qX * qCZ = parQ1 (qX * qZ) (qZ * qX) := by
      calc qCZ * parQ1 qX qX * qCZ
          = (qCZ * parQ1 qX 1 * qCZ) * (qCZ * parQ1 1 qX * qCZ) := by
            rw [parQ1_eq_disjoint]; exact conj_inv_mul qCZ_sq _ _
        _ = parQ1 qX qZ * parQ1 qZ qX := by rw [hCZ_X0, hCZ_X1]
        _ = parQ1 (qX * qZ) (qZ * qX) := (parQ1_mul _ _ _ _).symm
    have hR : qCZ * parQ1 qX qX * qCZ = parQ1 (qZ * qX) (qX * qZ) := by
      calc qCZ * parQ1 qX qX * qCZ
          = (qCZ * parQ1 1 qX * qCZ) * (qCZ * parQ1 qX 1 * qCZ) := by
            rw [parQ1_eq_disjoint, parQ1_disjoint]; exact conj_inv_mul qCZ_sq _ _
        _ = parQ1 qZ qX * parQ1 qX qZ := by rw [hCZ_X0, hCZ_X1]
        _ = parQ1 (qZ * qX) (qX * qZ) := (parQ1_mul _ _ _ _).symm
    exact hL.symm.trans hR
  let M : QCS7 1 := qZ * qX * qZ * qX
  have hM_eq : M = (qZ * qH) ^ 4 := by
    dsimp [M]; rw [qX_def]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hMM : parQ1 M M = 1 := by
    have h1 : parQ1 (qX * qZ * (qZ * qX)) (qZ * qX * (qX * qZ)) =
              parQ1 (qZ * qX * (qZ * qX)) (qX * qZ * (qX * qZ)) := by
      rw [parQ1_mul (qX * qZ) (qZ * qX) (qZ * qX) (qX * qZ), hXX_comm, ← parQ1_mul]
    have hLHS : parQ1 (qX * qZ * (qZ * qX)) (qZ * qX * (qX * qZ)) = 1 := by
      have a : qX * qZ * (qZ * qX) = 1 := by
        calc qX * qZ * (qZ * qX) = qX * (qZ * qZ) * qX := by simp only [mul_assoc]
          _ = 1 := by rw [qZ_sq, mul_one, qX_sq]
      have b : qZ * qX * (qX * qZ) = 1 := by
        calc qZ * qX * (qX * qZ) = qZ * (qX * qX) * qZ := by simp only [mul_assoc]
          _ = 1 := by rw [qX_sq, mul_one, qZ_sq]
      rw [a, b, parQ1_one_one]
    have hM2 : parQ1 M (qX * qZ * (qX * qZ)) = 1 := by
      simpa only [M, mul_assoc] using h1.symm.trans hLHS
    have hconjZ : qZ * (qX * qZ * (qX * qZ)) * qZ = M := by
      dsimp [M]; simp only [mul_assoc, qZ_sq, mul_one]
    calc parQ1 M M = parQ1 (1 * M * 1) (qZ * (qX * qZ * (qX * qZ)) * qZ) := by
          rw [one_mul, mul_one, hconjZ]
      _ = parQ1 1 qZ * parQ1 M (qX * qZ * (qX * qZ)) * parQ1 1 qZ := by
          rw [← parQ1_mul, ← parQ1_mul]
      _ = parQ1 1 qZ * parQ1 1 qZ := by rw [hM2, mul_one]
      _ = 1 := by rw [← parQ1_mul, one_mul, qZ_sq, parQ1_one_one]
  have hM01 : parR1 2 (parQ1 M 1) * parR1 2 (parQ1 1 M) = 1 := by
    rw [← map_mul, ← parQ1_mul, mul_one, one_mul, hMM, map_one]
  have hM12 : parL1 2 (parQ1 M 1) * parL1 2 (parQ1 1 M) = 1 := by
    rw [← map_mul, ← parQ1_mul, mul_one, one_mul, hMM, map_one]
  have hmid : parR1 2 (parQ1 1 M) = parL1 2 (parQ1 M 1) := parR1_parQ1_bot M
  have h0_eq_2 : parR1 2 (parQ1 M 1) = parL1 2 (parQ1 1 M) := by
    calc parR1 2 (parQ1 M 1)
        = parR1 2 (parQ1 M 1) * (parL1 2 (parQ1 M 1) * parL1 2 (parQ1 1 M)) := by rw [hM12, mul_one]
      _ = (parR1 2 (parQ1 M 1) * parR1 2 (parQ1 1 M)) * parL1 2 (parQ1 1 M) := by rw [← hmid, mul_assoc]
      _ = parL1 2 (parQ1 1 M) := by rw [hM01, one_mul]
  have h02_one : parR1 2 (parQ1 M 1) * parL1 2 (parQ1 1 M) = 1 := by
    have hsw2 : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
    have hsw_M0 : parL1 2 qSwap * parR1 2 (parQ1 M 1) * parL1 2 qSwap = parR1 2 (parQ1 M 1) := by
      have hc : parR1 2 (parQ1 M 1) * parL1 2 qSwap = parL1 2 qSwap * parR1 2 (parQ1 M 1) :=
        parQ1_comm_R1_L1 M qSwap
      rw [← hc, mul_assoc, hsw2, mul_one]
    have hsw_M1 : parL1 2 qSwap * parL1 2 (parQ1 M 1) * parL1 2 qSwap = parL1 2 (parQ1 1 M) := by
      rw [← map_mul, ← map_mul, qSwap_conj_top]
    calc parR1 2 (parQ1 M 1) * parL1 2 (parQ1 1 M)
        = (parL1 2 qSwap * parR1 2 (parQ1 M 1) * parL1 2 qSwap) *
          (parL1 2 qSwap * parL1 2 (parQ1 M 1) * parL1 2 qSwap) := by rw [hsw_M0, hsw_M1]
      _ = parL1 2 qSwap * (parR1 2 (parQ1 M 1) * parR1 2 (parQ1 1 M)) * parL1 2 qSwap := by
          rw [← hmid]; exact (conj_inv_mul hsw2 _ _).symm
      _ = 1 := by rw [hM01, mul_one, hsw2]
  have hM2_3 : parR1 2 (parR1 1 (M * M)) = parR1 2 (parR1 1 1) := by
    have h1 : parR1 2 (parQ1 M 1) * parR1 2 (parQ1 M 1) = 1 := by
      rw [← h0_eq_2] at h02_one; exact h02_one
    rw [map_mul, map_mul, map_one, map_one]
    exact h1
  have hM2 : M * M = 1 := parR1_inj (parR1_inj hM2_3)
  calc (qZ * qH) ^ 8 = (qZ * qH) ^ 4 * (qZ * qH) ^ 4 := by rw [← pow_add]
    _ = M * M := by rw [← hM_eq]
    _ = 1 := hM2

theorem s7_derives_eq3 : QCEqvS7 1 (power 1 (chain 1 [.H, .Z]) 8) .id1 := by
  have h1 : mkS7 (power 1 (chain 1 [.H, .Z]) 8) (hasType_power (by unfold chain; exact .seq .Z .H) 8) =
      (qZ * qH) ^ 8 := by
    simp only [power, chain, List.foldl, mkS7_seq, mkS7_idN, qZ, qH, pow_succ, pow_zero,
      one_mul, mul_one, mul_assoc]
  have h2 : QCEqvS7 1 (power 1 (chain 1 [.H, .Z]) 8) (idN 1) :=
    (mkS7_eq_iff _ (hasType_idN 1)).mp (h1.trans qEq3)
  exact .trans h2 (.prop (.empty_left .id1))

/-! ### Step 11: `(14)`-Free Derivation of Eq `(10)` and Eq `(11)` -/

/-- 4-qubit disjointness: `(a ⊗ id1 ⊗ id1)` commutes with `(id1 ⊗ id1 ⊗ b)`. -/
lemma parQ4_disjoint_22 (a b : QCS7 2) :
    parR1 3 (parR1 2 a) * parL1 3 (parL1 2 b) = parL1 3 (parL1 2 b) * parR1 3 (parR1 2 a) := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  change parR1 3 (parR1 2 (mkS7 x.1 x.2)) * parL1 3 (parL1 2 (mkS7 y.1 y.2)) =
    parL1 3 (parL1 2 (mkS7 y.1 y.2)) * parR1 3 (parR1 2 (mkS7 x.1 x.2))
  rw [parR1_mk, parR1_mk, parL1_mk, parL1_mk]
  have hL : mkS7 (.par (.par x.1 .id1) .id1) (.par (.par x.2 .id1) .id1) =
      parQ (mkS7 x.1 x.2) (1 : QCS7 2) := by
    rw [← mkS7_idN 2, parQ_mk, mkS7_eq_iff]
    exact s7_cast (show 2 + 2 = 4 by omega) (.trans (.prop (.par_assoc x.2 .id1 .id1))
      (.par_cong (.refl x.2) (.prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1)))))
  have hy1 : HasType (.par .id1 y.1) (2 + 1) := Nat.add_comm 1 2 ▸ HasType.par .id1 y.2
  have hy2 : HasType (.par .id1 (.par .id1 y.1)) (3 + 1) := Nat.add_comm 1 3 ▸ HasType.par .id1 hy1
  have hR : mkS7 (.par .id1 (.par .id1 y.1)) hy2 =
      parQ (1 : QCS7 2) (mkS7 y.1 y.2) := by
    rw [← mkS7_idN 2, parQ_mk, mkS7_eq_iff]
    have h1 : QCEqvS7 4 (.par .id1 (.par .id1 y.1)) (.par (.par .id1 .id1) y.1) :=
      s7_cast (by omega) (.prop (.symm (.par_assoc .id1 .id1 y.2)))
    have h2 : QCEqvS7 (2 + 2) (.par (.par .id1 .id1) y.1) (.par (idN 2) y.1) :=
      .par_cong (.prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))) (.refl y.2)
    exact .trans h1 (s7_cast (by omega) h2)
  rw [hL, hR, parQ_disjoint]

/-- RHS of Eq `(14)` in `QCS7 3`: `qR14 = (I ⊗ CZ) * CH_02 * (I ⊗ CZ) * CH_02`. -/
def qR14 : QCS7 3 := parL1 2 qCZ * qCH02 * parL1 2 qCZ * qCH02

/-- `(swap ⊗ id1) * mcZX2 * (swap ⊗ id1) = qR14` (pure PROP + `(9)`!). -/
lemma qSwap01_conj_mcZX2_eq_R14 : parR1 2 qSwap * qMcZX2 * parR1 2 qSwap = qR14 := by
  have hsw : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  calc parR1 2 qSwap * qMcZX2 * parR1 2 qSwap
      = (parR1 2 qSwap * qCZ02 * parR1 2 qSwap) *
        (parR1 2 qSwap * parL1 2 qCH * parR1 2 qSwap) *
        (parR1 2 qSwap * qCZ02 * parR1 2 qSwap) *
        (parR1 2 qSwap * parL1 2 qCH * parR1 2 qSwap) := by
          rw [qMcZX2_def]; exact conj_inv_mul4 hsw _ _ _ _
    _ = qR14 := by rw [qSwap01_conj_CZ02, qSwap01_conj_id1_CH]; rfl

/-- `(14)`-free proof of `qR14 * qR14 = CZ ⊗ id1` from `(9) + (15)`! -/
lemma qR14_sq : qR14 * qR14 = parR1 2 qCZ := by
  have hsw : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  calc qR14 * qR14
      = (parR1 2 qSwap * qMcZX2 * parR1 2 qSwap) * (parR1 2 qSwap * qMcZX2 * parR1 2 qSwap) := by
        rw [qSwap01_conj_mcZX2_eq_R14]
    _ = parR1 2 qSwap * (qMcZX2 * qMcZX2) * parR1 2 qSwap := (conj_inv_mul hsw _ _).symm
    _ = parR1 2 (qSwap * qCZ * qSwap) := by rw [qEq15, map_mul, map_mul]
    _ = parR1 2 qCZ := by rw [qEq9, mul_assoc, qSwap_sq, mul_one]

/-- Shared 4-qubit commutation `[K', R14 ⊗ id1] = 0` (ZERO `(14)`!), used for BOTH `(10)` and `(14)`! -/
lemma qKp_comm_R14 :
    let U : QCS7 4 := parL1 3 (parL1 2 qPP)
    let U_inv : QCS7 4 := parL1 3 (parL1 2 qPP_inv)
    let SW12 : QCS7 4 := parR1 3 (parL1 2 qSwap)
    let PP13 : QCS7 4 := SW12 * U * SW12
    let PP13_inv : QCS7 4 := SW12 * U_inv * SW12
    let Kp : QCS7 4 := PP13_inv * parR1 3 (parR1 2 qCZW) * PP13
    Kp * parR1 3 qR14 = parR1 3 qR14 * Kp := by
  intro U U_inv SW12 PP13 PP13_inv Kp
  have hUL : U_inv * U = 1 := by rw [← map_mul, ← map_mul, qPP_hasInv.1, map_one, map_one]
  have hUR : U * U_inv = 1 := by rw [← map_mul, ← map_mul, qPP_hasInv.2, map_one, map_one]
  have hSW2 : SW12 * SW12 = 1 := by rw [← map_mul, ← map_mul, qSwap_sq, map_one, map_one]
  have hPPL : PP13_inv * PP13 = 1 := by
    dsimp [PP13, PP13_inv]; rw [← conj_inv_mul hSW2, hUL, mul_one, hSW2]
  have hPPR : PP13 * PP13_inv = 1 := by
    dsimp [PP13, PP13_inv]; rw [← conj_inv_mul hSW2, hUR, mul_one, hSW2]
  -- U_inv * parR1 3 (parL1 2 qCH) * U = parR1 3 (parL1 2 qCZ)
  have hU_CH12 : U_inv * parR1 3 (parL1 2 qCH) * U = parR1 3 (parL1 2 qCZ) := by
    have h18_4 : U * parL1 3 (parR1 2 qCZ) = parL1 3 (parR1 2 qCH) * U := by
      dsimp [U]; rw [← map_mul, ← map_mul, qEq18]
    rw [parR1_parL1_eq qCH, parR1_parL1_eq qCZ]
    calc U_inv * parL1 3 (parR1 2 qCH) * U = U_inv * (parL1 3 (parR1 2 qCH) * U) := by rw [mul_assoc]
      _ = (U_inv * U) * parL1 3 (parR1 2 qCZ) := by rw [← h18_4, ← mul_assoc]
      _ = parL1 3 (parR1 2 qCZ) := by rw [hUL, one_mul]
  have hU_CH01 : U_inv * parR1 3 (parR1 2 qCH) * U = parR1 3 (parR1 2 qCH) := by
    have hc : parR1 3 (parR1 2 qCH) * U = U * parR1 3 (parR1 2 qCH) := parQ4_disjoint_22 qCH qPP
    rw [mul_assoc, hc, ← mul_assoc, hUL, one_mul]
  -- Step A: K = U_inv * (CZ_W02 ⊗ I) * U commutes with (I⊗CZ)*(CH⊗I)*(I⊗CZ) ⊗ I
  let K : QCS7 4 := U_inv * parR1 3 qCZW02 * U
  let wA : QCS7 4 := parR1 3 (parL1 2 qCZ * parR1 2 qCH * parL1 2 qCZ)
  have hStepA : K * wA = wA * K := by
    have h17_4 : parR1 3 qCZW02 * parR1 3 (parL1 2 qCH * parR1 2 qCH * parL1 2 qCH) =
        parR1 3 (parL1 2 qCH * parR1 2 qCH * parL1 2 qCH) * parR1 3 qCZW02 := by
      rw [← map_mul, ← map_mul]; exact congrArg (parR1 3) (by simpa only [mul_assoc] using qEq17.symm)
    have hwA : U_inv * parR1 3 (parL1 2 qCH * parR1 2 qCH * parL1 2 qCH) * U = wA := by
      dsimp [wA]; simp only [map_mul]
      rw [conj_inv_mul3 hUR, hU_CH12, hU_CH01]
    calc K * wA
        = (U_inv * parR1 3 qCZW02 * U) * (U_inv * parR1 3 (parL1 2 qCH * parR1 2 qCH * parL1 2 qCH) * U) := by
          rw [hwA]
      _ = U_inv * (parR1 3 qCZW02 * parR1 3 (parL1 2 qCH * parR1 2 qCH * parL1 2 qCH)) * U :=
          (conj_inv_mul hUR _ _).symm
      _ = U_inv * (parR1 3 (parL1 2 qCH * parR1 2 qCH * parL1 2 qCH) * parR1 3 qCZW02) * U := by rw [h17_4]
      _ = (U_inv * parR1 3 (parL1 2 qCH * parR1 2 qCH * parL1 2 qCH) * U) * (U_inv * parR1 3 qCZW02 * U) :=
          conj_inv_mul hUR _ _
      _ = wA * K := by rw [hwA]
  -- Step B: conjugate Step A by SW12 -> [Kp, (I⊗CZ)*CH_02*(I⊗CZ) ⊗ I] = 0
  have hSW_K : SW12 * K * SW12 = Kp := by
    have hczw : SW12 * parR1 3 qCZW02 * SW12 = parR1 3 (parR1 2 qCZW) := by
      rw [qCZW02_def, map_mul, map_mul]
      calc SW12 * (SW12 * parR1 3 (parR1 2 qCZW) * SW12) * SW12
          = (SW12 * SW12) * parR1 3 (parR1 2 qCZW) * (SW12 * SW12) := by simp only [mul_assoc]
        _ = parR1 3 (parR1 2 qCZW) := by rw [hSW2, one_mul, mul_one]
    dsimp [K, Kp, PP13, PP13_inv]
    rw [conj_inv_mul3 hSW2, hczw]
  let wB : QCS7 4 := parR1 3 (parL1 2 qCZ * qCH02 * parL1 2 qCZ)
  have hSW_wA : SW12 * wA * SW12 = wB := by
    have h1 : SW12 * parR1 3 (parL1 2 qCZ) * SW12 = parR1 3 (parL1 2 qCZ) := by
      dsimp [SW12]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, qEq9, mul_assoc, qSwap_sq, mul_one]
    have h2 : SW12 * parR1 3 (parR1 2 qCH) * SW12 = parR1 3 qCH02 := by
      dsimp [SW12]; rw [qCH02_def, map_mul, map_mul]
    dsimp [wA, wB]; simp only [map_mul]
    rw [conj_inv_mul3 hSW2, h1, h2]
  have hStepB : Kp * wB = wB * Kp := by
    rw [← hSW_K, ← hSW_wA]
    calc (SW12 * K * SW12) * (SW12 * wA * SW12)
        = SW12 * (K * wA) * SW12 := (conj_inv_mul hSW2 _ _).symm
      _ = SW12 * (wA * K) * SW12 := by rw [hStepA]
      _ = (SW12 * wA * SW12) * (SW12 * K * SW12) := conj_inv_mul hSW2 _ _
  -- Step C: [Kp, parR1 3 qCH02] = 0
  have hCZW_CH02 : parR1 2 qCZW * qCH02 = qCH02 * parR1 2 qCZW := by
    have hCZ_CH02 : parR1 2 qCZ * qCH02 = qCH02 * parR1 2 qCZ := by
      have hsw1 : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
      have hcz_sw : parR1 2 qSwap * parR1 2 qCZ * parR1 2 qSwap = parR1 2 qCZ := by
        rw [← map_mul, ← map_mul, qEq9, mul_assoc, qSwap_sq, mul_one]
      calc parR1 2 qCZ * qCH02
          = (parR1 2 qSwap * parR1 2 qCZ * parR1 2 qSwap) *
            (parR1 2 qSwap * parL1 2 qCH * parR1 2 qSwap) := by rw [hcz_sw, qSwap01_conj_id1_CH]
        _ = parR1 2 qSwap * (parR1 2 qCZ * parL1 2 qCH) * parR1 2 qSwap := (conj_inv_mul hsw1 _ _).symm
        _ = parR1 2 qSwap * (parL1 2 qCH * parR1 2 qCZ) * parR1 2 qSwap := by rw [qEq13]
        _ = (parR1 2 qSwap * parL1 2 qCH * parR1 2 qSwap) *
            (parR1 2 qSwap * parR1 2 qCZ * parR1 2 qSwap) := conj_inv_mul hsw1 _ _
        _ = qCH02 * parR1 2 qCZ := by rw [hcz_sw, qSwap01_conj_id1_CH]
    have hZ1_CH02 : parR1 2 (parQ1 1 qZ) * qCH02 = qCH02 * parR1 2 (parQ1 1 qZ) := by
      have hsw2 : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
      have hZ_sw : parL1 2 qSwap * parR1 2 (parQ1 1 qZ) * parL1 2 qSwap = parL1 2 (parQ1 1 qZ) := by
        rw [parR1_parQ1_bot qZ, ← map_mul, ← map_mul, qSwap_conj_top]
      have hZ_sw' : parL1 2 qSwap * parL1 2 (parQ1 1 qZ) * parL1 2 qSwap = parR1 2 (parQ1 1 qZ) := by
        rw [← hZ_sw]
        calc parL1 2 qSwap * (parL1 2 qSwap * parR1 2 (parQ1 1 qZ) * parL1 2 qSwap) * parL1 2 qSwap
            = (parL1 2 qSwap * parL1 2 qSwap) * parR1 2 (parQ1 1 qZ) * (parL1 2 qSwap * parL1 2 qSwap) := by
              simp only [mul_assoc]
          _ = parR1 2 (parQ1 1 qZ) := by rw [hsw2, one_mul, mul_one]
      have hdisj : parL1 2 (parQ1 1 qZ) * parR1 2 qCH = parR1 2 qCH * parL1 2 (parQ1 1 qZ) :=
        (parQ1_comm_R2_L2 qCH qZ).symm
      calc parR1 2 (parQ1 1 qZ) * qCH02
          = (parL1 2 qSwap * parL1 2 (parQ1 1 qZ) * parL1 2 qSwap) *
            (parL1 2 qSwap * parR1 2 qCH * parL1 2 qSwap) := by rw [hZ_sw', qCH02_def]
        _ = parL1 2 qSwap * (parL1 2 (parQ1 1 qZ) * parR1 2 qCH) * parL1 2 qSwap := (conj_inv_mul hsw2 _ _).symm
        _ = parL1 2 qSwap * (parR1 2 qCH * parL1 2 (parQ1 1 qZ)) * parL1 2 qSwap := by rw [hdisj]
        _ = (parL1 2 qSwap * parR1 2 qCH * parL1 2 qSwap) *
            (parL1 2 qSwap * parL1 2 (parQ1 1 qZ) * parL1 2 qSwap) := conj_inv_mul hsw2 _ _
        _ = qCH02 * parR1 2 (parQ1 1 qZ) := by rw [← qCH02_def, hZ_sw']
    have hczw_eq : qCZW = parQ1 1 qZ * qCZ := by
      calc qCZW = (qCZW * qCZ) * qCZ := by rw [mul_assoc, qCZ_sq, mul_one]
        _ = parQ1 1 qZ * qCZ := by rw [qEq6]
    rw [hczw_eq, map_mul, mul_assoc, hCZ_CH02, ← mul_assoc, hZ1_CH02, mul_assoc]
  have hPP13_CH02 : PP13_inv * parR1 3 qCH02 * PP13 = parR1 3 qCH02 := by
    have hsw_ch : SW12 * parR1 3 qCH02 * SW12 = parR1 3 (parR1 2 qCH) := by
      rw [qCH02_def, map_mul, map_mul]
      calc SW12 * (SW12 * parR1 3 (parR1 2 qCH) * SW12) * SW12
          = (SW12 * SW12) * parR1 3 (parR1 2 qCH) * (SW12 * SW12) := by simp only [mul_assoc]
        _ = parR1 3 (parR1 2 qCH) := by rw [hSW2, one_mul, mul_one]
    calc PP13_inv * parR1 3 qCH02 * PP13
        = SW12 * (U_inv * (SW12 * parR1 3 qCH02 * SW12) * U) * SW12 := by
          dsimp [PP13, PP13_inv]; simp only [mul_assoc]
      _ = SW12 * (U_inv * parR1 3 (parR1 2 qCH) * U) * SW12 := by rw [hsw_ch]
      _ = SW12 * parR1 3 (parR1 2 qCH) * SW12 := by rw [hU_CH01]
      _ = parR1 3 qCH02 := by
          rw [← hsw_ch]
          calc SW12 * (SW12 * parR1 3 qCH02 * SW12) * SW12
              = (SW12 * SW12) * parR1 3 qCH02 * (SW12 * SW12) := by simp only [mul_assoc]
            _ = parR1 3 qCH02 := by rw [hSW2, one_mul, mul_one]
  have hStepC : Kp * parR1 3 qCH02 = parR1 3 qCH02 * Kp := by
    have h4 : parR1 3 (parR1 2 qCZW) * parR1 3 qCH02 = parR1 3 qCH02 * parR1 3 (parR1 2 qCZW) := by
      rw [← map_mul, ← map_mul, hCZW_CH02]
    calc Kp * parR1 3 qCH02
        = (PP13_inv * parR1 3 (parR1 2 qCZW) * PP13) * (PP13_inv * parR1 3 qCH02 * PP13) := by
          rw [hPP13_CH02]
      _ = PP13_inv * (parR1 3 (parR1 2 qCZW) * parR1 3 qCH02) * PP13 := (conj_inv_mul hPPR _ _).symm
      _ = PP13_inv * (parR1 3 qCH02 * parR1 3 (parR1 2 qCZW)) * PP13 := by rw [h4]
      _ = (PP13_inv * parR1 3 qCH02 * PP13) * (PP13_inv * parR1 3 (parR1 2 qCZW) * PP13) :=
          conj_inv_mul hPPR _ _
      _ = parR1 3 qCH02 * Kp := by rw [hPP13_CH02]
  -- Step D': multiply Step B and Step C -> [Kp, parR1 3 qR14] = 0!
  have hR14_eq : parR1 3 qR14 = wB * parR1 3 qCH02 := by dsimp [wB, qR14]; rw [map_mul]
  rw [hR14_eq, ← mul_assoc, hStepB, mul_assoc, hStepC, ← mul_assoc]

/-- **`(14)`-Free Derivation of Eq `(10)` (`CZ_top_white ∘ CH = CH ∘ CZ_top_white`)**! -/
lemma qEq10 : qCZW * qCH = qCH * qCZW := by
  let U : QCS7 4 := parL1 3 (parL1 2 qPP)
  let U_inv : QCS7 4 := parL1 3 (parL1 2 qPP_inv)
  let SW12 : QCS7 4 := parR1 3 (parL1 2 qSwap)
  let PP13 : QCS7 4 := SW12 * U * SW12
  let PP13_inv : QCS7 4 := SW12 * U_inv * SW12
  let Kp : QCS7 4 := PP13_inv * parR1 3 (parR1 2 qCZW) * PP13
  have hUL : U_inv * U = 1 := by rw [← map_mul, ← map_mul, qPP_hasInv.1, map_one, map_one]
  have hUR : U * U_inv = 1 := by rw [← map_mul, ← map_mul, qPP_hasInv.2, map_one, map_one]
  have hSW2 : SW12 * SW12 = 1 := by rw [← map_mul, ← map_mul, qSwap_sq, map_one, map_one]
  have hPPL : PP13_inv * PP13 = 1 := by
    dsimp [PP13, PP13_inv]; rw [← conj_inv_mul hSW2, hUL, mul_one, hSW2]
  have hPPR : PP13 * PP13_inv = 1 := by
    dsimp [PP13, PP13_inv]; rw [← conj_inv_mul hSW2, hUR, mul_one, hSW2]
  have hD := qKp_comm_R14
  -- Step E: [Kp, parR1 3 (parR1 2 qCZ)] = 0 using qR14_sq
  have hStepE : Kp * parR1 3 (parR1 2 qCZ) = parR1 3 (parR1 2 qCZ) * Kp := by
    rw [← qR14_sq, map_mul, ← mul_assoc, hD, mul_assoc, hD, ← mul_assoc]
  -- Step F: conjugate by PP13 * (-) * PP13_inv
  have hPP13_Kp : PP13 * Kp * PP13_inv = parR1 3 (parR1 2 qCZW) := by
    dsimp [Kp]
    calc PP13 * (PP13_inv * parR1 3 (parR1 2 qCZW) * PP13) * PP13_inv
        = (PP13 * PP13_inv) * parR1 3 (parR1 2 qCZW) * (PP13 * PP13_inv) := by simp only [mul_assoc]
      _ = parR1 3 (parR1 2 qCZW) := by rw [hPPR, one_mul, mul_one]
  have hPP13_CZ : PP13 * parR1 3 (parR1 2 qCZ) * PP13_inv = parR1 3 (parR1 2 qCH) := by
    have hU_CZ12 : U * parR1 3 (parL1 2 qCZ) * U_inv = parR1 3 (parL1 2 qCH) := by
      have h18_4 : U * parL1 3 (parR1 2 qCZ) = parL1 3 (parR1 2 qCH) * U := by
        dsimp [U]; rw [← map_mul, ← map_mul, qEq18]
      rw [parR1_parL1_eq qCZ, parR1_parL1_eq qCH, h18_4, mul_assoc, hUR, mul_one]
    have hU_CZ02 : U * parR1 3 qCZ02 * U_inv = parR1 3 qCH02 := by
      have hsw_U : parR1 3 (parR1 2 qSwap) * U = U * parR1 3 (parR1 2 qSwap) :=
        parQ4_disjoint_22 qSwap qPP
      have hsw_Ui : U * parR1 3 (parR1 2 qSwap) * U_inv = parR1 3 (parR1 2 qSwap) := by
        rw [← hsw_U, mul_assoc, hUR, mul_one]
      rw [← qSwap01_conj_id1_CZ, ← qSwap01_conj_id1_CH]; simp only [map_mul]
      rw [conj_inv_mul3 hUL, hsw_Ui, hU_CZ12]
    have hsw_CZ : SW12 * parR1 3 (parR1 2 qCZ) * SW12 = parR1 3 qCZ02 := by
      dsimp [SW12]; rw [qCZ02_def, map_mul, map_mul]
    have hsw_CH02 : SW12 * parR1 3 qCH02 * SW12 = parR1 3 (parR1 2 qCH) := by
      rw [qCH02_def, map_mul, map_mul]
      calc SW12 * (SW12 * parR1 3 (parR1 2 qCH) * SW12) * SW12
          = (SW12 * SW12) * parR1 3 (parR1 2 qCH) * (SW12 * SW12) := by simp only [mul_assoc]
        _ = parR1 3 (parR1 2 qCH) := by rw [hSW2, one_mul, mul_one]
    calc PP13 * parR1 3 (parR1 2 qCZ) * PP13_inv
        = SW12 * (U * (SW12 * parR1 3 (parR1 2 qCZ) * SW12) * U_inv) * SW12 := by
          dsimp [PP13, PP13_inv]; simp only [mul_assoc]
      _ = SW12 * (U * parR1 3 qCZ02 * U_inv) * SW12 := by rw [hsw_CZ]
      _ = SW12 * parR1 3 qCH02 * SW12 := by rw [hU_CZ02]
      _ = parR1 3 (parR1 2 qCH) := hsw_CH02
  have h4 : parR1 3 (parR1 2 (qCZW * qCH)) = parR1 3 (parR1 2 (qCH * qCZW)) := by
    simp only [map_mul]
    calc parR1 3 (parR1 2 qCZW) * parR1 3 (parR1 2 qCH)
        = (PP13 * Kp * PP13_inv) * (PP13 * parR1 3 (parR1 2 qCZ) * PP13_inv) := by
          rw [hPP13_Kp, hPP13_CZ]
      _ = PP13 * (Kp * parR1 3 (parR1 2 qCZ)) * PP13_inv := (conj_inv_mul hPPL _ _).symm
      _ = PP13 * (parR1 3 (parR1 2 qCZ) * Kp) * PP13_inv := by rw [hStepE]
      _ = (PP13 * parR1 3 (parR1 2 qCZ) * PP13_inv) * (PP13 * Kp * PP13_inv) := conj_inv_mul hPPL _ _
      _ = parR1 3 (parR1 2 qCH) * parR1 3 (parR1 2 qCZW) := by rw [hPP13_Kp, hPP13_CZ]
  exact parR1_inj (parR1_inj h4)

theorem s7_derives_eq10 :
    QCEqvS7 2 (chain 2 [.CH, CZ_top_white]) (chain 2 [CZ_top_white, .CH]) :=
  (mkS7_eq_iff (.seq hasType_CZ_top_white .CH) (.seq .CH hasType_CZ_top_white)).mp qEq10

/-- Step 12: **Derivation of Eq `(11)`** from `(1),(2),(4),(5),(6),(7),(9),(10),(18)+(Canc)`! -/
lemma qEq11 :
    parQ1 qH 1 * qCH * parQ1 qZ 1 * parQ1 qH 1 * qCH =
    qCH * parQ1 qH 1 * qCH * parQ1 qZ 1 * parQ1 qH 1 := by
  -- 1. Elementary 2-qubit commutations from (1),(2),(4),(5),(6),(7),(9),(10)
  have hH0_sq : parQ1 qH 1 * parQ1 qH 1 = 1 := by rw [← parQ1_mul, qH_sq, one_mul, parQ1_one_one]
  have hH1_sq : parQ1 1 qH * parQ1 1 qH = 1 := by rw [← parQ1_mul, one_mul, qH_sq, parQ1_one_one]
  have hX0_sq : parQ1 qX 1 * parQ1 qX 1 = 1 := by rw [← parQ1_mul, qX_sq, one_mul, parQ1_one_one]
  have hZ0_sq : parQ1 qZ 1 * parQ1 qZ 1 = 1 := by rw [← parQ1_mul, qZ_sq, one_mul, parQ1_one_one]
  have hZ1_sq : parQ1 1 qZ * parQ1 1 qZ = 1 := by rw [← parQ1_mul, one_mul, qZ_sq, parQ1_one_one]
  have hCZ_Z1 : qCZ * parQ1 1 qZ = parQ1 1 qZ * qCZ := by
    have h6 : parQ1 qX 1 * qCZ * parQ1 qX 1 * qCZ = parQ1 1 qZ := by rw [← qCZW_def]; exact qEq6
    have hBXB : qCZ * parQ1 qX 1 * qCZ = parQ1 qX 1 * parQ1 1 qZ := by
      calc qCZ * parQ1 qX 1 * qCZ = (parQ1 qX 1 * parQ1 qX 1) * (qCZ * parQ1 qX 1 * qCZ) := by rw [hX0_sq, one_mul]
        _ = parQ1 qX 1 * (parQ1 qX 1 * qCZ * parQ1 qX 1 * qCZ) := by simp only [mul_assoc]
        _ = parQ1 qX 1 * parQ1 1 qZ := by rw [h6]
    calc qCZ * parQ1 1 qZ = qCZ * (parQ1 qX 1 * qCZ * parQ1 qX 1 * qCZ) := by rw [← h6]
      _ = (qCZ * parQ1 qX 1 * qCZ) * parQ1 qX 1 * qCZ := by simp only [mul_assoc]
      _ = parQ1 qX 1 * parQ1 1 qZ * parQ1 qX 1 * qCZ := by rw [hBXB]
      _ = parQ1 1 qZ * (parQ1 qX 1 * parQ1 qX 1) * qCZ := by rw [parQ1_disjoint]; simp only [mul_assoc]
      _ = parQ1 1 qZ * qCZ := by rw [hX0_sq, mul_one]
  have hCZ_Z0 : qCZ * parQ1 qZ 1 = parQ1 qZ 1 * qCZ := by
    have hS : qSwap * qCZ * qSwap = qCZ := by rw [qEq9, mul_assoc, qSwap_sq, mul_one]
    calc qCZ * parQ1 qZ 1
        = (qSwap * qCZ * qSwap) * (qSwap * parQ1 1 qZ * qSwap) := by rw [hS, qSwap_conj_bot]
      _ = qSwap * (qCZ * parQ1 1 qZ) * qSwap := by simp only [mul_assoc]; rw [← mul_assoc qSwap qSwap, qSwap_sq, one_mul]
      _ = qSwap * (parQ1 1 qZ * qCZ) * qSwap := by rw [hCZ_Z1]
      _ = (qSwap * parQ1 1 qZ * qSwap) * (qSwap * qCZ * qSwap) := by
          simp only [mul_assoc]; rw [← mul_assoc qSwap qSwap, qSwap_sq, one_mul]
      _ = parQ1 qZ 1 * qCZ := by rw [hS, qSwap_conj_bot]
  have hCZ_CHW : qCZ * qCHW = qCHW * qCZ := by
    -- Conjugate qEq10 (qCZW * qCH = qCH * qCZW) by X ⊗ I!
    have h1 : parQ1 qX 1 * qCZW * parQ1 qX 1 = qCZ := by
      rw [qCZW_def]; simp only [mul_assoc, hX0_sq, mul_one]; rw [← mul_assoc, hX0_sq, one_mul]
    calc qCZ * qCHW = (parQ1 qX 1 * qCZW * parQ1 qX 1) * (parQ1 qX 1 * qCH * parQ1 qX 1) := by
          rw [h1, ← qCHW_def]
      _ = parQ1 qX 1 * (qCZW * qCH) * parQ1 qX 1 := by
          simp only [mul_assoc]; rw [← mul_assoc (parQ1 qX 1) (parQ1 qX 1), hX0_sq, one_mul]
      _ = parQ1 qX 1 * (qCH * qCZW) * parQ1 qX 1 := by rw [qEq10]
      _ = (parQ1 qX 1 * qCH * parQ1 qX 1) * (parQ1 qX 1 * qCZW * parQ1 qX 1) := by
          simp only [mul_assoc]; rw [← mul_assoc (parQ1 qX 1) (parQ1 qX 1), hX0_sq, one_mul]
      _ = qCHW * qCZ := by rw [h1, ← qCHW_def]
  -- 2. CNOT = CH * CZ * CH
  let CNOT : QCS7 2 := parQ1 1 qH * qCZ * parQ1 1 qH
  let CNOT_up : QCS7 2 := parQ1 qH 1 * qCZ * parQ1 qH 1
  have hCNOT_eq : CNOT = qCH * qCZ * qCH := by
    have h7' : qCHW = parQ1 1 qH * qCH := by
      calc qCHW = (qCHW * qCH) * qCH := by rw [mul_assoc, qCH_sq, mul_one]
        _ = parQ1 1 qH * qCH := by rw [qEq7]
    calc CNOT = parQ1 1 qH * qCZ * (qCHW * qCH) := by rw [qEq7]
      _ = parQ1 1 qH * (qCHW * qCZ) * qCH := by rw [← hCZ_CHW]; simp only [mul_assoc]
      _ = (parQ1 1 qH * parQ1 1 qH) * qCH * qCZ * qCH := by rw [h7']; simp only [mul_assoc]
      _ = qCH * qCZ * qCH := by rw [hH1_sq, one_mul]
  have hCZW_CNOT : qCZW * CNOT = CNOT * qCZW := by
    have hczw_cz : qCZW * qCZ = qCZ * qCZW := by
      have hc : qCZW = parQ1 1 qZ * qCZ := by rw [← qEq6, mul_assoc, qCZ_sq, mul_one]
      rw [hc, mul_assoc, qCZ_sq, mul_one, ← mul_assoc, hCZ_Z1, mul_assoc, qCZ_sq, mul_one]
    rw [hCNOT_eq]
    calc qCZW * (qCH * qCZ * qCH) = (qCZW * qCH) * qCZ * qCH := by simp only [mul_assoc]
      _ = qCH * (qCZW * qCZ) * qCH := by rw [qEq10]; simp only [mul_assoc]
      _ = qCH * qCZ * (qCZW * qCH) := by rw [hczw_cz]; simp only [mul_assoc]
      _ = (qCH * qCZ * qCH) * qCZW := by rw [qEq10]; simp only [mul_assoc]
  have hCNOT_up_swap : qSwap * CNOT * qSwap = CNOT_up := by
    have hS : qSwap * qCZ * qSwap = qCZ := by rw [qEq9, mul_assoc, qSwap_sq, mul_one]
    dsimp [CNOT, CNOT_up]
    rw [conj_inv_mul3 qSwap_sq, qSwap_conj_bot, hS]
  -- 3. CNOT_up * (Z ⊗ I) * CNOT_up = Z ⊗ Z and CNOT_up * CZ * CNOT_up = (I ⊗ Z) * CZ
  have hCNOT_up_sq : CNOT_up * CNOT_up = 1 := by
    dsimp [CNOT_up]; simp only [mul_assoc]
    rw [← mul_assoc (parQ1 qH 1) (parQ1 qH 1), hH0_sq, one_mul, ← mul_assoc qCZ qCZ, qCZ_sq, one_mul, hH0_sq]
  have hCNOT_up_Z0 : CNOT_up * parQ1 qZ 1 * CNOT_up = parQ1 qZ qZ := by
    have hCZ_X0 : qCZ * parQ1 qX 1 * qCZ = parQ1 qX qZ := by
      have h6 : parQ1 qX 1 * qCZ * parQ1 qX 1 * qCZ = parQ1 1 qZ := by rw [← qCZW_def]; exact qEq6
      calc qCZ * parQ1 qX 1 * qCZ
          = (parQ1 qX 1 * parQ1 qX 1) * (qCZ * parQ1 qX 1 * qCZ) := by rw [hX0_sq, one_mul]
        _ = parQ1 qX 1 * (parQ1 qX 1 * qCZ * parQ1 qX 1 * qCZ) := by simp only [mul_assoc]
        _ = parQ1 qX 1 * parQ1 1 qZ := by rw [h6]
        _ = parQ1 qX qZ := (parQ1_eq_disjoint qX qZ).symm
    have hHZH : parQ1 qH 1 * parQ1 qZ 1 * parQ1 qH 1 = parQ1 qX 1 := by
      rw [← parQ1_mul, ← parQ1_mul, one_mul, one_mul, qX_def]
    have hHXH : parQ1 qH 1 * parQ1 qX qZ * parQ1 qH 1 = parQ1 qZ qZ := by
      rw [← parQ1_mul, ← parQ1_mul, one_mul, mul_one, qX_def]
      have h1 : qH * (qH * qZ * qH) * qH = qZ := by
        calc qH * (qH * qZ * qH) * qH = (qH * qH) * qZ * (qH * qH) := by simp only [mul_assoc]
          _ = qZ := by rw [qH_sq, one_mul, mul_one]
      rw [h1]
    calc CNOT_up * parQ1 qZ 1 * CNOT_up
        = parQ1 qH 1 * (qCZ * (parQ1 qH 1 * parQ1 qZ 1 * parQ1 qH 1) * qCZ) * parQ1 qH 1 := by
          dsimp [CNOT_up]; simp only [mul_assoc]
      _ = parQ1 qH 1 * (qCZ * parQ1 qX 1 * qCZ) * parQ1 qH 1 := by rw [hHZH]
      _ = parQ1 qH 1 * parQ1 qX qZ * parQ1 qH 1 := by rw [hCZ_X0]
      _ = parQ1 qZ qZ := hHXH
  have hCNOT_up_CZ : CNOT_up * qCZ * CNOT_up = parQ1 1 qZ * qCZ := by
    -- Conjugate [qCZW, CNOT] = 0 by swap -> [CZ_bot_white, CNOT_up] = 0 where CZ_bot_white = (Z⊗I)*CZ!
    have hS : qSwap * qCZ * qSwap = qCZ := by rw [qEq9, mul_assoc, qSwap_sq, mul_one]
    have hCZBW_eq : qSwap * qCZW * qSwap = parQ1 qZ 1 * qCZ := by
      have hc : qCZW = parQ1 1 qZ * qCZ := by rw [← qEq6, mul_assoc, qCZ_sq, mul_one]
      calc qSwap * qCZW * qSwap
          = (qSwap * parQ1 1 qZ * qSwap) * (qSwap * qCZ * qSwap) := by
            rw [hc]; simp only [mul_assoc]; rw [← mul_assoc qSwap qSwap, qSwap_sq, one_mul]
        _ = parQ1 qZ 1 * qCZ := by rw [qSwap_conj_bot, hS]
    have hcomm_bw : (parQ1 qZ 1 * qCZ) * CNOT_up = CNOT_up * (parQ1 qZ 1 * qCZ) := by
      rw [← hCZBW_eq, ← hCNOT_up_swap]
      calc (qSwap * qCZW * qSwap) * (qSwap * CNOT * qSwap)
          = qSwap * (qCZW * CNOT) * qSwap := by simp only [mul_assoc]; rw [← mul_assoc qSwap qSwap, qSwap_sq, one_mul]
        _ = qSwap * (CNOT * qCZW) * qSwap := by rw [hCZW_CNOT]
        _ = (qSwap * CNOT * qSwap) * (qSwap * qCZW * qSwap) := by
            simp only [mul_assoc]; rw [← mul_assoc qSwap qSwap, qSwap_sq, one_mul]
    calc CNOT_up * qCZ * CNOT_up
        = CNOT_up * ((parQ1 qZ 1 * parQ1 qZ 1) * qCZ) * CNOT_up := by rw [hZ0_sq, one_mul]
      _ = (CNOT_up * parQ1 qZ 1 * CNOT_up) * (CNOT_up * (parQ1 qZ 1 * qCZ) * CNOT_up) := by
          simp only [mul_assoc]; rw [← mul_assoc CNOT_up CNOT_up, hCNOT_up_sq, one_mul]
      _ = parQ1 qZ qZ * (parQ1 qZ 1 * qCZ) := by
          rw [hCNOT_up_Z0, ← hcomm_bw, mul_assoc, hCNOT_up_sq, mul_one]
      _ = (parQ1 1 qZ * parQ1 qZ 1) * parQ1 qZ 1 * qCZ := by
          rw [parQ1_eq_disjoint, parQ1_disjoint]; simp only [mul_assoc]
      _ = parQ1 1 qZ * qCZ := by rw [mul_assoc (parQ1 1 qZ), hZ0_sq, mul_one]
  -- 4. CZ version of Eq (11)
  have h11_CZ :
      parQ1 qH 1 * qCZ * parQ1 qZ 1 * parQ1 qH 1 * qCZ =
      qCZ * parQ1 qH 1 * qCZ * parQ1 qZ 1 * parQ1 qH 1 := by
    have hZ1_CNOT : parQ1 1 qZ * CNOT_up = CNOT_up * parQ1 1 qZ := by
      dsimp [CNOT_up]
      have hHZ : parQ1 1 qZ * parQ1 qH 1 = parQ1 qH 1 * parQ1 1 qZ := (parQ1_disjoint qH qZ).symm
      calc parQ1 1 qZ * (parQ1 qH 1 * qCZ * parQ1 qH 1)
          = parQ1 qH 1 * (parQ1 1 qZ * qCZ) * parQ1 qH 1 := by rw [← mul_assoc, ← mul_assoc, hHZ]; simp only [mul_assoc]
        _ = parQ1 qH 1 * qCZ * (parQ1 1 qZ * parQ1 qH 1) := by rw [← hCZ_Z1]; simp only [mul_assoc]
        _ = (parQ1 qH 1 * qCZ * parQ1 qH 1) * parQ1 1 qZ := by rw [hHZ]; simp only [mul_assoc]
    have hmid : CNOT_up * qCZ * parQ1 qZ 1 = parQ1 qZ 1 * qCZ * CNOT_up := by
      calc CNOT_up * qCZ * parQ1 qZ 1
          = (CNOT_up * parQ1 qZ 1 * CNOT_up) * (CNOT_up * qCZ) := by
            rw [mul_assoc CNOT_up, hCZ_Z0]; simp only [mul_assoc]
            rw [← mul_assoc CNOT_up CNOT_up, hCNOT_up_sq, one_mul]
        _ = parQ1 qZ 1 * (parQ1 1 qZ * CNOT_up) * qCZ := by
            rw [hCNOT_up_Z0, parQ1_eq_disjoint]; simp only [mul_assoc]
        _ = parQ1 qZ 1 * CNOT_up * (parQ1 1 qZ * qCZ) := by rw [hZ1_CNOT]; simp only [mul_assoc]
        _ = parQ1 qZ 1 * CNOT_up * (CNOT_up * qCZ * CNOT_up) := by rw [← hCNOT_up_CZ]
        _ = parQ1 qZ 1 * (CNOT_up * CNOT_up) * qCZ * CNOT_up := by simp only [mul_assoc]
        _ = parQ1 qZ 1 * qCZ * CNOT_up := by rw [hCNOT_up_sq, mul_one]
    have hconj := congrArg (fun t => parQ1 qH 1 * t * parQ1 qH 1) hmid
    dsimp only [CNOT_up] at hconj
    have hL : parQ1 qH 1 * (parQ1 qH 1 * qCZ * parQ1 qH 1 * qCZ * parQ1 qZ 1) * parQ1 qH 1 =
        qCZ * parQ1 qH 1 * qCZ * parQ1 qZ 1 * parQ1 qH 1 := by
      simp only [mul_assoc]; rw [← mul_assoc (parQ1 qH 1) (parQ1 qH 1), hH0_sq, one_mul]
    have hR : parQ1 qH 1 * (parQ1 qZ 1 * qCZ * (parQ1 qH 1 * qCZ * parQ1 qH 1)) * parQ1 qH 1 =
        parQ1 qH 1 * qCZ * parQ1 qZ 1 * parQ1 qH 1 * qCZ := by
      simp only [mul_assoc, hH0_sq, mul_one]; rw [← mul_assoc (parQ1 qZ 1) qCZ, ← hCZ_Z0]; simp only [mul_assoc]
    rw [hL, hR] at hconj
    exact hconj.symm
  -- 5. Conjugate (h11_CZ ⊗ I) by (I ⊗ PP) using Eq (18) and cancel wire 2!
  have hPP_CZ : parL1 2 qPP * parR1 2 qCZ * parL1 2 qPP_inv = parR1 2 qCH := by
    rw [qEq18, mul_assoc, ← map_mul, qPP_hasInv.2, map_one, mul_one]
  have hPP_H0 : parL1 2 qPP * parR1 2 (parQ1 qH 1) * parL1 2 qPP_inv = parR1 2 (parQ1 qH 1) := by
    rw [← parQ1_comm_R1_L1 qH qPP, mul_assoc, ← map_mul, qPP_hasInv.2, map_one, mul_one]
  have hPP_Z0 : parL1 2 qPP * parR1 2 (parQ1 qZ 1) * parL1 2 qPP_inv = parR1 2 (parQ1 qZ 1) := by
    rw [← parQ1_comm_R1_L1 qZ qPP, mul_assoc, ← map_mul, qPP_hasInv.2, map_one, mul_one]
  have hPPL : parL1 2 qPP_inv * parL1 2 qPP = 1 := by rw [← map_mul, qPP_hasInv.1, map_one]
  have h3 : parR1 2 (parQ1 qH 1 * qCH * parQ1 qZ 1 * parQ1 qH 1 * qCH) =
            parR1 2 (qCH * parQ1 qH 1 * qCH * parQ1 qZ 1 * parQ1 qH 1) := by
    have hconj := congrArg (fun t => parL1 2 qPP * parR1 2 t * parL1 2 qPP_inv) h11_CZ
    have hsplit : ∀ a b : QCS7 3,
        parL1 2 qPP * (a * b) * parL1 2 qPP_inv =
        (parL1 2 qPP * a * parL1 2 qPP_inv) * (parL1 2 qPP * b * parL1 2 qPP_inv) :=
      conj_inv_mul hPPL
    simp only [map_mul, hsplit, hPP_CZ, hPP_H0, hPP_Z0] at hconj
    simpa only [map_mul, mul_assoc] using hconj
  exact parR1_inj h3

theorem s7_derives_eq11 :
    QCEqvS7 2
      (chain 2 [.CH, .par .H .id1, .par .Z .id1, .CH, .par .H .id1])
      (chain 2 [.par .H .id1, .par .Z .id1, .CH, .par .H .id1, .CH]) := by
  have h := qEq11
  rw [← mkS7_id1, qH, qZ, qCH, parQ1_mk, parQ1_mk] at h
  have h1 : HasType (chain 2 [.CH, .par .H .id1, .par .Z .id1, .CH, .par .H .id1]) 2 :=
    QCEqv.eq11.hasType_both.1
  have h2 : HasType (chain 2 [.par .H .id1, .par .Z .id1, .CH, .par .H .id1, .CH]) 2 :=
    QCEqv.eq11.hasType_both.2
  exact (mkS7_eq_iff h1 h2).mp (by simpa only [chain, List.foldl, mkS7_seq, mul_assoc] using h)

/-! ### Section 4: Arity `≤ 2` Lifting, `PP² = I₂`, Eq `(14)`, Eq `(16)`, and Arity `≤ 4` Lifting -/

/-- Every `QCEqv` derivation of arity `≤ 2` uses ONLY PROP + `(1)–(11)`, hence lifts into `QCEqvS7`! -/
theorem s7_of_qcEqv_le2 {n : ℕ} {c1 c2 : Circ} (hn : n ≤ 2) (h : QCEqv n c1 c2) :
    QCEqvS7 n c1 c2 := by
  induction h with
  | prop hp => exact .prop hp
  | symm _ ih => exact .symm (ih hn)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hn) (ih2 hn)
  | seq_cong _ _ ih1 ih2 => exact .seq_cong (ih1 hn) (ih2 hn)
  | par_cong _ _ ih1 ih2 => exact .par_cong (ih1 (by omega)) (ih2 (by omega))
  | eq1 => exact .eq1
  | eq2 => exact s7_derives_eq2
  | eq3 => exact s7_derives_eq3
  | eq4 => exact s7_derives_eq4
  | eq5 => exact s7_derives_eq5
  | eq6 => exact .eq6
  | eq7 => exact .eq7
  | eq8 => exact .eq8
  | eq9 => exact s7_derives_eq9
  | eq10 => exact s7_derives_eq10
  | eq11 => exact s7_derives_eq11
  | eq12 | eq13 | eq14 | eq15 | eq16 | eq17 | eq18 => omega
  | eq19 k hk => omega

/-- 2-qubit semantic completeness directly inside `QCEqvS7 2` (using only `(1)–(11)`!). -/
lemma s7_complete_2 (hFig6_4 : GenG.CompletenessFig6 4) {c1 c2 : Circ}
    (h1 : HasType c1 2) (h2 : HasType c2 2) (hsem : evalMat c1 2 = evalMat c2 2) :
    QCEqvS7 2 c1 c2 :=
  s7_of_qcEqv_le2 (by omega) (AppendixC2.two_qubit_completeness_from_fig6 hFig6_4 c1 c2 h1 h2 hsem)

/-- `PP * PP = 1` in `QCEqvS7 2` (5-line consequence of `s7_complete_2` + `evalMat_PP`!). -/
theorem s7_derives_PP_invol (hFig6_4 : GenG.CompletenessFig6 4) :
    QCEqvS7 2 (.seq PP PP) (idN 2) := by
  apply s7_complete_2 hFig6_4 (.seq hasType_PP hasType_PP) (hasType_idN 2)
  rw [evalMat_seq, evalMat_PP, evalMat_idN]
  exact FunRepresents.eq_of_funBeq (rep_matPP.mul rep_matPP) (FunRepresents.one 4) (by decide)

lemma qPP_sq (hFig6_4 : GenG.CompletenessFig6 4) : qPP * qPP = 1 :=
  (mkS7_eq_iff (.seq hasType_PP hasType_PP) (hasType_idN 2)).mpr (s7_derives_PP_invol hFig6_4)

/-- Part 2 of `REPORT_EQ14_REDUNDANT_S7.md`:
`swap = CZ ∘ C ∘ D ∘ C` where `C = CH_W (I ⊗ Z) CH_W` and `D = swap ∘ C ∘ swap`,
proved in `QCS7 2` directly from `(1)–(10)` (via `s7_complete_2` or elementary algebra). -/
lemma qSwap_eq_CZ_CDC (hFig6_4 : GenG.CompletenessFig6 4) :
    let qC : QCS7 2 := qCHW * parQ1 1 qZ * qCHW
    let qD : QCS7 2 := qSwap * qC * qSwap
    qSwap = qCZ * qC * qD * qC := by
  intro qC qD
  let Ccirc : Circ := chain 2 [CH_top_white, .par .id1 .Z, CH_top_white]
  let Dcirc : Circ := chain 2 [.swap, Ccirc, .swap]
  let rhs : Circ := chain 2 [Ccirc, Dcirc, Ccirc, .CZ]
  have hC : HasType Ccirc 2 := by
    unfold Ccirc chain; exact .seq hasType_CH_top_white (.seq (.par .id1 .Z) hasType_CH_top_white)
  have hD : HasType Dcirc 2 := by
    unfold Dcirc chain; exact .seq .swap (.seq hC .swap)
  have hrhs : HasType rhs 2 := by
    unfold rhs chain; exact .seq .CZ (.seq hC (.seq hD hC))
  have hsem : evalMat .swap 2 = evalMat rhs 2 := by
    have hZ1 : evalMat (.par .id1 .Z) 2 = QMat.kron (1 : QMat 1) QMat.matZ := by
      simpa [evalMat, QMat.matId1] using evalMat_par .id1 .Z
    have hCmat : evalMat Ccirc 2 = Matrix.of fun i j : Fin 4 =>
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
           (i.val = 2 ∧ j.val = 2) then (1 : QSqrt2)
        else if i.val = 3 ∧ j.val = 3 then -1 else 0 := by
      simp only [Ccirc, chain, List.foldl, evalMat_seq, evalMat_CH_top_white, hZ1]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, matCHTopWhite, QMat.kron, QMat.matZ,
          Matrix.one_apply, QSqrt2.invSqrt2]
      all_goals (ext <;> norm_num)
    have hDmat : evalMat Dcirc 2 = Matrix.of fun i j : Fin 4 =>
        if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
           (i.val = 1 ∧ j.val = 1) then (1 : QSqrt2)
        else if i.val = 3 ∧ j.val = 3 then -1 else 0 := by
      simp only [Dcirc, chain, List.foldl, evalMat_seq, hCmat]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.matSwap]
    simp only [rhs, chain, List.foldl, evalMat_seq, hCmat, hDmat]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.matSwap, QMat.matCZ]
  have heq := (mkS7_eq_iff .swap hrhs).mpr (s7_complete_2 hFig6_4 .swap hrhs hsem)
  have hC_mk : mkS7 Ccirc hC = qC := by
    simp only [Ccirc, chain, List.foldl, mkS7_seq, qC, qCHW, qZ, ← mkS7_id1, parQ1_mk, mul_assoc]
  have hD_mk : mkS7 Dcirc hD = qD := by
    simp only [Dcirc, chain, List.foldl, mkS7_seq, hC_mk, qD, qSwap, mul_assoc]
  have hrhs_mk : mkS7 rhs hrhs = qCZ * qC * qD * qC := by
    simp only [rhs, chain, List.foldl, mkS7_seq, hC_mk, hD_mk, qCZ, mul_assoc]
  simpa [qSwap, hrhs_mk] using heq

/-- **Derivation of Eq `(14)` in `QCEqvS7 3`** (`REPORT_EQ14_REDUNDANT_S7.md` Part 3)! -/
lemma qEq14 (hFig6_4 : GenG.CompletenessFig6 4) : qMcZX2 = qR14 := by
  let U : QCS7 4 := parL1 3 (parL1 2 qPP)
  let SW12 : QCS7 4 := parR1 3 (parL1 2 qSwap)
  let PP13 : QCS7 4 := SW12 * U * SW12
  have hPP2 : qPP * qPP = 1 := qPP_sq hFig6_4
  have hPP_inv_eq : qPP_inv = qPP := by
    calc qPP_inv = qPP_inv * (qPP * qPP) := by rw [hPP2, mul_one]
      _ = qPP := by rw [← mul_assoc, qPP_hasInv.1, one_mul]
  have hU2 : U * U = 1 := by rw [← map_mul, ← map_mul, hPP2, map_one, map_one]
  have hSW2 : SW12 * SW12 = 1 := by rw [← map_mul, ← map_mul, qSwap_sq, map_one, map_one]
  have hPP13_sq : PP13 * PP13 = 1 := by
    dsimp [PP13]; rw [← conj_inv_mul hSW2, hU2, mul_one, hSW2]
  have hU_CZ12 : U * parR1 3 (parL1 2 qCZ) * U = parR1 3 (parL1 2 qCH) := by
    have h18_4 : U * parL1 3 (parR1 2 qCZ) = parL1 3 (parR1 2 qCH) * U := by
      dsimp [U]; rw [← map_mul, ← map_mul, qEq18]
    rw [parR1_parL1_eq qCZ, parR1_parL1_eq qCH, h18_4, mul_assoc, hU2, mul_one]
  have hU_CH12 : U * parR1 3 (parL1 2 qCH) * U = parR1 3 (parL1 2 qCZ) := by
    rw [← hU_CZ12]
    calc U * (U * parR1 3 (parL1 2 qCZ) * U) * U
        = (U * U) * parR1 3 (parL1 2 qCZ) * (U * U) := by simp only [mul_assoc]
      _ = parR1 3 (parL1 2 qCZ) := by rw [hU2, one_mul, mul_one]
  have hU_CZ02 : U * parR1 3 qCZ02 * U = parR1 3 qCH02 := by
    have hsw_U : U * parR1 3 (parR1 2 qSwap) * U = parR1 3 (parR1 2 qSwap) := by
      rw [← parQ4_disjoint_22 qSwap qPP, mul_assoc, hU2, mul_one]
    rw [← qSwap01_conj_id1_CZ, ← qSwap01_conj_id1_CH]; simp only [map_mul]
    rw [conj_inv_mul3 hU2, hsw_U, hU_CZ12]
  have hU_CH02 : U * parR1 3 qCH02 * U = parR1 3 qCZ02 := by
    rw [← hU_CZ02]
    calc U * (U * parR1 3 qCZ02 * U) * U
        = (U * U) * parR1 3 qCZ02 * (U * U) := by simp only [mul_assoc]
      _ = parR1 3 qCZ02 := by rw [hU2, one_mul, mul_one]
  -- 1. [CH_W ⊗ I, R14] = 0 from qKp_comm_R14 + PP^2 = 1!
  have hKp_eq : PP13 * parR1 3 (parR1 2 qCZW) * PP13 = parR1 3 (parR1 2 qCHW) := by
    have hX_U : U * parR1 3 (parR1 2 (parQ1 qX 1)) * U = parR1 3 (parR1 2 (parQ1 qX 1)) := by
      rw [← parQ4_disjoint_22 (parQ1 qX 1) qPP, mul_assoc, hU2, mul_one]
    have hX_SW : SW12 * parR1 3 (parR1 2 (parQ1 qX 1)) * SW12 = parR1 3 (parR1 2 (parQ1 qX 1)) := by
      have hc : parR1 2 (parQ1 qX 1) * parL1 2 qSwap = parL1 2 qSwap * parR1 2 (parQ1 qX 1) :=
        parQ1_comm_R1_L1 qX qSwap
      have hc4 : SW12 * parR1 3 (parR1 2 (parQ1 qX 1)) = parR1 3 (parR1 2 (parQ1 qX 1)) * SW12 := by
        dsimp [SW12]; rw [← map_mul, ← map_mul, hc]
      rw [hc4, mul_assoc, hSW2, mul_one]
    have hSW_CZ : SW12 * parR1 3 (parR1 2 qCZ) * SW12 = parR1 3 qCZ02 := by
      dsimp [SW12]; rw [qCZ02_def, map_mul, map_mul]
    have hSW_CH02 : SW12 * parR1 3 qCH02 * SW12 = parR1 3 (parR1 2 qCH) := by
      rw [qCH02_def, map_mul, map_mul]
      calc SW12 * (SW12 * parR1 3 (parR1 2 qCH) * SW12) * SW12
          = (SW12 * SW12) * parR1 3 (parR1 2 qCH) * (SW12 * SW12) := by simp only [mul_assoc]
        _ = parR1 3 (parR1 2 qCH) := by rw [hSW2, one_mul, mul_one]
    have hPP_CZ : PP13 * parR1 3 (parR1 2 qCZ) * PP13 = parR1 3 (parR1 2 qCH) := by
      calc PP13 * parR1 3 (parR1 2 qCZ) * PP13
          = SW12 * (U * (SW12 * parR1 3 (parR1 2 qCZ) * SW12) * U) * SW12 := by
            dsimp [PP13]; simp only [mul_assoc]
        _ = SW12 * (U * parR1 3 qCZ02 * U) * SW12 := by rw [hSW_CZ]
        _ = SW12 * parR1 3 qCH02 * SW12 := by rw [hU_CZ02]
        _ = parR1 3 (parR1 2 qCH) := hSW_CH02
    have hPP_X : PP13 * parR1 3 (parR1 2 (parQ1 qX 1)) * PP13 = parR1 3 (parR1 2 (parQ1 qX 1)) := by
      calc PP13 * parR1 3 (parR1 2 (parQ1 qX 1)) * PP13
          = SW12 * (U * (SW12 * parR1 3 (parR1 2 (parQ1 qX 1)) * SW12) * U) * SW12 := by
            dsimp [PP13]; simp only [mul_assoc]
        _ = SW12 * (U * parR1 3 (parR1 2 (parQ1 qX 1)) * U) * SW12 := by rw [hX_SW]
        _ = SW12 * parR1 3 (parR1 2 (parQ1 qX 1)) * SW12 := by rw [hX_U]
        _ = parR1 3 (parR1 2 (parQ1 qX 1)) := hX_SW
    rw [qCZW_def, qCHW_def]; simp only [map_mul]
    rw [conj_inv_mul3 hPP13_sq, hPP_X, hPP_CZ]
  have hCHW_R14_4 : parR1 3 (parR1 2 qCHW) * parR1 3 qR14 = parR1 3 qR14 * parR1 3 (parR1 2 qCHW) := by
    have h := qKp_comm_R14
    dsimp only at h
    rw [hPP_inv_eq] at h
    simpa only [U, SW12, PP13, hKp_eq] using h
  have hCHW_R14 : parR1 2 qCHW * qR14 = qR14 * parR1 2 qCHW :=
    parR1_inj (by rw [map_mul, map_mul]; exact hCHW_R14_4)
  -- 2. [CH_W ⊗ I, mcZX2] = 0 by conjugating hCHW_R14_4 by U = I_2 ⊗ PP!
  have hCHW_mcZX2 : parR1 2 qCHW * qMcZX2 = qMcZX2 * parR1 2 qCHW := by
    have hU_CHW : U * parR1 3 (parR1 2 qCHW) * U = parR1 3 (parR1 2 qCHW) := by
      rw [← parQ4_disjoint_22 qCHW qPP, mul_assoc, hU2, mul_one]
    have hU_R14 : U * parR1 3 qR14 * U = parR1 3 qMcXZ2 := by
      rw [qR14, qMcXZ2_def]; simp only [map_mul]
      rw [conj_inv_mul4 hU2, hU_CZ12, hU_CH02]
    have h4 : parR1 3 (parR1 2 qCHW * qMcXZ2) = parR1 3 (qMcXZ2 * parR1 2 qCHW) := by
      rw [map_mul, map_mul, ← hU_CHW, ← hU_R14]
      calc (U * parR1 3 (parR1 2 qCHW) * U) * (U * parR1 3 qR14 * U)
          = U * (parR1 3 (parR1 2 qCHW) * parR1 3 qR14) * U := (conj_inv_mul hU2 _ _).symm
        _ = U * (parR1 3 qR14 * parR1 3 (parR1 2 qCHW)) * U := by rw [hCHW_R14_4]
        _ = (U * parR1 3 qR14 * U) * (U * parR1 3 (parR1 2 qCHW) * U) := conj_inv_mul hU2 _ _
    have hXZ := parR1_inj h4
    calc parR1 2 qCHW * qMcZX2
        = qMcZX2 * (qMcXZ2 * parR1 2 qCHW) * qMcZX2 := by
          simp only [← mul_assoc, qMcZX2_mcXZ2_inv, one_mul]
      _ = qMcZX2 * (parR1 2 qCHW * qMcXZ2) * qMcZX2 := by rw [hXZ]
      _ = qMcZX2 * parR1 2 qCHW := by simp only [mul_assoc, qMcXZ2_mcZX2_inv, mul_one]
  -- 3. [swap * CH_W * swap ⊗ I, mcZX2] = 0 (conjugate hCHW_R14 by swap ⊗ I!)
  have hCHWup_mcZX2 : parR1 2 (qSwap * qCHW * qSwap) * qMcZX2 = qMcZX2 * parR1 2 (qSwap * qCHW * qSwap) := by
    have hsw : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
    have hmc : parR1 2 qSwap * qR14 * parR1 2 qSwap = qMcZX2 := by
      rw [← qSwap01_conj_mcZX2_eq_R14]
      calc parR1 2 qSwap * (parR1 2 qSwap * qMcZX2 * parR1 2 qSwap) * parR1 2 qSwap
          = (parR1 2 qSwap * parR1 2 qSwap) * qMcZX2 * (parR1 2 qSwap * parR1 2 qSwap) := by simp only [mul_assoc]
        _ = qMcZX2 := by rw [hsw, one_mul, mul_one]
    rw [map_mul, map_mul, ← hmc]
    calc (parR1 2 qSwap * parR1 2 qCHW * parR1 2 qSwap) * (parR1 2 qSwap * qR14 * parR1 2 qSwap)
        = parR1 2 qSwap * (parR1 2 qCHW * qR14) * parR1 2 qSwap := (conj_inv_mul hsw _ _).symm
      _ = parR1 2 qSwap * (qR14 * parR1 2 qCHW) * parR1 2 qSwap := by rw [hCHW_R14]
      _ = (parR1 2 qSwap * qR14 * parR1 2 qSwap) * (parR1 2 qSwap * parR1 2 qCHW * parR1 2 qSwap) :=
          conj_inv_mul hsw _ _
  -- 4. [Z_0, mcZX2] = [Z_1, mcZX2] = [CZ_01, mcZX2] = 0
  have hZ0_CZ : parQ1 qZ 1 * qCZ = qCZ * parQ1 qZ 1 := by
    have h : QCEqvS7 2 (.seq (.par .Z .id1) .CZ) (.seq .CZ (.par .Z .id1)) := by
      apply s7_complete_2 hFig6_4 (.seq (.par .Z .id1) .CZ) (.seq .CZ (.par .Z .id1))
      have hZ0 : evalMat (.par .Z .id1) 2 = QMat.kron QMat.matZ (1 : QMat 1) := by
        simpa [evalMat, QMat.matId1] using evalMat_par .Z .id1
      simp only [evalMat_seq, hZ0]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.kron, QMat.matZ, QMat.matCZ, Matrix.one_apply]
    have hm := (mkS7_eq_iff (.seq (.par .Z .id1) .CZ) (.seq .CZ (.par .Z .id1))).mpr h
    rw [mkS7_seq, mkS7_seq] at hm
    simpa only [qZ, qCZ, ← mkS7_id1, parQ1_mk] using hm
  have hZ0_CH : parQ1 qZ 1 * qCH = qCH * parQ1 qZ 1 := by
    have h : QCEqvS7 2 (.seq (.par .Z .id1) .CH) (.seq .CH (.par .Z .id1)) := by
      apply s7_complete_2 hFig6_4 (.seq (.par .Z .id1) .CH) (.seq .CH (.par .Z .id1))
      have hZ0 : evalMat (.par .Z .id1) 2 = QMat.kron QMat.matZ (1 : QMat 1) := by
        simpa [evalMat, QMat.matId1] using evalMat_par .Z .id1
      simp only [evalMat_seq, hZ0]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.kron, QMat.matZ, QMat.matCH, Matrix.one_apply]
    have hm := (mkS7_eq_iff (.seq (.par .Z .id1) .CH) (.seq .CH (.par .Z .id1))).mpr h
    rw [mkS7_seq, mkS7_seq] at hm
    simpa only [qZ, qCH, ← mkS7_id1, parQ1_mk] using hm
  have hZ0_mcZX2 : parR1 2 (parQ1 qZ 1) * qMcZX2 = qMcZX2 * parR1 2 (parQ1 qZ 1) := by
    have h1 : parR1 2 (parQ1 qZ 1) * parL1 2 qCH = parL1 2 qCH * parR1 2 (parQ1 qZ 1) :=
      parQ1_comm_R1_L1 qZ qCH
    have h2 : parR1 2 (parQ1 qZ 1) * qCZ02 = qCZ02 * parR1 2 (parQ1 qZ 1) := by
      have hsw2 : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
      have hZ_sw : parL1 2 qSwap * parR1 2 (parQ1 qZ 1) * parL1 2 qSwap = parR1 2 (parQ1 qZ 1) := by
        rw [← parQ1_comm_R1_L1 qZ qSwap, mul_assoc, hsw2, mul_one]
      rw [qCZ02_def, ← hZ_sw]
      calc (parL1 2 qSwap * parR1 2 (parQ1 qZ 1) * parL1 2 qSwap) *
           (parL1 2 qSwap * parR1 2 qCZ * parL1 2 qSwap)
          = parL1 2 qSwap * parR1 2 (parQ1 qZ 1 * qCZ) * parL1 2 qSwap := by
            rw [map_mul]; exact (conj_inv_mul hsw2 _ _).symm
        _ = parL1 2 qSwap * parR1 2 (qCZ * parQ1 qZ 1) * parL1 2 qSwap := by rw [hZ0_CZ]
        _ = (parL1 2 qSwap * parR1 2 qCZ * parL1 2 qSwap) *
            (parL1 2 qSwap * parR1 2 (parQ1 qZ 1) * parL1 2 qSwap) := by
            rw [map_mul]; exact conj_inv_mul hsw2 _ _
    rw [qMcZX2_def]
    calc parR1 2 (parQ1 qZ 1) * (qCZ02 * parL1 2 qCH * qCZ02 * parL1 2 qCH)
        = (parR1 2 (parQ1 qZ 1) * qCZ02) * parL1 2 qCH * qCZ02 * parL1 2 qCH := by simp only [mul_assoc]
      _ = qCZ02 * (parR1 2 (parQ1 qZ 1) * parL1 2 qCH) * qCZ02 * parL1 2 qCH := by rw [h2]; simp only [mul_assoc]
      _ = qCZ02 * parL1 2 qCH * (parR1 2 (parQ1 qZ 1) * qCZ02) * parL1 2 qCH := by rw [h1]; simp only [mul_assoc]
      _ = qCZ02 * parL1 2 qCH * qCZ02 * (parR1 2 (parQ1 qZ 1) * parL1 2 qCH) := by rw [h2]; simp only [mul_assoc]
      _ = (qCZ02 * parL1 2 qCH * qCZ02 * parL1 2 qCH) * parR1 2 (parQ1 qZ 1) := by rw [h1]; simp only [mul_assoc]
  have hZ1_mcZX2 : parR1 2 (parQ1 1 qZ) * qMcZX2 = qMcZX2 * parR1 2 (parQ1 1 qZ) := by
    have h1 : parR1 2 (parQ1 1 qZ) * parL1 2 qCH = parL1 2 qCH * parR1 2 (parQ1 1 qZ) := by
      rw [parR1_parQ1_bot qZ, ← map_mul, ← map_mul, hZ0_CH]
    have h2 : parR1 2 (parQ1 1 qZ) * qCZ02 = qCZ02 * parR1 2 (parQ1 1 qZ) := by
      have hsw2 : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
      have hZ_sw : parL1 2 qSwap * parR1 2 (parQ1 1 qZ) * parL1 2 qSwap = parL1 2 (parQ1 1 qZ) := by
        rw [parR1_parQ1_bot qZ, ← map_mul, ← map_mul, qSwap_conj_top]
      have hZ_sw' : parL1 2 qSwap * parL1 2 (parQ1 1 qZ) * parL1 2 qSwap = parR1 2 (parQ1 1 qZ) := by
        rw [← hZ_sw]
        calc parL1 2 qSwap * (parL1 2 qSwap * parR1 2 (parQ1 1 qZ) * parL1 2 qSwap) * parL1 2 qSwap
            = (parL1 2 qSwap * parL1 2 qSwap) * parR1 2 (parQ1 1 qZ) * (parL1 2 qSwap * parL1 2 qSwap) := by
              simp only [mul_assoc]
          _ = parR1 2 (parQ1 1 qZ) := by rw [hsw2, one_mul, mul_one]
      have hdisj : parL1 2 (parQ1 1 qZ) * parR1 2 qCZ = parR1 2 qCZ * parL1 2 (parQ1 1 qZ) :=
        (parQ1_comm_R2_L2 qCZ qZ).symm
      calc parR1 2 (parQ1 1 qZ) * qCZ02
          = (parL1 2 qSwap * parL1 2 (parQ1 1 qZ) * parL1 2 qSwap) *
            (parL1 2 qSwap * parR1 2 qCZ * parL1 2 qSwap) := by rw [hZ_sw', qCZ02_def]
        _ = parL1 2 qSwap * (parL1 2 (parQ1 1 qZ) * parR1 2 qCZ) * parL1 2 qSwap := (conj_inv_mul hsw2 _ _).symm
        _ = parL1 2 qSwap * (parR1 2 qCZ * parL1 2 (parQ1 1 qZ)) * parL1 2 qSwap := by rw [hdisj]
        _ = (parL1 2 qSwap * parR1 2 qCZ * parL1 2 qSwap) *
            (parL1 2 qSwap * parL1 2 (parQ1 1 qZ) * parL1 2 qSwap) := conj_inv_mul hsw2 _ _
        _ = qCZ02 * parR1 2 (parQ1 1 qZ) := by rw [← qCZ02_def, hZ_sw']
    rw [qMcZX2_def]
    calc parR1 2 (parQ1 1 qZ) * (qCZ02 * parL1 2 qCH * qCZ02 * parL1 2 qCH)
        = (parR1 2 (parQ1 1 qZ) * qCZ02) * parL1 2 qCH * qCZ02 * parL1 2 qCH := by simp only [mul_assoc]
      _ = qCZ02 * (parR1 2 (parQ1 1 qZ) * parL1 2 qCH) * qCZ02 * parL1 2 qCH := by rw [h2]; simp only [mul_assoc]
      _ = qCZ02 * parL1 2 qCH * (parR1 2 (parQ1 1 qZ) * qCZ02) * parL1 2 qCH := by rw [h1]; simp only [mul_assoc]
      _ = qCZ02 * parL1 2 qCH * qCZ02 * (parR1 2 (parQ1 1 qZ) * parL1 2 qCH) := by rw [h2]; simp only [mul_assoc]
      _ = (qCZ02 * parL1 2 qCH * qCZ02 * parL1 2 qCH) * parR1 2 (parQ1 1 qZ) := by rw [h1]; simp only [mul_assoc]
  have hCZ_mcZX2 : parR1 2 qCZ * qMcZX2 = qMcZX2 * parR1 2 qCZ := by
    rw [← qEq15, mul_assoc]
  -- 5. Combine: mcZX2 commutes with C ⊗ I, D ⊗ I, and hence (CZ * C * D * C) ⊗ I = swap ⊗ I!
  let qC : QCS7 2 := qCHW * parQ1 1 qZ * qCHW
  let qD : QCS7 2 := qSwap * qC * qSwap
  have hC_comm : parR1 2 qC * qMcZX2 = qMcZX2 * parR1 2 qC := by
    dsimp [qC]; simp only [map_mul]
    calc parR1 2 qCHW * parR1 2 (parQ1 1 qZ) * parR1 2 qCHW * qMcZX2
        = parR1 2 qCHW * parR1 2 (parQ1 1 qZ) * (parR1 2 qCHW * qMcZX2) := by simp only [mul_assoc]
      _ = parR1 2 qCHW * (parR1 2 (parQ1 1 qZ) * qMcZX2) * parR1 2 qCHW := by rw [hCHW_mcZX2]; simp only [mul_assoc]
      _ = (parR1 2 qCHW * qMcZX2) * parR1 2 (parQ1 1 qZ) * parR1 2 qCHW := by rw [hZ1_mcZX2]; simp only [mul_assoc]
      _ = qMcZX2 * (parR1 2 qCHW * parR1 2 (parQ1 1 qZ) * parR1 2 qCHW) := by rw [hCHW_mcZX2]; simp only [mul_assoc]
  have hD_eq : qD = (qSwap * qCHW * qSwap) * parQ1 qZ 1 * (qSwap * qCHW * qSwap) := by
    dsimp [qD, qC]
    rw [conj_inv_mul3 qSwap_sq, qSwap_conj_bot]
  have hD_comm : parR1 2 qD * qMcZX2 = qMcZX2 * parR1 2 qD := by
    rw [hD_eq, map_mul, map_mul]
    calc parR1 2 (qSwap * qCHW * qSwap) * parR1 2 (parQ1 qZ 1) * parR1 2 (qSwap * qCHW * qSwap) * qMcZX2
        = parR1 2 (qSwap * qCHW * qSwap) * parR1 2 (parQ1 qZ 1) * (parR1 2 (qSwap * qCHW * qSwap) * qMcZX2) := by
          simp only [mul_assoc]
      _ = parR1 2 (qSwap * qCHW * qSwap) * (parR1 2 (parQ1 qZ 1) * qMcZX2) * parR1 2 (qSwap * qCHW * qSwap) := by
          rw [hCHWup_mcZX2]; simp only [mul_assoc]
      _ = (parR1 2 (qSwap * qCHW * qSwap) * qMcZX2) * parR1 2 (parQ1 qZ 1) * parR1 2 (qSwap * qCHW * qSwap) := by
          rw [hZ0_mcZX2]; simp only [mul_assoc]
      _ = qMcZX2 * (parR1 2 (qSwap * qCHW * qSwap) * parR1 2 (parQ1 qZ 1) * parR1 2 (qSwap * qCHW * qSwap)) := by
          rw [hCHWup_mcZX2]; simp only [mul_assoc]
  have hSwap_comm : parR1 2 qSwap * qMcZX2 = qMcZX2 * parR1 2 qSwap := by
    have hsw_eq : qSwap = qCZ * qC * qD * qC := qSwap_eq_CZ_CDC hFig6_4
    rw [hsw_eq]; simp only [map_mul]
    calc parR1 2 qCZ * parR1 2 qC * parR1 2 qD * parR1 2 qC * qMcZX2
        = parR1 2 qCZ * parR1 2 qC * parR1 2 qD * (parR1 2 qC * qMcZX2) := by simp only [mul_assoc]
      _ = parR1 2 qCZ * parR1 2 qC * (parR1 2 qD * qMcZX2) * parR1 2 qC := by rw [hC_comm]; simp only [mul_assoc]
      _ = parR1 2 qCZ * (parR1 2 qC * qMcZX2) * parR1 2 qD * parR1 2 qC := by rw [hD_comm]; simp only [mul_assoc]
      _ = (parR1 2 qCZ * qMcZX2) * parR1 2 qC * parR1 2 qD * parR1 2 qC := by rw [hC_comm]; simp only [mul_assoc]
      _ = qMcZX2 * (parR1 2 qCZ * parR1 2 qC * parR1 2 qD * parR1 2 qC) := by rw [hCZ_mcZX2]; simp only [mul_assoc]
  -- 6. Conclusion: mcZX2 = (swap ⊗ I) * mcZX2 * (swap ⊗ I) = R14!
  have hsw : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  calc qMcZX2 = (parR1 2 qSwap * parR1 2 qSwap) * qMcZX2 := by rw [hsw, one_mul]
    _ = parR1 2 qSwap * (parR1 2 qSwap * qMcZX2) := by rw [mul_assoc]
    _ = parR1 2 qSwap * (qMcZX2 * parR1 2 qSwap) := by rw [hSwap_comm]
    _ = parR1 2 qSwap * qMcZX2 * parR1 2 qSwap := (mul_assoc _ _ _).symm
    _ = qR14 := qSwap01_conj_mcZX2_eq_R14

theorem s7_derives_eq14 (hFig6_4 : GenG.CompletenessFig6 4) :
    QCEqvS7 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ]) := by
  have h := qEq14 hFig6_4
  rw [qR14, qCZ, qCH02, parL1_mk] at h
  have h1 : HasType (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02]) 3 := QCEqv.eq14.hasType_both.1
  have h2 : HasType (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ]) 3 := QCEqv.eq14.hasType_both.2
  exact (mkS7_eq_iff h1 h2).mp (by simpa only [qMcZX2, mcZX2, chain, List.foldl, mkS7_seq, mul_assoc] using h)

/-- **Derivation of Eq `(16)` in `QCEqvS7 3`** (`REPORT_9_AXIOM_PRESENTATION.md` Derivation 8)! -/
lemma qEq16 (hFig6_4 : GenG.CompletenessFig6 4) :
    parL1 2 qCH * qCZ02 * parL1 2 qCH * qCZW02 =
    qCZW02 * parL1 2 qCH * qCZ02 * parL1 2 qCH := by
  have hsw2 : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  -- 1. [CZ_W02, CZ_02] = 0
  have hCZW_CZ : qCZW * qCZ = qCZ * qCZW := by
    have hc : qCZW = parQ1 1 qZ * qCZ := by rw [← qEq6, mul_assoc, qCZ_sq, mul_one]
    have hCZ_Z1 : qCZ * parQ1 1 qZ = parQ1 1 qZ * qCZ := by
      have h : QCEqvS7 2 (.seq .CZ (.par .id1 .Z)) (.seq (.par .id1 .Z) .CZ) := by
        apply s7_complete_2 hFig6_4 (.seq .CZ (.par .id1 .Z)) (.seq (.par .id1 .Z) .CZ)
        have hZ1 : evalMat (.par .id1 .Z) 2 = QMat.kron (1 : QMat 1) QMat.matZ := by
          simpa [evalMat, QMat.matId1] using evalMat_par .id1 .Z
        simp only [evalMat_seq, hZ1]
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.kron, QMat.matZ, QMat.matCZ, Matrix.one_apply]
      have hm := (mkS7_eq_iff (.seq .CZ (.par .id1 .Z)) (.seq (.par .id1 .Z) .CZ)).mpr h
      rw [mkS7_seq, mkS7_seq] at hm
      simpa only [qZ, qCZ, ← mkS7_id1, parQ1_mk] using hm
    rw [hc, mul_assoc, qCZ_sq, mul_one, ← mul_assoc, hCZ_Z1, mul_assoc, qCZ_sq, mul_one]
  have hCZW02_CZ02 : qCZW02 * qCZ02 = qCZ02 * qCZW02 := by
    rw [qCZW02_def, qCZ02_def]
    calc (parL1 2 qSwap * parR1 2 qCZW * parL1 2 qSwap) * (parL1 2 qSwap * parR1 2 qCZ * parL1 2 qSwap)
        = parL1 2 qSwap * parR1 2 (qCZW * qCZ) * parL1 2 qSwap := by
          rw [map_mul]; exact (conj_inv_mul hsw2 _ _).symm
      _ = parL1 2 qSwap * parR1 2 (qCZ * qCZW) * parL1 2 qSwap := by rw [hCZW_CZ]
      _ = (parL1 2 qSwap * parR1 2 qCZ * parL1 2 qSwap) * (parL1 2 qSwap * parR1 2 qCZW * parL1 2 qSwap) := by
          rw [map_mul]; exact conj_inv_mul hsw2 _ _
  -- 2. [CZ_W02, CH_02] = 0 (conjugate Eq (10) by id1 ⊗ swap!)
  have hCZW02_CH02 : qCZW02 * qCH02 = qCH02 * qCZW02 := by
    rw [qCZW02_def, qCH02_def]
    calc (parL1 2 qSwap * parR1 2 qCZW * parL1 2 qSwap) * (parL1 2 qSwap * parR1 2 qCH * parL1 2 qSwap)
        = parL1 2 qSwap * parR1 2 (qCZW * qCH) * parL1 2 qSwap := by
          rw [map_mul]; exact (conj_inv_mul hsw2 _ _).symm
      _ = parL1 2 qSwap * parR1 2 (qCH * qCZW) * parL1 2 qSwap := by rw [qEq10]
      _ = (parL1 2 qSwap * parR1 2 qCH * parL1 2 qSwap) * (parL1 2 qSwap * parR1 2 qCZW * parL1 2 qSwap) := by
          rw [map_mul]; exact conj_inv_mul hsw2 _ _
  -- 3. [CZ_W02, I ⊗ CZ] = 0 (conjugate Eq (12) by id1 ⊗ swap, then by X ⊗ I_2!)
  have hCZW02_CZ12 : qCZW02 * parL1 2 qCZ = parL1 2 qCZ * qCZW02 := by
    have hCZ02_CZ12 : qCZ02 * parL1 2 qCZ = parL1 2 qCZ * qCZ02 := by
      have hcz_sw : parL1 2 qSwap * parL1 2 qCZ * parL1 2 qSwap = parL1 2 qCZ := by
        rw [← map_mul, ← map_mul, qEq9, mul_assoc, qSwap_sq, mul_one]
      rw [qCZ02_def, ← hcz_sw]
      calc (parL1 2 qSwap * parR1 2 qCZ * parL1 2 qSwap) * (parL1 2 qSwap * parL1 2 qCZ * parL1 2 qSwap)
          = parL1 2 qSwap * (parR1 2 qCZ * parL1 2 qCZ) * parL1 2 qSwap := (conj_inv_mul hsw2 _ _).symm
        _ = parL1 2 qSwap * (parL1 2 qCZ * parR1 2 qCZ) * parL1 2 qSwap := by rw [← qEq12]
        _ = (parL1 2 qSwap * parL1 2 qCZ * parL1 2 qSwap) * (parL1 2 qSwap * parR1 2 qCZ * parL1 2 qSwap) :=
            conj_inv_mul hsw2 _ _
    have hCZW02_eq : qCZW02 = parR1 2 (parQ1 qX 1) * qCZ02 * parR1 2 (parQ1 qX 1) := by
      have hX_sw : parL1 2 qSwap * parR1 2 (parQ1 qX 1) * parL1 2 qSwap = parR1 2 (parQ1 qX 1) := by
        rw [← parQ1_comm_R1_L1 qX qSwap, mul_assoc, hsw2, mul_one]
      rw [qCZW02_def, qCZW_def, qCZ02_def]; simp only [map_mul]
      rw [conj_inv_mul3 hsw2, hX_sw]
    have hX_CZ12 : parR1 2 (parQ1 qX 1) * parL1 2 qCZ = parL1 2 qCZ * parR1 2 (parQ1 qX 1) :=
      parQ1_comm_R1_L1 qX qCZ
    rw [hCZW02_eq]
    calc parR1 2 (parQ1 qX 1) * qCZ02 * parR1 2 (parQ1 qX 1) * parL1 2 qCZ
        = parR1 2 (parQ1 qX 1) * (qCZ02 * parL1 2 qCZ) * parR1 2 (parQ1 qX 1) := by
          rw [mul_assoc, mul_assoc, hX_CZ12]; simp only [mul_assoc]
      _ = (parR1 2 (parQ1 qX 1) * parL1 2 qCZ) * qCZ02 * parR1 2 (parQ1 qX 1) := by
          rw [hCZ02_CZ12]; simp only [mul_assoc]
      _ = parL1 2 qCZ * (parR1 2 (parQ1 qX 1) * qCZ02 * parR1 2 (parQ1 qX 1)) := by
          rw [hX_CZ12]; simp only [mul_assoc]
  -- 4. Hence CZ_W02 commutes with R14 = mcZX2 = CZ_02 * (I⊗CH * CZ_02 * I⊗CH); cancel CZ_02!
  have hCZW02_mcZX2 : qCZW02 * qMcZX2 = qMcZX2 * qCZW02 := by
    rw [qEq14 hFig6_4, qR14]
    calc qCZW02 * (parL1 2 qCZ * qCH02 * parL1 2 qCZ * qCH02)
        = (qCZW02 * parL1 2 qCZ) * qCH02 * parL1 2 qCZ * qCH02 := by simp only [mul_assoc]
      _ = parL1 2 qCZ * (qCZW02 * qCH02) * parL1 2 qCZ * qCH02 := by rw [hCZW02_CZ12]; simp only [mul_assoc]
      _ = parL1 2 qCZ * qCH02 * (qCZW02 * parL1 2 qCZ) * qCH02 := by rw [hCZW02_CH02]; simp only [mul_assoc]
      _ = parL1 2 qCZ * qCH02 * parL1 2 qCZ * (qCZW02 * qCH02) := by rw [hCZW02_CZ12]; simp only [mul_assoc]
      _ = (parL1 2 qCZ * qCH02 * parL1 2 qCZ * qCH02) * qCZW02 := by rw [hCZW02_CH02]; simp only [mul_assoc]
  let A : QCS7 3 := parL1 2 qCH * qCZ02 * parL1 2 qCH
  have hmc_eq : qMcZX2 = qCZ02 * A := by dsimp [A]; rw [qMcZX2_def]; simp only [mul_assoc]
  have h1 : qCZ02 * (qCZW02 * A) = qCZ02 * (A * qCZW02) := by
    calc qCZ02 * (qCZW02 * A) = (qCZW02 * qCZ02) * A := by rw [← mul_assoc, ← hCZW02_CZ02]
      _ = qCZW02 * qMcZX2 := by rw [hmc_eq, mul_assoc]
      _ = qMcZX2 * qCZW02 := hCZW02_mcZX2
      _ = qCZ02 * (A * qCZW02) := by rw [hmc_eq, mul_assoc]
  have h2 : qCZW02 * A = A * qCZW02 := by
    calc qCZW02 * A = (qCZ02 * qCZ02) * (qCZW02 * A) := by rw [qCZ02_sq, one_mul]
      _ = qCZ02 * (qCZ02 * (qCZW02 * A)) := by rw [mul_assoc]
      _ = qCZ02 * (qCZ02 * (A * qCZW02)) := by rw [h1]
      _ = A * qCZW02 := by rw [← mul_assoc, qCZ02_sq, one_mul]
  simpa only [A, mul_assoc] using h2.symm

theorem s7_derives_eq16 (hFig6_4 : GenG.CompletenessFig6 4) :
    QCEqvS7 3
      (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02]) := by
  have h := qEq16 hFig6_4
  rw [qCZW02, qCZ02, qCH, parL1_mk] at h
  have h1 : HasType (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH]) 3 := QCEqv.eq16.hasType_both.1
  have h2 : HasType (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02]) 3 := QCEqv.eq16.hasType_both.2
  exact (mkS7_eq_iff h1 h2).mp (by simpa only [chain, List.foldl, mkS7_seq, mul_assoc] using h)

/-- **Full Arity `≤ 4` Lifting Theorem**:
EVERY proof in `QCEqv` of arity `n ≤ 4` (using ANY of Figure 4 Equations `(1)–(18)` + PROP)
lifts into the 7-axiom cancellative theory `QCEqvS7`! -/
theorem s7_of_qcEqv_le4 (hFig6_4 : GenG.CompletenessFig6 4) {n : ℕ} {c1 c2 : Circ}
    (hn : n ≤ 4) (h : QCEqv n c1 c2) : QCEqvS7 n c1 c2 := by
  induction h with
  | prop hp => exact .prop hp
  | symm _ ih => exact .symm (ih hn)
  | trans _ _ ih1 ih2 => exact .trans (ih1 hn) (ih2 hn)
  | seq_cong _ _ ih1 ih2 => exact .seq_cong (ih1 hn) (ih2 hn)
  | par_cong _ _ ih1 ih2 => exact .par_cong (ih1 (by omega)) (ih2 (by omega))
  | eq1 => exact .eq1
  | eq2 => exact s7_derives_eq2
  | eq3 => exact s7_derives_eq3
  | eq4 => exact s7_derives_eq4
  | eq5 => exact s7_derives_eq5
  | eq6 => exact .eq6
  | eq7 => exact .eq7
  | eq8 => exact .eq8
  | eq9 => exact s7_derives_eq9
  | eq10 => exact s7_derives_eq10
  | eq11 => exact s7_derives_eq11
  | eq12 => exact s7_derives_eq12
  | eq13 => exact s7_derives_eq13
  | eq14 => exact s7_derives_eq14 hFig6_4
  | eq15 => exact .eq15
  | eq16 => exact s7_derives_eq16 hFig6_4
  | eq17 => exact .eq17
  | eq18 => exact .eq18
  | eq19 k hk => omega

/-! ### Section 5: Inductive Elimination of ALL `eq19 k` (`k ≥ 4`) via `(Canc)` & Full Completeness! -/

/-! #### Section 5.1: General `QCS7 n` Monoid Infrastructure, `evalQ`, `CompleteAtS7`, `qSigma`, `qMcZAnc` -/

/-- Exact `ℚ(√2)` matrix evaluation lifted to the quotient monoid `QCS7 n`. -/
def evalQ {n : ℕ} : QCS7 n →* QMat n where
  toFun := Quotient.lift (fun x => evalMat x.1 n) (fun _ _ h => QCEqvS7.sound h)
  map_one' := evalMat_idN n
  map_mul' a b := Quotient.inductionOn₂ a b (fun x y => evalMat_seq x.1 y.1 n)

@[simp] lemma evalQ_mk {n : ℕ} {c : Circ} (hc : HasType c n) :
    evalQ (mkS7 c hc) = evalMat c n := rfl

lemma evalQ_castQ {n1 n2 : ℕ} (h : n1 = n2) (a : QCS7 n1) :
    evalQ (castQ h a) = QMat.ofArity n1 n2 (evalQ a) := by
  subst h; simp [castQ, QMat.ofArity]

@[simp] lemma castQ_symm_apply {n1 n2 : ℕ} (h : n1 = n2) (a : QCS7 n1) :
    castQ h.symm (castQ h a) = a := by
  subst h; rfl

lemma evalQ_parQ {n1 n2 : ℕ} (a : QCS7 n1) (b : QCS7 n2) :
    evalQ (parQ a b) = QMat.kron (evalQ a) (evalQ b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  change evalMat (.par x.1 y.1) (n1 + n2) = QMat.kron (evalMat x.1 n1) (evalMat y.1 n2)
  exact evalMat_par x.2 y.2

lemma evalQ_parR1 {n : ℕ} (a : QCS7 n) :
    evalQ (parR1 n a) = QMat.kron (evalQ a) (1 : QMat 1) := by
  change evalQ (parQ a (1 : QCS7 1)) = _
  rw [evalQ_parQ, map_one]

lemma evalQ_parL1 {n : ℕ} (a : QCS7 n) :
    evalQ (parL1 n a) = QMat.ofArity (1 + n) (n + 1) (QMat.kron (1 : QMat 1) (evalQ a)) := by
  change evalQ (castQ (Nat.add_comm 1 n) (parQ (1 : QCS7 1) a)) = _
  rw [evalQ_castQ, evalQ_parQ, map_one]

/-- Semantic completeness of `QCEqvS7` at arity `n`. -/
def CompleteAtS7 (n : ℕ) : Prop :=
  ∀ c1 c2 : Circ, HasType c1 n → HasType c2 n → evalMat c1 n = evalMat c2 n → QCEqvS7 n c1 c2

lemma CompleteAtS7.eq_of_evalQ {n : ℕ} (h : CompleteAtS7 n) {a b : QCS7 n}
    (he : evalQ a = evalQ b) : a = b := by
  refine Quotient.inductionOn₂ a b ?_ he
  intro x y hxy
  exact Quotient.sound (h x.1 y.1 x.2 y.2 hxy)

/-- Base cases `n ≤ 4`: completeness of `QCEqvS7` immediately from `s7_of_qcEqv_le4` + Theorem 8.9! -/
lemma s7_complete_le4 (H : CompletenessHypotheses) {n : ℕ} (hn : n ≤ 4) : CompleteAtS7 n := by
  intro c1 c2 h1 h2 hsem
  exact s7_of_qcEqv_le4 (H.fig6_complete 4 (by omega)) hn
    (theorem_8_9_completeness H n c1 c2 h1 h2 hsem)

/-- Tensor with `idN m` on the right as a `MonoidHom`. -/
def parRight (n m : ℕ) : QCS7 n →* QCS7 (n + m) where
  toFun a := parQ a (1 : QCS7 m)
  map_one' := parQ_one_one n m
  map_mul' a b := by rw [← parQ_mul, mul_one]

/-- Tensor with `idN k` on the left as a `MonoidHom`. -/
def parLeft (k n : ℕ) : QCS7 n →* QCS7 (k + n) where
  toFun a := parQ (1 : QCS7 k) a
  map_one' := parQ_one_one k n
  map_mul' a b := by rw [← parQ_mul, mul_one]

lemma parRight_mk {n m : ℕ} {c : Circ} (hc : HasType c n) :
    parRight n m (mkS7 c hc) = mkS7 (.par c (idN m)) (.par hc (hasType_idN m)) := by
  change parQ (mkS7 c hc) (1 : QCS7 m) = _
  rw [← mkS7_idN m, parQ_mk]

lemma parLeft_mk {k n : ℕ} {c : Circ} (hc : HasType c n) :
    parLeft k n (mkS7 c hc) = mkS7 (.par (idN k) c) (.par (hasType_idN k) hc) := by
  change parQ (1 : QCS7 k) (mkS7 c hc) = _
  rw [← mkS7_idN k, parQ_mk]

lemma evalQ_parRight {n m : ℕ} (a : QCS7 n) :
    evalQ (parRight n m a) = QMat.kron (evalQ a) (1 : QMat m) := by
  change evalQ (parQ a (1 : QCS7 m)) = _
  rw [evalQ_parQ, map_one]

lemma evalQ_parLeft {k n : ℕ} (a : QCS7 n) :
    evalQ (parLeft k n a) = QMat.kron (1 : QMat k) (evalQ a) := by
  change evalQ (parQ (1 : QCS7 k) a) = _
  rw [evalQ_parQ, map_one]

lemma parRight_one (n : ℕ) (a : QCS7 n) : parRight n 1 a = parR1 n a := rfl

lemma parRight_zero (n : ℕ) (a : QCS7 n) : parRight n 0 a = a := by
  refine Quotient.inductionOn a ?_
  intro x
  change parRight n 0 (mkS7 x.1 x.2) = mkS7 x.1 x.2
  rw [parRight_mk, mkS7_eq_iff]
  exact .prop (.empty_right x.2)

lemma parLeft_zero (n : ℕ) (a : QCS7 n) : castQ (Nat.zero_add n) (parLeft 0 n a) = a := by
  refine Quotient.inductionOn a ?_
  intro x
  change castQ (Nat.zero_add n) (parLeft 0 n (mkS7 x.1 x.2)) = mkS7 x.1 x.2
  rw [parLeft_mk, castQ_mk, mkS7_eq_iff]
  exact .prop (.empty_left x.2)

lemma parRight_succ {n m : ℕ} (a : QCS7 n) :
    parRight n (m + 1) a = parR1 (n + m) (parRight n m a) := by
  change parQ a (1 : QCS7 (m + 1)) = parQ (parQ a (1 : QCS7 m)) (1 : QCS7 1)
  have h := parQ_assoc a (1 : QCS7 m) (1 : QCS7 1)
  rw [parQ_one_one m 1] at h
  exact h.symm

lemma parRight_add {n m1 m2 : ℕ} (a : QCS7 n) :
    castQ (Nat.add_assoc n m1 m2) (parRight (n + m1) m2 (parRight n m1 a)) = parRight n (m1 + m2) a := by
  change castQ (Nat.add_assoc n m1 m2) (parQ (parQ a (1 : QCS7 m1)) (1 : QCS7 m2)) =
    parQ a (1 : QCS7 (m1 + m2))
  rw [parQ_assoc, parQ_one_one]

lemma parLeft_add {k1 k2 n : ℕ} (a : QCS7 n) :
    castQ (Nat.add_assoc k1 k2 n).symm (parLeft k1 (k2 + n) (parLeft k2 n a)) = parLeft (k1 + k2) n a := by
  have h := parQ_assoc (1 : QCS7 k1) (1 : QCS7 k2) a
  rw [parQ_one_one k1 k2] at h
  change castQ (Nat.add_assoc k1 k2 n).symm (parQ (1 : QCS7 k1) (parQ (1 : QCS7 k2) a)) = _
  rw [← h, castQ_symm_apply]
  rfl

lemma parRight_parLeft_assoc {k n m : ℕ} (a : QCS7 n) :
    castQ (Nat.add_assoc k n m) (parRight (k + n) m (parLeft k n a)) = parLeft k (n + m) (parRight n m a) :=
  parQ_assoc (1 : QCS7 k) a (1 : QCS7 m)

lemma parLeft_parR1_eq {k n : ℕ} (a : QCS7 n) :
    parLeft k (n + 1) (parR1 n a) = parR1 (k + n) (parLeft k n a) := by
  have h := parRight_parLeft_assoc (k := k) (n := n) (m := 1) a
  exact h.symm

lemma parLeft_parL1_eq {k n : ℕ} (a : QCS7 n) :
    parLeft k (n + 1) (parL1 n a) = castQ (by omega) (parLeft (k + 1) n a) := by
  refine Quotient.inductionOn a ?_
  intro x
  change parLeft k (n + 1) (parL1 n (mkS7 x.1 x.2)) = castQ (by omega) (parLeft (k + 1) n (mkS7 x.1 x.2))
  rw [parL1_mk, parLeft_mk, parLeft_mk, castQ_mk, mkS7_eq_iff]
  have h3 : QCEqvS7 ((k + 1) + n) (.par (idN k) (.par .id1 x.1)) (.par (.par (idN k) .id1) x.1) :=
    .prop (.symm (.par_assoc (hasType_idN k) .id1 x.2))
  exact s7_cast (by omega) h3

lemma parRight_parLeft_comm {n1 n2 : ℕ} (a : QCS7 n1) (b : QCS7 n2) :
    parRight n1 n2 a * parLeft n1 n2 b = parLeft n1 n2 b * parRight n1 n2 a :=
  parQ_disjoint a b

lemma parRight_inj {n m : ℕ} {a b : QCS7 n} (h : parRight n m a = parRight n m b) : a = b := by
  induction m with
  | zero => simpa [parRight_zero] using h
  | succ m ih =>
    rw [parRight_succ, parRight_succ] at h
    exact ih (parR1_inj h)

lemma parLeft_inj {k n : ℕ} {a b : QCS7 n} (h : parLeft k n a = parLeft k n b) : a = b := by
  refine Quotient.inductionOn₂ a b ?_ h
  intro x y hxy
  change parLeft k n (mkS7 x.1 x.2) = parLeft k n (mkS7 y.1 y.2) at hxy
  rw [parLeft_mk, parLeft_mk, mkS7_eq_iff] at hxy
  exact Quotient.sound (QCEqvS7.canc_left_idN x.2 y.2 hxy)

/-- `qSigma k` and `qSigmaInv k` in `QCS7 (k + 1)` with exact naturality `qSigma k * parR1 k a = parL1 k a * qSigma k`. -/
def qSigma (k : ℕ) : QCS7 (k + 1) := mkS7 (sigma k) (hasType_sigma k)
def qSigmaInv (k : ℕ) : QCS7 (k + 1) := mkS7 (sigmaInv k) (hasType_sigmaInv k)

lemma qSigma_inv_left (k : ℕ) : qSigmaInv k * qSigma k = 1 :=
  (mkS7_eq_iff (.seq (hasType_sigmaInv k) (hasType_sigma k)) (hasType_idN (k + 1))).mpr
    (s7_sigma_hasInv k).1

lemma qSigma_inv_right (k : ℕ) : qSigma k * qSigmaInv k = 1 :=
  (mkS7_eq_iff (.seq (hasType_sigma k) (hasType_sigmaInv k)) (hasType_idN (k + 1))).mpr
    (s7_sigma_hasInv k).2

lemma qSigma_nat {k : ℕ} (a : QCS7 k) : qSigma k * parR1 k a = parL1 k a * qSigma k := by
  refine Quotient.inductionOn a ?_
  intro x
  change qSigma k * parR1 k (mkS7 x.1 x.2) = parL1 k (mkS7 x.1 x.2) * qSigma k
  rw [qSigma, parR1_mk, parL1_mk, mkS7_mul, mkS7_mul, mkS7_eq_iff]
  exact .prop (.swap_nat x.2)

lemma qSigma_conj_parR1 {k : ℕ} (a : QCS7 k) : qSigma k * parR1 k a * qSigmaInv k = parL1 k a := by
  rw [qSigma_nat, mul_assoc, qSigma_inv_right, mul_one]

lemma qSigma_conj_parL1 {k : ℕ} (a : QCS7 k) : qSigmaInv k * parL1 k a * qSigma k = parR1 k a := by
  rw [← qSigma_conj_parR1 a, ← mul_assoc, ← mul_assoc, qSigma_inv_left, one_mul, mul_assoc,
    qSigma_inv_left, mul_one]

lemma qSigma_zero : qSigma 0 = 1 := by
  change mkS7 .id1 .id1 = mkS7 (idN 1) (hasType_idN 1)
  rw [mkS7_eq_iff]
  exact .prop (.symm (.empty_left .id1))

lemma qSigma_one : qSigma 1 = qSwap := by
  change mkS7 (sigma 1) (hasType_sigma 1) = mkS7 .swap .swap
  rw [mkS7_eq_iff]
  exact .prop (.trans (.seq_cong (.par_cong (.symm (.empty_left .id1)) (.refl .id1)) (.empty_right .swap))
    (.id_right .swap))

lemma qSigma_succ (k : ℕ) :
    qSigma (k + 1) = castQ (Nat.add_comm 2 k) (parRight 2 k qSwap) * parL1 (k + 1) (qSigma k) := by
  rw [qSigma, qSwap, parRight_mk, castQ_mk, qSigma, parL1_mk, mkS7_mul]
  rfl

/-- `qSwap02`, `qCNOT`, and `qMcZAnc k` shorthands in `QCS7`. -/
def qSwap02 : QCS7 3 := mkS7 swap02 hasType_swap02
def qCNOT : QCS7 2 := mkS7 CNOT hasType_CNOT
def qMcZAnc (k : ℕ) : QCS7 (k + 1) := mkS7 (mcZ_anc k) (hasType_mcZ_anc k)

lemma qSwap02_def : qSwap02 = parR1 2 qSwap * parL1 2 qSwap * parR1 2 qSwap := by
  rw [qSwap02, qSwap, parR1_mk, parL1_mk]
  simp only [swap02, chain, List.foldl, mkS7_seq, mul_assoc]

lemma qSwap02_sq : qSwap02 * qSwap02 = 1 := by
  have h01 : parR1 2 qSwap * parR1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  have h12 : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  rw [qSwap02_def]
  calc (parR1 2 qSwap * parL1 2 qSwap * parR1 2 qSwap) * (parR1 2 qSwap * parL1 2 qSwap * parR1 2 qSwap)
      = parR1 2 qSwap * parL1 2 qSwap * (parR1 2 qSwap * parR1 2 qSwap) * parL1 2 qSwap * parR1 2 qSwap := by
        simp only [mul_assoc]
    _ = parR1 2 qSwap * (parL1 2 qSwap * parL1 2 qSwap) * parR1 2 qSwap := by rw [h01, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [h12, mul_one, h01]

lemma qSwap02_braid :
    parR1 2 qSwap * parL1 2 qSwap * parR1 2 qSwap = parL1 2 qSwap * parR1 2 qSwap * parL1 2 qSwap := by
  have h := qSigma2_nat qSwap
  have h12 : parL1 2 qSwap * parL1 2 qSwap = 1 := by rw [← map_mul, qSwap_sq, map_one]
  calc parR1 2 qSwap * parL1 2 qSwap * parR1 2 qSwap
      = (parR1 2 qSwap * parL1 2 qSwap * parR1 2 qSwap) * (parL1 2 qSwap * parL1 2 qSwap) := by rw [h12, mul_one]
    _ = (parL1 2 qSwap * parR1 2 qSwap * parL1 2 qSwap) * parL1 2 qSwap * parL1 2 qSwap := by
        rw [← mul_assoc, h]
    _ = parL1 2 qSwap * parR1 2 qSwap * parL1 2 qSwap := by rw [mul_assoc, h12, mul_one]

lemma qCNOT_def : qCNOT = parQ1 1 qH * qCZ * parQ1 1 qH := by
  rw [qCNOT, ← mkS7_id1, qH, qCZ, parQ1_mk]
  simp only [CNOT, chain, List.foldl, mkS7_seq, mul_assoc]

lemma qCNOT_sq : qCNOT * qCNOT = 1 := by
  have hH1 : parQ1 1 qH * parQ1 1 qH = 1 := by rw [← parQ1_mul, one_mul, qH_sq, parQ1_one_one]
  rw [qCNOT_def]
  calc (parQ1 1 qH * qCZ * parQ1 1 qH) * (parQ1 1 qH * qCZ * parQ1 1 qH)
      = parQ1 1 qH * qCZ * (parQ1 1 qH * parQ1 1 qH) * qCZ * parQ1 1 qH := by simp only [mul_assoc]
    _ = parQ1 1 qH * (qCZ * qCZ) * parQ1 1 qH := by rw [hH1, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [qCZ_sq, mul_one, hH1]

lemma qMcZAnc_two : qMcZAnc 2 = parR1 2 qCZ := by
  rw [qMcZAnc, qCZ, parR1_mk]; rfl

lemma qMcZAnc_succ3 (k : ℕ) :
    qMcZAnc (k + 3) =
      (parLeft (k + 1) 3 qSwap02 * parR1 (k + 3) (qMcZAnc (k + 2)) * parLeft (k + 1) 3 qSwap02) *
      parLeft (k + 1) 3 qMcXZ2 *
      (parLeft (k + 1) 3 qSwap02 * parR1 (k + 3) (qMcZAnc (k + 2)) * parLeft (k + 1) 3 qSwap02) *
      parLeft (k + 1) 3 qMcZX2 := by
  rw [qMcZAnc, qSwap02, qMcZAnc, qMcXZ2, qMcZX2, parLeft_mk, parLeft_mk, parLeft_mk, parR1_mk]
  simp only [mcZ_anc, chain, List.foldl, mkS7_seq, mul_assoc]

@[simp] lemma evalQ_qMcZAnc (k : ℕ) : evalQ (qMcZAnc k) = matMcZAnc k :=
  evalMat_mcZ_anc k

@[simp] lemma evalQ_qMcZX2 : evalQ qMcZX2 = matMcZX2 := evalMat_mcZX2
@[simp] lemma evalQ_qMcXZ2 : evalQ qMcXZ2 = matMcXZ2 := evalMat_mcXZ2
@[simp] lemma evalQ_qSwap02 : evalQ qSwap02 = matSwap02 := evalMat_swap02
@[simp] lemma evalQ_qSwap : evalQ qSwap = QMat.matSwap := rfl
@[simp] lemma evalQ_qCZ : evalQ qCZ = QMat.matCZ := rfl
@[simp] lemma evalQ_qCH : evalQ qCH = QMat.matCH := rfl
@[simp] lemma evalQ_qH : evalQ qH = QMat.matH := rfl
@[simp] lemma evalQ_qZ : evalQ qZ = QMat.matZ := rfl

lemma evalQ_qCNOT : evalQ qCNOT = QMat.kron (1 : QMat 1) QMat.matH * QMat.matCZ * QMat.kron (1 : QMat 1) QMat.matH := by
  rw [qCNOT_def, map_mul, map_mul, evalQ_parQ (1 : QCS7 1) qH, map_one, evalQ_qH, evalQ_qCZ]

/-- `8 × 8` block-diagonal matrix on `m + 3` qubits indexed by the top `m` bits (`x / 8`). -/
def block8 (m : ℕ) (f : Fin (2 ^ m) → QMat 3) : QMat (m + 3) :=
  Matrix.of fun i j =>
    let pi := (QMat.splitEquiv m 3).symm i
    let pj := (QMat.splitEquiv m 3).symm j
    if pi.1 = pj.1 then f pi.1 pi.2 pj.2 else 0

lemma block8_mul {m : ℕ} (f g : Fin (2 ^ m) → QMat 3) :
    block8 m f * block8 m g = block8 m (fun q => f q * g q) := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply]
  simp only [block8, Matrix.of_apply]
  set pi := (QMat.splitEquiv m 3).symm i
  set pj := (QMat.splitEquiv m 3).symm j
  let F : Fin (2 ^ m) × Fin (2 ^ 3) → QSqrt2 := fun p =>
    (if pi.1 = p.1 then f pi.1 pi.2 p.2 else 0) *
    (if p.1 = pj.1 then g p.1 p.2 pj.2 else 0)
  have hsum : (∑ x : Fin (2 ^ (m + 3)),
      (if pi.1 = ((QMat.splitEquiv m 3).symm x).1
       then f pi.1 pi.2 ((QMat.splitEquiv m 3).symm x).2
       else 0) *
      (if ((QMat.splitEquiv m 3).symm x).1 = pj.1
       then g ((QMat.splitEquiv m 3).symm x).1 ((QMat.splitEquiv m 3).symm x).2 pj.2
       else 0)) = ∑ p : Fin (2 ^ m) × Fin (2 ^ 3), F p := by
    refine (Fintype.sum_equiv (QMat.splitEquiv m 3) F _ ?_).symm
    intro p; simp [F]
  rw [hsum, Fintype.sum_prod_type]
  by_cases hq : pi.1 = pj.1
  · simp only [hq, ↓reduceIte]
    have hinner : ∀ q : Fin (2 ^ m),
        (∑ r : Fin (2 ^ 3), F (q, r)) =
        if q = pj.1 then (f pj.1 * g pj.1) pi.2 pj.2 else 0 := by
      intro q
      by_cases hqp : q = pj.1
      · subst hqp; simp [F, hq, Matrix.mul_apply]
      · simp [F, hq, hqp]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq']
    simp
  · simp only [hq, ↓reduceIte]
    apply Finset.sum_eq_zero; intro q _
    apply Finset.sum_eq_zero; intro r _
    dsimp only [F]
    by_cases h1 : pi.1 = q
    · have h2 : q ≠ pj.1 := by rw [← h1]; exact hq
      simp [h1, h2]
    · simp [h1]

lemma kron_one_eq_block8 {m : ℕ} (B : QMat 3) :
    QMat.kron (1 : QMat m) B = block8 m (fun _ => B) := by
  apply Matrix.ext; intro i j
  rw [QMat.kron_apply, block8, Matrix.of_apply]
  by_cases h : ((QMat.splitEquiv m 3).symm i).1 = ((QMat.splitEquiv m 3).symm j).1 <;>
    simp [Matrix.one_apply, h]

lemma matMcZAnc_kron_id1_eq_block4 (m : ℕ) :
    QMat.kron (matMcZAnc m) (1 : QMat 1) =
    block4 m (fun q => if q.val = 2 ^ m - 1 then (-1 : QMat 2) else 1) := by
  apply Matrix.ext; intro i j
  simp only [QMat.kron, block4, Matrix.of_apply, matMcZAnc, Matrix.one_apply, QMat.splitEquiv,
    Equiv.coe_fn_symm_mk, show (2 : ℕ) ^ 2 = 4 by norm_num, pow_one, Fin.ext_iff]
  by_cases hq : i.val / 4 = j.val / 4
  · simp only [hq.symm, ↓reduceIte]
    by_cases hmod : i.val % 4 = j.val % 4
    · have h1 : i.val / 2 = j.val / 2 := by omega
      have h2 : i.val % 2 = j.val % 2 := by omega
      have hdivj : j.val / 2 / 2 = i.val / 4 := by omega
      by_cases htop : i.val / 4 = 2 ^ m - 1
      · simp [h1, h2, hmod, htop, hdivj, Matrix.neg_apply]
      · simp [h1, h2, htop, hdivj, Matrix.one_apply, hmod]
    · have hne : ¬ (i.val / 2 = j.val / 2 ∧ i.val % 2 = j.val % 2) := by omega
      have hL : (if i.val / 2 = j.val / 2 then if i.val / 2 / 2 = 2 ^ m - 1 then (-1 : QSqrt2) else 1 else 0) *
                (if i.val % 2 = j.val % 2 then 1 else 0) = 0 := by
        by_cases h1 : i.val / 2 = j.val / 2
        · have h2 : i.val % 2 ≠ j.val % 2 := fun h2 => hne ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [hL]
      have hne4 : (⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) ≠
                  ⟨j.val % 4, Nat.mod_lt _ (by norm_num)⟩ := by
        intro he; exact hmod (congrArg Fin.val he)
      by_cases htop : i.val / 4 = 2 ^ m - 1
      · simp [htop, hne4, Matrix.neg_apply]
      · simp [htop, hne4]
  · have h1 : i.val / 2 ≠ j.val / 2 := by omega
    simp [hq, h1]

lemma matMcZAnc_succ_kron_id1_eq_block8 (m : ℕ) :
    QMat.kron (matMcZAnc (m + 1)) (1 : QMat 1) =
    block8 m (fun q => if q.val = 2 ^ m - 1 then QMat.kron QMat.matZ (1 : QMat 2) else 1) := by
  apply Matrix.ext; intro i j
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  simp only [QMat.kron, block8, Matrix.of_apply, matMcZAnc, Matrix.one_apply, QMat.splitEquiv,
    Equiv.coe_fn_symm_mk, show (2 : ℕ) ^ 3 = 8 by norm_num, show (2 : ℕ) ^ 2 = 4 by norm_num,
    pow_one, Fin.ext_iff]
  by_cases hq : i.val / 8 = j.val / 8
  · simp only [hq.symm, ↓reduceIte]
    by_cases htop : i.val / 2 ^ 3 = 2 ^ m - 1
    · simp only [htop, ↓reduceIte, Matrix.of_apply]
      have htop8 : i.val / 8 = 2 ^ m - 1 := by simpa using htop
      by_cases hmod : i.val % 8 = j.val % 8
      · have h1 : i.val / 2 = j.val / 2 := by omega
        have h2 : i.val % 2 = j.val % 2 := by omega
        have h4 : i.val % 8 % 4 = j.val % 8 % 4 := by omega
        simp only [h1, h2, h4, ↓reduceIte, mul_one]
        by_cases hbit : j.val % 8 / 4 = 1
        · have hd : j.val / 2 / 2 = 2 ^ (m + 1) - 1 := by omega
          have hbit_i : i.val % 8 / 4 = 1 := by omega
          simp [hd, hbit, hbit_i, QMat.matZ]
        · have hbit0 : j.val % 8 / 4 = 0 := by omega
          have hbit0_i : i.val % 8 / 4 = 0 := by omega
          have hd : j.val / 2 / 2 ≠ 2 ^ (m + 1) - 1 := by omega
          simp [hd, hbit0, hbit0_i, QMat.matZ]
      · have hne : ¬ (i.val / 2 = j.val / 2 ∧ i.val % 2 = j.val % 2) := by omega
        have hL : (if i.val / 2 = j.val / 2 then if i.val / 2 / 2 = 2 ^ (m + 1) - 1 then (-1 : QSqrt2) else 1 else 0) *
                  (if i.val % 2 = j.val % 2 then 1 else 0) = 0 := by
          by_cases h1 : i.val / 2 = j.val / 2
          · have h2 : i.val % 2 ≠ j.val % 2 := fun h2 => hne ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
        rw [hL]
        by_cases h4 : i.val % 4 = j.val % 4
        · have ha : i.val % 8 / 4 < 2 := by omega
          have hb : j.val % 8 / 4 < 2 := by omega
          have h4ne : i.val % 8 / 4 ≠ j.val % 8 / 4 := by omega
          have hZ0 : ∀ x y : Fin 2, x ≠ y → QMat.matZ x y = 0 := by
            intro x y hxy; fin_cases x <;> fin_cases y <;> first | contradiction | rfl
          have hne_fin : (⟨i.val % 8 / 4, ha⟩ : Fin 2) ≠ ⟨j.val % 8 / 4, hb⟩ :=
            fun he => h4ne (congrArg Fin.val he)
          simp [hZ0 _ _ hne_fin]
        · simp [h4]
    · simp only [htop, ↓reduceIte, Matrix.one_apply, Fin.ext_iff]
      have htop8 : i.val / 8 ≠ 2 ^ m - 1 := by simpa using htop
      by_cases hmod : i.val % 8 = j.val % 8
      · have h1 : i.val / 2 = j.val / 2 := by omega
        have h2 : i.val % 2 = j.val % 2 := by omega
        have hd : j.val / 2 / 2 ≠ 2 ^ (m + 1) - 1 := by omega
        simp [h1, h2, hd, hmod]
      · have hne : ¬ (i.val / 2 = j.val / 2 ∧ i.val % 2 = j.val % 2) := by omega
        by_cases h1 : i.val / 2 = j.val / 2
        · have h2 : i.val % 2 ≠ j.val % 2 := fun h2 => hne ⟨h1, h2⟩
          simp [h1, h2, hmod]
        · simp [h1, hmod]
  · have h1 : i.val / 2 ≠ j.val / 2 := by omega
    simp [hq, h1]

lemma matMcZAnc_mul_self (k : ℕ) : matMcZAnc k * matMcZAnc k = 1 := by
  apply Matrix.ext; intro i j
  rw [matMcZAnc, QMat.diag_mul_apply]
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> norm_num
  · simp [hij]

lemma block4_one (m : ℕ) : block4 m (fun _ => (1 : QMat 2)) = (1 : QMat (m + 2)) := by
  rw [← kron_one_eq_block4]
  apply Matrix.ext; intro i j
  rw [QMat.kron_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : (QMat.splitEquiv m 2).symm i ≠ (QMat.splitEquiv m 2).symm j :=
      fun he => h ((QMat.splitEquiv m 2).symm.injective he)
    by_cases h1 : ((QMat.splitEquiv m 2).symm i).1 = ((QMat.splitEquiv m 2).symm j).1
    · have h2 : ((QMat.splitEquiv m 2).symm i).2 ≠ ((QMat.splitEquiv m 2).symm j).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      simp [h, h1, h2]
    · simp [h, h1]

lemma block8_one (m : ℕ) : block8 m (fun _ => (1 : QMat 3)) = (1 : QMat (m + 3)) := by
  rw [← kron_one_eq_block8]
  apply Matrix.ext; intro i j
  rw [QMat.kron_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : (QMat.splitEquiv m 3).symm i ≠ (QMat.splitEquiv m 3).symm j :=
      fun he => h ((QMat.splitEquiv m 3).symm.injective he)
    by_cases h1 : ((QMat.splitEquiv m 3).symm i).1 = ((QMat.splitEquiv m 3).symm j).1
    · have h2 : ((QMat.splitEquiv m 3).symm i).2 ≠ ((QMat.splitEquiv m 3).symm j).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      simp [h, h1, h2]
    · simp [h, h1]

lemma evalQ_parQ1 (a b : QCS7 1) : evalQ (parQ1 a b) = QMat.kron (evalQ a) (evalQ b) :=
  evalQ_parQ a b

/-- Helper: `CompleteAtS7 (n + 1)` implies `CompleteAtS7 n` (via `(Canc)`). -/
lemma CompleteAtS7.down {n : ℕ} (h : CompleteAtS7 (n + 1)) : CompleteAtS7 n := by
  intro c1 c2 h1 h2 hsem
  have h1' : HasType (.par c1 .id1) (n + 1) := .par h1 .id1
  have h2' : HasType (.par c2 .id1) (n + 1) := .par h2 .id1
  have hsem' : evalMat (.par c1 .id1) (n + 1) = evalMat (.par c2 .id1) (n + 1) := by
    rw [evalMat_par h1 .id1, evalMat_par h2 .id1, hsem]
  exact .canc h1 h2 (h _ _ h1' h2' hsem')

/-! #### Section 5.2: Fast `FunRepresents` Library & Direct Proof of the 5-Qubit `W`-Identity -/

private lemma dyadic2_one_toQ : Dyadic2.one.toQSqrt2 = 1 := by
  ext <;> norm_num [Dyadic2.one, Dyadic2.toQSqrt2]

private lemma dyadic2_negOne_toQ : Dyadic2.negOne.toQSqrt2 = -1 := by
  ext <;> norm_num [Dyadic2.negOne, Dyadic2.toQSqrt2]

private lemma dyadic2_zero_toQ : Dyadic2.zero.toQSqrt2 = 0 := by
  ext <;> norm_num [Dyadic2.zero, Dyadic2.toQSqrt2]

private lemma rep_evalQ_parR1 {n : ℕ} {F : FunMat} {a : QCS7 n}
    (h : FunRepresents F (evalQ a)) :
    FunRepresents (kronF 2 F idF) (evalQ (parR1 n a)) := by
  rw [evalQ_parR1]
  have h' : FunRepresents (kronF (2 ^ 1) F idF) (QMat.kron (evalQ a) (1 : QMat 1)) :=
    FunRepresents.kron h (FunRepresents.one 2)
  simpa [pow_one] using h'

private lemma rep_evalQ_parL1 {n : ℕ} {F : FunMat} {a : QCS7 n}
    (h : FunRepresents F (evalQ a)) :
    FunRepresents (kronF (2 ^ n) idF F) (evalQ (parL1 n a)) := by
  rw [evalQ_parL1]
  exact FunRepresents.ofArity (Nat.add_comm 1 n) (FunRepresents.kron (FunRepresents.one 2) h)

private lemma rep_evalQ_parQ1 {F1 F2 : FunMat} {a b : QCS7 1}
    (h1 : FunRepresents F1 (evalQ a)) (h2 : FunRepresents F2 (evalQ b)) :
    FunRepresents (kronF 2 F1 F2) (evalQ (parQ1 a b)) := by
  rw [evalQ_parQ1]
  have h' := FunRepresents.kron h1 h2
  simpa [pow_one] using h'

private lemma rep_evalQ_mul {n : ℕ} {F1 F2 : FunMat} {a b : QCS7 n}
    (h1 : FunRepresents F1 (evalQ a)) (h2 : FunRepresents F2 (evalQ b)) :
    FunRepresents (mulF (2 ^ n) F1 F2) (evalQ (a * b)) := by
  rw [map_mul]; exact h1.mul h2

private lemma rep_evalQ_one (n : ℕ) : FunRepresents idF (evalQ (1 : QCS7 n)) := by
  rw [map_one]; exact FunRepresents.one (2 ^ n)

/-- O(1) left multiplication by a permutation matrix `P_{i,j} = δ_{i, σ j}` with inverse `σi`. -/
private lemma rep_mul_perm_left {n : ℕ} {σ σi : ℕ → ℕ} {A : FunMat} {P a : QCS7 n}
    (hσi_lt : ∀ i < 2 ^ n, σi i < 2 ^ n)
    (hσ_left : ∀ i < 2 ^ n, σi (σ i) = i)
    (hσ_right : ∀ i < 2 ^ n, σ (σi i) = i)
    (hP : FunRepresents (fun i j => if i == σ j then Dyadic2.one else Dyadic2.zero) (evalQ P))
    (hA : FunRepresents A (evalQ a)) :
    FunRepresents (fun i j => A (σi i) j) (evalQ (P * a)) := by
  intro i j
  rw [map_mul, Matrix.mul_apply]
  let k0 : Fin (2 ^ n) := ⟨σi i.val, hσi_lt i.val i.isLt⟩
  rw [Finset.sum_eq_single k0]
  · rw [← hP i k0, ← hA k0 j]
    have h1 : (i.val == σ (σi i.val)) = true := beq_iff_eq.mpr (hσ_right i.val i.isLt).symm
    simp only [k0, h1, ↓reduceIte, dyadic2_one_toQ, one_mul]
  · intro k _ hne
    rw [← hP i k]
    have hneq : i.val ≠ σ k.val := by
      intro he; apply hne; ext; dsimp [k0]; rw [he, hσ_left k.val k.isLt]
    simp [beq_eq_false_iff_ne.mpr hneq]
  · intro h; exact absurd (Finset.mem_univ k0) h

/-- O(1) right multiplication by a permutation matrix `P_{i,j} = δ_{i, σ j}`. -/
private lemma rep_mul_perm_right {n : ℕ} {σ : ℕ → ℕ} {A : FunMat} {a P : QCS7 n}
    (hσ_lt : ∀ j < 2 ^ n, σ j < 2 ^ n)
    (hA : FunRepresents A (evalQ a))
    (hP : FunRepresents (fun i j => if i == σ j then Dyadic2.one else Dyadic2.zero) (evalQ P)) :
    FunRepresents (fun i j => A i (σ j)) (evalQ (a * P)) := by
  intro i j
  rw [map_mul, Matrix.mul_apply]
  let k0 : Fin (2 ^ n) := ⟨σ j.val, hσ_lt j.val j.isLt⟩
  rw [Finset.sum_eq_single k0]
  · rw [← hA i k0, ← hP k0 j]
    simp only [k0, beq_self_eq_true, ↓reduceIte, dyadic2_one_toQ, mul_one]
  · intro k _ hne
    rw [← hP k j]
    have hneq : k.val ≠ σ j.val := fun he => hne (Fin.ext he)
    simp [beq_eq_false_iff_ne.mpr hneq]
  · intro h; exact absurd (Finset.mem_univ k0) h

/-- O(1) conjugation `P * a * P` by an involutive permutation `σ`. -/
private lemma rep_conj_invol {n : ℕ} {σ : ℕ → ℕ} {A : FunMat} {P a : QCS7 n}
    (hσ_lt : ∀ i < 2 ^ n, σ i < 2 ^ n)
    (hσ_inv : ∀ i < 2 ^ n, σ (σ i) = i)
    (hP : FunRepresents (fun i j => if i == σ j then Dyadic2.one else Dyadic2.zero) (evalQ P))
    (hA : FunRepresents A (evalQ a)) :
    FunRepresents (fun i j => A (σ i) (σ j)) (evalQ (P * a * P)) :=
  rep_mul_perm_right hσ_lt (rep_mul_perm_left hσ_lt hσ_inv hσ_inv hP hA) hP

/-- O(1) left multiplication by a diagonal matrix `D_{i,j} = δ_{i,j} d(i)`. -/
private lemma rep_mul_diag_left {n : ℕ} {d : ℕ → Dyadic2} {A : FunMat} {D a : QCS7 n}
    (hD : FunRepresents (fun i j => if i == j then d i else Dyadic2.zero) (evalQ D))
    (hA : FunRepresents A (evalQ a)) :
    FunRepresents (fun i j => Dyadic2.mul (d i) (A i j)) (evalQ (D * a)) := by
  intro i j
  rw [map_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · rw [← hD i i, ← hA i j, Dyadic2.toQSqrt2_mul]
    simp only [beq_self_eq_true, ↓reduceIte]
  · intro k _ hne
    rw [← hD i k]
    have hneq : i.val ≠ k.val := fun he => hne (Fin.ext he.symm)
    simp [beq_eq_false_iff_ne.mpr hneq]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- O(1) right multiplication by a diagonal matrix `D_{i,j} = δ_{i,j} d(j)`. -/
private lemma rep_mul_diag_right {n : ℕ} {d : ℕ → Dyadic2} {A : FunMat} {a D : QCS7 n}
    (hA : FunRepresents A (evalQ a))
    (hD : FunRepresents (fun i j => if i == j then d i else Dyadic2.zero) (evalQ D)) :
    FunRepresents (fun i j => Dyadic2.mul (A i j) (d j)) (evalQ (a * D)) := by
  intro i j
  rw [map_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [← hA i j, ← hD j j, Dyadic2.toQSqrt2_mul]
    simp only [beq_self_eq_true, ↓reduceIte]
  · intro k _ hne
    rw [← hD k j]
    have hneq : k.val ≠ j.val := fun he => hne (Fin.ext he)
    simp [beq_eq_false_iff_ne.mpr hneq]
  · intro h; exact absurd (Finset.mem_univ j) h

private def matSwap02F (i j : ℕ) : Dyadic2 :=
  if i == swap02Idx j then Dyadic2.one else Dyadic2.zero

private def matCZ02F (i j : ℕ) : Dyadic2 :=
  if i == j then (if i / 4 == 1 && i % 2 == 1 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero

private def matMcZX2F (i j : ℕ) : Dyadic2 :=
  if i == 6 && j == 7 then Dyadic2.one
  else if i == 7 && j == 6 then Dyadic2.negOne
  else if i < 6 && i == j then Dyadic2.one
  else Dyadic2.zero

private def matMcXZ2F (i j : ℕ) : Dyadic2 :=
  if i == 7 && j == 6 then Dyadic2.one
  else if i == 6 && j == 7 then Dyadic2.negOne
  else if i < 6 && i == j then Dyadic2.one
  else Dyadic2.zero

private def matMcZAnc3D (i : ℕ) : Dyadic2 :=
  if i / 2 == 7 then Dyadic2.negOne else Dyadic2.one

private def matMcZAnc3F (i j : ℕ) : Dyadic2 :=
  if i == j then matMcZAnc3D i else Dyadic2.zero

private def matCNOTF (i j : ℕ) : Dyadic2 :=
  if i == (if j / 2 == 1 then j ^^^ 1 else j) then Dyadic2.one else Dyadic2.zero

private lemma rep_matSwap02 : FunRepresents matSwap02F (evalQ qSwap02) := by
  rw [evalQ_qSwap02]; intro i j
  fin_cases i <;> fin_cases j <;>
    (ext <;> norm_num [matSwap02F, matSwap02, swap02Idx, Dyadic2.one, Dyadic2.zero, Dyadic2.toQSqrt2])

private lemma rep_matCZ02 : FunRepresents matCZ02F (evalQ qCZ02) := by
  have he : evalQ qCZ02 = matCZ02 := evalMat_CZ_02
  rw [he]; intro i j
  fin_cases i <;> fin_cases j <;>
    (ext <;> norm_num [matCZ02F, matCZ02, cz02Diag, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero, Dyadic2.toQSqrt2])

private lemma rep_matMcZX2 : FunRepresents matMcZX2F (evalQ qMcZX2) := by
  rw [evalQ_qMcZX2]; intro i j
  fin_cases i <;> fin_cases j <;>
    (ext <;> norm_num [matMcZX2F, matMcZX2, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero, Dyadic2.toQSqrt2])

private lemma rep_matMcXZ2 : FunRepresents matMcXZ2F (evalQ qMcXZ2) := by
  rw [evalQ_qMcXZ2]; intro i j
  fin_cases i <;> fin_cases j <;>
    (ext <;> norm_num [matMcXZ2F, matMcXZ2, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero, Dyadic2.toQSqrt2])

private lemma rep_matMcZAnc3 : FunRepresents matMcZAnc3F (evalQ (qMcZAnc 3)) := by
  rw [evalQ_qMcZAnc]; intro i j
  change (matMcZAnc3F i.val j.val).toQSqrt2 =
    if i = j then (if i.val / 2 = 2 ^ 3 - 1 then -1 else 1) else 0
  by_cases h : i = j
  · subst h
    simp only [matMcZAnc3F, matMcZAnc3D, beq_self_eq_true, ↓reduceIte, show 2 ^ 3 - 1 = 7 by norm_num]
    by_cases h7 : i.val / 2 = 7
    · simp only [h7, beq_self_eq_true, ↓reduceIte, dyadic2_negOne_toQ]
    · simp only [h7, beq_eq_false_iff_ne.mpr h7, Bool.false_eq_true, ↓reduceIte, dyadic2_one_toQ]
  · have hne : (i.val == j.val) = false := beq_eq_false_iff_ne.mpr (fun he => h (Fin.ext he))
    simp [matMcZAnc3F, h, hne]

private lemma rep_matCNOT : FunRepresents matCNOTF (evalQ qCNOT) := by
  have h1 : FunRepresents (mulF 4 (mulF 4 (kronF 2 idF matHF) matCZF) (kronF 2 idF matHF)) (evalQ qCNOT) := by
    rw [qCNOT_def]
    exact rep_evalQ_mul (rep_evalQ_mul (rep_evalQ_parQ1 (rep_evalQ_one 1) rep_matH) rep_matCZ)
      (rep_evalQ_parQ1 (rep_evalQ_one 1) rep_matH)
  exact FunRepresents.of_funBeq h1 (by decide)

-- Compact 4-qubit permutation functions, diagonal functions, and FunMats (zero nested mulF 16!)
private def sw01_4P (j : ℕ) : ℕ := (j / 4 % 2) * 8 + (j / 8) * 4 + j % 4
private def sw12_4P (j : ℕ) : ℕ := (j / 8) * 8 + (j % 4 / 2) * 4 + (j / 4 % 2) * 2 + j % 2
private def sw02_4P (j : ℕ) : ℕ := (j % 4 / 2) * 8 + (j / 4 % 2) * 4 + (j / 8) * 2 + j % 2
private def sw13_4P (j : ℕ) : ℕ := (j / 8) * 8 + (j % 2) * 4 + (j % 4 / 2) * 2 + (j / 4 % 2)
private def sw23_4P (j : ℕ) : ℕ := (j / 4) * 4 + (j % 2) * 2 + (j / 2 % 2)
private def sw03_4P (j : ℕ) : ℕ := (j % 2) * 8 + (j / 4 % 2) * 4 + (j / 2 % 2) * 2 + j / 8
private def cnot03_4P (j : ℕ) : ℕ := if j / 8 == 1 then j ^^^ 1 else j
private def cnot30_4P (j : ℕ) : ℕ := if j % 2 == 1 then j ^^^ 8 else j
private def cnot23_4P (j : ℕ) : ℕ := if j / 2 % 2 == 1 then j ^^^ 1 else j
private def sig3_4P (j : ℕ) : ℕ := (j % 2) * 8 + j / 2
private def sig3i_4P (j : ℕ) : ℕ := (j % 8) * 2 + j / 8

private def CZ03_4D (i : ℕ) : Dyadic2 := if i / 8 == 1 && i % 2 == 1 then Dyadic2.negOne else Dyadic2.one
private def Astar_4D (i : ℕ) : Dyadic2 := if i % 8 == 7 then Dyadic2.negOne else Dyadic2.one

private def sw02_4F (i j : ℕ) : Dyadic2 := if i == sw02_4P j then Dyadic2.one else Dyadic2.zero
private def sw23_4F (i j : ℕ) : Dyadic2 := if i == sw23_4P j then Dyadic2.one else Dyadic2.zero
private def sw03_4F (i j : ℕ) : Dyadic2 := if i == sw03_4P j then Dyadic2.one else Dyadic2.zero
private def CZ03_4F (i j : ℕ) : Dyadic2 := if i == j then CZ03_4D i else Dyadic2.zero
private def CNOT03_4F (i j : ℕ) : Dyadic2 := if i == cnot03_4P j then Dyadic2.one else Dyadic2.zero
private def CNOT30_4F (i j : ℕ) : Dyadic2 := if i == cnot30_4P j then Dyadic2.one else Dyadic2.zero
private def Astar_4F (i j : ℕ) : Dyadic2 := if i == j then Astar_4D i else Dyadic2.zero
private def sig3_4F (i j : ℕ) : Dyadic2 := if i == sig3_4P j then Dyadic2.one else Dyadic2.zero

private def H0_4F (i j : ℕ) : Dyadic2 := kronF 8 matHF idF i j
private def H2_4F (i j : ℕ) : Dyadic2 := kronF 4 idF (kronF 2 matHF idF) i j
private def H3_4F (i j : ℕ) : Dyadic2 := kronF 4 idF (kronF 2 idF matHF) i j
private def mcZX2_012F (i j : ℕ) : Dyadic2 := kronF 2 matMcZX2F idF i j
private def mcXZ2_012F (i j : ℕ) : Dyadic2 := kronF 2 matMcXZ2F idF i j
private def mcZX2_013F (i j : ℕ) : Dyadic2 :=
  if i == 12 && j == 13 then Dyadic2.one
  else if i == 13 && j == 12 then Dyadic2.negOne
  else if i == 14 && j == 15 then Dyadic2.one
  else if i == 15 && j == 14 then Dyadic2.negOne
  else if i < 12 && i == j then Dyadic2.one
  else Dyadic2.zero

private lemma sw01_4P_lt : ∀ i < 2 ^ 4, sw01_4P i < 2 ^ 4 := by decide
private lemma sw01_4P_inv : ∀ i < 2 ^ 4, sw01_4P (sw01_4P i) = i := by decide
private lemma sw12_4P_lt : ∀ i < 2 ^ 4, sw12_4P i < 2 ^ 4 := by decide
private lemma sw12_4P_inv : ∀ i < 2 ^ 4, sw12_4P (sw12_4P i) = i := by decide
private lemma sw02_4P_lt : ∀ i < 2 ^ 4, sw02_4P i < 2 ^ 4 := by decide
private lemma sw02_4P_inv : ∀ i < 2 ^ 4, sw02_4P (sw02_4P i) = i := by decide
private lemma sw13_4P_lt : ∀ i < 2 ^ 4, sw13_4P i < 2 ^ 4 := by decide
private lemma sw13_4P_inv : ∀ i < 2 ^ 4, sw13_4P (sw13_4P i) = i := by decide
private lemma sw23_4P_lt : ∀ i < 2 ^ 4, sw23_4P i < 2 ^ 4 := by decide
private lemma sw23_4P_inv : ∀ i < 2 ^ 4, sw23_4P (sw23_4P i) = i := by decide
private lemma sw03_4P_lt : ∀ i < 2 ^ 4, sw03_4P i < 2 ^ 4 := by decide
private lemma sw03_4P_inv : ∀ i < 2 ^ 4, sw03_4P (sw03_4P i) = i := by decide
private lemma cnot03_4P_lt : ∀ i < 2 ^ 4, cnot03_4P i < 2 ^ 4 := by decide
private lemma cnot03_4P_inv : ∀ i < 2 ^ 4, cnot03_4P (cnot03_4P i) = i := by decide
private lemma cnot30_4P_lt : ∀ i < 2 ^ 4, cnot30_4P i < 2 ^ 4 := by decide
private lemma cnot30_4P_inv : ∀ i < 2 ^ 4, cnot30_4P (cnot30_4P i) = i := by decide
private lemma cnot23_4P_lt : ∀ i < 2 ^ 4, cnot23_4P i < 2 ^ 4 := by decide
private lemma cnot23_4P_inv : ∀ i < 2 ^ 4, cnot23_4P (cnot23_4P i) = i := by decide
private lemma sig3i_4P_lt : ∀ i < 2 ^ 4, sig3i_4P i < 2 ^ 4 := by decide
private lemma sig3_4P_left : ∀ i < 2 ^ 4, sig3i_4P (sig3_4P i) = i := by decide
private lemma sig3_4P_right : ∀ i < 2 ^ 4, sig3_4P (sig3i_4P i) = i := by decide

private lemma rep_sw02_4 : FunRepresents sw02_4F (evalQ (parR1 3 qSwap02)) :=
  FunRepresents.of_funBeq (rep_evalQ_parR1 rep_matSwap02) (by decide)

private lemma rep_sw23_4 : FunRepresents sw23_4F (evalQ (parL1 3 (parL1 2 qSwap))) :=
  FunRepresents.of_funBeq (rep_evalQ_parL1 (rep_evalQ_parL1 rep_matSwap)) (by decide)

private lemma rep_sw03_4 :
    FunRepresents sw03_4F (evalQ (parL1 3 (parL1 2 qSwap) * parR1 3 qSwap02 * parL1 3 (parL1 2 qSwap))) :=
  FunRepresents.of_funBeq (rep_conj_invol sw23_4P_lt sw23_4P_inv rep_sw23_4 rep_sw02_4) (by decide)

private lemma rep_H0_4 : FunRepresents H0_4F (evalQ (parR1 3 (parR1 2 (parQ1 qH 1)))) :=
  FunRepresents.of_funBeq
    (rep_evalQ_parR1 (rep_evalQ_parR1 (rep_evalQ_parQ1 rep_matH (rep_evalQ_one 1)))) (by decide)

private lemma rep_H2_4 : FunRepresents H2_4F (evalQ (parR1 3 (parL1 2 (parQ1 1 qH)))) :=
  FunRepresents.of_funBeq
    (rep_evalQ_parR1 (rep_evalQ_parL1 (rep_evalQ_parQ1 (rep_evalQ_one 1) rep_matH))) (by decide)

private lemma rep_H3_4 : FunRepresents H3_4F (evalQ (parL1 3 (parL1 2 (parQ1 1 qH)))) :=
  FunRepresents.of_funBeq
    (rep_evalQ_parL1 (rep_evalQ_parL1 (rep_evalQ_parQ1 (rep_evalQ_one 1) rep_matH))) (by decide)

private lemma rep_CZ03_4 :
    FunRepresents CZ03_4F (evalQ (parL1 3 qSwap02 * parR1 3 (parR1 2 qCZ) * parL1 3 qSwap02)) := by
  have h1 : FunRepresents (fun i j => if i == sw13_4P j then Dyadic2.one else Dyadic2.zero)
      (evalQ (parL1 3 qSwap02)) :=
    FunRepresents.of_funBeq (rep_evalQ_parL1 rep_matSwap02) (by decide)
  have h2 : FunRepresents (kronF 2 (kronF 2 matCZF idF) idF) (evalQ (parR1 3 (parR1 2 qCZ))) :=
    rep_evalQ_parR1 (rep_evalQ_parR1 rep_matCZ)
  exact FunRepresents.of_funBeq (rep_conj_invol sw13_4P_lt sw13_4P_inv h1 h2) (by decide)

private lemma rep_CNOT03_4 :
    FunRepresents CNOT03_4F
      (evalQ (parL1 3 (parL1 2 (parQ1 1 qH)) *
        (parL1 3 qSwap02 * parR1 3 (parR1 2 qCZ) * parL1 3 qSwap02) *
        parL1 3 (parL1 2 (parQ1 1 qH)))) := by
  have h1 := rep_mul_diag_right rep_H3_4 rep_CZ03_4
  exact FunRepresents.of_funBeq (rep_evalQ_mul h1 rep_H3_4) (by decide)

private lemma rep_CNOT30_4 :
    FunRepresents CNOT30_4F
      (evalQ (parR1 3 (parR1 2 (parQ1 qH 1)) *
        (parL1 3 qSwap02 * parR1 3 (parR1 2 qCZ) * parL1 3 qSwap02) *
        parR1 3 (parR1 2 (parQ1 qH 1)))) := by
  have h1 := rep_mul_diag_right rep_H0_4 rep_CZ03_4
  exact FunRepresents.of_funBeq (rep_evalQ_mul h1 rep_H0_4) (by decide)

private lemma rep_Astar_4 :
    FunRepresents Astar_4F
      (evalQ ((parL1 3 (parL1 2 qSwap) * parR1 3 qSwap02 * parL1 3 (parL1 2 qSwap)) *
        qMcZAnc 3 *
        (parL1 3 (parL1 2 qSwap) * parR1 3 qSwap02 * parL1 3 (parL1 2 qSwap)))) :=
  FunRepresents.of_funBeq (rep_conj_invol sw03_4P_lt sw03_4P_inv rep_sw03_4 rep_matMcZAnc3) (by decide)

private lemma rep_sig3_4 : FunRepresents sig3_4F (evalQ (qSigma 3)) := by
  have h3s : qSigma 3 = parR1 3 (parR1 2 qSwap) * parL1 3 (parR1 2 qSwap) * parL1 3 (parL1 2 qSwap) := by
    rw [qSigma_succ 2, qSigma_succ 1, qSigma_one]
    have h1 : castQ (Nat.add_comm 2 2) (parRight 2 2 qSwap) = parR1 3 (parR1 2 qSwap) := by
      rw [parRight_succ, parRight_one]; rfl
    have h2 : castQ (Nat.add_comm 2 1) (parRight 2 1 qSwap) = parR1 2 qSwap := by
      rw [parRight_one]; rfl
    rw [h1, h2, map_mul, mul_assoc]
  rw [h3s]
  have r01 : FunRepresents (fun i j => if i == sw01_4P j then Dyadic2.one else Dyadic2.zero)
      (evalQ (parR1 3 (parR1 2 qSwap))) :=
    FunRepresents.of_funBeq (rep_evalQ_parR1 (rep_evalQ_parR1 rep_matSwap)) (by decide)
  have r12 : FunRepresents (fun i j => if i == sw12_4P j then Dyadic2.one else Dyadic2.zero)
      (evalQ (parL1 3 (parR1 2 qSwap))) :=
    FunRepresents.of_funBeq (rep_evalQ_parL1 (rep_evalQ_parR1 rep_matSwap)) (by decide)
  have r012 := rep_mul_perm_right sw12_4P_lt r01 r12
  exact FunRepresents.of_funBeq (rep_mul_perm_right sw23_4P_lt r012 rep_sw23_4) (by decide)

private lemma rep_mcZX2_012 : FunRepresents mcZX2_012F (evalQ (parR1 3 qMcZX2)) :=
  rep_evalQ_parR1 rep_matMcZX2

private lemma rep_mcXZ2_012 : FunRepresents mcXZ2_012F (evalQ (parR1 3 qMcXZ2)) :=
  rep_evalQ_parR1 rep_matMcXZ2

private lemma rep_mcZX2_013 :
    FunRepresents mcZX2_013F (evalQ (parL1 3 (parL1 2 qSwap) * parR1 3 qMcZX2 * parL1 3 (parL1 2 qSwap))) :=
  FunRepresents.of_funBeq (rep_conj_invol sw23_4P_lt sw23_4P_inv rep_sw23_4 rep_mcZX2_012) (by decide)

private def W4_F (i j : ℕ) : Dyadic2 :=
  if i / 4 == 3 && j / 4 == 3 then
    let r := i % 4; let c := j % 4
    if r == 0 && c == 2 then Dyadic2.one
    else if r == 1 && c == 3 then Dyadic2.negOne
    else if r == 2 && c == 0 then Dyadic2.one
    else if r == 3 && c == 1 then Dyadic2.negOne
    else Dyadic2.zero
  else if i == j then Dyadic2.one else Dyadic2.zero

private lemma rep_W4_lhs :
    FunRepresents W4_F
      (evalQ (parL1 3 (parL1 2 qCNOT) *
        (parR1 3 qMcZX2 * (parL1 3 (parL1 2 qSwap) * parR1 3 qMcZX2 * parL1 3 (parL1 2 qSwap))) *
        parL1 3 (parL1 2 qCNOT))) := by
  have hCN : FunRepresents (fun i j => if i == cnot23_4P j then Dyadic2.one else Dyadic2.zero)
      (evalQ (parL1 3 (parL1 2 qCNOT))) :=
    FunRepresents.of_funBeq (rep_evalQ_parL1 (rep_evalQ_parL1 rep_matCNOT)) (by decide)
  have hmid : FunRepresents (mulF 16 mcZX2_012F mcZX2_013F)
      (evalQ (parR1 3 qMcZX2 * (parL1 3 (parL1 2 qSwap) * parR1 3 qMcZX2 * parL1 3 (parL1 2 qSwap)))) :=
    rep_evalQ_mul rep_mcZX2_012 rep_mcZX2_013
  exact FunRepresents.of_funBeq (rep_conj_invol cnot23_4P_lt cnot23_4P_inv hCN hmid) (by decide)

private lemma rep_W4_rhs :
    FunRepresents W4_F
      (evalQ ((parR1 3 (parL1 2 (parQ1 1 qH)) * qMcZAnc 3 * parR1 3 (parL1 2 (parQ1 1 qH))) *
        (parL1 3 (parL1 2 qSwap) * qMcZAnc 3 * parL1 3 (parL1 2 qSwap)))) := by
  have h1 : FunRepresents (mulF 16 (fun i j => Dyadic2.mul (H2_4F i j) (matMcZAnc3D j)) H2_4F)
      (evalQ (parR1 3 (parL1 2 (parQ1 1 qH)) * qMcZAnc 3 * parR1 3 (parL1 2 (parQ1 1 qH)))) :=
    rep_evalQ_mul (rep_mul_diag_right rep_H2_4 rep_matMcZAnc3) rep_H2_4
  have h2 : FunRepresents (fun i j => if i == j then (if i / 4 == 3 && i % 2 == 1 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero)
      (evalQ (parL1 3 (parL1 2 qSwap) * qMcZAnc 3 * parL1 3 (parL1 2 qSwap))) :=
    FunRepresents.of_funBeq (rep_conj_invol sw23_4P_lt sw23_4P_inv rep_sw23_4 rep_matMcZAnc3) (by decide)
  exact FunRepresents.of_funBeq (rep_mul_diag_right h1 h2) (by decide)

private lemma w5_h3c_CNOT04 (h3 : CompleteAtS7 3) :
    (parL1 2 (parQ1 1 qH) * qCZ02 * parL1 2 (parQ1 1 qH)) * parL1 2 qCZ *
    (parL1 2 (parQ1 1 qH) * qCZ02 * parL1 2 (parQ1 1 qH)) = parR1 2 qCZ * parL1 2 qCZ := by
  have hH2_3 : FunRepresents (kronF 4 idF (kronF 2 idF matHF)) (evalQ (parL1 2 (parQ1 1 qH))) :=
    rep_evalQ_parL1 (rep_evalQ_parQ1 (rep_evalQ_one 1) rep_matH)
  have hCN02 : FunRepresents (fun i j => if i == (if j / 4 == 1 then j ^^^ 1 else j) then Dyadic2.one else Dyadic2.zero)
      (evalQ (parL1 2 (parQ1 1 qH) * qCZ02 * parL1 2 (parQ1 1 qH))) :=
    FunRepresents.of_funBeq (rep_evalQ_mul (rep_evalQ_mul hH2_3 rep_matCZ02) hH2_3) (by decide)
  exact h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_evalQ_mul (rep_evalQ_mul hCN02 (rep_evalQ_parL1 rep_matCZ)) hCN02)
    (rep_evalQ_mul (rep_evalQ_parR1 rep_matCZ) (rep_evalQ_parL1 rep_matCZ)) (by decide))

private lemma w5_h3c_CNOT03 (h3 : CompleteAtS7 3) :
    parR1 2 qCNOT * parL1 2 qCZ * parR1 2 qCNOT = qCZ02 * parL1 2 qCZ :=
  h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_evalQ_mul (rep_evalQ_mul (rep_evalQ_parR1 rep_matCNOT) (rep_evalQ_parL1 rep_matCZ))
      (rep_evalQ_parR1 rep_matCNOT))
    (rep_evalQ_mul rep_matCZ02 (rep_evalQ_parL1 rep_matCZ)) (by decide))

private lemma w5_h3c_CNOT30 (h3 : CompleteAtS7 3) :
    (parR1 2 (parQ1 qH 1) * parR1 2 qCZ * parR1 2 (parQ1 qH 1)) * parL1 2 qCZ *
    (parR1 2 (parQ1 qH 1) * parR1 2 qCZ * parR1 2 (parQ1 qH 1)) = parL1 2 qCZ := by
  have hH0_3 : FunRepresents (kronF 2 (kronF 2 matHF idF) idF) (evalQ (parR1 2 (parQ1 qH 1))) :=
    rep_evalQ_parR1 (rep_evalQ_parQ1 rep_matH (rep_evalQ_one 1))
  have hCN10 : FunRepresents (fun i j => if i == (if j / 2 % 2 == 1 then j ^^^ 4 else j) then Dyadic2.one else Dyadic2.zero)
      (evalQ (parR1 2 (parQ1 qH 1) * parR1 2 qCZ * parR1 2 (parQ1 qH 1))) :=
    FunRepresents.of_funBeq (rep_evalQ_mul (rep_evalQ_mul hH0_3 (rep_evalQ_parR1 rep_matCZ)) hH0_3) (by decide)
  exact h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_evalQ_mul (rep_evalQ_mul hCN10 (rep_evalQ_parL1 rep_matCZ)) hCN10)
    (rep_evalQ_parL1 rep_matCZ) (by decide))

private lemma w5_h2eq_swap (h2 : CompleteAtS7 2) :
    qSwap = qCNOT * (parQ1 qH 1 * qCZ * parQ1 qH 1) * qCNOT := by
  have hH0_2 : FunRepresents (kronF 2 matHF idF) (evalQ (parQ1 qH 1)) :=
    rep_evalQ_parQ1 rep_matH (rep_evalQ_one 1)
  have hCNup : FunRepresents (fun i j => if i == (if j % 2 == 1 then j ^^^ 2 else j) then Dyadic2.one else Dyadic2.zero)
      (evalQ (parQ1 qH 1 * qCZ * parQ1 qH 1)) :=
    FunRepresents.of_funBeq (rep_evalQ_mul (rep_evalQ_mul hH0_2 rep_matCZ) hH0_2) (by decide)
  exact h2.eq_of_evalQ (FunRepresents.eq_of_funBeq rep_matSwap
    (rep_evalQ_mul (rep_evalQ_mul rep_matCNOT hCNup) rep_matCNOT) (by decide))

private lemma w5_hH2A_4 (h4 : CompleteAtS7 4) :
    parR1 3 (parL1 2 (parQ1 1 qH)) * qMcZAnc 3 * parR1 3 (parL1 2 (parQ1 1 qH)) =
    parR1 3 qMcXZ2 * qMcZAnc 3 :=
  h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_evalQ_mul (rep_mul_diag_right rep_H2_4 rep_matMcZAnc3) rep_H2_4)
    (rep_mul_diag_right rep_mcXZ2_012 rep_matMcZAnc3) (by decide))

private lemma w5_hH3A_4 (h4 : CompleteAtS7 4) :
    parL1 3 (parL1 2 (parQ1 1 qH)) * qMcZAnc 3 * parL1 3 (parL1 2 (parQ1 1 qH)) = qMcZAnc 3 :=
  h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_evalQ_mul (rep_mul_diag_right rep_H3_4 rep_matMcZAnc3) rep_H3_4) rep_matMcZAnc3 (by decide))

/-- **5-Qubit `W`-Identity** proved directly from `CompleteAtS7 4` (ZERO `(19)`!):
On 5 wires `(a=0, b=1, c=2, d=3, e=4)`:
- `W_4 = CNOT_{2→3} * (mcZX2_{0,1,2} * mcZX2_{0,1,3}) * CNOT_{2→3}` on `{0, 1, 2, 3}`,
- `T_5 = H_2 * M_3(0, 1, 2; 4) * H_2` and `U_5 = M_3(0, 1, 3; 4)` on `{0, 1, 2, 3, 4}`,
- `parR1 4 W_4 = T_5 * U_5` in `QCS7 5`! -/
theorem s7_W_identity_5q (h4 : CompleteAtS7 4) :
    let sw23_4 : QCS7 4 := parL1 3 (parL1 2 qSwap)
    let cnot23_4 : QCS7 4 := parL1 3 (parL1 2 qCNOT)
    let Bc_4 : QCS7 4 := parR1 3 qMcZX2
    let Bd_4 : QCS7 4 := sw23_4 * Bc_4 * sw23_4
    let W_4 : QCS7 4 := cnot23_4 * (Bc_4 * Bd_4) * cnot23_4
    let sw23_5 : QCS7 5 := parR1 4 sw23_4
    let sw34_5 : QCS7 5 := parL1 4 (parL1 3 (parL1 2 qSwap))
    let H2_5 : QCS7 5 := parR1 4 (parR1 3 (parL1 2 (parQ1 1 qH)))
    let M3_012_4 : QCS7 5 := sw34_5 * parR1 4 (qMcZAnc 3) * sw34_5
    let M3_013_4 : QCS7 5 := sw23_5 * M3_012_4 * sw23_5
    parR1 4 W_4 = (H2_5 * M3_012_4 * H2_5) * M3_013_4 := by
  intro sw23_4 cnot23_4 Bc_4 Bd_4 W_4 sw23_5 sw34_5 H2_5 M3_012_4 M3_013_4
  have h3 : CompleteAtS7 3 := h4.down
  have h2 : CompleteAtS7 2 := h3.down
  -- Shorthands on 4 wires
  let sw02_4 : QCS7 4 := parR1 3 qSwap02
  let sw03_4 : QCS7 4 := sw23_4 * sw02_4 * sw23_4
  let H0_4 : QCS7 4 := parR1 3 (parR1 2 (parQ1 qH 1))
  let H2_4 : QCS7 4 := parR1 3 (parL1 2 (parQ1 1 qH))
  let H3_4 : QCS7 4 := parL1 3 (parL1 2 (parQ1 1 qH))
  let CZ03_4 : QCS7 4 := parL1 3 qSwap02 * parR1 3 (parR1 2 qCZ) * parL1 3 qSwap02
  let CNOT03_4 : QCS7 4 := H3_4 * CZ03_4 * H3_4
  let CNOT30_4 : QCS7 4 := H0_4 * CZ03_4 * H0_4
  let A4 : QCS7 4 := qMcZAnc 3
  let Astar_4 : QCS7 4 := sw03_4 * A4 * sw03_4
  -- Shorthands on 5 wires
  let A5 : QCS7 5 := parR1 4 A4
  let B5 : QCS7 5 := parL1 4 (parL1 3 (parL1 2 qCZ))
  let β5 : QCS7 5 := B5 * A5 * B5 * A5
  let sw02_5 : QCS7 5 := parR1 4 sw02_4
  let sw03_5 : QCS7 5 := parR1 4 sw03_4
  let H0_5 : QCS7 5 := parR1 4 H0_4
  let H3_5 : QCS7 5 := parR1 4 H3_4
  let H4_5 : QCS7 5 := parL1 4 (parL1 3 (parL1 2 (parQ1 1 qH)))
  let CZ03_5 : QCS7 5 := parR1 4 CZ03_4
  let CZ04_5 : QCS7 5 := sw03_5 * B5 * sw03_5
  let CNOT04_5 : QCS7 5 := H4_5 * CZ04_5 * H4_5
  let CNOT03_5 : QCS7 5 := parR1 4 CNOT03_4
  let CNOT30_5 : QCS7 5 := parR1 4 CNOT30_4
  let CNOT34_5 : QCS7 5 := H4_5 * B5 * H4_5
  let CNOT43_5 : QCS7 5 := H3_5 * B5 * H3_5
  let Astar_5 : QCS7 5 := parR1 4 Astar_4
  -- Basic involutions
  have hA4_sq : A4 * A4 = 1 := h4.eq_of_evalQ (by simp [A4, matMcZAnc_mul_self])
  have hA5_sq : A5 * A5 = 1 := by dsimp [A5]; rw [← map_mul, hA4_sq, map_one]
  have hB5_sq : B5 * B5 = 1 := by dsimp [B5]; rw [← map_mul, ← map_mul, ← map_mul, qCZ_sq, map_one, map_one, map_one]
  have hsw02_4_sq : sw02_4 * sw02_4 = 1 := by dsimp [sw02_4]; rw [← map_mul, qSwap02_sq, map_one]
  have hsw23_4_sq : sw23_4 * sw23_4 = 1 := by dsimp [sw23_4]; rw [← map_mul, ← map_mul, qSwap_sq, map_one, map_one]
  have hsw03_4_sq : sw03_4 * sw03_4 = 1 := by
    dsimp [sw03_4]; rw [← conj_inv_mul hsw23_4_sq, hsw02_4_sq, mul_one, hsw23_4_sq]
  have hsw02_5_sq : sw02_5 * sw02_5 = 1 := by dsimp [sw02_5]; rw [← map_mul, hsw02_4_sq, map_one]
  have hsw23_5_sq : sw23_5 * sw23_5 = 1 := by dsimp [sw23_5]; rw [← map_mul, hsw23_4_sq, map_one]
  have hsw03_5_sq : sw03_5 * sw03_5 = 1 := by dsimp [sw03_5]; rw [← map_mul, hsw03_4_sq, map_one]
  have hsw34_5_sq : sw34_5 * sw34_5 = 1 := by dsimp [sw34_5]; rw [← map_mul, ← map_mul, ← map_mul, qSwap_sq, map_one, map_one, map_one]
  have hH0_5_sq : H0_5 * H0_5 = 1 := by
    dsimp [H0_5, H0_4]; simp only [← map_mul, ← parQ1_mul, qH_sq, one_mul, parQ1_one_one, map_one]
  have hH2_5_sq : H2_5 * H2_5 = 1 := by
    dsimp [H2_5]; simp only [← map_mul, ← parQ1_mul, one_mul, qH_sq, parQ1_one_one, map_one]
  have hH3_5_sq : H3_5 * H3_5 = 1 := by
    dsimp [H3_5, H3_4]; simp only [← map_mul, ← parQ1_mul, one_mul, qH_sq, parQ1_one_one, map_one]
  have hH4_5_sq : H4_5 * H4_5 = 1 := by
    dsimp [H4_5]; simp only [← map_mul, ← parQ1_mul, one_mul, qH_sq, parQ1_one_one, map_one]
  have hCZ03_4_sq : CZ03_4 * CZ03_4 = 1 :=
    h4.eq_of_evalQ (FunRepresents.eq_of_funBeq (rep_evalQ_mul rep_CZ03_4 rep_CZ03_4) (rep_evalQ_one 4) (by decide))
  have hCZ03_5_sq : CZ03_5 * CZ03_5 = 1 := by dsimp [CZ03_5]; rw [← map_mul, hCZ03_4_sq, map_one]
  have hCZ04_5_sq : CZ04_5 * CZ04_5 = 1 := by
    dsimp [CZ04_5]; rw [← conj_inv_mul hsw03_5_sq, hB5_sq, mul_one, hsw03_5_sq]
  -- Disjointness on 5 wires: {0,1,2} vs B5 ({3,4}) and {0,1,2,3} vs H4_5 ({4})
  have hdisj_32 : ∀ x : QCS7 3, parR1 4 (parR1 3 x) * B5 = B5 * parR1 4 (parR1 3 x) := by
    intro x
    have hL : parR1 4 (parR1 3 x) = parRight 3 2 x := (parRight_succ (n := 3) (m := 1) x).symm
    have hR : B5 = parLeft 3 2 qCZ := by
      dsimp [B5]; rw [qCZ, parL1_mk, parL1_mk, parL1_mk, parLeft_mk, mkS7_eq_iff]
      have p1 : QCEqvS7 5 (.par .id1 (.par .id1 (.par .id1 .CZ))) (.par (.par .id1 .id1) (.par .id1 .CZ)) :=
        s7_cast (by omega) (.prop (.symm (.par_assoc .id1 .id1 (.par .id1 .CZ))))
      have p2 : QCEqvS7 5 (.par (.par .id1 .id1) (.par .id1 .CZ)) (.par (.par (.par .id1 .id1) .id1) .CZ) :=
        s7_cast (by omega) (.prop (.symm (.par_assoc (.par .id1 .id1) .id1 .CZ)))
      have p3 : QCEqvS7 3 (.par (.par .id1 .id1) .id1) (idN 3) :=
        .prop (.par_cong (.par_cong (.symm (.empty_left .id1)) (.refl .id1)) (.refl .id1))
      exact .trans p1 (.trans p2 (s7_cast (by omega) (.par_cong p3 (.refl .CZ))))
    rw [hL, hR]; exact parRight_parLeft_comm x qCZ
  have hdisj_41 : ∀ x : QCS7 4, parR1 4 x * H4_5 = H4_5 * parR1 4 x := by
    intro x
    have hH4 : H4_5 = parLeft 4 1 qH := by
      dsimp [H4_5]; rw [← mkS7_id1, qH, parQ1_mk, parL1_mk, parL1_mk, parL1_mk, parLeft_mk, mkS7_eq_iff]
      have p1 : QCEqvS7 5 (.par .id1 (.par .id1 (.par .id1 (.par .id1 .H))))
          (.par (.par .id1 .id1) (.par .id1 (.par .id1 .H))) :=
        s7_cast (by omega) (.prop (.symm (.par_assoc .id1 .id1 (.par .id1 (.par .id1 .H)))))
      have p2 : QCEqvS7 5 (.par (.par .id1 .id1) (.par .id1 (.par .id1 .H)))
          (.par (.par (.par .id1 .id1) .id1) (.par .id1 .H)) :=
        s7_cast (by omega) (.prop (.symm (.par_assoc (.par .id1 .id1) .id1 (.par .id1 .H))))
      have p3 : QCEqvS7 5 (.par (.par (.par .id1 .id1) .id1) (.par .id1 .H))
          (.par (.par (.par (.par .id1 .id1) .id1) .id1) .H) :=
        s7_cast (by omega) (.prop (.symm (.par_assoc (.par (.par .id1 .id1) .id1) .id1 .H)))
      have p4 : QCEqvS7 4 (.par (.par (.par .id1 .id1) .id1) .id1) (idN 4) :=
        .prop (.par_cong (.par_cong (.par_cong (.symm (.empty_left .id1)) (.refl .id1)) (.refl .id1)) (.refl .id1))
      exact .trans p1 (.trans p2 (.trans p3 (s7_cast (by omega) (.par_cong p4 (.refl .H)))))
    rw [← parRight_one 4 x, hH4]; exact parRight_parLeft_comm x qH
  -- Step 1: sw02_5, H2_5, H0_5 commute with β5
  have hComm_sw02 : sw02_5 * β5 = β5 * sw02_5 := by
    have hA : sw02_4 * A4 = A4 * sw02_4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_evalQ_mul rep_sw02_4 rep_matMcZAnc3) (rep_evalQ_mul rep_matMcZAnc3 rep_sw02_4) (by decide))
    have hA5 : sw02_5 * A5 = A5 * sw02_5 := by dsimp [sw02_5, A5]; rw [← map_mul, hA, map_mul]
    have hB5 : sw02_5 * B5 = B5 * sw02_5 := hdisj_32 qSwap02
    dsimp [β5]
    calc sw02_5 * (B5 * A5 * B5 * A5) = (sw02_5 * B5) * A5 * B5 * A5 := by simp only [mul_assoc]
      _ = B5 * (sw02_5 * A5) * B5 * A5 := by rw [hB5]; simp only [mul_assoc]
      _ = B5 * A5 * (sw02_5 * B5) * A5 := by rw [hA5]; simp only [mul_assoc]
      _ = B5 * A5 * B5 * (sw02_5 * A5) := by rw [hB5]; simp only [mul_assoc]
      _ = (B5 * A5 * B5 * A5) * sw02_5 := by rw [hA5]; simp only [mul_assoc]
  have hComm_H2 : H2_5 * β5 = β5 * H2_5 := by
    let R5 : QCS7 5 := parR1 4 (parR1 3 qMcXZ2)
    let R5_inv : QCS7 5 := parR1 4 (parR1 3 qMcZX2)
    have hRR : R5 * R5_inv = 1 := by dsimp [R5, R5_inv]; rw [← map_mul, ← map_mul, qMcXZ2_mcZX2_inv, map_one, map_one]
    have hH2A_4 : H2_4 * A4 * H2_4 = parR1 3 qMcXZ2 * A4 := w5_hH2A_4 h4
    have hAR_4 : A4 * parR1 3 qMcXZ2 = parR1 3 qMcZX2 * A4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_mul_diag_left rep_matMcZAnc3 rep_mcXZ2_012)
        (rep_mul_diag_right rep_mcZX2_012 rep_matMcZAnc3) (by decide))
    have hH2A : H2_5 * A5 * H2_5 = R5 * A5 := by
      dsimp [H2_5, A5, R5]; rw [← map_mul, ← map_mul, ← map_mul]; exact congrArg (parR1 4) hH2A_4
    have hAR : A5 * R5 = R5_inv * A5 := by
      dsimp [A5, R5, R5_inv]; rw [← map_mul, ← map_mul]; exact congrArg (parR1 4) hAR_4
    have hH2B : H2_5 * B5 * H2_5 = B5 := by
      rw [hdisj_32 (parL1 2 (parQ1 1 qH)), mul_assoc, hH2_5_sq, mul_one]
    have hRB : R5 * B5 = B5 * R5 := hdisj_32 qMcXZ2
    have hRiB : R5_inv * B5 = B5 * R5_inv := hdisj_32 qMcZX2
    have hconj : H2_5 * β5 * H2_5 = β5 := by
      dsimp [β5]; rw [conj_inv_mul4 hH2_5_sq, hH2B, hH2A]
      calc B5 * (R5 * A5) * B5 * (R5 * A5)
          = (B5 * R5) * A5 * (B5 * R5) * A5 := by simp only [mul_assoc]
        _ = R5 * B5 * (A5 * R5) * B5 * A5 := by rw [← hRB]; simp only [mul_assoc]
        _ = R5 * (B5 * R5_inv) * A5 * B5 * A5 := by rw [hAR]; simp only [mul_assoc]
        _ = (R5 * R5_inv) * B5 * A5 * B5 * A5 := by rw [← hRiB]; simp only [mul_assoc]
        _ = B5 * A5 * B5 * A5 := by rw [hRR, one_mul]
    calc H2_5 * β5 = (H2_5 * β5 * H2_5) * H2_5 := by rw [mul_assoc, hH2_5_sq, mul_one]
      _ = β5 * H2_5 := by rw [hconj]
  have hComm_H0 : H0_5 * β5 = β5 * H0_5 := by
    have hH0_4 : H0_4 = sw02_4 * H2_4 * sw02_4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq rep_H0_4
        (rep_conj_invol sw02_4P_lt sw02_4P_inv rep_sw02_4 rep_H2_4) (by decide))
    have hH0_eq : H0_5 = sw02_5 * H2_5 * sw02_5 := by
      dsimp [H0_5, sw02_5, H2_5]; rw [hH0_4, map_mul, map_mul]
    rw [hH0_eq]
    calc sw02_5 * H2_5 * sw02_5 * β5 = sw02_5 * H2_5 * (sw02_5 * β5) := by simp only [mul_assoc]
      _ = sw02_5 * (H2_5 * β5) * sw02_5 := by rw [hComm_sw02]; simp only [mul_assoc]
      _ = (sw02_5 * β5) * H2_5 * sw02_5 := by rw [hComm_H2]; simp only [mul_assoc]
      _ = β5 * (sw02_5 * H2_5 * sw02_5) := by rw [hComm_sw02]; simp only [mul_assoc]
  -- Conjugation by sw02_5 pushes {CZ04_5, CZ03_5, CNOT04_5, CNOT03_5, CNOT30_5, B5} into {2,3,4} (arity 3)
  have hsw02_sw03_4 : sw02_4 * sw03_4 = sw23_4 * sw02_4 :=
    h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
      (rep_mul_perm_right sw03_4P_lt rep_sw02_4 rep_sw03_4)
      (rep_mul_perm_right sw02_4P_lt rep_sw23_4 rep_sw02_4) (by decide))
  have hsw02_B : sw02_5 * B5 * sw02_5 = B5 := by rw [hdisj_32 qSwap02, mul_assoc, hsw02_5_sq, mul_one]
  have hsw02_CZ04 : sw02_5 * CZ04_5 * sw02_5 = parL1 4 (parL1 3 qCZ02) := by
    have hsw23_eq : sw23_5 = parL1 4 (parL1 3 (parR1 2 qSwap)) := by
      dsimp [sw23_5, sw23_4]; rw [parR1_parL1_eq, parR1_parL1_eq]
    have hbraid : sw02_5 * sw03_5 = sw23_5 * sw02_5 := by
      dsimp [sw02_5, sw03_5, sw23_5]; rw [← map_mul, ← map_mul, hsw02_sw03_4]
    have hbraid' : sw03_5 * sw02_5 = sw02_5 * sw23_5 := by
      calc sw03_5 * sw02_5 = (sw02_5 * sw02_5) * (sw03_5 * sw02_5) := by rw [hsw02_5_sq, one_mul]
        _ = sw02_5 * (sw02_5 * sw03_5) * sw02_5 := by simp only [mul_assoc]
        _ = sw02_5 * (sw23_5 * sw02_5) * sw02_5 := by rw [hbraid]
        _ = sw02_5 * sw23_5 := by simp only [mul_assoc, hsw02_5_sq, mul_one]
    calc sw02_5 * CZ04_5 * sw02_5
        = (sw02_5 * sw03_5) * B5 * (sw03_5 * sw02_5) := by dsimp [CZ04_5]; simp only [mul_assoc]
      _ = sw23_5 * (sw02_5 * B5 * sw02_5) * sw23_5 := by rw [hbraid, hbraid']; simp only [mul_assoc]
      _ = sw23_5 * B5 * sw23_5 := by rw [hsw02_B]
      _ = parL1 4 (parL1 3 (parR1 2 qSwap * parL1 2 qCZ * parR1 2 qSwap)) := by
          dsimp [B5]; rw [hsw23_eq, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      _ = parL1 4 (parL1 3 qCZ02) := by rw [qSwap01_conj_id1_CZ]
  have hsw02_CZ03 : sw02_5 * CZ03_5 * sw02_5 = parL1 4 (parL1 3 (parR1 2 qCZ)) := by
    have h4eq : sw02_4 * CZ03_4 * sw02_4 = parL1 3 (parL1 2 qCZ) :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_conj_invol sw02_4P_lt sw02_4P_inv rep_sw02_4 rep_CZ03_4)
        (rep_evalQ_parL1 (rep_evalQ_parL1 rep_matCZ)) (by decide))
    calc sw02_5 * CZ03_5 * sw02_5 = parR1 4 (sw02_4 * CZ03_4 * sw02_4) := by
          dsimp [sw02_5, CZ03_5]; rw [← map_mul, ← map_mul]
      _ = parR1 4 (parL1 3 (parL1 2 qCZ)) := by rw [h4eq]
      _ = parL1 4 (parL1 3 (parR1 2 qCZ)) := by rw [parR1_parL1_eq, parR1_parL1_eq]
  have hsw02_H4 : sw02_5 * H4_5 * sw02_5 = H4_5 := by rw [hdisj_41 sw02_4, mul_assoc, hsw02_5_sq, mul_one]
  have hsw02_H3 : sw02_5 * H3_5 * sw02_5 = H3_5 := by
    have h4eq : sw02_4 * H3_4 * sw02_4 = H3_4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_conj_invol sw02_4P_lt sw02_4P_inv rep_sw02_4 rep_H3_4) rep_H3_4 (by decide))
    dsimp [sw02_5, H3_5]; rw [← map_mul, ← map_mul, h4eq]
  have hsw02_H0 : sw02_5 * H0_5 * sw02_5 = H2_5 := by
    have h4eq : sw02_4 * H0_4 * sw02_4 = H2_4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_conj_invol sw02_4P_lt sw02_4P_inv rep_sw02_4 rep_H0_4) rep_H2_4 (by decide))
    dsimp [sw02_5, H0_5, H2_5]; rw [← map_mul, ← map_mul, h4eq]
  -- Step 2: CZ04_5 commutes with A5 and B5, hence β5; CNOT04_5 commutes with β5
  have hCZ04_A5 : CZ04_5 * A5 = A5 * CZ04_5 := by
    have hA4_exp : A4 = CZ03_4 * parL1 3 qMcXZ2 * CZ03_4 * parL1 3 qMcZX2 := by
      have h := qMcZAnc_succ3 0
      rw [qMcZAnc_two] at h
      have hpar : ∀ x : QCS7 3, parLeft 1 3 x = parL1 3 x := by
        intro x; refine Quotient.inductionOn x ?_; intro c
        change parLeft 1 3 (mkS7 c.1 c.2) = parL1 3 (mkS7 c.1 c.2)
        rw [parLeft_mk, parL1_mk, mkS7_eq_iff]
        exact s7_cast (by omega) (.par_cong (.prop (.empty_left .id1)) (.refl c.2))
      simpa only [A4, CZ03_4, hpar] using h
    have hCZ04_123 : ∀ x : QCS7 3, CZ04_5 * parR1 4 (parL1 3 x) = parR1 4 (parL1 3 x) * CZ04_5 := by
      intro x
      let sig3_5 : QCS7 5 := parR1 4 (qSigma 3)
      let sig3_5i : QCS7 5 := parR1 4 (qSigmaInv 3)
      have hsigL : sig3_5i * sig3_5 = 1 := by dsimp [sig3_5, sig3_5i]; rw [← map_mul, qSigma_inv_left, map_one]
      have hsigR : sig3_5 * sig3_5i = 1 := by dsimp [sig3_5, sig3_5i]; rw [← map_mul, qSigma_inv_right, map_one]
      have hsig_eq : qSigma 3 * parR1 3 (parL1 2 qSwap * parR1 2 qSwap) = sw03_4 := by
        have r3 : FunRepresents (mulF 8 (kronF 4 idF matSwapF) (kronF 2 matSwapF idF))
            (evalQ (parL1 2 qSwap * parR1 2 qSwap)) :=
          rep_evalQ_mul (rep_evalQ_parL1 rep_matSwap) (rep_evalQ_parR1 rep_matSwap)
        exact h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
          (rep_mul_perm_left sig3i_4P_lt sig3_4P_left sig3_4P_right rep_sig3_4 (rep_evalQ_parR1 r3))
          rep_sw03_4 (by decide))
      have hsig_sw : qSigmaInv 3 * sw03_4 = parR1 3 (parL1 2 qSwap * parR1 2 qSwap) := by
        calc qSigmaInv 3 * sw03_4
            = qSigmaInv 3 * (qSigma 3 * parR1 3 (parL1 2 qSwap * parR1 2 qSwap)) := by rw [hsig_eq]
          _ = parR1 3 (parL1 2 qSwap * parR1 2 qSwap) := by rw [← mul_assoc, qSigma_inv_left, one_mul]
      have hsig_CZ04 : sig3_5i * CZ04_5 * sig3_5 = B5 := by
        have hcomm : (sig3_5i * sw03_5) * B5 = B5 * (sig3_5i * sw03_5) := by
          have heq : sig3_5i * sw03_5 = parR1 4 (parR1 3 (parL1 2 qSwap * parR1 2 qSwap)) := by
            dsimp [sig3_5i, sw03_5]; rw [← map_mul, hsig_sw]
          rw [heq]; exact hdisj_32 _
        have hcomm' : (sw03_5 * sig3_5) * B5 = B5 * (sw03_5 * sig3_5) := by
          calc (sw03_5 * sig3_5) * B5
              = (sw03_5 * sig3_5) * (B5 * (sig3_5i * sw03_5)) * (sw03_5 * sig3_5) := by
                simp only [mul_assoc]
                rw [← mul_assoc sw03_5 sw03_5, hsw03_5_sq, one_mul, hsigL, mul_one]
            _ = (sw03_5 * sig3_5) * ((sig3_5i * sw03_5) * B5) * (sw03_5 * sig3_5) := by rw [← hcomm]
            _ = B5 * (sw03_5 * sig3_5) := by
                simp only [mul_assoc]
                rw [← mul_assoc sig3_5 sig3_5i, hsigR, one_mul, ← mul_assoc sw03_5 sw03_5, hsw03_5_sq, one_mul]
        calc sig3_5i * CZ04_5 * sig3_5
            = (sig3_5i * sw03_5) * (B5 * (sw03_5 * sig3_5)) := by dsimp [CZ04_5]; simp only [mul_assoc]
          _ = (sig3_5i * sw03_5) * ((sw03_5 * sig3_5) * B5) := by rw [← hcomm']
          _ = B5 := by
              simp only [mul_assoc]
              rw [← mul_assoc sw03_5 sw03_5, hsw03_5_sq, one_mul, ← mul_assoc sig3_5i sig3_5, hsigL, one_mul]
      have hsig_x : sig3_5i * parR1 4 (parL1 3 x) * sig3_5 = parR1 4 (parR1 3 x) := by
        dsimp [sig3_5, sig3_5i]; rw [← map_mul, ← map_mul, qSigma_conj_parL1]
      have hconj_comm : (sig3_5i * CZ04_5 * sig3_5) * (sig3_5i * parR1 4 (parL1 3 x) * sig3_5) =
          (sig3_5i * parR1 4 (parL1 3 x) * sig3_5) * (sig3_5i * CZ04_5 * sig3_5) := by
        rw [hsig_CZ04, hsig_x]; exact (hdisj_32 x).symm
      rw [← conj_inv_mul hsigR, ← conj_inv_mul hsigR] at hconj_comm
      calc CZ04_5 * parR1 4 (parL1 3 x)
          = sig3_5 * (sig3_5i * (CZ04_5 * parR1 4 (parL1 3 x)) * sig3_5) * sig3_5i := by
            simp only [mul_assoc, hsigR, mul_one]; rw [← mul_assoc sig3_5 sig3_5i, hsigR, one_mul]
        _ = sig3_5 * (sig3_5i * (parR1 4 (parL1 3 x) * CZ04_5) * sig3_5) * sig3_5i := by rw [hconj_comm]
        _ = parR1 4 (parL1 3 x) * CZ04_5 := by
            simp only [mul_assoc, hsigR, mul_one]; rw [← mul_assoc sig3_5 sig3_5i, hsigR, one_mul]
    have hCZ04_CZ03 : CZ04_5 * CZ03_5 = CZ03_5 * CZ04_5 := by
      have h3c : qCZ02 * parR1 2 qCZ = parR1 2 qCZ * qCZ02 :=
        h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
          (rep_evalQ_mul rep_matCZ02 (rep_evalQ_parR1 rep_matCZ))
          (rep_evalQ_mul (rep_evalQ_parR1 rep_matCZ) rep_matCZ02) (by decide))
      have h5c : (sw02_5 * CZ04_5 * sw02_5) * (sw02_5 * CZ03_5 * sw02_5) =
          (sw02_5 * CZ03_5 * sw02_5) * (sw02_5 * CZ04_5 * sw02_5) := by
        rw [hsw02_CZ04, hsw02_CZ03, ← map_mul, ← map_mul, ← map_mul, ← map_mul, h3c]
      rw [← conj_inv_mul hsw02_5_sq, ← conj_inv_mul hsw02_5_sq] at h5c
      calc CZ04_5 * CZ03_5 = sw02_5 * (sw02_5 * (CZ04_5 * CZ03_5) * sw02_5) * sw02_5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
        _ = sw02_5 * (sw02_5 * (CZ03_5 * CZ04_5) * sw02_5) * sw02_5 := by rw [h5c]
        _ = CZ03_5 * CZ04_5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
    have hA5_exp : A5 = CZ03_5 * parR1 4 (parL1 3 qMcXZ2) * CZ03_5 * parR1 4 (parL1 3 qMcZX2) := by
      dsimp [A5, CZ03_5]; rw [hA4_exp]; simp only [map_mul]
    rw [hA5_exp]
    calc CZ04_5 * (CZ03_5 * parR1 4 (parL1 3 qMcXZ2) * CZ03_5 * parR1 4 (parL1 3 qMcZX2))
        = (CZ04_5 * CZ03_5) * parR1 4 (parL1 3 qMcXZ2) * CZ03_5 * parR1 4 (parL1 3 qMcZX2) := by simp only [mul_assoc]
      _ = CZ03_5 * (CZ04_5 * parR1 4 (parL1 3 qMcXZ2)) * CZ03_5 * parR1 4 (parL1 3 qMcZX2) := by rw [hCZ04_CZ03]; simp only [mul_assoc]
      _ = CZ03_5 * parR1 4 (parL1 3 qMcXZ2) * (CZ04_5 * CZ03_5) * parR1 4 (parL1 3 qMcZX2) := by rw [hCZ04_123 qMcXZ2]; simp only [mul_assoc]
      _ = CZ03_5 * parR1 4 (parL1 3 qMcXZ2) * CZ03_5 * (CZ04_5 * parR1 4 (parL1 3 qMcZX2)) := by rw [hCZ04_CZ03]; simp only [mul_assoc]
      _ = (CZ03_5 * parR1 4 (parL1 3 qMcXZ2) * CZ03_5 * parR1 4 (parL1 3 qMcZX2)) * CZ04_5 := by rw [hCZ04_123 qMcZX2]; simp only [mul_assoc]
  have hCZ04_B5 : CZ04_5 * B5 = B5 * CZ04_5 := by
    have h3c : qCZ02 * parL1 2 qCZ = parL1 2 qCZ * qCZ02 :=
      h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_evalQ_mul rep_matCZ02 (rep_evalQ_parL1 rep_matCZ))
        (rep_evalQ_mul (rep_evalQ_parL1 rep_matCZ) rep_matCZ02) (by decide))
    have h5c : (sw02_5 * CZ04_5 * sw02_5) * (sw02_5 * B5 * sw02_5) =
        (sw02_5 * B5 * sw02_5) * (sw02_5 * CZ04_5 * sw02_5) := by
      rw [hsw02_CZ04, hsw02_B]; dsimp [B5]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, h3c]
    rw [← conj_inv_mul hsw02_5_sq, ← conj_inv_mul hsw02_5_sq] at h5c
    calc CZ04_5 * B5 = sw02_5 * (sw02_5 * (CZ04_5 * B5) * sw02_5) * sw02_5 := by
          simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
      _ = sw02_5 * (sw02_5 * (B5 * CZ04_5) * sw02_5) * sw02_5 := by rw [h5c]
      _ = B5 * CZ04_5 := by
          simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
  have hComm_CZ04 : CZ04_5 * β5 = β5 * CZ04_5 := by
    dsimp [β5]
    calc CZ04_5 * (B5 * A5 * B5 * A5) = (CZ04_5 * B5) * A5 * B5 * A5 := by simp only [mul_assoc]
      _ = B5 * (CZ04_5 * A5) * B5 * A5 := by rw [hCZ04_B5]; simp only [mul_assoc]
      _ = B5 * A5 * (CZ04_5 * B5) * A5 := by rw [hCZ04_A5]; simp only [mul_assoc]
      _ = B5 * A5 * B5 * (CZ04_5 * A5) := by rw [hCZ04_B5]; simp only [mul_assoc]
      _ = (B5 * A5 * B5 * A5) * CZ04_5 := by rw [hCZ04_A5]; simp only [mul_assoc]
  have hComm_CNOT04 : CNOT04_5 * β5 = β5 * CNOT04_5 := by
    have hCNOT04_sq : CNOT04_5 * CNOT04_5 = 1 := by
      dsimp [CNOT04_5]; rw [← conj_inv_mul hH4_5_sq, hCZ04_5_sq, mul_one, hH4_5_sq]
    have hCNOT04_A5 : CNOT04_5 * A5 * CNOT04_5 = A5 := by
      have hH4A : H4_5 * A5 * H4_5 = A5 := by rw [← hdisj_41 A4, mul_assoc, hH4_5_sq, mul_one]
      have hCZA : CZ04_5 * A5 * CZ04_5 = A5 := by rw [hCZ04_A5, mul_assoc, hCZ04_5_sq, mul_one]
      calc CNOT04_5 * A5 * CNOT04_5
          = H4_5 * (CZ04_5 * (H4_5 * A5 * H4_5) * CZ04_5) * H4_5 := by dsimp [CNOT04_5]; simp only [mul_assoc]
        _ = H4_5 * (CZ04_5 * A5 * CZ04_5) * H4_5 := by rw [hH4A]
        _ = H4_5 * A5 * H4_5 := by rw [hCZA]
        _ = A5 := hH4A
    have hCNOT04_B5 : CNOT04_5 * B5 * CNOT04_5 = CZ03_5 * B5 := by
      have hsw02_CNOT04 : sw02_5 * CNOT04_5 * sw02_5 =
          parL1 4 (parL1 3 (parL1 2 (parQ1 1 qH) * qCZ02 * parL1 2 (parQ1 1 qH))) := by
        dsimp [CNOT04_5]; rw [conj_inv_mul3 hsw02_5_sq H4_5 CZ04_5 H4_5, hsw02_H4, hsw02_CZ04]
        dsimp [H4_5]; simp only [map_mul]
      have h5c : sw02_5 * (CNOT04_5 * B5 * CNOT04_5) * sw02_5 = sw02_5 * (CZ03_5 * B5) * sw02_5 := by
        rw [conj_inv_mul3 hsw02_5_sq CNOT04_5 B5 CNOT04_5, conj_inv_mul hsw02_5_sq CZ03_5 B5,
          hsw02_CNOT04, hsw02_B, hsw02_CZ03]
        dsimp [B5]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, w5_h3c_CNOT04 h3]
      calc CNOT04_5 * B5 * CNOT04_5 = sw02_5 * (sw02_5 * (CNOT04_5 * B5 * CNOT04_5) * sw02_5) * sw02_5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
        _ = sw02_5 * (sw02_5 * (CZ03_5 * B5) * sw02_5) * sw02_5 := by rw [h5c]
        _ = CZ03_5 * B5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
    have hCZ03_A5 : CZ03_5 * A5 = A5 * CZ03_5 := by
      have h4c : CZ03_4 * A4 = A4 * CZ03_4 :=
        h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
          (rep_mul_diag_left rep_CZ03_4 rep_matMcZAnc3) (rep_mul_diag_right rep_matMcZAnc3 rep_CZ03_4) (by decide))
      dsimp [CZ03_5, A5]; rw [← map_mul, h4c, map_mul]
    have hCZ03_B5 : CZ03_5 * B5 = B5 * CZ03_5 := by
      have h5c : sw02_5 * (CZ03_5 * B5) * sw02_5 = sw02_5 * (B5 * CZ03_5) * sw02_5 := by
        rw [conj_inv_mul hsw02_5_sq, conj_inv_mul hsw02_5_sq, hsw02_CZ03, hsw02_B]
        dsimp [B5]; simp only [← map_mul]; rw [qEq12]
      calc CZ03_5 * B5 = sw02_5 * (sw02_5 * (CZ03_5 * B5) * sw02_5) * sw02_5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
        _ = sw02_5 * (sw02_5 * (B5 * CZ03_5) * sw02_5) * sw02_5 := by rw [h5c]
        _ = B5 * CZ03_5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
    have hconj : CNOT04_5 * β5 * CNOT04_5 = β5 := by
      dsimp [β5]; rw [conj_inv_mul4 hCNOT04_sq, hCNOT04_B5, hCNOT04_A5]
      calc (CZ03_5 * B5) * A5 * (CZ03_5 * B5) * A5
          = CZ03_5 * B5 * (A5 * CZ03_5) * B5 * A5 := by simp only [mul_assoc]
        _ = CZ03_5 * (B5 * CZ03_5) * A5 * B5 * A5 := by rw [← hCZ03_A5]; simp only [mul_assoc]
        _ = (CZ03_5 * CZ03_5) * B5 * A5 * B5 * A5 := by rw [← hCZ03_B5]; simp only [mul_assoc]
        _ = B5 * A5 * B5 * A5 := by rw [hCZ03_5_sq, one_mul]
    calc CNOT04_5 * β5 = (CNOT04_5 * β5 * CNOT04_5) * CNOT04_5 := by
          rw [mul_assoc (CNOT04_5 * β5) CNOT04_5 CNOT04_5, hCNOT04_sq, mul_one]
      _ = β5 * CNOT04_5 := by rw [hconj]
  -- Step 3: CNOT03_5 commutes with β5
  have hComm_CNOT03 : CNOT03_5 * β5 = β5 * CNOT03_5 := by
    have hCNOT03_4_sq : CNOT03_4 * CNOT03_4 = 1 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_mul_perm_right cnot03_4P_lt rep_CNOT03_4 rep_CNOT03_4) (rep_evalQ_one 4) (by decide))
    have hCNOT03_sq : CNOT03_5 * CNOT03_5 = 1 := by dsimp [CNOT03_5]; rw [← map_mul, hCNOT03_4_sq, map_one]
    have hCNOT03_A5 : CNOT03_5 * A5 * CNOT03_5 = A5 := by
      have h4c : CNOT03_4 * A4 * CNOT03_4 = A4 :=
        h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
          (rep_conj_invol cnot03_4P_lt cnot03_4P_inv rep_CNOT03_4 rep_matMcZAnc3) rep_matMcZAnc3 (by decide))
      dsimp [CNOT03_5, A5]; rw [← map_mul, ← map_mul, h4c]
    have hCNOT03_B5 : CNOT03_5 * B5 * CNOT03_5 = CZ04_5 * B5 := by
      have hsw02_CNOT03 : sw02_5 * CNOT03_5 * sw02_5 = parL1 4 (parL1 3 (parR1 2 qCNOT)) := by
        have hH3_eq : H3_5 = parL1 4 (parL1 3 (parR1 2 (parQ1 1 qH))) := by
          dsimp [H3_5, H3_4]; rw [parR1_parL1_eq, parR1_parL1_eq]
        have hC : CNOT03_5 = H3_5 * CZ03_5 * H3_5 := by
          dsimp [CNOT03_5, CNOT03_4, H3_5, CZ03_5]; simp only [map_mul]
        rw [hC, conj_inv_mul3 hsw02_5_sq H3_5 CZ03_5 H3_5, hsw02_H3, hsw02_CZ03]
        rw [hH3_eq, qCNOT_def]; simp only [map_mul]
      have h5c : sw02_5 * (CNOT03_5 * B5 * CNOT03_5) * sw02_5 = sw02_5 * (CZ04_5 * B5) * sw02_5 := by
        rw [conj_inv_mul3 hsw02_5_sq CNOT03_5 B5 CNOT03_5, conj_inv_mul hsw02_5_sq CZ04_5 B5,
          hsw02_CNOT03, hsw02_B, hsw02_CZ04]
        dsimp [B5]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, w5_h3c_CNOT03 h3]
      calc CNOT03_5 * B5 * CNOT03_5 = sw02_5 * (sw02_5 * (CNOT03_5 * B5 * CNOT03_5) * sw02_5) * sw02_5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
        _ = sw02_5 * (sw02_5 * (CZ04_5 * B5) * sw02_5) * sw02_5 := by rw [h5c]
        _ = CZ04_5 * B5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
    have hconj : CNOT03_5 * β5 * CNOT03_5 = β5 := by
      dsimp [β5]; rw [conj_inv_mul4 hCNOT03_sq, hCNOT03_B5, hCNOT03_A5]
      calc (CZ04_5 * B5) * A5 * (CZ04_5 * B5) * A5
          = CZ04_5 * B5 * (A5 * CZ04_5) * B5 * A5 := by simp only [mul_assoc]
        _ = CZ04_5 * (B5 * CZ04_5) * A5 * B5 * A5 := by rw [← hCZ04_A5]; simp only [mul_assoc]
        _ = (CZ04_5 * CZ04_5) * B5 * A5 * B5 * A5 := by rw [← hCZ04_B5]; simp only [mul_assoc]
        _ = B5 * A5 * B5 * A5 := by rw [hCZ04_5_sq, one_mul]
    calc CNOT03_5 * β5 = (CNOT03_5 * β5 * CNOT03_5) * CNOT03_5 := by rw [mul_assoc, hCNOT03_sq, mul_one]
      _ = β5 * CNOT03_5 := by rw [hconj]
  -- Step 4: CNOT30_5 commutes with β5
  have hComm_CNOT30 : CNOT30_5 * β5 = β5 * CNOT30_5 := by
    have hCNOT30_4_sq : CNOT30_4 * CNOT30_4 = 1 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_mul_perm_right cnot30_4P_lt rep_CNOT30_4 rep_CNOT30_4) (rep_evalQ_one 4) (by decide))
    have hCNOT30_sq : CNOT30_5 * CNOT30_5 = 1 := by dsimp [CNOT30_5]; rw [← map_mul, hCNOT30_4_sq, map_one]
    have hCNOT30_B5 : CNOT30_5 * B5 * CNOT30_5 = B5 := by
      have hsw02_CNOT30 : sw02_5 * CNOT30_5 * sw02_5 =
          parL1 4 (parL1 3 (parR1 2 (parQ1 qH 1) * parR1 2 qCZ * parR1 2 (parQ1 qH 1))) := by
        have hH2_eq : H2_5 = parL1 4 (parL1 3 (parR1 2 (parQ1 qH 1))) := by
          dsimp [H2_5]; rw [parR1_parL1_eq, parR1_parQ1_bot qH, parR1_parL1_eq, parR1_parL1_eq]
        have hC : CNOT30_5 = H0_5 * CZ03_5 * H0_5 := by
          dsimp [CNOT30_5, CNOT30_4, H0_5, CZ03_5]; simp only [map_mul]
        rw [hC, conj_inv_mul3 hsw02_5_sq H0_5 CZ03_5 H0_5, hsw02_H0, hsw02_CZ03]
        rw [hH2_eq]; simp only [map_mul]
      have h5c : sw02_5 * (CNOT30_5 * B5 * CNOT30_5) * sw02_5 = sw02_5 * B5 * sw02_5 := by
        rw [conj_inv_mul3 hsw02_5_sq CNOT30_5 B5 CNOT30_5, hsw02_CNOT30, hsw02_B]
        dsimp [B5]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, w5_h3c_CNOT30 h3]
      calc CNOT30_5 * B5 * CNOT30_5 = sw02_5 * (sw02_5 * (CNOT30_5 * B5 * CNOT30_5) * sw02_5) * sw02_5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
        _ = sw02_5 * (sw02_5 * B5 * sw02_5) * sw02_5 := by rw [h5c]
        _ = B5 := by
            simp only [mul_assoc, hsw02_5_sq, mul_one]; rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul]
    have hCNOT30_A4 : CNOT30_4 * A4 * CNOT30_4 = Astar_4 * A4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_conj_invol cnot30_4P_lt cnot30_4P_inv rep_CNOT30_4 rep_matMcZAnc3)
        (rep_mul_diag_left rep_Astar_4 rep_matMcZAnc3) (by decide))
    have hAstar_A4 : Astar_4 * A4 = A4 * Astar_4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
        (rep_mul_diag_left rep_Astar_4 rep_matMcZAnc3)
        (rep_mul_diag_right rep_matMcZAnc3 rep_Astar_4) (by decide))
    have hAstar_sq : Astar_5 * Astar_5 = 1 := by
      have h4sq : Astar_4 * Astar_4 = 1 := by
        dsimp [Astar_4]; rw [← conj_inv_mul hsw03_4_sq, hA4_sq, mul_one, hsw03_4_sq]
      dsimp [Astar_5]; rw [← map_mul, h4sq, map_one]
    have hAstar_A5 : Astar_5 * A5 = A5 * Astar_5 := by
      dsimp [Astar_5, A5]; rw [← map_mul, hAstar_A4, map_mul]
    have hCNOT30_A5 : CNOT30_5 * A5 * CNOT30_5 = Astar_5 * A5 := by
      dsimp [CNOT30_5, A5, Astar_5]; rw [← map_mul, ← map_mul, ← map_mul, hCNOT30_A4]
    have hAstar_B5 : Astar_5 * B5 = B5 * Astar_5 := by
      have h1 : sw03_5 * CZ04_5 * sw03_5 = B5 := by
        dsimp [CZ04_5]
        calc sw03_5 * (sw03_5 * B5 * sw03_5) * sw03_5
            = (sw03_5 * sw03_5) * B5 * (sw03_5 * sw03_5) := by simp only [mul_assoc]
          _ = B5 := by rw [hsw03_5_sq, one_mul, mul_one]
      have h2 : Astar_5 = sw03_5 * A5 * sw03_5 := by
        dsimp [Astar_5, Astar_4, sw03_5, A5]; simp only [map_mul]
      rw [h2, ← h1]
      calc (sw03_5 * A5 * sw03_5) * (sw03_5 * CZ04_5 * sw03_5)
          = sw03_5 * (A5 * CZ04_5) * sw03_5 := (conj_inv_mul hsw03_5_sq _ _).symm
        _ = sw03_5 * (CZ04_5 * A5) * sw03_5 := by rw [hCZ04_A5]
        _ = (sw03_5 * CZ04_5 * sw03_5) * (sw03_5 * A5 * sw03_5) := conj_inv_mul hsw03_5_sq _ _
    have hconj : CNOT30_5 * β5 * CNOT30_5 = β5 := by
      dsimp [β5]; rw [conj_inv_mul4 hCNOT30_sq, hCNOT30_B5, hCNOT30_A5]
      calc B5 * (Astar_5 * A5) * B5 * (Astar_5 * A5)
          = (B5 * Astar_5) * A5 * (B5 * Astar_5) * A5 := by simp only [mul_assoc]
        _ = Astar_5 * B5 * (A5 * Astar_5) * B5 * A5 := by rw [← hAstar_B5]; simp only [mul_assoc]
        _ = Astar_5 * (B5 * Astar_5) * A5 * B5 * A5 := by rw [← hAstar_A5]; simp only [mul_assoc]
        _ = (Astar_5 * Astar_5) * B5 * A5 * B5 * A5 := by rw [← hAstar_B5]; simp only [mul_assoc]
        _ = B5 * A5 * B5 * A5 := by rw [hAstar_sq, one_mul]
    calc CNOT30_5 * β5 = (CNOT30_5 * β5 * CNOT30_5) * CNOT30_5 := by rw [mul_assoc, hCNOT30_sq, mul_one]
      _ = β5 * CNOT30_5 := by rw [hconj]
  -- Step 5: Closure -> sw03_5, H3_5, B5, β5^2 = 1, CNOT34_5, CNOT43_5, sw34_5, H4_5, sw23_5 commute with β5
  have hComm_mul : ∀ {x y : QCS7 5}, x * β5 = β5 * x → y * β5 = β5 * y → (x * y) * β5 = β5 * (x * y) := by
    intro x y hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hComm_sw03 : sw03_5 * β5 = β5 * sw03_5 := by
    have h4eq : sw03_4 = CNOT03_4 * CNOT30_4 * CNOT03_4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq rep_sw03_4
        (rep_conj_invol cnot03_4P_lt cnot03_4P_inv rep_CNOT03_4 rep_CNOT30_4) (by decide))
    have h5eq : sw03_5 = CNOT03_5 * CNOT30_5 * CNOT03_5 := by
      dsimp [sw03_5, CNOT03_5, CNOT30_5]; rw [h4eq, map_mul, map_mul]
    rw [h5eq]; exact hComm_mul (hComm_mul hComm_CNOT03 hComm_CNOT30) hComm_CNOT03
  have hComm_H3 : H3_5 * β5 = β5 * H3_5 := by
    have h4eq : H3_4 = sw03_4 * H0_4 * sw03_4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq rep_H3_4
        (rep_conj_invol sw03_4P_lt sw03_4P_inv rep_sw03_4 rep_H0_4) (by decide))
    have h5eq : H3_5 = sw03_5 * H0_5 * sw03_5 := by
      dsimp [H3_5, sw03_5, H0_5]; rw [h4eq, map_mul, map_mul]
    rw [h5eq]; exact hComm_mul (hComm_mul hComm_sw03 hComm_H0) hComm_sw03
  have hComm_B5 : B5 * β5 = β5 * B5 := by
    have h5eq : B5 = sw03_5 * CZ04_5 * sw03_5 := by
      dsimp [CZ04_5]
      calc B5 = (sw03_5 * sw03_5) * B5 * (sw03_5 * sw03_5) := by rw [hsw03_5_sq, one_mul, mul_one]
        _ = sw03_5 * (sw03_5 * B5 * sw03_5) * sw03_5 := by simp only [mul_assoc]
    rw [h5eq]; exact hComm_mul (hComm_mul hComm_sw03 hComm_CZ04) hComm_sw03
  have hβ5_sq : β5 * β5 = 1 := by
    have hinv : β5 * (B5 * β5 * B5) = 1 := by
      dsimp [β5]
      calc (B5 * A5 * B5 * A5) * (B5 * (B5 * A5 * B5 * A5) * B5)
          = B5 * A5 * B5 * A5 * (B5 * B5) * A5 * B5 * A5 * B5 := by simp only [mul_assoc]
        _ = B5 * A5 * B5 * (A5 * A5) * B5 * A5 * B5 := by rw [hB5_sq, mul_one]; simp only [mul_assoc]
        _ = B5 * A5 * (B5 * B5) * A5 * B5 := by rw [hA5_sq, mul_one]; simp only [mul_assoc]
        _ = B5 * (A5 * A5) * B5 := by rw [hB5_sq, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hA5_sq, mul_one, hB5_sq]
    have heq : B5 * β5 * B5 = β5 := by rw [hComm_B5, mul_assoc, hB5_sq, mul_one]
    rwa [heq] at hinv
  have hComm_CNOT34 : CNOT34_5 * β5 = β5 * CNOT34_5 := by
    have hsw03_H4 : sw03_5 * H4_5 * sw03_5 = H4_5 := by rw [hdisj_41 sw03_4, mul_assoc, hsw03_5_sq, mul_one]
    have h5eq : CNOT34_5 = sw03_5 * CNOT04_5 * sw03_5 := by
      dsimp [CNOT34_5, CNOT04_5, CZ04_5]
      rw [conj_inv_mul3 hsw03_5_sq, hsw03_H4]
      congr 1; congr 1
      calc B5 = (sw03_5 * sw03_5) * B5 * (sw03_5 * sw03_5) := by rw [hsw03_5_sq, one_mul, mul_one]
        _ = sw03_5 * (sw03_5 * B5 * sw03_5) * sw03_5 := by simp only [mul_assoc]
    rw [h5eq]; exact hComm_mul (hComm_mul hComm_sw03 hComm_CNOT04) hComm_sw03
  have hComm_CNOT43 : CNOT43_5 * β5 = β5 * CNOT43_5 :=
    hComm_mul (hComm_mul hComm_H3 hComm_B5) hComm_H3
  have hH3_eq_4 : H3_5 = parL1 4 (parL1 3 (parL1 2 (parQ1 qH 1))) := by
    dsimp [H3_5, H3_4]; rw [parR1_parL1_eq, parR1_parL1_eq, parR1_parQ1_bot qH]
  have hsw34_eq : sw34_5 = CNOT34_5 * CNOT43_5 * CNOT34_5 := by
    have h34 : CNOT34_5 = parL1 4 (parL1 3 (parL1 2 qCNOT)) := by
      dsimp [CNOT34_5, H4_5, B5]; rw [qCNOT_def]; simp only [map_mul]
    have h43 : CNOT43_5 = parL1 4 (parL1 3 (parL1 2 (parQ1 qH 1 * qCZ * parQ1 qH 1))) := by
      dsimp [CNOT43_5, B5]; rw [hH3_eq_4]; simp only [map_mul]
    dsimp [sw34_5]; rw [h34, h43, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, w5_h2eq_swap h2]
  have hComm_sw34 : sw34_5 * β5 = β5 * sw34_5 := by
    rw [hsw34_eq]; exact hComm_mul (hComm_mul hComm_CNOT34 hComm_CNOT43) hComm_CNOT34
  have hComm_H4 : H4_5 * β5 = β5 * H4_5 := by
    have h5eq : H4_5 = sw34_5 * H3_5 * sw34_5 := by
      dsimp [H4_5, sw34_5]; rw [hH3_eq_4, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, qSwap_conj_top]
    rw [h5eq]; exact hComm_mul (hComm_mul hComm_sw34 hComm_H3) hComm_sw34
  have hComm_sw23 : sw23_5 * β5 = β5 * sw23_5 := by
    have h4eq : sw23_4 = sw03_4 * sw02_4 * sw03_4 :=
      h4.eq_of_evalQ (FunRepresents.eq_of_funBeq rep_sw23_4
        (rep_conj_invol sw03_4P_lt sw03_4P_inv rep_sw03_4 rep_sw02_4) (by decide))
    have h5eq : sw23_5 = sw03_5 * sw02_5 * sw03_5 := by
      dsimp [sw23_5, sw03_5, sw02_5]; rw [h4eq, map_mul, map_mul]
    rw [h5eq]; exact hComm_mul (hComm_mul hComm_sw03 hComm_sw02) hComm_sw03
  -- Step 6: M3_012_4 = β5 * A5, M3_013_4 = β5 * (sw23_5 * A5 * sw23_5), and W-identity!
  have hBAB : B5 * A5 * B5 = β5 * A5 := by
    dsimp [β5]; rw [mul_assoc (B5 * A5 * B5) A5 A5, hA5_sq, mul_one]
  have hCNOT34_A5 : CNOT34_5 * A5 * CNOT34_5 = β5 * A5 := by
    have hH4A : H4_5 * A5 * H4_5 = A5 := by rw [← hdisj_41 A4, mul_assoc, hH4_5_sq, mul_one]
    calc CNOT34_5 * A5 * CNOT34_5
        = H4_5 * (B5 * (H4_5 * A5 * H4_5) * B5) * H4_5 := by dsimp [CNOT34_5]; simp only [mul_assoc]
      _ = H4_5 * (β5 * A5) * H4_5 := by rw [hH4A, hBAB]
      _ = β5 * (H4_5 * A5 * H4_5) := by
          rw [← mul_assoc H4_5 β5, hComm_H4]; simp only [mul_assoc]
      _ = β5 * A5 := by rw [hH4A]
  have hCNOT43_A5 : CNOT43_5 * A5 * CNOT43_5 = β5 * A5 := by
    have hH3A : H3_5 * A5 * H3_5 = A5 := by dsimp [H3_5, A5]; rw [← map_mul, ← map_mul, w5_hH3A_4 h4]
    calc CNOT43_5 * A5 * CNOT43_5
        = H3_5 * (B5 * (H3_5 * A5 * H3_5) * B5) * H3_5 := by dsimp [CNOT43_5]; simp only [mul_assoc]
      _ = H3_5 * (β5 * A5) * H3_5 := by rw [hH3A, hBAB]
      _ = β5 * (H3_5 * A5 * H3_5) := by
          rw [← mul_assoc H3_5 β5, hComm_H3]; simp only [mul_assoc]
      _ = β5 * A5 := by rw [hH3A]
  have hM3_012 : M3_012_4 = β5 * A5 := by
    dsimp [M3_012_4]; rw [hsw34_eq]
    calc (CNOT34_5 * CNOT43_5 * CNOT34_5) * A5 * (CNOT34_5 * CNOT43_5 * CNOT34_5)
        = CNOT34_5 * (CNOT43_5 * (CNOT34_5 * A5 * CNOT34_5) * CNOT43_5) * CNOT34_5 := by simp only [mul_assoc]
      _ = CNOT34_5 * (CNOT43_5 * (β5 * A5) * CNOT43_5) * CNOT34_5 := by rw [hCNOT34_A5]
      _ = CNOT34_5 * (β5 * (CNOT43_5 * A5 * CNOT43_5)) * CNOT34_5 := by
          rw [← mul_assoc CNOT43_5 β5, hComm_CNOT43]; simp only [mul_assoc]
      _ = CNOT34_5 * ((β5 * β5) * A5) * CNOT34_5 := by rw [hCNOT43_A5, ← mul_assoc β5 β5 A5]
      _ = β5 * A5 := by rw [hβ5_sq, one_mul, hCNOT34_A5]
  have hM3_013 : M3_013_4 = β5 * (sw23_5 * A5 * sw23_5) := by
    dsimp [M3_013_4]; rw [hM3_012, ← mul_assoc sw23_5 β5, hComm_sw23]; simp only [mul_assoc]
  have hW4_eq : W_4 = (H2_4 * A4 * H2_4) * (sw23_4 * A4 * sw23_4) :=
    h4.eq_of_evalQ (FunRepresents.eq_of_funBeq rep_W4_lhs rep_W4_rhs (by decide))
  have hA5_β5 : A5 * β5 = β5 * A5 := by
    have hinv : A5 * β5 * A5 = B5 * β5 * B5 := by
      dsimp [β5]; simp only [mul_assoc, hA5_sq, mul_one]; rw [← mul_assoc B5 B5, hB5_sq, one_mul]
    have hB : B5 * β5 * B5 = β5 := by rw [hComm_B5, mul_assoc, hB5_sq, mul_one]
    calc A5 * β5 = (A5 * β5 * A5) * A5 := by rw [mul_assoc, hA5_sq, mul_one]
      _ = β5 * A5 := by rw [hinv, hB]
  have hT_β5 : (H2_5 * A5 * H2_5) * β5 = β5 * (H2_5 * A5 * H2_5) :=
    hComm_mul (hComm_mul hComm_H2 hA5_β5) hComm_H2
  calc parR1 4 W_4
      = parR1 4 ((H2_4 * A4 * H2_4) * (sw23_4 * A4 * sw23_4)) := congrArg (parR1 4) hW4_eq
    _ = (H2_5 * A5 * H2_5) * (sw23_5 * A5 * sw23_5) := by
        dsimp [H2_5, A5, sw23_5, H2_4]; simp only [map_mul]
    _ = (β5 * β5) * (H2_5 * A5 * H2_5) * (sw23_5 * A5 * sw23_5) := by rw [hβ5_sq, one_mul]
    _ = β5 * (β5 * (H2_5 * A5 * H2_5)) * (sw23_5 * A5 * sw23_5) := by simp only [mul_assoc]
    _ = β5 * ((H2_5 * A5 * H2_5) * β5) * (sw23_5 * A5 * sw23_5) := by rw [hT_β5]
    _ = (β5 * (H2_5 * A5 * H2_5)) * (β5 * (sw23_5 * A5 * sw23_5)) := by simp only [mul_assoc]
    _ = (H2_5 * (β5 * A5) * H2_5) * (β5 * (sw23_5 * A5 * sw23_5)) := by
        rw [← mul_assoc H2_5 β5, hComm_H2]; simp only [mul_assoc]
    _ = (H2_5 * M3_012_4 * H2_5) * M3_013_4 := by rw [hM3_012, hM3_013]

/-! #### Section 5.3: Inductive `swap-anc` Elimination via 5-Qubit `W`-Identity & `(Canc)` -/

private lemma parLeft_parL1_5 (k : ℕ) (a : QCS7 5) :
    parLeft k 6 (parL1 5 a) = parLeft (k + 1) 5 a := by
  simpa [castQ] using parLeft_parL1_eq (k := k) (n := 5) a

private lemma parLeft_parL1_4 (k : ℕ) (a : QCS7 4) :
    parLeft k 5 (parL1 4 a) = parLeft (k + 1) 4 a := by
  simpa [castQ] using parLeft_parL1_eq (k := k) (n := 4) a

private lemma parLeft_parL1_3 (k : ℕ) (a : QCS7 3) :
    parLeft k 4 (parL1 3 a) = parLeft (k + 1) 3 a := by
  simpa [castQ] using parLeft_parL1_eq (k := k) (n := 3) a

private lemma parLeft_parL1_2 (k : ℕ) (a : QCS7 2) :
    parLeft k 3 (parL1 2 a) = parLeft (k + 1) 2 a := by
  simpa [castQ] using parLeft_parL1_eq (k := k) (n := 2) a

private lemma parLeft_parL1_1 (k : ℕ) (a : QCS7 1) :
    parLeft k 2 (parL1 1 a) = parLeft (k + 1) 1 a := by
  simpa [castQ] using parLeft_parL1_eq (k := k) (n := 1) a

private lemma qSigma4_eq_parR1_sig3 :
    qSigma 4 = parR1 4 (qSigma 3) * parL1 4 (parL1 3 (parL1 2 qSwap)) := by
  have h1 : qSigma 4 = parR1 4 (parR1 3 (parR1 2 qSwap)) * parL1 4 (qSigma 3) := by
    rw [qSigma_succ 3]
    have hc : castQ (Nat.add_comm 2 3) (parRight 2 3 qSwap) = parR1 4 (parR1 3 (parR1 2 qSwap)) := by
      rw [parRight_succ, parRight_succ, parRight_one]; rfl
    rw [hc]
  have h3s : qSigma 3 = parR1 3 (parR1 2 qSwap) * parL1 3 (parR1 2 qSwap) * parL1 3 (parL1 2 qSwap) := by
    rw [qSigma_succ 2, qSigma_succ 1, qSigma_one]
    have hc1 : castQ (Nat.add_comm 2 2) (parRight 2 2 qSwap) = parR1 3 (parR1 2 qSwap) := by
      rw [parRight_succ, parRight_one]; rfl
    have hc2 : castQ (Nat.add_comm 2 1) (parRight 2 1 qSwap) = parR1 2 qSwap := by
      rw [parRight_one]; rfl
    rw [hc1, hc2, map_mul, mul_assoc]
  rw [h1, h3s, map_mul, map_mul, map_mul, map_mul]
  rw [parR1_parL1_eq, parR1_parL1_eq, parR1_parL1_eq]
  simp only [mul_assoc]

private lemma rep_sw01_4 :
    FunRepresents (fun i j => if i == sw01_4P j then Dyadic2.one else Dyadic2.zero)
      (evalQ (parR1 3 (parR1 2 qSwap))) :=
  FunRepresents.of_funBeq (rep_evalQ_parR1 (rep_evalQ_parR1 rep_matSwap)) (by decide)

private lemma rep_sw12_4 :
    FunRepresents (fun i j => if i == sw12_4P j then Dyadic2.one else Dyadic2.zero)
      (evalQ (parL1 3 (parR1 2 qSwap))) :=
  FunRepresents.of_funBeq (rep_evalQ_parL1 (rep_evalQ_parR1 rep_matSwap)) (by decide)

private lemma sw_h4_sw02_mcZX2 (h4 : CompleteAtS7 4) :
    parR1 3 qSwap02 * parL1 3 qMcZX2 * parR1 3 qSwap02 =
    parL1 3 (parL1 2 qSwap) * parR1 3 qMcZX2 * parL1 3 (parL1 2 qSwap) :=
  h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_conj_invol sw02_4P_lt sw02_4P_inv rep_sw02_4 (rep_evalQ_parL1 rep_matMcZX2))
    rep_mcZX2_013 (by decide))

private lemma sw_h4_sw02_mcXZ2 (h4 : CompleteAtS7 4) :
    parR1 3 qSwap02 * parL1 3 qMcXZ2 * parR1 3 qSwap02 =
    parL1 3 (parL1 2 qSwap) * parR1 3 qMcXZ2 * parL1 3 (parL1 2 qSwap) :=
  h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_conj_invol sw02_4P_lt sw02_4P_inv rep_sw02_4 (rep_evalQ_parL1 rep_matMcXZ2))
    (rep_conj_invol sw23_4P_lt sw23_4P_inv rep_sw23_4 rep_mcXZ2_012) (by decide))

private lemma sw_h4_Bc_Bd_comm (h4 : CompleteAtS7 4) :
    parR1 3 qMcZX2 * (parL1 3 (parL1 2 qSwap) * parR1 3 qMcZX2 * parL1 3 (parL1 2 qSwap)) =
    (parL1 3 (parL1 2 qSwap) * parR1 3 qMcZX2 * parL1 3 (parL1 2 qSwap)) * parR1 3 qMcZX2 :=
  h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_evalQ_mul rep_mcZX2_012 rep_mcZX2_013)
    (rep_evalQ_mul rep_mcZX2_013 rep_mcZX2_012) (by decide))

private lemma sw_h4_W4_sq (h4 : CompleteAtS7 4) :
    let sw23_4 : QCS7 4 := parL1 3 (parL1 2 qSwap)
    let cnot23_4 : QCS7 4 := parL1 3 (parL1 2 qCNOT)
    let Bc_4 : QCS7 4 := parR1 3 qMcZX2
    let Bd_4 : QCS7 4 := sw23_4 * Bc_4 * sw23_4
    let W_4 : QCS7 4 := cnot23_4 * (Bc_4 * Bd_4) * cnot23_4
    W_4 * W_4 = 1 :=
  h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_evalQ_mul rep_W4_lhs rep_W4_lhs) (rep_evalQ_one 4) (by decide))

private lemma sw_h4_sig3_sw02 (h4 : CompleteAtS7 4) :
    qSigmaInv 3 * parR1 3 qSwap02 = parR1 3 (parR1 2 qSwap) * parL1 3 (parL1 2 qSwap) := by
  have h1 : qSigma 3 * (parR1 3 (parR1 2 qSwap) * parL1 3 (parL1 2 qSwap)) = parR1 3 qSwap02 :=
    h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
      (rep_mul_perm_left sig3i_4P_lt sig3_4P_left sig3_4P_right rep_sig3_4
        (rep_mul_perm_right sw23_4P_lt rep_sw01_4 rep_sw23_4))
      rep_sw02_4 (by decide))
  calc qSigmaInv 3 * parR1 3 qSwap02
      = qSigmaInv 3 * (qSigma 3 * (parR1 3 (parR1 2 qSwap) * parL1 3 (parL1 2 qSwap))) := by rw [h1]
    _ = parR1 3 (parR1 2 qSwap) * parL1 3 (parL1 2 qSwap) := by rw [← mul_assoc, qSigma_inv_left, one_mul]

private lemma sw_h4_braid_T (h4 : CompleteAtS7 4) :
    parR1 3 qSwap02 * parL1 3 (parL1 2 qSwap) = qSigma 3 * parR1 3 (parR1 2 qSwap) :=
  h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_mul_perm_right sw23_4P_lt rep_sw02_4 rep_sw23_4)
    (rep_mul_perm_right sw01_4P_lt rep_sig3_4 rep_sw01_4) (by decide))

private lemma sw_h4_sw01_H2 (h4 : CompleteAtS7 4) :
    parR1 3 (parR1 2 qSwap) * parR1 3 (parL1 2 (parQ1 1 qH)) * parR1 3 (parR1 2 qSwap) =
    parR1 3 (parL1 2 (parQ1 1 qH)) :=
  h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_conj_invol sw01_4P_lt sw01_4P_inv rep_sw01_4 rep_H2_4) rep_H2_4 (by decide))

private lemma sw_h4_sw01_mcZAnc3 (h4 : CompleteAtS7 4) :
    parR1 3 (parR1 2 qSwap) * qMcZAnc 3 * parR1 3 (parR1 2 qSwap) = qMcZAnc 3 :=
  h4.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_conj_invol sw01_4P_lt sw01_4P_inv rep_sw01_4 rep_matMcZAnc3) rep_matMcZAnc3 (by decide))

private lemma sw_h4_mcZAnc3_CZ23 (h4 : CompleteAtS7 4) :
    qMcZAnc 3 =
      parL1 3 (parL1 2 qCZ) * (parL1 3 (parL1 2 qSwap) * parR1 3 qMcXZ2 * parL1 3 (parL1 2 qSwap)) *
      parL1 3 (parL1 2 qCZ) * (parL1 3 (parL1 2 qSwap) * parR1 3 qMcZX2 * parL1 3 (parL1 2 qSwap)) := by
  have hCZ23 : FunRepresents (fun i j => if i == j then (if i % 4 == 3 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero)
      (evalQ (parL1 3 (parL1 2 qCZ))) :=
    FunRepresents.of_funBeq (rep_evalQ_parL1 (rep_evalQ_parL1 rep_matCZ)) (by decide)
  have hXZ013 : FunRepresents (fun i j => mcXZ2_012F (sw23_4P i) (sw23_4P j))
      (evalQ (parL1 3 (parL1 2 qSwap) * parR1 3 qMcXZ2 * parL1 3 (parL1 2 qSwap))) :=
    rep_conj_invol sw23_4P_lt sw23_4P_inv rep_sw23_4 rep_mcXZ2_012
  have h123 := rep_mul_diag_right (rep_mul_diag_left hCZ23 hXZ013) hCZ23
  exact h4.eq_of_evalQ (FunRepresents.eq_of_funBeq rep_matMcZAnc3
    (rep_evalQ_mul h123 rep_mcZX2_013) (by decide))

private lemma sw_h4_sw23_sw02_CZ23 (h4 : CompleteAtS7 4) :
    (parL1 3 (parL1 2 qSwap) * parR1 3 qSwap02) * parL1 3 (parL1 2 qCZ) *
    (parR1 3 qSwap02 * parL1 3 (parL1 2 qSwap)) = parR1 3 qCZ02 := by
  have hCZ23 : FunRepresents (fun i j => if i == j then (if i % 4 == 3 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero)
      (evalQ (parL1 3 (parL1 2 qCZ))) :=
    FunRepresents.of_funBeq (rep_evalQ_parL1 (rep_evalQ_parL1 rep_matCZ)) (by decide)
  have hmid : FunRepresents (fun i j => (fun a b => if a == b then (if a % 4 == 3 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero) (sw02_4P i) (sw02_4P j))
      (evalQ (parR1 3 qSwap02 * parL1 3 (parL1 2 qCZ) * parR1 3 qSwap02)) :=
    rep_conj_invol sw02_4P_lt sw02_4P_inv rep_sw02_4 hCZ23
  have hfull := rep_conj_invol sw23_4P_lt sw23_4P_inv rep_sw23_4 hmid
  have heq : evalQ (parL1 3 (parL1 2 qSwap) * (parR1 3 qSwap02 * parL1 3 (parL1 2 qCZ) * parR1 3 qSwap02) *
      parL1 3 (parL1 2 qSwap)) = evalQ (parR1 3 qCZ02) :=
    FunRepresents.eq_of_funBeq hfull (rep_evalQ_parR1 rep_matCZ02) (by decide)
  simpa only [mul_assoc] using h4.eq_of_evalQ heq

private lemma sw_h3_sw_CZ (h3 : CompleteAtS7 3) :
    (parL1 2 qSwap * parR1 2 qSwap) * parL1 2 qCZ * (parR1 2 qSwap * parL1 2 qSwap) = parR1 2 qCZ := by
  have hmid : parR1 2 qSwap * parL1 2 qCZ * parR1 2 qSwap = qCZ02 := qSwap01_conj_id1_CZ
  have h2 : parL1 2 qSwap * qCZ02 * parL1 2 qSwap = parR1 2 qCZ :=
    h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
      (rep_evalQ_mul (rep_evalQ_mul (rep_evalQ_parL1 rep_matSwap) rep_matCZ02) (rep_evalQ_parL1 rep_matSwap))
      (rep_evalQ_parR1 rep_matCZ) (by decide))
  calc (parL1 2 qSwap * parR1 2 qSwap) * parL1 2 qCZ * (parR1 2 qSwap * parL1 2 qSwap)
      = parL1 2 qSwap * (parR1 2 qSwap * parL1 2 qCZ * parR1 2 qSwap) * parL1 2 qSwap := by simp only [mul_assoc]
    _ = parR1 2 qCZ := by rw [hmid, h2]

private lemma sw_h3_braid (h3 : CompleteAtS7 3) :
    parR1 2 qSwap * parL1 2 qSwap * parR1 2 qSwap = parL1 2 qSwap * parR1 2 qSwap * parL1 2 qSwap :=
  h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
    (rep_evalQ_mul (rep_evalQ_mul (rep_evalQ_parR1 rep_matSwap) (rep_evalQ_parL1 rep_matSwap)) (rep_evalQ_parR1 rep_matSwap))
    (rep_evalQ_mul (rep_evalQ_mul (rep_evalQ_parL1 rep_matSwap) (rep_evalQ_parR1 rep_matSwap)) (rep_evalQ_parL1 rep_matSwap))
    (by decide))

/-- `block8 (j + 1)` helper for Step 3: `[A1, A2] = 0` and `CNOT_{1→2} * (A1 * A2) * CNOT_{1→2} = A2` in `QCS7 (j + 4)`. -/
private lemma sw_block8_comm_cnot (j : ℕ) (ih : CompleteAtS7 (j + 4)) :
    let M0_4 : QCS7 (j + 4) := parR1 (j + 3) (qMcZAnc (j + 2))
    let s01_4 : QCS7 (j + 4) := parLeft (j + 1) 3 (parR1 2 qSwap)
    let s12_4 : QCS7 (j + 4) := parLeft (j + 1) 3 (parL1 2 qSwap)
    let cn12_4 : QCS7 (j + 4) := parLeft (j + 1) 3 (parL1 2 qCNOT)
    let A1 : QCS7 (j + 4) := s01_4 * M0_4 * s01_4
    let A2 : QCS7 (j + 4) := s12_4 * A1 * s12_4
    A1 * A2 = A2 * A1 ∧ cn12_4 * (A1 * A2) * cn12_4 = A2 := by
  intro M0_4 s01_4 s12_4 cn12_4 A1 A2
  let Z0 : QMat 3 := QMat.kron QMat.matZ (1 : QMat 2)
  let S01 : QMat 3 := evalQ (parR1 2 qSwap)
  let S12 : QMat 3 := evalQ (parL1 2 qSwap)
  let CN12 : QMat 3 := evalQ (parL1 2 qCNOT)
  let Z1 : QMat 3 := S01 * Z0 * S01
  let Z2 : QMat 3 := S12 * Z1 * S12
  have hZ0_rep : FunRepresents (kronF 4 matZF idF) Z0 := by
    have h := FunRepresents.kron (n1 := 1) (n2 := 2) rep_matZ (FunRepresents.one (2 ^ 2))
    simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using h
  have hS01_rep : FunRepresents (kronF 2 matSwapF idF) S01 := rep_evalQ_parR1 rep_matSwap
  have hS12_rep : FunRepresents (kronF 4 idF matSwapF) S12 := rep_evalQ_parL1 rep_matSwap
  have hCN12_rep : FunRepresents (kronF 4 idF matCNOTF) CN12 := rep_evalQ_parL1 rep_matCNOT
  have hZ1_rep : FunRepresents (fun i j => if i == j then (if i / 2 % 2 == 1 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero) Z1 :=
    FunRepresents.of_funBeq ((hS01_rep.mul hZ0_rep).mul hS01_rep) (by decide)
  have hZ2_rep : FunRepresents (fun i j => if i == j then (if i % 2 == 1 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero) Z2 :=
    FunRepresents.of_funBeq ((hS12_rep.mul hZ1_rep).mul hS12_rep) (by decide)
  have hS01_sq : S01 * S01 = 1 :=
    FunRepresents.eq_of_funBeq (hS01_rep.mul hS01_rep) (FunRepresents.one (2 ^ 3)) (by decide)
  have hS12_sq : S12 * S12 = 1 :=
    FunRepresents.eq_of_funBeq (hS12_rep.mul hS12_rep) (FunRepresents.one (2 ^ 3)) (by decide)
  have hCN12_sq : CN12 * CN12 = 1 :=
    FunRepresents.eq_of_funBeq (hCN12_rep.mul hCN12_rep) (FunRepresents.one (2 ^ 3)) (by decide)
  have hZ1Z2 : Z1 * Z2 = Z2 * Z1 :=
    FunRepresents.eq_of_funBeq (hZ1_rep.mul hZ2_rep) (hZ2_rep.mul hZ1_rep) (by decide)
  have hZ1Z2_rep : FunRepresents
      (fun i j => if i == j then (if (i / 2 % 2 == 1) != (i % 2 == 1) then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero)
      (Z1 * Z2) :=
    FunRepresents.of_funBeq (hZ1_rep.mul hZ2_rep) (by decide)
  have hCNZ1Z2 : CN12 * (Z1 * Z2) * CN12 = Z2 :=
    FunRepresents.eq_of_funBeq ((hCN12_rep.mul hZ1Z2_rep).mul hCN12_rep) hZ2_rep (by decide)
  have hM0_ev : evalQ M0_4 = block8 (j + 1) (fun q => if q.val = 2 ^ (j + 1) - 1 then Z0 else 1) := by
    dsimp [M0_4, Z0]; rw [evalQ_parR1, evalQ_qMcZAnc, matMcZAnc_succ_kron_id1_eq_block8 (j + 1)]
  have hA1_ev : evalQ A1 = block8 (j + 1) (fun q => if q.val = 2 ^ (j + 1) - 1 then Z1 else 1) := by
    dsimp [A1, s01_4]
    rw [map_mul, map_mul, evalQ_parLeft (k := j + 1) (n := 3), kron_one_eq_block8, hM0_ev, block8_mul, block8_mul]
    congr 1; funext q; split_ifs <;> simp [Z1, S01, hS01_sq]
  have hA2_ev : evalQ A2 = block8 (j + 1) (fun q => if q.val = 2 ^ (j + 1) - 1 then Z2 else 1) := by
    dsimp [A2, s12_4]
    rw [map_mul, map_mul, evalQ_parLeft (k := j + 1) (n := 3), kron_one_eq_block8, hA1_ev, block8_mul, block8_mul]
    congr 1; funext q; split_ifs <;> simp [Z2, S12, hS12_sq]
  constructor
  · apply ih.eq_of_evalQ
    rw [map_mul evalQ A1 A2, map_mul evalQ A2 A1, hA1_ev, hA2_ev, block8_mul, block8_mul]
    congr 1; funext q; split_ifs <;> simp [hZ1Z2]
  · apply ih.eq_of_evalQ
    rw [map_mul evalQ (cn12_4 * (A1 * A2)) cn12_4, map_mul evalQ cn12_4 (A1 * A2), map_mul evalQ A1 A2]
    dsimp [cn12_4]
    rw [evalQ_parLeft (k := j + 1) (n := 3), kron_one_eq_block8, hA1_ev, hA2_ev,
      block8_mul, block8_mul, block8_mul]
    congr 1; funext q; split_ifs <;> simp [CN12, hCN12_sq, hCNZ1Z2]

/-- `block8 (j + 1)` helper for Step 4: `M0_4` commutes with `parLeft (j + 1) 3 qCZ02` in `QCS7 (j + 4)`. -/
private lemma sw_block8_M0_CZ02 (j : ℕ) (ih : CompleteAtS7 (j + 4)) :
    parR1 (j + 3) (qMcZAnc (j + 2)) * parLeft (j + 1) 3 qCZ02 =
    parLeft (j + 1) 3 qCZ02 * parR1 (j + 3) (qMcZAnc (j + 2)) := by
  let Z0 : QMat 3 := QMat.kron QMat.matZ (1 : QMat 2)
  have hZ0_rep : FunRepresents (kronF 4 matZF idF) Z0 := by
    have h := FunRepresents.kron (n1 := 1) (n2 := 2) rep_matZ (FunRepresents.one (2 ^ 2))
    simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using h
  have hcomm : Z0 * evalQ qCZ02 = evalQ qCZ02 * Z0 :=
    FunRepresents.eq_of_funBeq (hZ0_rep.mul rep_matCZ02) (rep_matCZ02.mul hZ0_rep) (by decide)
  apply ih.eq_of_evalQ
  rw [map_mul, map_mul, evalQ_parR1, evalQ_qMcZAnc, matMcZAnc_succ_kron_id1_eq_block8 (j + 1),
    evalQ_parLeft (k := j + 1) (n := 3), kron_one_eq_block8, block8_mul, block8_mul]
  congr 1; funext q; split_ifs <;> simp [Z0, hcomm]

/-- **Inductive `swap-anc` step (`m = j + 3`)** from `CompleteAtS7 (j + 4)` + `CompleteAtS7 4` + `(Canc)`! -/
theorem s7_swap_anc_step (j : ℕ) (ih : CompleteAtS7 (j + 4)) (h4 : CompleteAtS7 4) :
    parR1 (j + 4) (qMcZAnc (j + 3)) * parLeft (j + 3) 2 qSwap =
    parLeft (j + 3) 2 qSwap * parR1 (j + 4) (qMcZAnc (j + 3)) := by
  have h3 : CompleteAtS7 3 := h4.down
  -- Work on j + 7 wires: (j + 1) top controls + 6 tail wires {0,1,2,3,4,5}.
  let lift6 : QCS7 6 →* QCS7 (j + 7) := parLeft (j + 1) 6
  let M0 : QCS7 (j + 7) := parRight (j + 3) 4 (qMcZAnc (j + 2))
  let s01_6 : QCS7 6 := parR1 5 (parR1 4 (parR1 3 (parR1 2 qSwap)))
  let s12_6 : QCS7 6 := parL1 5 (parR1 4 (parR1 3 (parR1 2 qSwap)))
  let s23_6 : QCS7 6 := parL1 5 (parL1 4 (parR1 3 (parR1 2 qSwap)))
  let s34_6 : QCS7 6 := parL1 5 (parL1 4 (parL1 3 (parR1 2 qSwap)))
  let s02_6 : QCS7 6 := parR1 5 (parR1 4 (parR1 3 qSwap02))
  let cnot23_6 : QCS7 6 := parL1 5 (parL1 4 (parR1 3 (parR1 2 qCNOT)))
  let Bc_6 : QCS7 6 := parR1 5 (parR1 4 (parR1 3 qMcZX2))
  let Bci_6 : QCS7 6 := parR1 5 (parR1 4 (parR1 3 qMcXZ2))
  let Bd_6 : QCS7 6 := s23_6 * Bc_6 * s23_6
  let Bdi_6 : QCS7 6 := s23_6 * Bci_6 * s23_6
  let Ac : QCS7 (j + 7) := lift6 s02_6 * M0 * lift6 s02_6
  let Ad : QCS7 (j + 7) := lift6 s23_6 * Ac * lift6 s23_6
  let Bc : QCS7 (j + 7) := lift6 Bc_6
  let Bci : QCS7 (j + 7) := lift6 Bci_6
  let Bd : QCS7 (j + 7) := lift6 Bd_6
  let Bdi : QCS7 (j + 7) := lift6 Bdi_6
  let Mc5 : QCS7 (j + 5) := parR1 (j + 4) (qMcZAnc (j + 3))
  let sw5 : QCS7 (j + 5) := parLeft (j + 3) 2 qSwap
  let M_c : QCS7 (j + 7) := parRight (j + 5) 2 Mc5
  let M_d : QCS7 (j + 7) := lift6 s23_6 * M_c * lift6 s23_6
  -- Wiring identities connecting parLeft/parRight and lift6 (zero castQ!)
  have h_lift6_r3 : ∀ x : QCS7 3,
      lift6 (parR1 5 (parR1 4 (parR1 3 x))) = parRight (j + 4) 3 (parLeft (j + 1) 3 x) := by
    intro x
    dsimp [lift6]
    rw [parLeft_parR1_eq, parLeft_parR1_eq, parLeft_parR1_eq, parRight_succ, parRight_succ, parRight_one]
  have h_lift6_l2 : ∀ x : QCS7 4, lift6 (parL1 5 (parL1 4 x)) = parLeft (j + 3) 4 x := by
    intro x; dsimp [lift6]; rw [parLeft_parL1_5, parLeft_parL1_4]
  have h_lift6_s23 : lift6 s23_6 = parRight (j + 5) 2 sw5 := by
    dsimp [s23_6, sw5]
    rw [h_lift6_l2, parLeft_parR1_eq, parLeft_parR1_eq, parRight_succ, parRight_one]
  have h_lift6_s12 : lift6 s12_6 = parRight (j + 4) 3 (parLeft (j + 2) 2 qSwap) := by
    dsimp [lift6, s12_6]
    rw [parLeft_parL1_5, parLeft_parR1_eq, parLeft_parR1_eq, parLeft_parR1_eq,
      parRight_succ, parRight_succ, parRight_one]
  have h_M0_r3 : M0 = parRight (j + 4) 3 (parR1 (j + 3) (qMcZAnc (j + 2))) := by
    dsimp [M0]; simp only [parRight_succ, parRight_one]
  -- Basic involutions
  have hs02_sq : lift6 s02_6 * lift6 s02_6 = 1 := by
    dsimp [s02_6]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, qSwap02_sq, map_one, map_one, map_one, map_one]
  have hs23_sq : lift6 s23_6 * lift6 s23_6 = 1 := by
    dsimp [s23_6]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, qSwap_sq,
      map_one, map_one, map_one, map_one, map_one]
  have hcnot23_sq : lift6 cnot23_6 * lift6 cnot23_6 = 1 := by
    dsimp [cnot23_6]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, qCNOT_sq,
      map_one, map_one, map_one, map_one, map_one]
  have hM0_sq : M0 * M0 = 1 := by
    have h4sq : parR1 (j + 3) (qMcZAnc (j + 2)) * parR1 (j + 3) (qMcZAnc (j + 2)) = 1 := by
      apply ih.eq_of_evalQ
      rw [map_mul, map_one, evalQ_parR1, evalQ_qMcZAnc, matMcZAnc_kron_id1_eq_block4,
        block4_mul, ← block4_one (j + 2)]
      congr 1; funext q; split_ifs <;> simp
    rw [h_M0_r3, ← map_mul, h4sq, map_one]
  have hAc_sq : Ac * Ac = 1 := by dsimp [Ac]; rw [← conj_inv_mul hs02_sq, hM0_sq, mul_one, hs02_sq]
  have hAd_sq : Ad * Ad = 1 := by dsimp [Ad]; rw [← conj_inv_mul hs23_sq, hAc_sq, mul_one, hs23_sq]
  -- Expand M_c and M_d via qMcZAnc_succ3 j
  have hMc_exp : M_c = Ac * Bci * Ac * Bc := by
    have h1 : M_c = parRight (j + 4) 3 (qMcZAnc (j + 3)) := by
      dsimp [M_c, Mc5]; simp only [parRight_succ, parRight_one]
    rw [h1, qMcZAnc_succ3 j]
    simp only [map_mul]
    rw [← h_lift6_r3 qSwap02, ← h_lift6_r3 qMcXZ2, ← h_lift6_r3 qMcZX2, ← h_M0_r3]
  have hMd_exp : M_d = Ad * Bdi * Ad * Bd := by
    dsimp [M_d]; rw [hMc_exp, conj_inv_mul4 hs23_sq]
    dsimp [Ad, Bd, Bdi, Bc, Bci, Bd_6, Bdi_6]; simp only [map_mul]
  -- Step 1: Master Lemma 1 — M0 commutes with any 4-qubit gate on tail {1,2,3,4}
  have hM0_s12 : M0 * lift6 s12_6 = lift6 s12_6 * M0 := by
    have h4c : parR1 (j + 3) (qMcZAnc (j + 2)) * parLeft (j + 2) 2 qSwap =
        parLeft (j + 2) 2 qSwap * parR1 (j + 3) (qMcZAnc (j + 2)) := by
      apply ih.eq_of_evalQ
      rw [map_mul, map_mul, evalQ_parR1, evalQ_qMcZAnc, matMcZAnc_kron_id1_eq_block4 (j + 2),
        evalQ_parLeft (k := j + 2) (n := 2) qSwap, evalQ_qSwap, kron_one_eq_block4, block4_mul, block4_mul]
      congr 1; funext q; split_ifs <;> simp
    rw [h_M0_r3, h_lift6_s12, ← map_mul, ← map_mul, h4c]
  have hM0_2345 : ∀ x : QCS7 4, M0 * lift6 (parL1 5 (parL1 4 x)) = lift6 (parL1 5 (parL1 4 x)) * M0 := by
    intro x; rw [h_lift6_l2]; exact parRight_parLeft_comm (qMcZAnc (j + 2)) x
  have hM0_comm_1234 : ∀ x : QCS7 4, M0 * lift6 (parR1 5 (parL1 4 x)) = lift6 (parR1 5 (parL1 4 x)) * M0 := by
    intro x
    let S : QCS7 (j + 7) := lift6 (parL1 5 (qSigma 4))
    let Si : QCS7 (j + 7) := lift6 (parL1 5 (qSigmaInv 4))
    have hSL : Si * S = 1 := by dsimp [S, Si]; rw [← map_mul, ← map_mul, qSigma_inv_left, map_one, map_one]
    have hSR : S * Si = 1 := by dsimp [S, Si]; rw [← map_mul, ← map_mul, qSigma_inv_right, map_one, map_one]
    have hS_eq : S = lift6 s12_6 * lift6 (parL1 5 (parL1 4 (qSigma 3))) := by
      dsimp [S, s12_6]; rw [← map_mul, ← map_mul, qSigma_succ 3]
      have hc : castQ (Nat.add_comm 2 3) (parRight 2 3 qSwap) = parR1 4 (parR1 3 (parR1 2 qSwap)) := by
        rw [parRight_succ, parRight_succ, parRight_one]; rfl
      rw [hc]
    have hM0_S : M0 * S = S * M0 := by
      rw [hS_eq, ← mul_assoc, hM0_s12, mul_assoc, hM0_2345 (qSigma 3), ← mul_assoc]
    have hM0_Si : Si * M0 * S = M0 := by rw [mul_assoc Si M0 S, hM0_S, ← mul_assoc, hSL, one_mul]
    have hconj_x : Si * lift6 (parL1 5 (parL1 4 x)) * S = lift6 (parR1 5 (parL1 4 x)) := by
      dsimp [S, Si]; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, qSigma_conj_parL1, parR1_parL1_eq]
    calc M0 * lift6 (parR1 5 (parL1 4 x))
        = (Si * M0 * S) * (Si * lift6 (parL1 5 (parL1 4 x)) * S) := by rw [hM0_Si, hconj_x]
      _ = Si * (M0 * lift6 (parL1 5 (parL1 4 x))) * S := (conj_inv_mul hSR _ _).symm
      _ = Si * (lift6 (parL1 5 (parL1 4 x)) * M0) * S := by rw [hM0_2345 x]
      _ = (Si * lift6 (parL1 5 (parL1 4 x)) * S) * (Si * M0 * S) := conj_inv_mul hSR _ _
      _ = lift6 (parR1 5 (parL1 4 x)) * M0 := by rw [hM0_Si, hconj_x]
  -- Step 2: Cross-commutations [Ac, Bd] = [Ac, Bdi] = [Ad, Bc] = [Ad, Bci] = 0 and [Bc, Bd] = 0
  have hAc_Bd : Ac * Bd = Bd * Ac := by
    have h1 := hM0_comm_1234 (parR1 3 qMcZX2)
    have hconj_B : lift6 s02_6 * lift6 (parR1 5 (parL1 4 (parR1 3 qMcZX2))) * lift6 s02_6 = Bd := by
      dsimp [Bd, Bd_6, s02_6, s23_6, Bc_6]
      rw [← parR1_parL1_eq qMcZX2]
      simp only [← map_mul]
      rw [sw_h4_sw02_mcZX2 h4]
      simp only [map_mul, parR1_parL1_eq]
    calc Ac * Bd = (lift6 s02_6 * M0 * lift6 s02_6) * (lift6 s02_6 * lift6 (parR1 5 (parL1 4 (parR1 3 qMcZX2))) * lift6 s02_6) := by rw [hconj_B]
      _ = lift6 s02_6 * (M0 * lift6 (parR1 5 (parL1 4 (parR1 3 qMcZX2)))) * lift6 s02_6 := (conj_inv_mul hs02_sq _ _).symm
      _ = lift6 s02_6 * (lift6 (parR1 5 (parL1 4 (parR1 3 qMcZX2))) * M0) * lift6 s02_6 := by rw [h1]
      _ = (lift6 s02_6 * lift6 (parR1 5 (parL1 4 (parR1 3 qMcZX2))) * lift6 s02_6) * (lift6 s02_6 * M0 * lift6 s02_6) := conj_inv_mul hs02_sq _ _
      _ = Bd * Ac := by rw [hconj_B]
  have hAc_Bdi : Ac * Bdi = Bdi * Ac := by
    have h1 := hM0_comm_1234 (parR1 3 qMcXZ2)
    have hconj_B : lift6 s02_6 * lift6 (parR1 5 (parL1 4 (parR1 3 qMcXZ2))) * lift6 s02_6 = Bdi := by
      dsimp [Bdi, Bdi_6, s02_6, s23_6, Bci_6]
      rw [← parR1_parL1_eq qMcXZ2]
      simp only [← map_mul]
      rw [sw_h4_sw02_mcXZ2 h4]
      simp only [map_mul, parR1_parL1_eq]
    calc Ac * Bdi = (lift6 s02_6 * M0 * lift6 s02_6) * (lift6 s02_6 * lift6 (parR1 5 (parL1 4 (parR1 3 qMcXZ2))) * lift6 s02_6) := by rw [hconj_B]
      _ = lift6 s02_6 * (M0 * lift6 (parR1 5 (parL1 4 (parR1 3 qMcXZ2)))) * lift6 s02_6 := (conj_inv_mul hs02_sq _ _).symm
      _ = lift6 s02_6 * (lift6 (parR1 5 (parL1 4 (parR1 3 qMcXZ2))) * M0) * lift6 s02_6 := by rw [h1]
      _ = (lift6 s02_6 * lift6 (parR1 5 (parL1 4 (parR1 3 qMcXZ2))) * lift6 s02_6) * (lift6 s02_6 * M0 * lift6 s02_6) := conj_inv_mul hs02_sq _ _
      _ = Bdi * Ac := by rw [hconj_B]
  have hAd_Bc : Ad * Bc = Bc * Ad := by
    have hs23_Bd : lift6 s23_6 * Bd * lift6 s23_6 = Bc := by
      dsimp [Bd, Bd_6, Bc]; simp only [map_mul, mul_assoc, hs23_sq, mul_one]
      rw [← mul_assoc (lift6 s23_6) (lift6 s23_6), hs23_sq, one_mul]
    calc Ad * Bc = (lift6 s23_6 * Ac * lift6 s23_6) * (lift6 s23_6 * Bd * lift6 s23_6) := by rw [hs23_Bd]
      _ = lift6 s23_6 * (Ac * Bd) * lift6 s23_6 := (conj_inv_mul hs23_sq _ _).symm
      _ = lift6 s23_6 * (Bd * Ac) * lift6 s23_6 := by rw [hAc_Bd]
      _ = (lift6 s23_6 * Bd * lift6 s23_6) * (lift6 s23_6 * Ac * lift6 s23_6) := conj_inv_mul hs23_sq _ _
      _ = Bc * Ad := by rw [hs23_Bd]
  have hAd_Bci : Ad * Bci = Bci * Ad := by
    have hs23_Bdi : lift6 s23_6 * Bdi * lift6 s23_6 = Bci := by
      dsimp [Bdi, Bdi_6, Bci]; simp only [map_mul, mul_assoc, hs23_sq, mul_one]
      rw [← mul_assoc (lift6 s23_6) (lift6 s23_6), hs23_sq, one_mul]
    calc Ad * Bci = (lift6 s23_6 * Ac * lift6 s23_6) * (lift6 s23_6 * Bdi * lift6 s23_6) := by rw [hs23_Bdi]
      _ = lift6 s23_6 * (Ac * Bdi) * lift6 s23_6 := (conj_inv_mul hs23_sq _ _).symm
      _ = lift6 s23_6 * (Bdi * Ac) * lift6 s23_6 := by rw [hAc_Bdi]
      _ = (lift6 s23_6 * Bdi * lift6 s23_6) * (lift6 s23_6 * Ac * lift6 s23_6) := conj_inv_mul hs23_sq _ _
      _ = Bci * Ad := by rw [hs23_Bdi]
  have hBc_Bci : Bc * Bci = 1 := by
    dsimp [Bc, Bci, Bc_6, Bci_6]; simp only [← map_mul]; rw [qMcZX2_mcXZ2_inv]; simp only [map_one]
  have hBci_Bc : Bci * Bc = 1 := by
    dsimp [Bc, Bci, Bc_6, Bci_6]; simp only [← map_mul]; rw [qMcXZ2_mcZX2_inv]; simp only [map_one]
  have hBd_Bdi : Bd * Bdi = 1 := by
    dsimp [Bd, Bdi, Bd_6, Bdi_6]; simp only [map_mul]
    rw [← conj_inv_mul hs23_sq, hBc_Bci, mul_one, hs23_sq]
  have hBdi_Bd : Bdi * Bd = 1 := by
    dsimp [Bd, Bdi, Bd_6, Bdi_6]; simp only [map_mul]
    rw [← conj_inv_mul hs23_sq, hBci_Bc, mul_one, hs23_sq]
  have hBc_Bd : Bc * Bd = Bd * Bc := by
    dsimp [Bc, Bd, Bc_6, Bd_6, s23_6]
    have h4eq := congrArg (fun x => lift6 (parR1 5 (parR1 4 x))) (sw_h4_Bc_Bd_comm h4)
    simpa only [map_mul, parR1_parL1_eq] using h4eq
  have hBc_Bdi : Bc * Bdi = Bdi * Bc := by
    calc Bc * Bdi = Bdi * (Bd * Bc) * Bdi := by rw [← mul_assoc, hBdi_Bd, one_mul]
      _ = Bdi * (Bc * Bd) * Bdi := by rw [hBc_Bd]
      _ = Bdi * Bc := by rw [mul_assoc, mul_assoc, hBd_Bdi, mul_one]
  -- Step 3: [Ac, Ad] = 0 and cnot23 * (Ac * Ad) * cnot23 = Ad (via qSigmaInv 3 + block8 (j + 1))
  have hStep3 : Ac * Ad = Ad * Ac ∧ lift6 cnot23_6 * (Ac * Ad) * lift6 cnot23_6 = Ad := by
    let P : QCS7 (j + 7) := lift6 (parR1 5 (parR1 4 (qSigmaInv 3)))
    let Pi : QCS7 (j + 7) := lift6 (parR1 5 (parR1 4 (qSigma 3)))
    have hPL : P * Pi = 1 := by dsimp [P, Pi]; simp only [← map_mul]; rw [qSigma_inv_left]; simp only [map_one]
    have hPR : Pi * P = 1 := by dsimp [P, Pi]; simp only [← map_mul]; rw [qSigma_inv_right]; simp only [map_one]
    have hP_s02 : P * lift6 s02_6 = lift6 s01_6 * lift6 s23_6 := by
      dsimp [P, s02_6, s01_6, s23_6]
      have h4eq := congrArg (fun x => lift6 (parR1 5 (parR1 4 x))) (sw_h4_sig3_sw02 h4)
      simpa only [map_mul, parR1_parL1_eq] using h4eq
    have hs02_Pi : lift6 s02_6 * Pi = lift6 s23_6 * lift6 s01_6 := by
      have hs01_sq : lift6 s01_6 * lift6 s01_6 = 1 := by
        dsimp [s01_6]; simp only [← map_mul]; rw [qSwap_sq]; simp only [map_one]
      calc lift6 s02_6 * Pi
          = (lift6 s23_6 * lift6 s01_6) * ((lift6 s01_6 * lift6 s23_6) * (lift6 s02_6 * Pi)) := by
            simp only [mul_assoc]
            rw [← mul_assoc (lift6 s01_6) (lift6 s01_6), hs01_sq, one_mul,
              ← mul_assoc (lift6 s23_6) (lift6 s23_6), hs23_sq, one_mul]
        _ = (lift6 s23_6 * lift6 s01_6) * ((P * lift6 s02_6) * (lift6 s02_6 * Pi)) := by rw [← hP_s02]
        _ = lift6 s23_6 * lift6 s01_6 := by
            simp only [mul_assoc]
            rw [← mul_assoc (lift6 s02_6) (lift6 s02_6), hs02_sq, one_mul, hPL, mul_one]
    have hM0_s23 : M0 * lift6 s23_6 = lift6 s23_6 * M0 := by
      dsimp [s23_6]; exact hM0_2345 (parR1 3 (parR1 2 qSwap))
    let A1_4 : QCS7 (j + 4) := parLeft (j + 1) 3 (parR1 2 qSwap) * parR1 (j + 3) (qMcZAnc (j + 2)) * parLeft (j + 1) 3 (parR1 2 qSwap)
    let A2_4 : QCS7 (j + 4) := parLeft (j + 1) 3 (parL1 2 qSwap) * A1_4 * parLeft (j + 1) 3 (parL1 2 qSwap)
    let cn12_4 : QCS7 (j + 4) := parLeft (j + 1) 3 (parL1 2 qCNOT)
    have hPAc : P * Ac * Pi = parRight (j + 4) 3 A1_4 := by
      calc P * Ac * Pi = (P * lift6 s02_6) * M0 * (lift6 s02_6 * Pi) := by dsimp [Ac]; simp only [mul_assoc]
        _ = lift6 s01_6 * (lift6 s23_6 * M0 * lift6 s23_6) * lift6 s01_6 := by
            rw [hP_s02, hs02_Pi]; simp only [mul_assoc]
        _ = lift6 s01_6 * M0 * lift6 s01_6 := by
            rw [← hM0_s23, mul_assoc M0 (lift6 s23_6) (lift6 s23_6), hs23_sq, mul_one]
        _ = parRight (j + 4) 3 A1_4 := by
            dsimp [A1_4, s01_6]; rw [h_M0_r3, h_lift6_r3 (parR1 2 qSwap)]; simp only [map_mul]
    have hPs23 : P * lift6 s23_6 * Pi = parRight (j + 4) 3 (parLeft (j + 1) 3 (parL1 2 qSwap)) := by
      dsimp [P, Pi, s23_6]
      have h1 : parL1 5 (parL1 4 (parR1 3 (parR1 2 qSwap))) = parR1 5 (parR1 4 (parL1 3 (parL1 2 qSwap))) := by
        rw [parR1_parL1_eq, parR1_parL1_eq, parR1_parL1_eq, parR1_parL1_eq]
      rw [h1, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        qSigma_conj_parL1, h_lift6_r3 (parL1 2 qSwap)]
    have hPAd : P * Ad * Pi = parRight (j + 4) 3 A2_4 := by
      dsimp [Ad]; rw [conj_inv_mul3 hPR, hPs23, hPAc]
      dsimp [A2_4]; simp only [map_mul]
    have hPcn : P * lift6 cnot23_6 * Pi = parRight (j + 4) 3 cn12_4 := by
      dsimp [P, Pi, cnot23_6, cn12_4]
      have h1 : parL1 5 (parL1 4 (parR1 3 (parR1 2 qCNOT))) = parR1 5 (parR1 4 (parL1 3 (parL1 2 qCNOT))) := by
        rw [parR1_parL1_eq, parR1_parL1_eq, parR1_parL1_eq, parR1_parL1_eq]
      rw [h1, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        qSigma_conj_parL1, h_lift6_r3 (parL1 2 qCNOT)]
    have ⟨hb1, hb2⟩ := sw_block8_comm_cnot j ih
    constructor
    · have hconj : P * (Ac * Ad) * Pi = P * (Ad * Ac) * Pi := by
        rw [conj_inv_mul hPR Ac Ad, conj_inv_mul hPR Ad Ac, hPAc, hPAd, ← map_mul, ← map_mul, hb1]
      calc Ac * Ad = Pi * (P * (Ac * Ad) * Pi) * P := by
            simp only [mul_assoc, hPR, mul_one]; rw [← mul_assoc Pi P, hPR, one_mul]
        _ = Pi * (P * (Ad * Ac) * Pi) * P := by rw [hconj]
        _ = Ad * Ac := by
            simp only [mul_assoc, hPR, mul_one]; rw [← mul_assoc Pi P, hPR, one_mul]
    · have hconj : P * (lift6 cnot23_6 * (Ac * Ad) * lift6 cnot23_6) * Pi = P * Ad * Pi := by
        rw [conj_inv_mul3 hPR (lift6 cnot23_6) (Ac * Ad) (lift6 cnot23_6), conj_inv_mul hPR Ac Ad,
          hPcn, hPAc, hPAd, ← map_mul, ← map_mul, ← map_mul, hb2]
      calc lift6 cnot23_6 * (Ac * Ad) * lift6 cnot23_6
          = Pi * (P * (lift6 cnot23_6 * (Ac * Ad) * lift6 cnot23_6) * Pi) * P := by
            simp only [mul_assoc, hPR, mul_one]; rw [← mul_assoc Pi P, hPR, one_mul]
        _ = Pi * (P * Ad * Pi) * P := by rw [hconj]
        _ = Ad := by
            simp only [mul_assoc, hPR, mul_one]; rw [← mul_assoc Pi P, hPR, one_mul]
  -- Step 4: Lift 5-qubit W-identity and prove Ad commutes with W = T * U
  let sw23_4 : QCS7 4 := parL1 3 (parL1 2 qSwap)
  let cnot23_4 : QCS7 4 := parL1 3 (parL1 2 qCNOT)
  let Bc_4 : QCS7 4 := parR1 3 qMcZX2
  let Bd_4 : QCS7 4 := sw23_4 * Bc_4 * sw23_4
  let W_4 : QCS7 4 := cnot23_4 * (Bc_4 * Bd_4) * cnot23_4
  let sw23_5 : QCS7 5 := parR1 4 sw23_4
  let sw34_5 : QCS7 5 := parL1 4 (parL1 3 (parL1 2 qSwap))
  let sw02_5 : QCS7 5 := parR1 4 (parR1 3 qSwap02)
  let sw01_5 : QCS7 5 := parR1 4 (parR1 3 (parR1 2 qSwap))
  let H2_5 : QCS7 5 := parR1 4 (parR1 3 (parL1 2 (parQ1 1 qH)))
  let M3_012_4 : QCS7 5 := sw34_5 * parR1 4 (qMcZAnc 3) * sw34_5
  let M3_013_4 : QCS7 5 := sw23_5 * M3_012_4 * sw23_5
  let T_5 : QCS7 5 := H2_5 * M3_012_4 * H2_5
  let U_5 : QCS7 5 := M3_013_4
  let W : QCS7 (j + 7) := lift6 (parR1 5 (parR1 4 W_4))
  let T : QCS7 (j + 7) := lift6 (parR1 5 T_5)
  let U : QCS7 (j + 7) := lift6 (parR1 5 U_5)
  have hW_eq_TU : W = T * U := by
    dsimp [W, T, U, T_5, U_5]
    rw [← map_mul, ← map_mul]
    exact congrArg (fun x => lift6 (parR1 5 x)) (s7_W_identity_5q h4)
  have hW_conj : lift6 cnot23_6 * (Bc * Bd) * lift6 cnot23_6 = W := by
    dsimp [W, W_4, cnot23_4, Bc_4, Bd_4, sw23_4, cnot23_6, Bc, Bd, Bc_6, Bd_6, s23_6]
    simp only [map_mul, parR1_parL1_eq]
  have hW_sq : W * W = 1 := by
    dsimp [W]; simp only [← map_mul]; rw [sw_h4_W4_sq h4]; simp only [map_one]
  -- 5-qubit permutation Q_5 = sw23_5 * sw02_5 sends M0 ↦ Ad
  let Q_5 : QCS7 5 := sw23_5 * sw02_5
  let Qi_5 : QCS7 5 := sw02_5 * sw23_5
  have hsw23_5_sq : sw23_5 * sw23_5 = 1 := by
    dsimp [sw23_5, sw23_4]; simp only [← map_mul]; rw [qSwap_sq]; simp only [map_one]
  have hsw02_5_sq : sw02_5 * sw02_5 = 1 := by
    dsimp [sw02_5]; simp only [← map_mul]; rw [qSwap02_sq]; simp only [map_one]
  have hsw34_5_sq : sw34_5 * sw34_5 = 1 := by
    dsimp [sw34_5]; simp only [← map_mul]; rw [qSwap_sq]; simp only [map_one]
  have hsw01_5_sq : sw01_5 * sw01_5 = 1 := by
    dsimp [sw01_5]; simp only [← map_mul]; rw [qSwap_sq]; simp only [map_one]
  have hQ5_L : Qi_5 * Q_5 = 1 := by
    dsimp [Q_5, Qi_5]; simp only [mul_assoc]
    rw [← mul_assoc sw23_5 sw23_5, hsw23_5_sq, one_mul, hsw02_5_sq]
  have hQ5_R : Q_5 * Qi_5 = 1 := by
    dsimp [Q_5, Qi_5]; simp only [mul_assoc]
    rw [← mul_assoc sw02_5 sw02_5, hsw02_5_sq, one_mul, hsw23_5_sq]
  have hQ_Ad : lift6 (parR1 5 Q_5) * M0 * lift6 (parR1 5 Qi_5) = Ad := by
    dsimp [Ad, Ac, Q_5, Qi_5, s23_6, s02_6, sw23_5, sw23_4, sw02_5]
    simp only [map_mul, parR1_parL1_eq, mul_assoc]
  have hdisj_32_5 : ∀ x : QCS7 3, parR1 4 (parR1 3 x) * sw34_5 = sw34_5 * parR1 4 (parR1 3 x) := by
    intro x
    have hL : parR1 4 (parR1 3 x) = parRight 3 2 x := (parRight_succ (n := 3) (m := 1) x).symm
    have hR : sw34_5 = parLeft 3 2 qSwap := by
      dsimp [sw34_5]; rw [qSwap, parL1_mk, parL1_mk, parL1_mk, parLeft_mk, mkS7_eq_iff]
      have p1 : QCEqvS7 5 (.par .id1 (.par .id1 (.par .id1 .swap))) (.par (.par .id1 .id1) (.par .id1 .swap)) :=
        s7_cast (by omega) (.prop (.symm (.par_assoc .id1 .id1 (.par .id1 .swap))))
      have p2 : QCEqvS7 5 (.par (.par .id1 .id1) (.par .id1 .swap)) (.par (.par (.par .id1 .id1) .id1) .swap) :=
        s7_cast (by omega) (.prop (.symm (.par_assoc (.par .id1 .id1) .id1 .swap)))
      have p3 : QCEqvS7 3 (.par (.par .id1 .id1) .id1) (idN 3) :=
        .prop (.par_cong (.par_cong (.symm (.empty_left .id1)) (.refl .id1)) (.refl .id1))
      exact .trans p1 (.trans p2 (s7_cast (by omega) (.par_cong p3 (.refl .swap))))
    rw [hL, hR]; exact parRight_parLeft_comm x qSwap
  have hbraid5 : Qi_5 * sw34_5 = qSigma 4 * sw01_5 := by
    calc Qi_5 * sw34_5 = (parR1 4 (qSigma 3) * sw01_5) * sw34_5 := by
          dsimp [Qi_5, sw02_5, sw23_5, sw23_4, sw01_5]
          rw [← map_mul, sw_h4_braid_T h4, map_mul]
      _ = (parR1 4 (qSigma 3) * sw34_5) * sw01_5 := by
          rw [mul_assoc, hdisj_32_5 (parR1 2 qSwap), ← mul_assoc]
      _ = qSigma 4 * sw01_5 := by rw [← qSigma4_eq_parR1_sig3]
  have hbraid5_inv : sw34_5 * Q_5 = sw01_5 * qSigmaInv 4 := by
    calc sw34_5 * Q_5
        = (sw01_5 * qSigmaInv 4) * ((qSigma 4 * sw01_5) * (sw34_5 * Q_5)) := by
          simp only [mul_assoc]
          rw [← mul_assoc (qSigmaInv 4) (qSigma 4), qSigma_inv_left, one_mul,
            ← mul_assoc sw01_5 sw01_5, hsw01_5_sq, one_mul]
      _ = (sw01_5 * qSigmaInv 4) * ((Qi_5 * sw34_5) * (sw34_5 * Q_5)) := by rw [← hbraid5]
      _ = sw01_5 * qSigmaInv 4 := by
          simp only [mul_assoc]
          rw [← mul_assoc sw34_5 sw34_5, hsw34_5_sq, one_mul, hQ5_L, mul_one]
  -- Step 4a: Ad * T = T * Ad
  have hAd_T : Ad * T = T * Ad := by
    let xT : QCS7 4 := parR1 3 (parL1 2 (parQ1 1 qH)) * qMcZAnc 3 * parR1 3 (parL1 2 (parQ1 1 qH))
    have hQiT : Qi_5 * T_5 * Q_5 = parL1 4 xT := by
      have hsw34_H2 : sw34_5 * H2_5 * sw34_5 = H2_5 := by
        dsimp [H2_5]; rw [← hdisj_32_5 (parL1 2 (parQ1 1 qH)), mul_assoc, hsw34_5_sq, mul_one]
      have hT_eq : T_5 = sw34_5 * parR1 4 xT * sw34_5 := by
        dsimp [T_5, M3_012_4, xT, H2_5]
        rw [map_mul, map_mul, conj_inv_mul3 hsw34_5_sq, hsw34_H2]
      have hsw01_xT : parR1 3 (parR1 2 qSwap) * xT * parR1 3 (parR1 2 qSwap) = xT := by
        have hsq : parR1 3 (parR1 2 qSwap) * parR1 3 (parR1 2 qSwap) = 1 := by
          simp only [← map_mul]; rw [qSwap_sq]; simp only [map_one]
        dsimp [xT]; rw [conj_inv_mul3 hsq, sw_h4_sw01_H2 h4, sw_h4_sw01_mcZAnc3 h4]
      calc Qi_5 * T_5 * Q_5 = (Qi_5 * sw34_5) * parR1 4 xT * (sw34_5 * Q_5) := by
            rw [hT_eq]; simp only [mul_assoc]
        _ = qSigma 4 * (sw01_5 * parR1 4 xT * sw01_5) * qSigmaInv 4 := by
            rw [hbraid5, hbraid5_inv]; simp only [mul_assoc]
        _ = qSigma 4 * parR1 4 xT * qSigmaInv 4 := by
            dsimp [sw01_5]; rw [← map_mul, ← map_mul, hsw01_xT]
        _ = parL1 4 xT := qSigma_conj_parR1 xT
    have hT_conj : lift6 (parR1 5 Q_5) * lift6 (parR1 5 (parL1 4 xT)) * lift6 (parR1 5 Qi_5) = T := by
      dsimp [T]; rw [← hQiT]; simp only [← map_mul, mul_assoc, hQ5_R, mul_one]
      rw [← mul_assoc Q_5 Qi_5, hQ5_R, one_mul]
    have hQR6 : lift6 (parR1 5 Qi_5) * lift6 (parR1 5 Q_5) = 1 := by
      simp only [← map_mul]; rw [hQ5_L]; simp only [map_one]
    calc Ad * T = (lift6 (parR1 5 Q_5) * M0 * lift6 (parR1 5 Qi_5)) *
                  (lift6 (parR1 5 Q_5) * lift6 (parR1 5 (parL1 4 xT)) * lift6 (parR1 5 Qi_5)) := by rw [hQ_Ad, hT_conj]
      _ = lift6 (parR1 5 Q_5) * (M0 * lift6 (parR1 5 (parL1 4 xT))) * lift6 (parR1 5 Qi_5) := (conj_inv_mul hQR6 _ _).symm
      _ = lift6 (parR1 5 Q_5) * (lift6 (parR1 5 (parL1 4 xT)) * M0) * lift6 (parR1 5 Qi_5) := by rw [hM0_comm_1234 xT]
      _ = (lift6 (parR1 5 Q_5) * lift6 (parR1 5 (parL1 4 xT)) * lift6 (parR1 5 Qi_5)) *
          (lift6 (parR1 5 Q_5) * M0 * lift6 (parR1 5 Qi_5)) := conj_inv_mul hQR6 _ _
      _ = T * Ad := by rw [hQ_Ad, hT_conj]
  -- Step 4b: Ad * U = U * Ad
  have hAd_U : Ad * U = U * Ad := by
    let CZ34_5 : QCS7 5 := parL1 4 (parL1 3 (parL1 2 qCZ))
    let X014 : QCS7 3 → QCS7 5 := fun y => sw34_5 * sw23_5 * parR1 4 (parR1 3 y) * sw23_5 * sw34_5
    have hU_exp : U_5 = CZ34_5 * X014 qMcXZ2 * CZ34_5 * X014 qMcZX2 := by
      have hsw23_34_sq : (sw23_5 * sw34_5) * (sw34_5 * sw23_5) = 1 := by
        simp only [mul_assoc]; rw [← mul_assoc sw34_5 sw34_5, hsw34_5_sq, one_mul, hsw23_5_sq]
      have hsw34_23_sq : (sw34_5 * sw23_5) * (sw23_5 * sw34_5) = 1 := by
        simp only [mul_assoc]; rw [← mul_assoc sw23_5 sw23_5, hsw23_5_sq, one_mul, hsw34_5_sq]
      have hbraid234 : sw23_5 * sw34_5 * sw23_5 = sw34_5 * sw23_5 * sw34_5 := by
        have h3b := congrArg (fun x => parL1 4 (parL1 3 x)) (sw_h3_braid h3)
        dsimp [sw23_5, sw23_4, sw34_5]
        simpa only [map_mul, parR1_parL1_eq] using h3b
      have hconj_CZ23 : (sw23_5 * sw34_5) * parR1 4 (parL1 3 (parL1 2 qCZ)) * (sw34_5 * sw23_5) = CZ34_5 := by
        have h3cz := congrArg (fun x => parL1 4 (parL1 3 x)) (sw_h3_sw_CZ h3)
        have h3cz' : (sw34_5 * sw23_5) * CZ34_5 * (sw23_5 * sw34_5) = parR1 4 (parL1 3 (parL1 2 qCZ)) := by
          dsimp [sw34_5, sw23_5, sw23_4, CZ34_5]
          simpa only [map_mul, parR1_parL1_eq] using h3cz
        rw [← h3cz']
        calc (sw23_5 * sw34_5) * ((sw34_5 * sw23_5) * CZ34_5 * (sw23_5 * sw34_5)) * (sw34_5 * sw23_5)
            = ((sw23_5 * sw34_5) * (sw34_5 * sw23_5)) * CZ34_5 * ((sw23_5 * sw34_5) * (sw34_5 * sw23_5)) := by simp only [mul_assoc]
          _ = CZ34_5 := by rw [hsw23_34_sq, one_mul, mul_one]
      have hconj_y : ∀ y : QCS7 3,
          (sw23_5 * sw34_5) * (sw23_5 * parR1 4 (parR1 3 y) * sw23_5) * (sw34_5 * sw23_5) = X014 y := by
        intro y
        calc (sw23_5 * sw34_5) * (sw23_5 * parR1 4 (parR1 3 y) * sw23_5) * (sw34_5 * sw23_5)
            = (sw23_5 * sw34_5 * sw23_5) * parR1 4 (parR1 3 y) * (sw23_5 * sw34_5 * sw23_5) := by simp only [mul_assoc]
          _ = (sw34_5 * sw23_5 * sw34_5) * parR1 4 (parR1 3 y) * (sw34_5 * sw23_5 * sw34_5) := by rw [hbraid234]
          _ = sw34_5 * sw23_5 * (sw34_5 * parR1 4 (parR1 3 y) * sw34_5) * sw23_5 * sw34_5 := by simp only [mul_assoc]
          _ = X014 y := by
              rw [← hdisj_32_5 y, mul_assoc (parR1 4 (parR1 3 y)) sw34_5 sw34_5, hsw34_5_sq, mul_one]
      calc U_5 = (sw23_5 * sw34_5) * parR1 4 (qMcZAnc 3) * (sw34_5 * sw23_5) := by
            dsimp [U_5, M3_013_4, M3_012_4]; simp only [mul_assoc]
        _ = (sw23_5 * sw34_5) * (parR1 4 (parL1 3 (parL1 2 qCZ)) * (sw23_5 * parR1 4 (parR1 3 qMcXZ2) * sw23_5) *
              parR1 4 (parL1 3 (parL1 2 qCZ)) * (sw23_5 * parR1 4 (parR1 3 qMcZX2) * sw23_5)) * (sw34_5 * sw23_5) := by
            rw [sw_h4_mcZAnc3_CZ23 h4]; dsimp [sw23_5, sw23_4]; simp only [map_mul]
        _ = CZ34_5 * X014 qMcXZ2 * CZ34_5 * X014 qMcZX2 := by
            rw [conj_inv_mul4 hsw34_23_sq, hconj_CZ23, hconj_y qMcXZ2, hconj_y qMcZX2]
    have hAd_X014 : ∀ y : QCS7 3, Ad * lift6 (parR1 5 (X014 y)) = lift6 (parR1 5 (X014 y)) * Ad := by
      intro y
      let xy : QCS7 4 := (parR1 3 (parR1 2 qSwap) * sw23_4) * parR1 3 y * (sw23_4 * parR1 3 (parR1 2 qSwap))
      have hQiX : Qi_5 * X014 y * Q_5 = parL1 4 xy := by
        calc Qi_5 * X014 y * Q_5
            = (Qi_5 * sw34_5) * sw23_5 * parR1 4 (parR1 3 y) * sw23_5 * (sw34_5 * Q_5) := by
              dsimp [X014]; simp only [mul_assoc]
          _ = qSigma 4 * ((sw01_5 * sw23_5) * parR1 4 (parR1 3 y) * (sw23_5 * sw01_5)) * qSigmaInv 4 := by
              rw [hbraid5, hbraid5_inv]; simp only [mul_assoc]
          _ = qSigma 4 * parR1 4 xy * qSigmaInv 4 := by
              dsimp [xy, sw01_5, sw23_5]; simp only [map_mul]
          _ = parL1 4 xy := qSigma_conj_parR1 xy
      have hX_conj : lift6 (parR1 5 Q_5) * lift6 (parR1 5 (parL1 4 xy)) * lift6 (parR1 5 Qi_5) = lift6 (parR1 5 (X014 y)) := by
        rw [← hQiX]; simp only [← map_mul, mul_assoc, hQ5_R, mul_one]
        rw [← mul_assoc Q_5 Qi_5, hQ5_R, one_mul]
      have hQR6 : lift6 (parR1 5 Qi_5) * lift6 (parR1 5 Q_5) = 1 := by
        simp only [← map_mul]; rw [hQ5_L]; simp only [map_one]
      calc Ad * lift6 (parR1 5 (X014 y))
          = (lift6 (parR1 5 Q_5) * M0 * lift6 (parR1 5 Qi_5)) *
            (lift6 (parR1 5 Q_5) * lift6 (parR1 5 (parL1 4 xy)) * lift6 (parR1 5 Qi_5)) := by rw [hQ_Ad, hX_conj]
        _ = lift6 (parR1 5 Q_5) * (M0 * lift6 (parR1 5 (parL1 4 xy))) * lift6 (parR1 5 Qi_5) := (conj_inv_mul hQR6 _ _).symm
        _ = lift6 (parR1 5 Q_5) * (lift6 (parR1 5 (parL1 4 xy)) * M0) * lift6 (parR1 5 Qi_5) := by rw [hM0_comm_1234 xy]
        _ = (lift6 (parR1 5 Q_5) * lift6 (parR1 5 (parL1 4 xy)) * lift6 (parR1 5 Qi_5)) *
            (lift6 (parR1 5 Q_5) * M0 * lift6 (parR1 5 Qi_5)) := conj_inv_mul hQR6 _ _
        _ = lift6 (parR1 5 (X014 y)) * Ad := by rw [hQ_Ad, hX_conj]
    have hAd_CZ34 : Ad * lift6 (parR1 5 CZ34_5) = lift6 (parR1 5 CZ34_5) * Ad := by
      let R_5 : QCS7 5 := sw23_5 * sw34_5
      let Ri_5 : QCS7 5 := sw34_5 * sw23_5
      have hRL : Ri_5 * R_5 = 1 := by
        dsimp [R_5, Ri_5]; simp only [mul_assoc]; rw [← mul_assoc sw23_5 sw23_5, hsw23_5_sq, one_mul, hsw34_5_sq]
      have hRR : R_5 * Ri_5 = 1 := by
        dsimp [R_5, Ri_5]; simp only [mul_assoc]; rw [← mul_assoc sw34_5 sw34_5, hsw34_5_sq, one_mul, hsw23_5_sq]
      have hR_CZ34 : (R_5 * Qi_5) * CZ34_5 * (Q_5 * Ri_5) = parR1 4 (parR1 3 qCZ02) := by
        have h3cz : Ri_5 * CZ34_5 * R_5 = parR1 4 (parL1 3 (parL1 2 qCZ)) := by
          have h3' := congrArg (fun x => parL1 4 (parL1 3 x)) (sw_h3_sw_CZ h3)
          dsimp [Ri_5, R_5, sw34_5, sw23_5, sw23_4, CZ34_5]
          simpa only [map_mul, parR1_parL1_eq] using h3'
        have hcomm : sw34_5 * sw02_5 = sw02_5 * sw34_5 := (hdisj_32_5 qSwap02).symm
        have hRQ : R_5 * Qi_5 = Q_5 * Ri_5 := by
          dsimp [R_5, Qi_5, Q_5, Ri_5]
          calc (sw23_5 * sw34_5) * (sw02_5 * sw23_5)
              = sw23_5 * (sw34_5 * sw02_5) * sw23_5 := by simp only [mul_assoc]
            _ = sw23_5 * (sw02_5 * sw34_5) * sw23_5 := by rw [hcomm]
            _ = (sw23_5 * sw02_5) * (sw34_5 * sw23_5) := by simp only [mul_assoc]
        have hQRi : Q_5 * Ri_5 = R_5 * Qi_5 := hRQ.symm
        calc (R_5 * Qi_5) * CZ34_5 * (Q_5 * Ri_5)
            = (Q_5 * Ri_5) * CZ34_5 * (R_5 * Qi_5) := by rw [hRQ, hQRi]
          _ = Q_5 * (Ri_5 * CZ34_5 * R_5) * Qi_5 := by simp only [mul_assoc]
          _ = Q_5 * parR1 4 (parL1 3 (parL1 2 qCZ)) * Qi_5 := by rw [h3cz]
          _ = parR1 4 (parR1 3 qCZ02) := by
              dsimp [Q_5, Qi_5, sw23_5, sw02_5]
              rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, sw_h4_sw23_sw02_CZ23 h4]
      have hM0_R : lift6 (parR1 5 R_5) * M0 * lift6 (parR1 5 Ri_5) = M0 := by
        have hM0_s23 : M0 * lift6 (parR1 5 sw23_5) = lift6 (parR1 5 sw23_5) * M0 := by
          have h1 : parR1 5 sw23_5 = parL1 5 (parL1 4 (parR1 3 (parR1 2 qSwap))) := by
            dsimp [sw23_5, sw23_4]; rw [parR1_parL1_eq, parR1_parL1_eq, parR1_parL1_eq, parR1_parL1_eq]
          rw [h1]; exact hM0_2345 _
        have hM0_s34 : M0 * lift6 (parR1 5 sw34_5) = lift6 (parR1 5 sw34_5) * M0 := by
          have h1 : parR1 5 sw34_5 = parL1 5 (parL1 4 (parL1 3 (parR1 2 qSwap))) := by
            dsimp [sw34_5]; rw [parR1_parL1_eq, parR1_parL1_eq, parR1_parL1_eq]
          rw [h1]; exact hM0_2345 _
        have hR_comm : lift6 (parR1 5 R_5) * M0 = M0 * lift6 (parR1 5 R_5) := by
          dsimp [R_5]; simp only [map_mul]; rw [mul_assoc, ← hM0_s34, ← mul_assoc, ← hM0_s23, mul_assoc]
        rw [hR_comm, mul_assoc, ← map_mul, ← map_mul, hRR, map_one, map_one, mul_one]
      have hM0_CZ02 : M0 * lift6 (parR1 5 (parR1 4 (parR1 3 qCZ02))) =
          lift6 (parR1 5 (parR1 4 (parR1 3 qCZ02))) * M0 := by
        rw [h_M0_r3, h_lift6_r3 qCZ02, ← map_mul, ← map_mul, sw_block8_M0_CZ02 j ih]
      let K : QCS7 (j + 7) := lift6 (parR1 5 (R_5 * Qi_5))
      let Ki : QCS7 (j + 7) := lift6 (parR1 5 (Q_5 * Ri_5))
      have hKL : K * Ki = 1 := by
        dsimp [K, Ki]; simp only [← map_mul, mul_assoc]
        rw [← mul_assoc Qi_5 Q_5, hQ5_L, one_mul, hRR]; simp only [map_one]
      have hKR : Ki * K = 1 := by
        dsimp [K, Ki]; simp only [← map_mul, mul_assoc]
        rw [← mul_assoc Ri_5 R_5, hRL, one_mul, hQ5_R]; simp only [map_one]
      have hK_Ad : K * Ad * Ki = M0 := by
        have hQ_inv : lift6 (parR1 5 Qi_5) * Ad * lift6 (parR1 5 Q_5) = M0 := by
          rw [← hQ_Ad]; simp only [mul_assoc]
          rw [← mul_assoc (lift6 (parR1 5 Qi_5)) (lift6 (parR1 5 Q_5)), ← map_mul, ← map_mul,
            hQ5_L, map_one, map_one, one_mul, mul_one]
        dsimp [K, Ki]; simp only [map_mul, mul_assoc]
        calc lift6 (parR1 5 R_5) * (lift6 (parR1 5 Qi_5) * (Ad * (lift6 (parR1 5 Q_5) * lift6 (parR1 5 Ri_5))))
            = lift6 (parR1 5 R_5) * (lift6 (parR1 5 Qi_5) * Ad * lift6 (parR1 5 Q_5)) * lift6 (parR1 5 Ri_5) := by simp only [mul_assoc]
          _ = M0 := by rw [hQ_inv, hM0_R]
      have hK_CZ : K * lift6 (parR1 5 CZ34_5) * Ki = lift6 (parR1 5 (parR1 4 (parR1 3 qCZ02))) := by
        dsimp [K, Ki]; simp only [← map_mul]; rw [hR_CZ34]
      have hconj : K * (Ad * lift6 (parR1 5 CZ34_5)) * Ki = K * (lift6 (parR1 5 CZ34_5) * Ad) * Ki := by
        rw [conj_inv_mul hKR Ad (lift6 (parR1 5 CZ34_5)), conj_inv_mul hKR (lift6 (parR1 5 CZ34_5)) Ad,
          hK_Ad, hK_CZ, hM0_CZ02]
      calc Ad * lift6 (parR1 5 CZ34_5)
          = Ki * (K * (Ad * lift6 (parR1 5 CZ34_5)) * Ki) * K := by
            simp only [mul_assoc, hKR, mul_one]; rw [← mul_assoc Ki K, hKR, one_mul]
        _ = Ki * (K * (lift6 (parR1 5 CZ34_5) * Ad) * Ki) * K := by rw [hconj]
        _ = lift6 (parR1 5 CZ34_5) * Ad := by
            simp only [mul_assoc, hKR, mul_one]; rw [← mul_assoc Ki K, hKR, one_mul]
    dsimp [U]; rw [hU_exp]; simp only [map_mul]
    calc Ad * (lift6 (parR1 5 CZ34_5) * lift6 (parR1 5 (X014 qMcXZ2)) * lift6 (parR1 5 CZ34_5) * lift6 (parR1 5 (X014 qMcZX2)))
        = (Ad * lift6 (parR1 5 CZ34_5)) * lift6 (parR1 5 (X014 qMcXZ2)) * lift6 (parR1 5 CZ34_5) * lift6 (parR1 5 (X014 qMcZX2)) := by simp only [mul_assoc]
      _ = lift6 (parR1 5 CZ34_5) * (Ad * lift6 (parR1 5 (X014 qMcXZ2))) * lift6 (parR1 5 CZ34_5) * lift6 (parR1 5 (X014 qMcZX2)) := by rw [hAd_CZ34]; simp only [mul_assoc]
      _ = lift6 (parR1 5 CZ34_5) * lift6 (parR1 5 (X014 qMcXZ2)) * (Ad * lift6 (parR1 5 CZ34_5)) * lift6 (parR1 5 (X014 qMcZX2)) := by rw [hAd_X014 qMcXZ2]; simp only [mul_assoc]
      _ = lift6 (parR1 5 CZ34_5) * lift6 (parR1 5 (X014 qMcXZ2)) * lift6 (parR1 5 CZ34_5) * (Ad * lift6 (parR1 5 (X014 qMcZX2))) := by rw [hAd_CZ34]; simp only [mul_assoc]
      _ = (lift6 (parR1 5 CZ34_5) * lift6 (parR1 5 (X014 qMcXZ2)) * lift6 (parR1 5 CZ34_5) * lift6 (parR1 5 (X014 qMcZX2))) * Ad := by rw [hAd_X014 qMcZX2]; simp only [mul_assoc]
  have hAd_W : Ad * W = W * Ad := by
    rw [hW_eq_TU, ← mul_assoc, hAd_T, mul_assoc, hAd_U, ← mul_assoc]
  -- Step 5: Factor M_c * M_d = 1 via cnot23 conjugation, cancel 2 wires via (Canc)!
  have hWi_conj : lift6 cnot23_6 * (Bci * Bdi) * lift6 cnot23_6 = W := by
    have hinv : (Bci * Bdi) * (Bc * Bd) = 1 := by
      calc (Bci * Bdi) * (Bc * Bd) = Bci * (Bdi * Bc) * Bd := by simp only [mul_assoc]
        _ = Bci * (Bc * Bdi) * Bd := by rw [← hBc_Bdi]
        _ = (Bci * Bc) * (Bdi * Bd) := by simp only [mul_assoc]
        _ = 1 := by rw [hBci_Bc, hBdi_Bd, mul_one]
    have h1 : (lift6 cnot23_6 * (Bci * Bdi) * lift6 cnot23_6) * W = 1 := by
      rw [← hW_conj, ← conj_inv_mul hcnot23_sq, hinv, mul_one, hcnot23_sq]
    calc lift6 cnot23_6 * (Bci * Bdi) * lift6 cnot23_6
        = (lift6 cnot23_6 * (Bci * Bdi) * lift6 cnot23_6) * (W * W) := by rw [hW_sq, mul_one]
      _ = ((lift6 cnot23_6 * (Bci * Bdi) * lift6 cnot23_6) * W) * W := by simp only [mul_assoc]
      _ = W := by rw [h1, one_mul]
  have hMcMd_factor : M_c * M_d = (Ac * Ad) * (Bci * Bdi) * (Ac * Ad) * (Bc * Bd) := by
    rw [hMc_exp, hMd_exp]
    calc (Ac * Bci * Ac * Bc) * (Ad * Bdi * Ad * Bd)
        = Ac * Bci * Ac * (Bc * Ad) * Bdi * Ad * Bd := by simp only [mul_assoc]
      _ = Ac * Bci * (Ac * Ad) * Bc * Bdi * Ad * Bd := by rw [← hAd_Bc]; simp only [mul_assoc]
      _ = Ac * (Bci * Ad) * Ac * (Bc * Bdi) * Ad * Bd := by rw [hStep3.1]; simp only [mul_assoc]
      _ = (Ac * Ad) * Bci * (Ac * Bdi) * (Bc * Ad) * Bd := by
          rw [← hAd_Bci, hBc_Bdi]; simp only [mul_assoc]
      _ = (Ac * Ad) * (Bci * Bdi) * (Ac * Ad) * (Bc * Bd) := by
          rw [hAc_Bdi, ← hAd_Bc]; simp only [mul_assoc]
  have hMcMd_one : M_c * M_d = 1 := by
    have hconj : lift6 cnot23_6 * (M_c * M_d) * lift6 cnot23_6 = 1 := by
      rw [hMcMd_factor, conj_inv_mul4 hcnot23_sq, hStep3.2, hWi_conj, hW_conj]
      calc Ad * W * Ad * W = Ad * (W * Ad) * W := by simp only [mul_assoc]
        _ = Ad * (Ad * W) * W := by rw [← hAd_W]
        _ = (Ad * Ad) * (W * W) := by simp only [mul_assoc]
        _ = 1 := by rw [hAd_sq, hW_sq, mul_one]
    calc M_c * M_d = lift6 cnot23_6 * (lift6 cnot23_6 * (M_c * M_d) * lift6 cnot23_6) * lift6 cnot23_6 := by
          simp only [mul_assoc, hcnot23_sq, mul_one]
          rw [← mul_assoc (lift6 cnot23_6) (lift6 cnot23_6), hcnot23_sq, one_mul]
      _ = 1 := by rw [hconj, mul_one, hcnot23_sq]
  -- Cancel the 2 ancilla wires via (Canc) and finish using Mc5^2 = 1!
  have h5_prod : Mc5 * (sw5 * Mc5 * sw5) = 1 := by
    apply parRight_inj (n := j + 5) (m := 2)
    rw [map_one, map_mul, map_mul, map_mul, ← h_lift6_s23]
    exact hMcMd_one
  have hMc5_sq : Mc5 * Mc5 = 1 := by
    have hsq : qMcZAnc (j + 3) * qMcZAnc (j + 3) = 1 := by
      apply ih.eq_of_evalQ; rw [map_mul, map_one, evalQ_qMcZAnc, matMcZAnc_mul_self]
    dsimp [Mc5]; rw [← map_mul, hsq, map_one]
  have hsw5_sq : sw5 * sw5 = 1 := by
    dsimp [sw5]; rw [← map_mul, qSwap_sq, map_one]
  have hconj5 : sw5 * Mc5 * sw5 = Mc5 := by
    calc sw5 * Mc5 * sw5 = (Mc5 * Mc5) * (sw5 * Mc5 * sw5) := by rw [hMc5_sq, one_mul]
      _ = Mc5 * (Mc5 * (sw5 * Mc5 * sw5)) := by simp only [mul_assoc]
      _ = Mc5 := by rw [h5_prod, mul_one]
  calc Mc5 * sw5 = (sw5 * Mc5 * sw5) * sw5 := by rw [hconj5]
    _ = sw5 * Mc5 := by rw [mul_assoc, hsw5_sq, mul_one]

/-! #### Section 5.4: From `swap-anc` to `CZ-anc` to `eq19` -/

/-- `swap-anc k` implies `CZ-anc k` via 1 ancilla wire + `(Canc)`. -/
theorem s7_CZ_anc_of_swap_anc (k : ℕ)
    (hsw : parR1 (k + 1) (qMcZAnc k) * parLeft k 2 qSwap = parLeft k 2 qSwap * parR1 (k + 1) (qMcZAnc k))
    (h3 : CompleteAtS7 3) :
    parR1 (k + 1) (qMcZAnc k) * parLeft k 2 qCZ = parLeft k 2 qCZ * parR1 (k + 1) (qMcZAnc k) := by
  let M : QCS7 (k + 3) := parR1 (k + 2) (parR1 (k + 1) (qMcZAnc k))
  let sw01 : QCS7 (k + 3) := parLeft k 3 (parR1 2 qSwap)
  let sw12 : QCS7 (k + 3) := parLeft k 3 (parL1 2 qSwap)
  let CZ12 : QCS7 (k + 3) := parLeft k 3 (parL1 2 qCZ)
  let CZ01 : QCS7 (k + 3) := parLeft k 3 (parR1 2 qCZ)
  have hM_r2 : M = parRight (k + 1) 2 (qMcZAnc k) := by
    dsimp [M]; rw [parRight_succ, parRight_one]
  have hM_sw01 : M * sw01 = sw01 * M := by
    dsimp [M, sw01]; rw [parLeft_parR1_eq, ← map_mul, ← map_mul, hsw]
  have hM_sw12 : M * sw12 = sw12 * M := by
    dsimp [sw12]; rw [hM_r2, parLeft_parL1_2]; exact parRight_parLeft_comm (qMcZAnc k) qSwap
  have hM_CZ12 : M * CZ12 = CZ12 * M := by
    dsimp [CZ12]; rw [hM_r2, parLeft_parL1_2]; exact parRight_parLeft_comm (qMcZAnc k) qCZ
  have hS_comm : (sw12 * sw01) * M = M * (sw12 * sw01) := by
    rw [mul_assoc, ← hM_sw01, ← mul_assoc, ← hM_sw12, mul_assoc]
  have hsw01_sq : sw01 * sw01 = 1 := by
    dsimp [sw01]; simp only [← map_mul]; rw [qSwap_sq]; simp only [map_one]
  have hsw12_sq : sw12 * sw12 = 1 := by
    dsimp [sw12]; simp only [← map_mul]; rw [qSwap_sq]; simp only [map_one]
  have hSL : (sw01 * sw12) * (sw12 * sw01) = 1 := by
    simp only [mul_assoc]; rw [← mul_assoc sw12 sw12, hsw12_sq, one_mul, hsw01_sq]
  have hSR : (sw12 * sw01) * (sw01 * sw12) = 1 := by
    simp only [mul_assoc]; rw [← mul_assoc sw01 sw01, hsw01_sq, one_mul, hsw12_sq]
  have hS_M : (sw12 * sw01) * M * (sw01 * sw12) = M := by
    rw [hS_comm, mul_assoc, hSR, mul_one]
  have hS_CZ : (sw12 * sw01) * CZ12 * (sw01 * sw12) = CZ01 := by
    dsimp [sw12, sw01, CZ12, CZ01]; simp only [← map_mul]; rw [sw_h3_sw_CZ h3]
  have hcomm3 : M * CZ01 = CZ01 * M := by
    calc M * CZ01 = ((sw12 * sw01) * M * (sw01 * sw12)) * ((sw12 * sw01) * CZ12 * (sw01 * sw12)) := by rw [hS_M, hS_CZ]
      _ = (sw12 * sw01) * (M * CZ12) * (sw01 * sw12) := (conj_inv_mul hSL _ _).symm
      _ = (sw12 * sw01) * (CZ12 * M) * (sw01 * sw12) := by rw [hM_CZ12]
      _ = ((sw12 * sw01) * CZ12 * (sw01 * sw12)) * ((sw12 * sw01) * M * (sw01 * sw12)) := conj_inv_mul hSL _ _
      _ = CZ01 * M := by rw [hS_M, hS_CZ]
  apply parR1_inj (n := k + 2)
  rw [map_mul, map_mul]
  simpa only [M, CZ01, parLeft_parR1_eq] using hcomm3

private lemma eq19_h3_facts (h3 : CompleteAtS7 3) :
    (qSwap02 * parL1 2 (parQ1 1 qZ) * qSwap02 = parR1 2 (parQ1 qZ 1)) ∧
    (qSwap02 * parR1 2 qCZ * qSwap02 = parL1 2 qCZ) ∧
    (qMcZX2 * parL1 2 (parQ1 1 qZ) * qMcXZ2 = parR1 2 qCZ * parL1 2 (parQ1 1 qZ)) ∧
    (qMcXZ2 * parL1 2 (parQ1 1 qZ) * qMcZX2 = parR1 2 qCZ * parL1 2 (parQ1 1 qZ)) ∧
    (qMcXZ2 * parR1 2 qCZ = parR1 2 qCZ * qMcXZ2) := by
  have rZ2 : FunRepresents (kronF 4 idF (kronF 2 idF matZF)) (evalQ (parL1 2 (parQ1 1 qZ))) :=
    rep_evalQ_parL1 (rep_evalQ_parQ1 (rep_evalQ_one 1) rep_matZ)
  have rZ0 : FunRepresents (kronF 2 (kronF 2 matZF idF) idF) (evalQ (parR1 2 (parQ1 qZ 1))) :=
    rep_evalQ_parR1 (rep_evalQ_parQ1 rep_matZ (rep_evalQ_one 1))
  have rCZ01 : FunRepresents (kronF 2 matCZF idF) (evalQ (parR1 2 qCZ)) := rep_evalQ_parR1 rep_matCZ
  have rCZ12 : FunRepresents (kronF 4 idF matCZF) (evalQ (parL1 2 qCZ)) := rep_evalQ_parL1 rep_matCZ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
      (rep_evalQ_mul (rep_evalQ_mul rep_matSwap02 rZ2) rep_matSwap02) rZ0 (by decide))
  · exact h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
      (rep_evalQ_mul (rep_evalQ_mul rep_matSwap02 rCZ01) rep_matSwap02) rCZ12 (by decide))
  · exact h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
      (rep_evalQ_mul (rep_evalQ_mul rep_matMcZX2 rZ2) rep_matMcXZ2) (rep_evalQ_mul rCZ01 rZ2) (by decide))
  · exact h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
      (rep_evalQ_mul (rep_evalQ_mul rep_matMcXZ2 rZ2) rep_matMcZX2) (rep_evalQ_mul rCZ01 rZ2) (by decide))
  · exact h3.eq_of_evalQ (FunRepresents.eq_of_funBeq
      (rep_evalQ_mul rep_matMcXZ2 rCZ01) (rep_evalQ_mul rCZ01 rep_matMcXZ2) (by decide))

/-- `CZ-anc (j + 3)` + `CompleteAtS7 (j + 4)` derives `eq19 (j + 4)` in `QCEqvS7 (j + 5)`! -/
theorem s7_eq19_of_CZ_anc (j : ℕ) (ih : CompleteAtS7 (j + 4)) (h4 : CompleteAtS7 4)
    (hCZ : parR1 (j + 4) (qMcZAnc (j + 3)) * parLeft (j + 3) 2 qCZ =
           parLeft (j + 3) 2 qCZ * parR1 (j + 4) (qMcZAnc (j + 3))) :
    QCEqvS7 (j + 5)
      (chain (j + 5) [.par (idN (j + 4)) .Z, mcZ_anc (j + 4)])
      (chain (j + 5) [mcZ_anc (j + 4), .par (idN (j + 4)) .Z]) := by
  have h3 : CompleteAtS7 3 := h4.down
  have ⟨hswZ, hswCZ, hZX_Z, hXZ_Z, hXZ_CZ⟩ := eq19_h3_facts h3
  -- Work in QCS7 (j + 5)
  let sw : QCS7 (j + 5) := parLeft (j + 2) 3 qSwap02
  let M3 : QCS7 (j + 5) := parR1 (j + 4) (qMcZAnc (j + 3))
  let g2 : QCS7 (j + 5) := sw * M3 * sw
  let g3 : QCS7 (j + 5) := parLeft (j + 2) 3 qMcXZ2
  let g1 : QCS7 (j + 5) := parLeft (j + 2) 3 qMcZX2
  let Zlast : QCS7 (j + 5) := parLeft (j + 2) 3 (parL1 2 (parQ1 1 qZ))
  let CZmid : QCS7 (j + 5) := parLeft (j + 2) 3 (parR1 2 qCZ)
  have hsw_sq : sw * sw = 1 := by dsimp [sw]; rw [← map_mul, qSwap02_sq, map_one]
  -- Step A: Zlast * g2 = g2 * Zlast
  have hA : Zlast * g2 = g2 * Zlast := by
    have hM3_Z0 : M3 * parLeft (j + 2) 3 (parR1 2 (parQ1 qZ 1)) =
        parLeft (j + 2) 3 (parR1 2 (parQ1 qZ 1)) * M3 := by
      have h4eq : qMcZAnc (j + 3) * parLeft (j + 2) 2 (parQ1 qZ 1) =
          parLeft (j + 2) 2 (parQ1 qZ 1) * qMcZAnc (j + 3) := by
        apply ih.eq_of_evalQ
        rw [map_mul, map_mul, evalQ_qMcZAnc, evalQ_parLeft (k := j + 2) (n := 2) (parQ1 qZ 1),
          evalQ_parQ1, evalQ_qZ, map_one]
        apply Matrix.ext; intro r c
        rw [matMcZAnc, QMat.diag_mul_apply, QMat.mul_diag_apply]
        by_cases hrc : r = c
        · subst hrc; exact mul_comm _ _
        · have hM0 : QMat.kron (1 : QMat (j + 2)) (QMat.kron QMat.matZ (1 : QMat 1)) r c = 0 := by
            rw [QMat.kron_apply, QMat.kron_apply]
            have hne : (QMat.splitEquiv (j + 2) 2).symm r ≠ (QMat.splitEquiv (j + 2) 2).symm c :=
              fun h => hrc ((QMat.splitEquiv (j + 2) 2).symm.injective h)
            by_cases h1 : ((QMat.splitEquiv (j + 2) 2).symm r).1 = ((QMat.splitEquiv (j + 2) 2).symm c).1
            · have h2 : ((QMat.splitEquiv (j + 2) 2).symm r).2 ≠ ((QMat.splitEquiv (j + 2) 2).symm c).2 :=
                fun h2 => hne (Prod.ext h1 h2)
              have h2' : (QMat.splitEquiv 1 1).symm ((QMat.splitEquiv (j + 2) 2).symm r).2 ≠
                  (QMat.splitEquiv 1 1).symm ((QMat.splitEquiv (j + 2) 2).symm c).2 :=
                fun h => h2 ((QMat.splitEquiv 1 1).symm.injective h)
              by_cases h2a : ((QMat.splitEquiv 1 1).symm ((QMat.splitEquiv (j + 2) 2).symm r).2).1 =
                  ((QMat.splitEquiv 1 1).symm ((QMat.splitEquiv (j + 2) 2).symm c).2).1
              · have h2b : ((QMat.splitEquiv 1 1).symm ((QMat.splitEquiv (j + 2) 2).symm r).2).2 ≠
                    ((QMat.splitEquiv 1 1).symm ((QMat.splitEquiv (j + 2) 2).symm c).2).2 :=
                  fun hb => h2' (Prod.ext h2a hb)
                simp [Matrix.one_apply, h2b]
              · have hZ0 : ∀ x y : Fin (2 ^ 1), x ≠ y → QMat.matZ x y = 0 := by
                  intro x y hxy; fin_cases x <;> fin_cases y <;> first | contradiction | rfl
                simp [hZ0 _ _ h2a]
            · simp [Matrix.one_apply, h1]
          rw [hM0, mul_zero, zero_mul]
      dsimp [M3]; rw [parLeft_parR1_eq, ← map_mul, ← map_mul, h4eq]
    have hsw_Z : sw * Zlast * sw = parLeft (j + 2) 3 (parR1 2 (parQ1 qZ 1)) := by
      dsimp [sw, Zlast]; simp only [← map_mul]; rw [hswZ]
    have hsw_g2 : sw * g2 * sw = M3 := by
      dsimp [g2]; simp only [mul_assoc, hsw_sq, mul_one]; rw [← mul_assoc sw sw, hsw_sq, one_mul]
    have hconj : sw * (Zlast * g2) * sw = sw * (g2 * Zlast) * sw := by
      rw [conj_inv_mul hsw_sq Zlast g2, conj_inv_mul hsw_sq g2 Zlast, hsw_Z, hsw_g2, hM3_Z0]
    calc Zlast * g2 = sw * (sw * (Zlast * g2) * sw) * sw := by
          simp only [mul_assoc, hsw_sq, mul_one]; rw [← mul_assoc sw sw, hsw_sq, one_mul]
      _ = sw * (sw * (g2 * Zlast) * sw) * sw := by rw [hconj]
      _ = g2 * Zlast := by
          simp only [mul_assoc, hsw_sq, mul_one]; rw [← mul_assoc sw sw, hsw_sq, one_mul]
  -- Step B: CZmid * g2 = g2 * CZmid (via hCZ!)
  have hB : CZmid * g2 = g2 * CZmid := by
    have hsw_CZ : sw * CZmid * sw = parLeft (j + 3) 2 qCZ := by
      dsimp [sw, CZmid]; simp only [← map_mul]; rw [hswCZ, parLeft_parL1_2]
    have hsw_g2 : sw * g2 * sw = M3 := by
      dsimp [g2]; simp only [mul_assoc, hsw_sq, mul_one]; rw [← mul_assoc sw sw, hsw_sq, one_mul]
    have hconj : sw * (CZmid * g2) * sw = sw * (g2 * CZmid) * sw := by
      rw [conj_inv_mul hsw_sq CZmid g2, conj_inv_mul hsw_sq g2 CZmid, hsw_CZ, hsw_g2, hCZ]
    calc CZmid * g2 = sw * (sw * (CZmid * g2) * sw) * sw := by
          simp only [mul_assoc, hsw_sq, mul_one]; rw [← mul_assoc sw sw, hsw_sq, one_mul]
      _ = sw * (sw * (g2 * CZmid) * sw) * sw := by rw [hconj]
      _ = g2 * CZmid := by
          simp only [mul_assoc, hsw_sq, mul_one]; rw [← mul_assoc sw sw, hsw_sq, one_mul]
  -- Step C: Algebraic 5-line finish in QCS7 (j + 5)!
  have hg1g3 : g1 * g3 = 1 := by dsimp [g1, g3]; rw [← map_mul, qMcZX2_mcXZ2_inv, map_one]
  have hg3g1 : g3 * g1 = 1 := by dsimp [g1, g3]; rw [← map_mul, qMcXZ2_mcZX2_inv, map_one]
  have hCZ_sq : CZmid * CZmid = 1 := by
    dsimp [CZmid]; simp only [← map_mul]; rw [qCZ_sq]; simp only [map_one]
  have hg1Z : g1 * Zlast = CZmid * Zlast * g1 := by
    have h1 : g1 * Zlast * g3 = CZmid * Zlast := by
      dsimp [g1, g3, Zlast, CZmid]; simp only [← map_mul]; rw [hZX_Z]
    calc g1 * Zlast = (g1 * Zlast * g3) * g1 := by rw [mul_assoc, hg3g1, mul_one]
      _ = CZmid * Zlast * g1 := by rw [h1]
  have hg3CZ : g3 * (CZmid * Zlast) = Zlast * g3 := by
    have h1 : g3 * Zlast * g1 = CZmid * Zlast := by
      dsimp [g1, g3, Zlast, CZmid]; simp only [← map_mul]; rw [hXZ_Z]
    have h2 : g3 * CZmid = CZmid * g3 := by
      dsimp [g3, CZmid]; simp only [← map_mul]; rw [hXZ_CZ]
    have h3' : g3 * Zlast = CZmid * Zlast * g3 := by
      calc g3 * Zlast = (g3 * Zlast * g1) * g3 := by rw [mul_assoc, hg1g3, mul_one]
        _ = CZmid * Zlast * g3 := by rw [h1]
    calc g3 * (CZmid * Zlast) = (g3 * CZmid) * Zlast := by rw [← mul_assoc]
      _ = CZmid * (g3 * Zlast) := by rw [h2, mul_assoc]
      _ = (CZmid * CZmid) * Zlast * g3 := by rw [h3']; simp only [mul_assoc]
      _ = Zlast * g3 := by rw [hCZ_sq, one_mul]
  have hZlast_eq : Zlast = parLeft (j + 4) 1 qZ := by
    dsimp [Zlast]
    have h1 : parQ1 (1 : QCS7 1) qZ = parL1 1 qZ := by
      change parQ (1 : QCS7 1) qZ = castQ (Nat.add_comm 1 1) (parQ (1 : QCS7 1) qZ); rfl
    rw [h1, parLeft_parL1_2, parLeft_parL1_1]
  have hcomm_q : qMcZAnc (j + 4) * parLeft (j + 4) 1 qZ = parLeft (j + 4) 1 qZ * qMcZAnc (j + 4) := by
    rw [← hZlast_eq, qMcZAnc_succ3 (j + 1)]
    change (g2 * g3 * g2 * g1) * Zlast = Zlast * (g2 * g3 * g2 * g1)
    calc (g2 * g3 * g2 * g1) * Zlast
        = g2 * g3 * g2 * (g1 * Zlast) := by simp only [mul_assoc]
      _ = g2 * g3 * (g2 * CZmid) * Zlast * g1 := by rw [hg1Z]; simp only [mul_assoc]
      _ = g2 * g3 * CZmid * (g2 * Zlast) * g1 := by rw [← hB]; simp only [mul_assoc]
      _ = g2 * (g3 * (CZmid * Zlast)) * g2 * g1 := by rw [← hA]; simp only [mul_assoc]
      _ = (g2 * Zlast) * g3 * g2 * g1 := by rw [hg3CZ]; simp only [mul_assoc]
      _ = Zlast * (g2 * g3 * g2 * g1) := by rw [← hA]; simp only [mul_assoc]
  -- Unpack QCS7 equality to QCEqvS7 (j + 5)
  have hL : mkS7 (chain (j + 5) [.par (idN (j + 4)) .Z, mcZ_anc (j + 4)])
      (by unfold chain; exact .seq (hasType_mcZ_anc (j + 4)) (.par (hasType_idN (j + 4)) .Z)) =
      qMcZAnc (j + 4) * parLeft (j + 4) 1 qZ := by
    simp only [chain, List.foldl, mkS7_seq, qMcZAnc, parLeft_mk, qZ]
  have hR : mkS7 (chain (j + 5) [mcZ_anc (j + 4), .par (idN (j + 4)) .Z])
      (by unfold chain; exact .seq (.par (hasType_idN (j + 4)) .Z) (hasType_mcZ_anc (j + 4))) =
      parLeft (j + 4) 1 qZ * qMcZAnc (j + 4) := by
    simp only [chain, List.foldl, mkS7_seq, qMcZAnc, parLeft_mk, qZ]
  exact (mkS7_eq_iff _ _).mp (by rw [hL, hR, hcomm_q])

/-! #### Section 5.5: Strong Induction, Elimination of ALL `eq19 k`, and Full Completeness of `S7 + (Canc)` -/

/-- **Main Strong Induction**: `QCEqvS7` is semantically complete at EVERY arity `n : ℕ`! -/
theorem s7_complete_all (H : CompletenessHypotheses) (n : ℕ) : CompleteAtS7 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 4
    · exact s7_complete_le4 H hn
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
      have h4 : CompleteAtS7 4 := ih 4 (by omega)
      have hj4 : CompleteAtS7 (j + 4) := ih (j + 4) (by omega)
      have hsw := s7_swap_anc_step j hj4 h4
      have hcz := s7_CZ_anc_of_swap_anc (j + 3) hsw h4.down
      have heq19 := s7_eq19_of_CZ_anc j hj4 h4 hcz
      have hle4 := fun {m c1 c2} (hm : m ≤ 4) (hq : QCEqv m c1 c2) =>
        s7_of_qcEqv_le4 (H.fig6_complete 4 (by omega)) hm hq
      have hlift : ∀ {m c1 c2}, m ≤ j + 5 → QCEqv m c1 c2 → QCEqvS7 m c1 c2 := by
        intro m c1 c2 hm hq
        induction hq with
        | prop hp => exact .prop hp
        | symm _ ihq => exact .symm (ihq hm)
        | trans _ _ ih1 ih2 => exact .trans (ih1 hm) (ih2 hm)
        | seq_cong _ _ ih1 ih2 => exact .seq_cong (ih1 hm) (ih2 hm)
        | par_cong _ _ ih1 ih2 => exact .par_cong (ih1 (by omega)) (ih2 (by omega))
        | eq1 => exact .eq1
        | eq2 => exact hle4 (by omega) .eq2
        | eq3 => exact hle4 (by omega) .eq3
        | eq4 => exact hle4 (by omega) .eq4
        | eq5 => exact hle4 (by omega) .eq5
        | eq6 => exact .eq6
        | eq7 => exact .eq7
        | eq8 => exact .eq8
        | eq9 => exact hle4 (by omega) .eq9
        | eq10 => exact hle4 (by omega) .eq10
        | eq11 => exact hle4 (by omega) .eq11
        | eq12 => exact hle4 (by omega) .eq12
        | eq13 => exact hle4 (by omega) .eq13
        | eq14 => exact hle4 (by omega) .eq14
        | eq15 => exact .eq15
        | eq16 => exact hle4 (by omega) .eq16
        | eq17 => exact .eq17
        | eq18 => exact .eq18
        | eq19 k hk =>
          by_cases hlt : k + 1 < j + 5
          · exact ih (k + 1) hlt _ _
              (by unfold chain; exact .seq (hasType_mcZ_anc k) (.par (hasType_idN k) .Z))
              (by unfold chain; exact .seq (.par (hasType_idN k) .Z) (hasType_mcZ_anc k))
              (sound_eq19 k)
          · have hkj : k = j + 4 := by omega
            subst hkj
            exact heq19
      intro c1 c2 h1 h2 hsem
      exact hlift le_rfl (theorem_8_9_completeness H (j + 5) c1 c2 h1 h2 hsem)

/-- **Inductive Elimination of the Entire Infinite Family `(19)`**:
Every instance `eq19 k` (`k ≥ 4`) is derivable in the **7-axiom finite cancellative theory `QCEqvS7`**. -/
theorem s7_derives_eq19 (H : CompletenessHypotheses) (k : ℕ) (_hk : 4 ≤ k) :
    QCEqvS7 (k + 1)
      (chain (k + 1) [.par (idN k) .Z, mcZ_anc k])
      (chain (k + 1) [mcZ_anc k, .par (idN k) .Z]) :=
  s7_complete_all H (k + 1) _ _
    (by unfold chain; exact .seq (hasType_mcZ_anc k) (.par (hasType_idN k) .Z))
    (by unfold chain; exact .seq (.par (hasType_idN k) .Z) (hasType_mcZ_anc k))
    (sound_eq19 k)

/-- **Full Derivation of the Original 19-Axiom Theory `QCEqv` inside `S7 + (Canc)`**. -/
theorem s7_of_qcEqv (H : CompletenessHypotheses) {n : ℕ} {c1 c2 : Circ} (h : QCEqv n c1 c2) :
    QCEqvS7 n c1 c2 :=
  s7_complete_all H n c1 c2 h.hasType_both.1 h.hasType_both.2 h.sound

/-- **Soundness & Completeness of the 7-Axiom Finite Cancellative Presentation `S7 + (Canc)`**
(`ℚ(√2)` matrix semantics, all arities `n : ℕ`). -/
theorem s7_sound_and_complete_iff (H : CompletenessHypotheses) (n : ℕ) {c1 c2 : Circ}
    (h1 : HasType c1 n) (h2 : HasType c2 n) :
    QCEqvS7 n c1 c2 ↔ evalMat c1 n = evalMat c2 n :=
  ⟨QCEqvS7.sound, s7_complete_all H n c1 c2 h1 h2⟩

/-- **Soundness & Completeness of `S7 + (Canc)`** (complex `ℂ^{2^n} → ℂ^{2^n}` semantics). -/
theorem s7_sound_and_complete_complex_iff (H : CompletenessHypotheses) (n : ℕ) {c1 c2 : Circ}
    (h1 : HasType c1 n) (h2 : HasType c2 n) :
    QCEqvS7 n c1 c2 ↔ evalComplex c1 n = evalComplex c2 n :=
  ⟨QCEqvS7.sound_complex, fun h => s7_complete_all H n c1 c2 h1 h2 (evalComplex_eq_iff.mp h)⟩

end RealCliffordCH.Circ.Minimality

end




