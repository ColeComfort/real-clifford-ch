module

public import RealCliffordCH.Completeness.OneQubit
public import Mathlib.Tactic

@[expose] public section

/-!
# Appendix B: General Circuit Properties & Auxiliary 1- and 2-Qubit Equations (pp. 55–62)

This module formalizes Appendix B of Clément (2026) with **zero `sorry`s** and **zero custom axioms**:

1. **Appendix B.1 (`QCEqv` Congruence, Associativity, Involution & Conjugation Calculus)**:
   - General `n`-qubit combinators: `seq_left`, `seq_right`, `seq_assoc`, `id_left`, `id_right`,
     `conj_invol`, `conj_seq`, `conj_comm`, `comm_of_invol_prod`, `comm_of_conj_invol`,
     `conj_of_comm_invol`, `cancel_left_invol`, `cancel_right_invol`.
   - 1-qubit lifting into 2-qubit wires (`par_top_of_qc1`, `par_bot_of_qc1`, `par_comm_11`,
     `swap_conj_top`, `swap_conj_bot`, `swap_conj_both`) powered by `one_qubit_completeness`.
2. **Appendix B.2 (Complete 2-Qubit Auxiliary Equations from Figure 4 `(1)–(11)`)**:
   - Involutions of ALL Figure 3 2-qubit shortcuts (`CZ`, `CH`, `CNOT`, `CNOT_up`, `CH_up`,
     `CZ_*_white`, `CH_*_white`, `CNOT_*_white`, `swap`, `(X⊗X) ∘ swap`).
   - All `swap`, `X⊗I`, `I⊗X`, `X⊗X` conjugations.
   - `CNOT = CH ∘ CZ ∘ CH` and `CNOT_top_white = CH_top_white ∘ CZ_top_white ∘ CH_top_white`.
   - `CNOT_top_white ∘ CNOT = I ⊗ X`, `CNOT ∘ (X ⊗ I) ∘ CNOT = X ⊗ X`,
     `CNOT ∘ (I ⊗ Z) ∘ CNOT = Z ⊗ Z`, `CNOT ∘ CZ ∘ CNOT = CZ_bot_white`.
   - `CNOT ∘ CNOT_up ∘ CNOT = swap` and `CNOT_up ∘ CNOT ∘ CNOT_up = swap` (from Eq `(8)` + `(9)`).
   - `Z ⊗ I = (CH ∘ CZ)^4`, `(Z ⊗ I) ∘ CH = CH ∘ (Z ⊗ I)`, `(Z_white ⊗ I) ∘ CH = CH ∘ (Z_white ⊗ I)`,
     `CZ_both_white ∘ CH = CH ∘ CZ_both_white`, and `CZ_top_white ∘ CH_up_bot_white = CH_up_bot_white ∘ CZ_top_white`.
   - `CNOT ∘ CH ∘ CNOT = (I ⊗ X) ∘ CH ∘ (I ⊗ X)`, `CNOT ∘ CH_up_bot_white ∘ CNOT = CNOT_up ∘ CH_top_white ∘ CNOT_up`,
     `CNOT_up ∘ CNOT_top_white ∘ CNOT_up = (X ⊗ X) ∘ swap`, and `d3_star` on 2 qubits (from Eq `(11)`).
-/

namespace RealCliffordCH

namespace Circ

namespace AppendixB

/-! ### B.1: General `n`-Qubit `QCEqv` Combinators -/

lemma seq_left {n : ℕ} {a b1 b2 : Circ} (ha : HasType a n) (hb : QCEqv n b1 b2) :
    QCEqv n (.seq b1 a) (.seq b2 a) :=
  .seq_cong (.refl ha) hb

lemma seq_right {n : ℕ} {a1 a2 b : Circ} (hb : HasType b n) (ha : QCEqv n a1 a2) :
    QCEqv n (.seq b a1) (.seq b a2) :=
  .seq_cong ha (.refl hb)

lemma seq_assoc {n : ℕ} {c1 c2 c3 : Circ}
    (h1 : HasType c1 n) (h2 : HasType c2 n) (h3 : HasType c3 n) :
    QCEqv n (.seq (.seq c3 c2) c1) (.seq c3 (.seq c2 c1)) :=
  .prop (.seq_assoc h1 h2 h3)

lemma id_left {n : ℕ} {c : Circ} (hc : HasType c n) : QCEqv n (.seq (idN n) c) c :=
  .prop (.id_left hc)

lemma id_right {n : ℕ} {c : Circ} (hc : HasType c n) : QCEqv n (.seq c (idN n)) c :=
  .prop (.id_right hc)

/-- Conjugation shorthand `conj x a := x ∘ a ∘ x` (right-associated). -/
abbrev conj (x a : Circ) : Circ := .seq x (.seq a x)

lemma hasType_conj {n : ℕ} {x a : Circ} (hx : HasType x n) (ha : HasType a n) :
    HasType (conj x a) n :=
  .seq hx (.seq ha hx)

lemma conj_eq {n : ℕ} {x a b : Circ} (hx : HasType x n) (hab : QCEqv n a b) :
    QCEqv n (conj x a) (conj x b) :=
  seq_right hx (seq_left hx hab)

lemma conj_congr {n : ℕ} {x y a b : Circ} (hxy : QCEqv n x y) (hab : QCEqv n a b) :
    QCEqv n (conj x a) (conj y b) :=
  .seq_cong (.seq_cong hxy hab) hxy

/-- Cancel an involution `x` (`x ∘ x = id_n`) on the left of `x ∘ a = x ∘ b`. -/
lemma cancel_left_invol {n : ℕ} {x a b : Circ}
    (hx : QCEqv n (.seq x x) (idN n)) (h : QCEqv n (.seq x a) (.seq x b)) :
    QCEqv n a b := by
  have hxT := hx.hasType_both.1
  have haT : HasType a n := by
    have := h.hasType_both.1; cases this; assumption
  have hbT : HasType b n := by
    have := h.hasType_both.2; cases this; assumption
  have hx1 : HasType x n := by cases hxT; assumption
  exact .trans (id_left haT).symm
    (.trans (seq_left haT hx.symm)
      (.trans (seq_assoc haT hx1 hx1)
        (.trans (seq_right hx1 h)
          (.trans (seq_assoc hbT hx1 hx1).symm
            (.trans (seq_left hbT hx) (id_left hbT))))))

/-- Cancel an involution `x` (`x ∘ x = id_n`) on the right of `a ∘ x = b ∘ x`. -/
lemma cancel_right_invol {n : ℕ} {x a b : Circ}
    (hx : QCEqv n (.seq x x) (idN n)) (h : QCEqv n (.seq a x) (.seq b x)) :
    QCEqv n a b := by
  have hxT := hx.hasType_both.1
  have haT : HasType a n := by
    have := h.hasType_both.1; cases this; assumption
  have hbT : HasType b n := by
    have := h.hasType_both.2; cases this; assumption
  have hx1 : HasType x n := by cases hxT; assumption
  exact .trans (id_right haT).symm
    (.trans (seq_right haT hx.symm)
      (.trans (seq_assoc hx1 hx1 haT).symm
        (.trans (seq_left hx1 h)
          (.trans (seq_assoc hx1 hx1 hbT)
            (.trans (seq_right hbT hx) (id_right hbT))))))

lemma invol_cancel_left {n : ℕ} {x a : Circ} (ha : HasType a n)
    (hx : QCEqv n (.seq x x) (idN n)) :
    QCEqv n (.seq x (.seq x a)) a := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  exact .trans (seq_assoc ha hx1 hx1).symm (.trans (seq_left ha hx) (id_left ha))

lemma invol_cancel_right {n : ℕ} {x a : Circ} (ha : HasType a n)
    (hx : QCEqv n (.seq x x) (idN n)) :
    QCEqv n (.seq (.seq a x) x) a := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  exact .trans (seq_assoc hx1 hx1 ha) (.trans (seq_right ha hx) (id_right ha))

lemma conj_seq {n : ℕ} {x a b : Circ}
    (ha : HasType a n) (hb : HasType b n) (hx : QCEqv n (.seq x x) (idN n)) :
    QCEqv n (.seq (conj x a) (conj x b)) (conj x (.seq a b)) := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  have h1 : QCEqv n (.seq (.seq x (.seq a x)) (.seq x (.seq b x)))
      (.seq x (.seq (.seq a x) (.seq x (.seq b x)))) :=
    seq_assoc (.seq hx1 (.seq hb hx1)) (.seq ha hx1) hx1
  have h2 : QCEqv n (.seq (.seq a x) (.seq x (.seq b x)))
      (.seq a (.seq x (.seq x (.seq b x)))) :=
    seq_assoc (.seq hx1 (.seq hb hx1)) hx1 ha
  have h3 : QCEqv n (.seq x (.seq x (.seq b x))) (.seq b x) :=
    invol_cancel_left (.seq hb hx1) hx
  have h4 : QCEqv n (.seq a (.seq b x)) (.seq (.seq a b) x) :=
    (seq_assoc hx1 hb ha).symm
  exact .trans h1 (seq_right hx1 (.trans h2 (.trans (seq_right ha h3) h4)))

lemma conj_invol {n : ℕ} {x a : Circ}
    (hx : QCEqv n (.seq x x) (idN n)) (ha : QCEqv n (.seq a a) (idN n)) :
    QCEqv n (.seq (conj x a) (conj x a)) (idN n) := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  have ha1 : HasType a n := by have := ha.hasType_both.1; cases this; assumption
  exact .trans (conj_seq ha1 ha1 hx)
    (.trans (conj_eq hx1 ha) (.trans (seq_right hx1 (id_left hx1)) hx))

lemma conj_conj_self {n : ℕ} {x a : Circ} (ha : HasType a n)
    (hx : QCEqv n (.seq x x) (idN n)) :
    QCEqv n (conj x (conj x a)) a := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  have h1 : QCEqv n (.seq x (.seq (.seq x (.seq a x)) x))
      (.seq x (.seq x (.seq (.seq a x) x))) :=
    seq_right hx1 (seq_assoc hx1 (.seq ha hx1) hx1)
  have h2 : QCEqv n (.seq (.seq a x) x) a := invol_cancel_right ha hx
  exact .trans h1 (.trans (seq_right hx1 (seq_right hx1 h2)) (invol_cancel_left ha hx))

lemma conj_comm {n : ℕ} {x a b : Circ}
    (hx : QCEqv n (.seq x x) (idN n)) (hab : QCEqv n (.seq a b) (.seq b a)) :
    QCEqv n (.seq (conj x a) (conj x b)) (.seq (conj x b) (conj x a)) := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  have ha1 : HasType a n := by have := hab.hasType_both.1; cases this; assumption
  have hb1 : HasType b n := by have := hab.hasType_both.1; cases this; assumption
  exact .trans (conj_seq ha1 hb1 hx) (.trans (conj_eq hx1 hab) (conj_seq hb1 ha1 hx).symm)

lemma comm_of_invol_prod {n : ℕ} {a b : Circ}
    (ha : QCEqv n (.seq a a) (idN n)) (hb : QCEqv n (.seq b b) (idN n))
    (hab : QCEqv n (.seq (.seq a b) (.seq a b)) (idN n)) :
    QCEqv n (.seq a b) (.seq b a) := by
  have ha1 : HasType a n := by have := ha.hasType_both.1; cases this; assumption
  have hb1 : HasType b n := by have := hb.hasType_both.1; cases this; assumption
  -- (a ∘ b) ∘ (a ∘ b) = id  =>  b ∘ (a ∘ b) = a  =>  a ∘ b = b ∘ a
  have h1 : QCEqv n (.seq a (.seq b (.seq a b))) (idN n) :=
    .trans (seq_assoc (.seq ha1 hb1) hb1 ha1).symm hab
  have h2 : QCEqv n (.seq b (.seq a b)) a :=
    cancel_left_invol ha (.trans h1 ha.symm)
  exact .trans (invol_cancel_left (.seq ha1 hb1) hb).symm (seq_right hb1 h2)

lemma comm_of_conj_invol {n : ℕ} {x a : Circ}
    (hx : QCEqv n (.seq x x) (idN n)) (h : QCEqv n (conj x a) a) :
    QCEqv n (.seq a x) (.seq x a) := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  have ha1 : HasType a n := h.hasType_both.2
  have h1 : QCEqv n (.seq (conj x a) x) (.seq a x) := seq_left hx1 h
  have h2 : QCEqv n (.seq (conj x a) x) (.seq x a) :=
    .trans (seq_assoc hx1 (.seq ha1 hx1) hx1) (seq_right hx1 (invol_cancel_right ha1 hx))
  exact .trans h1.symm h2

lemma conj_of_comm_invol {n : ℕ} {x a : Circ}
    (hx : QCEqv n (.seq x x) (idN n)) (h : QCEqv n (.seq a x) (.seq x a)) :
    QCEqv n (conj x a) a := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  have ha1 : HasType a n := by have := h.hasType_both.1; cases this; assumption
  exact .trans (seq_right hx1 h) (invol_cancel_left ha1 hx)

lemma conj_symm_invol {n : ℕ} {x a b : Circ}
    (hx : QCEqv n (.seq x x) (idN n)) (h : QCEqv n (conj x a) b) :
    QCEqv n (conj x b) a := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  have ha1 : HasType a n := by
    have := h.hasType_both.1; cases this with | seq _ h2 => cases h2; assumption
  exact .trans (conj_eq hx1 h.symm) (conj_conj_self ha1 hx)

lemma mul_invol_right_iff {n : ℕ} {x a b : Circ}
    (ha : HasType a n) (hb : HasType b n) (hx : QCEqv n (.seq x x) (idN n)) :
    QCEqv n (.seq a x) b ↔ QCEqv n a (.seq b x) := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  constructor
  · intro h
    exact .trans (invol_cancel_right ha hx).symm (seq_left hx1 h)
  · intro h
    exact .trans (seq_left hx1 h) (invol_cancel_right hb hx)

lemma mul_invol_left_iff {n : ℕ} {x a b : Circ}
    (ha : HasType a n) (hb : HasType b n) (hx : QCEqv n (.seq x x) (idN n)) :
    QCEqv n (.seq x a) b ↔ QCEqv n a (.seq x b) := by
  have hx1 : HasType x n := by have := hx.hasType_both.1; cases this; assumption
  constructor
  · intro h
    exact .trans (invol_cancel_left ha hx).symm (seq_right hx1 h)
  · intro h
    exact .trans (seq_right hx1 h) (invol_cancel_left hb hx)

/-- Conjugate by an invertible (not necessarily involutive) pair `u ∘ v = id`, `v ∘ u = id`. -/
lemma conj_inv_seq {n : ℕ} {u v a b : Circ}
    (ha : HasType a n) (hb : HasType b n)
    (hvu : QCEqv n (.seq v u) (idN n)) :
    QCEqv n (.seq (.seq u (.seq a v)) (.seq u (.seq b v))) (.seq u (.seq (.seq a b) v)) := by
  have hu : HasType u n := by have := hvu.hasType_both.1; cases this; assumption
  have hv : HasType v n := by have := hvu.hasType_both.1; cases this; assumption
  have h1 := seq_assoc (.seq hu (.seq hb hv)) (.seq ha hv) hu
  have h2 := seq_assoc (.seq hu (.seq hb hv)) hv ha
  have h3 : QCEqv n (.seq v (.seq u (.seq b v))) (.seq b v) :=
    .trans (seq_assoc (.seq hb hv) hu hv).symm (.trans (seq_left (.seq hb hv) hvu) (id_left (.seq hb hv)))
  have h4 := (seq_assoc hv hb ha).symm
  exact .trans h1 (seq_right hu (.trans h2 (.trans (seq_right ha h3) h4)))

/-! ### B.1b: 1-Qubit Completeness & 2-Qubit Wire-Lifting Combinators -/

lemma par_id2 : QCEqv 2 (.par .id1 .id1) (idN 2) :=
  .prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))

lemma par_id2_symm : QCEqv 2 (idN 2) (.par .id1 .id1) := par_id2.symm

lemma interchange2 {a1 a2 b1 b2 : Circ}
    (ha1 : HasType a1 1) (ha2 : HasType a2 1) (hb1 : HasType b1 1) (hb2 : HasType b2 1) :
    QCEqv 2 (.seq (.par a2 b2) (.par a1 b1)) (.par (.seq a2 a1) (.seq b2 b1)) :=
  .prop (.symm (.interchange ha1 ha2 hb1 hb2))

lemma par_seq_top {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    QCEqv 2 (.seq (.par a .id1) (.par b .id1)) (.par (.seq a b) .id1) :=
  .trans (interchange2 hb ha .id1 .id1)
    (.par_cong (.refl (.seq ha hb))
      (.prop (.trans (.seq_cong (.refl .id1) (.symm (.empty_left .id1))) (.id_left .id1))))

lemma par_seq_bot {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    QCEqv 2 (.seq (.par .id1 a) (.par .id1 b)) (.par .id1 (.seq a b)) :=
  .trans (interchange2 .id1 .id1 hb ha)
    (.par_cong (.prop (.trans (.seq_cong (.refl .id1) (.symm (.empty_left .id1))) (.id_left .id1)))
      (.refl (.seq ha hb)))

lemma par_top_bot_eq_par {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    QCEqv 2 (.seq (.par a .id1) (.par .id1 b)) (.par a b) := by
  have hidL : PROPEqv 1 (.seq .id1 b) b :=
    .trans (.seq_cong (.refl hb) (.symm (.empty_left .id1))) (.id_left hb)
  have hidR : PROPEqv 1 (.seq a .id1) a :=
    .trans (.seq_cong (.symm (.empty_left .id1)) (.refl ha)) (.id_right ha)
  exact .trans (interchange2 .id1 ha hb .id1) (.par_cong (.prop hidR) (.prop hidL))

lemma par_bot_top_eq_par {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    QCEqv 2 (.seq (.par .id1 b) (.par a .id1)) (.par a b) := by
  have hidL : PROPEqv 1 (.seq .id1 a) a :=
    .trans (.seq_cong (.refl ha) (.symm (.empty_left .id1))) (.id_left ha)
  have hidR : PROPEqv 1 (.seq b .id1) b :=
    .trans (.seq_cong (.symm (.empty_left .id1)) (.refl hb)) (.id_right hb)
  exact .trans (interchange2 ha .id1 .id1 hb) (.par_cong (.prop hidL) (.prop hidR))

lemma par_comm_11 {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    QCEqv 2 (.seq (.par a .id1) (.par .id1 b)) (.seq (.par .id1 b) (.par a .id1)) :=
  .trans (par_top_bot_eq_par ha hb) (par_bot_top_eq_par ha hb).symm

lemma qc_swap_invol : QCEqv 2 (.seq .swap .swap) (idN 2) :=
  .trans (.prop .swap_invol) par_id2

lemma prop_sigma_one : PROPEqv 2 (sigma 1) .swap := by
  have h1 : PROPEqv 2 (.par .swap .empty) .swap := .empty_right .swap
  have h2 : PROPEqv 2 (.par .id1 .id1) (idN 2) :=
    .par_cong (.symm (.empty_left .id1)) (.refl .id1)
  exact .trans (.seq_cong h2 h1) (.id_right .swap)

lemma swap_nat_top {a : Circ} (ha : HasType a 1) :
    QCEqv 2 (.seq .swap (.par a .id1)) (.seq (.par .id1 a) .swap) :=
  .trans (seq_left (.par ha .id1) (.prop prop_sigma_one.symm))
    (.trans (.prop (.swap_nat ha)) (seq_right (.par .id1 ha) (.prop prop_sigma_one)))

lemma swap_nat_bot {b : Circ} (hb : HasType b 1) :
    QCEqv 2 (.seq .swap (.par .id1 b)) (.seq (.par b .id1) .swap) := by
  have h := swap_nat_top hb
  have h1 : QCEqv 2 (.seq .swap (.seq (.par .id1 b) .swap)) (.par b .id1) :=
    .trans (seq_right .swap h.symm) (invol_cancel_left (.par hb .id1) qc_swap_invol)
  exact (mul_invol_right_iff (.seq .swap (.par .id1 hb)) (.par hb .id1) qc_swap_invol).mp
    (.trans (seq_assoc .swap (.par .id1 hb) .swap) h1)

lemma swap_nat_both {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    QCEqv 2 (.seq .swap (.par a b)) (.seq (.par b a) .swap) := by
  have h1 := seq_right .swap (par_top_bot_eq_par ha hb).symm
  have h2 := (seq_assoc (.par .id1 hb) (.par ha .id1) .swap).symm
  have h3 := seq_left (.par .id1 hb) (swap_nat_top ha)
  have h4 := seq_assoc (.par .id1 hb) .swap (.par .id1 ha)
  have h5 := seq_right (.par .id1 ha) (swap_nat_bot hb)
  have h6 := (seq_assoc .swap (.par hb .id1) (.par .id1 ha)).symm
  have h7 := seq_left .swap (par_bot_top_eq_par hb ha)
  exact .trans h1 (.trans h2 (.trans h3 (.trans h4 (.trans h5 (.trans h6 h7)))))

lemma swap_conj_both {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    QCEqv 2 (conj .swap (.par a b)) (.par b a) :=
  .trans (seq_assoc .swap (.par ha hb) .swap).symm
    (.trans (seq_left .swap (swap_nat_both ha hb)) (invol_cancel_right (.par hb ha) qc_swap_invol))

lemma swap_conj_top {a : Circ} (ha : HasType a 1) :
    QCEqv 2 (conj .swap (.par a .id1)) (.par .id1 a) :=
  swap_conj_both ha .id1

lemma swap_conj_bot {a : Circ} (ha : HasType a 1) :
    QCEqv 2 (conj .swap (.par .id1 a)) (.par a .id1) :=
  swap_conj_both .id1 ha

/-- Lift any 1-qubit `QCEqv 1` to the top wire of 2 qubits (`a ⊗ id1`). -/
lemma par_top_of_qc1 {a b : Circ} (h : QCEqv 1 a b) : QCEqv 2 (.par a .id1) (.par b .id1) :=
  .par_cong h (.refl .id1)

/-- Lift any 1-qubit `QCEqv 1` to the bottom wire of 2 qubits (`id1 ⊗ a`). -/
lemma par_bot_of_qc1 {a b : Circ} (h : QCEqv 1 a b) : QCEqv 2 (.par .id1 a) (.par .id1 b) :=
  .par_cong (.refl .id1) h

lemma hasType_seq_left {n : ℕ} {a b : Circ} (h : HasType (.seq b a) n) : HasType a n := by
  cases h; assumption

lemma hasType_seq_right {n : ℕ} {a b : Circ} (h : HasType (.seq b a) n) : HasType b n := by
  cases h; assumption

/-- Lift any 1-qubit involution (`a ∘ a = id1`) to top/bottom/both wires of 2 qubits. -/
lemma par_top_invol' {a : Circ} (ha : QCEqv 1 (.seq a a) .id1) :
    QCEqv 2 (.seq (.par a .id1) (.par a .id1)) (idN 2) := by
  have ha1 := hasType_seq_left ha.hasType_both.1
  exact .trans (par_seq_top ha1 ha1) (.trans (par_top_of_qc1 ha) par_id2)

lemma par_bot_invol' {a : Circ} (ha : QCEqv 1 (.seq a a) .id1) :
    QCEqv 2 (.seq (.par .id1 a) (.par .id1 a)) (idN 2) := by
  have ha1 := hasType_seq_left ha.hasType_both.1
  exact .trans (par_seq_bot ha1 ha1) (.trans (par_bot_of_qc1 ha) par_id2)

lemma par_both_invol' {a b : Circ} (ha : QCEqv 1 (.seq a a) .id1) (hb : QCEqv 1 (.seq b b) .id1) :
    QCEqv 2 (.seq (.par a b) (.par a b)) (idN 2) := by
  have ha1 := hasType_seq_left ha.hasType_both.1
  have hb1 := hasType_seq_left hb.hasType_both.1
  exact .trans (interchange2 ha1 ha1 hb1 hb1) (.trans (.par_cong ha hb) par_id2)

/-! ### B.2a: 1-Qubit Identities (via `one_qubit_completeness`) -/

/-- The 1-qubit global-phase `-I` circuit `(Z ∘ H)^4`. -/
def negI1 : Circ := power 1 (chain 1 [.H, .Z]) 4

lemma hasType_negI1 : HasType negI1 1 :=
  hasType_power (by unfold chain; exact .seq .Z .H) 4

lemma evalMat_negI1 : evalMat negI1 1 = -(1 : QMat 1) := by
  have hstep : evalMat (chain 1 [.H, .Z]) 1 = QMat.matZ * QMat.matH := by
    simp [chain, evalMat_seq, evalMat]
  simp only [negI1, power, evalMat_seq, hstep, evalMat_idN]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, QMat.matZ, QMat.matH, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

lemma evalMat_Z_white : evalMat Z_white 1 = -QMat.matZ := by
  simp only [Z_white, chain, List.foldl, evalMat_seq, evalMat_X]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_two, QMat.matZ, matX]

lemma qc1_H_invol : QCEqv 1 (.seq .H .H) .id1 := by
  simpa [chain] using QCEqv.eq1

lemma qc1_Z_invol : QCEqv 1 (.seq .Z .Z) .id1 := by
  simpa [chain] using QCEqv.eq2

lemma qc1_X_invol : QCEqv 1 (.seq X X) .id1 := by
  apply one_qubit_completeness (.seq hasType_X hasType_X) .id1
  rw [evalMat_seq, evalMat_X]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [evalMat, Matrix.mul_apply, Fin.sum_univ_two, matX, QMat.matId1]

lemma qc1_Z_white_invol : QCEqv 1 (.seq Z_white Z_white) .id1 := by
  apply one_qubit_completeness (.seq hasType_Z_white hasType_Z_white) .id1
  rw [evalMat_seq, evalMat_Z_white]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [evalMat, Matrix.mul_apply, QMat.matZ, QMat.matId1]

lemma qc1_negI1_invol : QCEqv 1 (.seq negI1 negI1) .id1 := by
  apply one_qubit_completeness (.seq hasType_negI1 hasType_negI1) .id1
  rw [evalMat_seq, evalMat_negI1]
  simp [evalMat, QMat.matId1]

lemma qc1_H_Z_H_eq_X : QCEqv 1 (conj .H .Z) X :=
  .refl hasType_X

lemma qc1_H_X_H_eq_Z : QCEqv 1 (conj .H X) .Z := by
  apply one_qubit_completeness (hasType_conj .H hasType_X) .Z
  rw [evalMat_seq, evalMat_seq, evalMat_X]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_two, QMat.matH, matX, QMat.matZ, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

lemma qc1_X_Z_X_eq_Z_white : QCEqv 1 (conj X .Z) Z_white :=
  .refl hasType_Z_white

lemma qc1_Z_white_eq_negI_Z : QCEqv 1 Z_white (.seq negI1 .Z) := by
  apply one_qubit_completeness hasType_Z_white (.seq hasType_negI1 .Z)
  rw [evalMat_Z_white, evalMat_seq, evalMat_negI1]
  simp [evalMat]

lemma qc1_negI_eq_Z_white_Z : QCEqv 1 negI1 (.seq Z_white .Z) := by
  apply one_qubit_completeness hasType_negI1 (.seq hasType_Z_white .Z)
  rw [evalMat_negI1, evalMat_seq, evalMat_Z_white]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, QMat.matZ]

lemma qc1_negI_eq_HZ4 :
    QCEqv 1 negI1 (.seq (.seq .H .Z) (.seq (.seq .H .Z) (.seq (.seq .H .Z) (.seq .H .Z)))) := by
  apply one_qubit_completeness hasType_negI1
    (.seq (.seq .H .Z) (.seq (.seq .H .Z) (.seq (.seq .H .Z) (.seq .H .Z))))
  rw [evalMat_negI1]
  simp only [evalMat]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, QMat.matH, QMat.matZ, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

lemma qc1_negI_comm_H : QCEqv 1 (.seq negI1 .H) (.seq .H negI1) := by
  apply one_qubit_completeness (.seq hasType_negI1 .H) (.seq .H hasType_negI1)
  rw [evalMat_seq, evalMat_seq, evalMat_negI1]; simp

lemma qc1_negI_comm_Z_white : QCEqv 1 (.seq negI1 Z_white) (.seq Z_white negI1) := by
  apply one_qubit_completeness (.seq hasType_negI1 hasType_Z_white) (.seq hasType_Z_white hasType_negI1)
  rw [evalMat_seq, evalMat_seq, evalMat_negI1]; simp

lemma qc1_ZX_XZ : QCEqv 1 (.seq (.seq .Z X) (.seq X .Z)) .id1 := by
  apply one_qubit_completeness (.seq (.seq .Z hasType_X) (.seq hasType_X .Z)) .id1
  simp only [evalMat_X, evalMat]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, QMat.matZ, matX, QMat.matId1]

lemma qc1_XZ_ZX : QCEqv 1 (.seq (.seq X .Z) (.seq .Z X)) .id1 := by
  apply one_qubit_completeness (.seq (.seq hasType_X .Z) (.seq .Z hasType_X)) .id1
  simp only [evalMat_X, evalMat]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, QMat.matZ, matX, QMat.matId1]

lemma qc1_ZX_conj_H : QCEqv 1 (.seq (.seq .Z X) (.seq .H (.seq X .Z))) (.seq negI1 .H) := by
  apply one_qubit_completeness
    (.seq (.seq .Z hasType_X) (.seq .H (.seq hasType_X .Z))) (.seq hasType_negI1 .H)
  simp only [evalMat_X, evalMat_negI1, evalMat]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, QMat.matZ, matX, QMat.matH, QSqrt2.invSqrt2, Matrix.one_apply]

lemma qc1_ZX_conj_Z : QCEqv 1 (.seq (.seq .Z X) (.seq .Z (.seq X .Z))) Z_white := by
  apply one_qubit_completeness
    (.seq (.seq .Z hasType_X) (.seq .Z (.seq hasType_X .Z))) hasType_Z_white
  simp only [evalMat_X, evalMat_Z_white, evalMat]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, QMat.matZ, matX]

/-! ### B.2b: 2-Qubit Involutions (All Figure 3 Shortcuts) -/

lemma qc_X_id_invol : QCEqv 2 (.seq (.par X .id1) (.par X .id1)) (idN 2) := par_top_invol' qc1_X_invol
lemma qc_id_X_invol : QCEqv 2 (.seq (.par .id1 X) (.par .id1 X)) (idN 2) := par_bot_invol' qc1_X_invol
lemma qc_X_X_invol : QCEqv 2 (.seq (.par X X) (.par X X)) (idN 2) := par_both_invol' qc1_X_invol qc1_X_invol
lemma qc_H_id_invol : QCEqv 2 (.seq (.par .H .id1) (.par .H .id1)) (idN 2) := par_top_invol' qc1_H_invol
lemma qc_id_H_invol : QCEqv 2 (.seq (.par .id1 .H) (.par .id1 .H)) (idN 2) := par_bot_invol' qc1_H_invol
lemma qc_H_H_invol : QCEqv 2 (.seq (.par .H .H) (.par .H .H)) (idN 2) := par_both_invol' qc1_H_invol qc1_H_invol
lemma qc_Z_id_invol : QCEqv 2 (.seq (.par .Z .id1) (.par .Z .id1)) (idN 2) := par_top_invol' qc1_Z_invol
lemma qc_id_Z_invol : QCEqv 2 (.seq (.par .id1 .Z) (.par .id1 .Z)) (idN 2) := par_bot_invol' qc1_Z_invol
lemma qc_Z_Z_invol : QCEqv 2 (.seq (.par .Z .Z) (.par .Z .Z)) (idN 2) := par_both_invol' qc1_Z_invol qc1_Z_invol
lemma qc_Z_white_id_invol : QCEqv 2 (.seq (.par Z_white .id1) (.par Z_white .id1)) (idN 2) :=
  par_top_invol' qc1_Z_white_invol
lemma qc_negI_id_invol : QCEqv 2 (.seq (.par negI1 .id1) (.par negI1 .id1)) (idN 2) :=
  par_top_invol' qc1_negI1_invol

lemma qc_CZ_invol : QCEqv 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using QCEqv.eq4
lemma qc_CH_invol : QCEqv 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using QCEqv.eq5

lemma qc_CZ_top_white_invol : QCEqv 2 (.seq CZ_top_white CZ_top_white) (idN 2) :=
  conj_invol qc_X_id_invol qc_CZ_invol

lemma qc_CZ_bot_white_invol : QCEqv 2 (.seq CZ_bot_white CZ_bot_white) (idN 2) :=
  conj_invol qc_id_X_invol qc_CZ_invol

lemma qc_CZ_both_white_invol : QCEqv 2 (.seq CZ_both_white CZ_both_white) (idN 2) :=
  conj_invol qc_X_X_invol qc_CZ_invol

lemma qc_CH_top_white_invol : QCEqv 2 (.seq CH_top_white CH_top_white) (idN 2) :=
  conj_invol qc_X_id_invol qc_CH_invol

lemma qc_CH_up_invol : QCEqv 2 (.seq CH_up CH_up) (idN 2) :=
  conj_invol qc_swap_invol qc_CH_invol

lemma qc_CH_up_bot_white_invol : QCEqv 2 (.seq CH_up_bot_white CH_up_bot_white) (idN 2) :=
  conj_invol qc_id_X_invol qc_CH_up_invol

lemma qc_CNOT_invol : QCEqv 2 (.seq CNOT CNOT) (idN 2) :=
  conj_invol qc_id_H_invol qc_CZ_invol

lemma qc_CNOT_top_white_invol : QCEqv 2 (.seq CNOT_top_white CNOT_top_white) (idN 2) :=
  conj_invol qc_X_id_invol qc_CNOT_invol

lemma qc_CNOT_up_invol : QCEqv 2 (.seq CNOT_up CNOT_up) (idN 2) :=
  conj_invol qc_swap_invol qc_CNOT_invol

lemma qc_CNOT_up_bot_white_invol : QCEqv 2 (.seq CNOT_up_bot_white CNOT_up_bot_white) (idN 2) :=
  conj_invol qc_id_X_invol qc_CNOT_up_invol

/-- `(X ⊗ X) ∘ swap` (which is `D2Gen (.X 0 3)`) is an involution! -/
lemma qc_X03_invol : QCEqv 2 (.seq (.seq (.par X X) .swap) (.seq (.par X X) .swap)) (idN 2) := by
  have hnat : QCEqv 2 (.seq .swap (.par X X)) (.seq (.par X X) .swap) :=
    swap_nat_both hasType_X hasType_X
  have h1 := seq_assoc (.seq (.par hasType_X hasType_X) .swap) .swap (.par hasType_X hasType_X)
  have h2 := seq_right (.par hasType_X hasType_X)
    (.trans (seq_assoc .swap (.par hasType_X hasType_X) .swap).symm
      (.trans (seq_left .swap hnat) (invol_cancel_right (.par hasType_X hasType_X) qc_swap_invol)))
  exact .trans h1 (.trans h2 qc_X_X_invol)

/-! ### B.2c: `swap` & Pauli-`X` Conjugations of Figure 3 Shortcuts -/

lemma qc_swap_comm_CZ : QCEqv 2 (.seq .swap .CZ) (.seq .CZ .swap) := by
  simpa [chain] using QCEqv.eq9

lemma qc_swap_CZ_swap : QCEqv 2 (conj .swap .CZ) .CZ :=
  conj_of_comm_invol qc_swap_invol qc_swap_comm_CZ.symm

lemma qc_swap_CZ_top_white_swap : QCEqv 2 (conj .swap CZ_top_white) CZ_bot_white := by
  have h1 : QCEqv 2 (conj .swap (.seq (.par X .id1) (.seq .CZ (.par X .id1))))
      (.seq (conj .swap (.par X .id1)) (conj .swap (.seq .CZ (.par X .id1)))) :=
    (conj_seq (.par hasType_X .id1) (.seq .CZ (.par hasType_X .id1)) qc_swap_invol).symm
  have h2 : QCEqv 2 (conj .swap (.seq .CZ (.par X .id1)))
      (.seq (conj .swap .CZ) (conj .swap (.par X .id1))) :=
    (conj_seq .CZ (.par hasType_X .id1) qc_swap_invol).symm
  exact .trans h1 (.trans (seq_right (hasType_conj .swap (.par hasType_X .id1)) h2)
    (.seq_cong (.seq_cong (swap_conj_top hasType_X) qc_swap_CZ_swap) (swap_conj_top hasType_X)))

lemma qc_swap_CZ_bot_white_swap : QCEqv 2 (conj .swap CZ_bot_white) CZ_top_white :=
  conj_symm_invol qc_swap_invol qc_swap_CZ_top_white_swap

lemma qc_swap_CZ_both_white_swap : QCEqv 2 (conj .swap CZ_both_white) CZ_both_white := by
  have h1 := (conj_seq (.par hasType_X hasType_X) (.seq .CZ (.par hasType_X hasType_X)) qc_swap_invol).symm
  have h2 := (conj_seq .CZ (.par hasType_X hasType_X) qc_swap_invol).symm
  exact .trans h1 (.trans (seq_right (hasType_conj .swap (.par hasType_X hasType_X)) h2)
    (.seq_cong (.seq_cong (swap_conj_both hasType_X hasType_X) qc_swap_CZ_swap)
      (swap_conj_both hasType_X hasType_X)))

lemma qc_X_id_CZ_bot_white : QCEqv 2 (conj (.par X .id1) CZ_bot_white) CZ_both_white := by
  have hpar := par_top_bot_eq_par hasType_X hasType_X
  have hpar' := par_bot_top_eq_par hasType_X hasType_X
  have h1 : QCEqv 2 (.seq (.par X .id1) (.seq (.seq (.par .id1 X) (.seq .CZ (.par .id1 X))) (.par X .id1)))
      (.seq (.seq (.par X .id1) (.par .id1 X)) (.seq .CZ (.seq (.par .id1 X) (.par X .id1)))) := by
    have s1 := (seq_assoc (.par hasType_X .id1) (.seq .CZ (.par .id1 hasType_X)) (.par .id1 hasType_X))
    have s2 := seq_right (.par hasType_X .id1) s1
    have s3 := (seq_assoc (.seq .CZ (.seq (.par .id1 hasType_X) (.par hasType_X .id1))) (.par .id1 hasType_X) (.par hasType_X .id1)).symm
    have s4 := seq_assoc (.par hasType_X .id1) (.par .id1 hasType_X) .CZ
    exact .trans s2 (.trans (seq_right (.par hasType_X .id1) (seq_right (.par .id1 hasType_X) s4)) s3)
  exact .trans h1 (.seq_cong (seq_right .CZ hpar') hpar)

lemma qc_X_id_CZ_both_white : QCEqv 2 (conj (.par X .id1) CZ_both_white) CZ_bot_white :=
  conj_symm_invol qc_X_id_invol qc_X_id_CZ_bot_white

lemma qc_id_X_CZ_top_white : QCEqv 2 (conj (.par .id1 X) CZ_top_white) CZ_both_white := by
  have h1 := conj_eq .swap qc_X_id_CZ_bot_white
  have hLHS : QCEqv 2 (conj .swap (conj (.par X .id1) CZ_bot_white)) (conj (.par .id1 X) CZ_top_white) := by
    have a1 := (conj_seq (.par hasType_X .id1) (.seq hasType_CZ_bot_white (.par hasType_X .id1)) qc_swap_invol).symm
    have a2 := (conj_seq hasType_CZ_bot_white (.par hasType_X .id1) qc_swap_invol).symm
    exact .trans a1 (.trans (seq_right (hasType_conj .swap (.par hasType_X .id1)) a2)
      (.seq_cong (.seq_cong (swap_conj_top hasType_X) qc_swap_CZ_bot_white_swap) (swap_conj_top hasType_X)))
  exact .trans hLHS.symm (.trans h1 qc_swap_CZ_both_white_swap)

lemma qc_id_X_CZ_both_white : QCEqv 2 (conj (.par .id1 X) CZ_both_white) CZ_top_white :=
  conj_symm_invol qc_id_X_invol qc_id_X_CZ_top_white

lemma qc_swap_CH_top_white_swap : QCEqv 2 (conj .swap CH_top_white) CH_up_bot_white := by
  have a1 := (conj_seq (.par hasType_X .id1) (.seq .CH (.par hasType_X .id1)) qc_swap_invol).symm
  have a2 := (conj_seq .CH (.par hasType_X .id1) qc_swap_invol).symm
  exact .trans a1 (.trans (seq_right (hasType_conj .swap (.par hasType_X .id1)) a2)
    (.seq_cong (.seq_cong (swap_conj_top hasType_X) (.refl hasType_CH_up)) (swap_conj_top hasType_X)))

lemma qc_swap_CH_up_bot_white_swap : QCEqv 2 (conj .swap CH_up_bot_white) CH_top_white :=
  conj_symm_invol qc_swap_invol qc_swap_CH_top_white_swap

lemma qc_swap_CNOT_top_white_swap : QCEqv 2 (conj .swap CNOT_top_white) CNOT_up_bot_white := by
  have a1 := (conj_seq (.par hasType_X .id1) (.seq hasType_CNOT (.par hasType_X .id1)) qc_swap_invol).symm
  have a2 := (conj_seq hasType_CNOT (.par hasType_X .id1) qc_swap_invol).symm
  exact .trans a1 (.trans (seq_right (hasType_conj .swap (.par hasType_X .id1)) a2)
    (.seq_cong (.seq_cong (swap_conj_top hasType_X) (.refl hasType_CNOT_up)) (swap_conj_top hasType_X)))

lemma qc_swap_CNOT_up_bot_white_swap : QCEqv 2 (conj .swap CNOT_up_bot_white) CNOT_top_white :=
  conj_symm_invol qc_swap_invol qc_swap_CNOT_top_white_swap

/-- `CNOT_up = (H ⊗ id1) ∘ CZ ∘ (H ⊗ id1)`! -/
lemma qc_CNOT_up_eq_H_CZ_H : QCEqv 2 CNOT_up (conj (.par .H .id1) .CZ) := by
  have a1 := (conj_seq (.par .id1 .H) (.seq .CZ (.par .id1 .H)) qc_swap_invol).symm
  have a2 := (conj_seq .CZ (.par .id1 .H) qc_swap_invol).symm
  exact .trans a1 (.trans (seq_right (hasType_conj .swap (.par .id1 .H)) a2)
    (.seq_cong (.seq_cong (swap_conj_bot .H) qc_swap_CZ_swap) (swap_conj_bot .H)))

/-! ### B.2d: Diagonal `CZ` Equations & Commutations (from Eq `(6)`) -/

lemma qc_CZ_top_white_CZ : QCEqv 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by
  simpa [chain] using QCEqv.eq6

lemma qc_CZ_comm_CZ_top_white : QCEqv 2 (.seq .CZ CZ_top_white) (.seq CZ_top_white .CZ) :=
  (comm_of_invol_prod qc_CZ_top_white_invol qc_CZ_invol
    (.trans (.seq_cong qc_CZ_top_white_CZ qc_CZ_top_white_CZ) qc_id_Z_invol)).symm

lemma qc_CZ_bot_white_CZ : QCEqv 2 (.seq CZ_bot_white .CZ) (.par .Z .id1) := by
  have h1 := conj_eq .swap qc_CZ_top_white_CZ
  exact .trans (.seq_cong qc_swap_CZ_swap.symm qc_swap_CZ_top_white_swap.symm)
    (.trans (conj_seq hasType_CZ_top_white .CZ qc_swap_invol)
      (.trans h1 (swap_conj_bot .Z)))

lemma qc_CZ_comm_CZ_bot_white : QCEqv 2 (.seq .CZ CZ_bot_white) (.seq CZ_bot_white .CZ) :=
  (comm_of_invol_prod qc_CZ_bot_white_invol qc_CZ_invol
    (.trans (.seq_cong qc_CZ_bot_white_CZ qc_CZ_bot_white_CZ) qc_Z_id_invol)).symm

lemma qc_CZ_both_white_CZ_top_white : QCEqv 2 (.seq CZ_both_white CZ_top_white) (.par Z_white .id1) := by
  have h1 := conj_eq (.par hasType_X .id1) qc_CZ_bot_white_CZ
  have hRHS : QCEqv 2 (conj (.par X .id1) (.par .Z .id1)) (.par Z_white .id1) :=
    .trans (seq_right (.par hasType_X .id1) (par_seq_top .Z hasType_X))
      (par_seq_top hasType_X (.seq .Z hasType_X))
  exact .trans (.seq_cong (.refl hasType_CZ_top_white) qc_X_id_CZ_bot_white.symm)
    (.trans (conj_seq hasType_CZ_bot_white .CZ qc_X_id_invol) (.trans h1 hRHS))

lemma qc_CZ_both_white_comm_CZ_top_white :
    QCEqv 2 (.seq CZ_both_white CZ_top_white) (.seq CZ_top_white CZ_both_white) :=
  comm_of_invol_prod qc_CZ_both_white_invol qc_CZ_top_white_invol
    (.trans (.seq_cong qc_CZ_both_white_CZ_top_white qc_CZ_both_white_CZ_top_white) qc_Z_white_id_invol)

lemma qc_CZ_comm_id_Z : QCEqv 2 (.seq .CZ (.par .id1 .Z)) (.seq (.par .id1 .Z) .CZ) := by
  have h1 := seq_right .CZ qc_CZ_top_white_CZ.symm
  have h2 := seq_left .CZ qc_CZ_top_white_CZ.symm
  have hmid : QCEqv 2 (.seq .CZ (.seq CZ_top_white .CZ)) (.seq (.seq CZ_top_white .CZ) .CZ) :=
    .trans (seq_assoc .CZ hasType_CZ_top_white .CZ).symm
      (seq_left .CZ qc_CZ_comm_CZ_top_white)
  exact .trans h1 (.trans hmid h2.symm)

lemma qc_CZ_comm_Z_id : QCEqv 2 (.seq .CZ (.par .Z .id1)) (.seq (.par .Z .id1) .CZ) := by
  have h1 := seq_right .CZ qc_CZ_bot_white_CZ.symm
  have h2 := seq_left .CZ qc_CZ_bot_white_CZ.symm
  have hmid : QCEqv 2 (.seq .CZ (.seq CZ_bot_white .CZ)) (.seq (.seq CZ_bot_white .CZ) .CZ) :=
    .trans (seq_assoc .CZ hasType_CZ_bot_white .CZ).symm
      (seq_left .CZ qc_CZ_comm_CZ_bot_white)
  exact .trans h1 (.trans hmid h2.symm)

/-! ### B.2e: `CH` Commutations & `CNOT = CH ∘ CZ ∘ CH` (from Eq `(7)` + `(10)`) -/

lemma qc_CH_top_white_CH : QCEqv 2 (.seq CH_top_white .CH) (.par .id1 .H) := by
  simpa [chain] using QCEqv.eq7

lemma qc_CH_comm_CH_top_white : QCEqv 2 (.seq .CH CH_top_white) (.seq CH_top_white .CH) :=
  (comm_of_invol_prod qc_CH_top_white_invol qc_CH_invol
    (.trans (.seq_cong qc_CH_top_white_CH qc_CH_top_white_CH) qc_id_H_invol)).symm

lemma qc_CH_up_bot_white_CH_up : QCEqv 2 (.seq CH_up_bot_white CH_up) (.par .H .id1) := by
  have h1 := conj_eq .swap qc_CH_top_white_CH
  exact .trans (.seq_cong (.refl hasType_CH_up) qc_swap_CH_top_white_swap.symm)
    (.trans (conj_seq hasType_CH_top_white .CH qc_swap_invol)
      (.trans h1 (swap_conj_bot .H)))

lemma qc_CZ_top_white_comm_CH : QCEqv 2 (.seq CZ_top_white .CH) (.seq .CH CZ_top_white) := by
  simpa [chain] using QCEqv.eq10

lemma qc_CZ_comm_CH_top_white : QCEqv 2 (.seq .CZ CH_top_white) (.seq CH_top_white .CZ) := by
  have h1 := conj_comm qc_X_id_invol qc_CZ_top_white_comm_CH
  have h2 := conj_conj_self .CZ qc_X_id_invol
  exact .trans (.seq_cong (.refl hasType_CH_top_white) h2.symm)
    (.trans h1 (.seq_cong h2 (.refl hasType_CH_top_white)))

/-- **Key Appendix B.2 Identity**: `CNOT = CH ∘ CZ ∘ CH`! -/
theorem qc_CNOT_eq_CH_CZ_CH : QCEqv 2 CNOT (conj .CH .CZ) := by
  -- CNOT = (I⊗H) ∘ CZ ∘ (I⊗H) = (CH ∘ CH_top_white) ∘ CZ ∘ (CH_top_white ∘ CH) = CH ∘ CZ ∘ CH!
  have hH1 : QCEqv 2 (.par .id1 .H) (.seq .CH CH_top_white) :=
    .trans qc_CH_top_white_CH.symm qc_CH_comm_CH_top_white.symm
  have hH2 : QCEqv 2 (.par .id1 .H) (.seq CH_top_white .CH) :=
    qc_CH_top_white_CH.symm
  have s1 : QCEqv 2 CNOT (.seq (.seq .CH CH_top_white) (.seq .CZ (.seq CH_top_white .CH))) :=
    .seq_cong (seq_right .CZ hH2) hH1
  have s2 : QCEqv 2 (.seq (.seq .CH CH_top_white) (.seq .CZ (.seq CH_top_white .CH)))
      (.seq .CH (.seq (conj CH_top_white .CZ) .CH)) := by
    have a1 := seq_assoc (.seq .CZ (.seq hasType_CH_top_white .CH)) hasType_CH_top_white .CH
    have a2 := (seq_assoc .CH hasType_CH_top_white .CZ).symm
    have a3 := (seq_assoc .CH (.seq .CZ hasType_CH_top_white) hasType_CH_top_white).symm
    exact .trans a1 (seq_right .CH (.trans (seq_right hasType_CH_top_white a2) a3))
  have hmid : QCEqv 2 (conj CH_top_white .CZ) .CZ :=
    conj_of_comm_invol qc_CH_top_white_invol qc_CZ_comm_CH_top_white
  exact .trans s1 (.trans s2 (seq_right .CH (seq_left .CH hmid)))

/-- Conjugate of `CNOT = CH ∘ CZ ∘ CH` by `X ⊗ id1`:
`CNOT_top_white = CH_top_white ∘ CZ_top_white ∘ CH_top_white`! -/
theorem qc_CNOT_top_white_eq_CH_CZ_CH : QCEqv 2 CNOT_top_white (conj CH_top_white CZ_top_white) := by
  have h1 := conj_eq (.par hasType_X .id1) qc_CNOT_eq_CH_CZ_CH
  have h2 := (conj_seq .CH (.seq .CZ .CH) qc_X_id_invol).symm
  have h3 := (conj_seq .CZ .CH qc_X_id_invol).symm
  exact .trans h1 (.trans h2 (seq_right hasType_CH_top_white h3))

/-- `CNOT_top_white` commutes with `CH`! -/
theorem qc_CNOT_top_white_comm_CH : QCEqv 2 (.seq CNOT_top_white .CH) (.seq .CH CNOT_top_white) := by
  have h1 : QCEqv 2 (conj .CH CNOT_top_white) CNOT_top_white := by
    have s1 := conj_eq .CH qc_CNOT_top_white_eq_CH_CZ_CH
    have s2 := (conj_seq hasType_CH_top_white (.seq hasType_CZ_top_white hasType_CH_top_white) qc_CH_invol).symm
    have s3 := (conj_seq hasType_CZ_top_white hasType_CH_top_white qc_CH_invol).symm
    have hA : QCEqv 2 (conj .CH CH_top_white) CH_top_white :=
      conj_of_comm_invol qc_CH_invol qc_CH_comm_CH_top_white.symm
    have hB : QCEqv 2 (conj .CH CZ_top_white) CZ_top_white :=
      conj_of_comm_invol qc_CH_invol qc_CZ_top_white_comm_CH
    exact .trans s1 (.trans s2 (.trans (seq_right (hasType_conj .CH hasType_CH_top_white) s3)
      (.trans (.seq_cong (.seq_cong hA hB) hA) qc_CNOT_top_white_eq_CH_CZ_CH.symm)))
  exact comm_of_conj_invol qc_CH_invol h1

/-- `CNOT` commutes with `CH_top_white`! -/
theorem qc_CNOT_comm_CH_top_white : QCEqv 2 (.seq CNOT CH_top_white) (.seq CH_top_white CNOT) := by
  have h1 := conj_comm qc_X_id_invol qc_CNOT_top_white_comm_CH
  have h2 := conj_conj_self hasType_CNOT qc_X_id_invol
  exact .trans (.seq_cong (.refl hasType_CH_top_white) h2.symm)
    (.trans h1 (.seq_cong h2 (.refl hasType_CH_top_white)))

/-- `CNOT` commutes with `CZ_top_white`! -/
theorem qc_CNOT_comm_CZ_top_white : QCEqv 2 (.seq CNOT CZ_top_white) (.seq CZ_top_white CNOT) := by
  have h1 : QCEqv 2 (conj CZ_top_white CNOT) CNOT := by
    have s1 := conj_eq hasType_CZ_top_white qc_CNOT_eq_CH_CZ_CH
    have s2 := (conj_seq .CH (.seq .CZ .CH) qc_CZ_top_white_invol).symm
    have s3 := (conj_seq .CZ .CH qc_CZ_top_white_invol).symm
    have hA : QCEqv 2 (conj CZ_top_white .CH) .CH :=
      conj_of_comm_invol qc_CZ_top_white_invol qc_CZ_top_white_comm_CH.symm
    have hB : QCEqv 2 (conj CZ_top_white .CZ) .CZ :=
      conj_of_comm_invol qc_CZ_top_white_invol qc_CZ_comm_CZ_top_white
    exact .trans s1 (.trans s2 (.trans (seq_right (hasType_conj hasType_CZ_top_white .CH) s3)
      (.trans (.seq_cong (.seq_cong hA hB) hA) qc_CNOT_eq_CH_CZ_CH.symm)))
  exact comm_of_conj_invol qc_CZ_top_white_invol h1

/-! ### B.2f: Clifford `CNOT` Conjugation Laws & `CNOT ∘ CNOT_up ∘ CNOT = swap` -/

/-- `CNOT_top_white ∘ CNOT = id1 ⊗ X`! -/
theorem qc_CNOT_top_white_CNOT : QCEqv 2 (.seq CNOT_top_white CNOT) (.par .id1 X) := by
  -- CNOT_top_white = (I⊗H) ∘ CZ_top_white ∘ (I⊗H)
  have hctw : QCEqv 2 CNOT_top_white (conj (.par .id1 .H) CZ_top_white) := by
    have hcomm : QCEqv 2 (conj (.par X .id1) (.par .id1 .H)) (.par .id1 .H) :=
      conj_of_comm_invol qc_X_id_invol (par_comm_11 hasType_X .H).symm
    have s1 := (conj_seq (.par .id1 .H) (.seq .CZ (.par .id1 .H)) qc_X_id_invol).symm
    have s2 := (conj_seq .CZ (.par .id1 .H) qc_X_id_invol).symm
    exact .trans s1 (.trans (seq_right (hasType_conj (.par hasType_X .id1) (.par .id1 .H)) s2)
      (.seq_cong (.seq_cong hcomm (.refl hasType_CZ_top_white)) hcomm))
  have hprod : QCEqv 2 (.seq (conj (.par .id1 .H) CZ_top_white) (conj (.par .id1 .H) .CZ))
      (conj (.par .id1 .H) (.par .id1 .Z)) :=
    .trans (conj_seq hasType_CZ_top_white .CZ qc_id_H_invol)
      (conj_eq (.par .id1 .H) qc_CZ_top_white_CZ)
  have hRHS : QCEqv 2 (conj (.par .id1 .H) (.par .id1 .Z)) (.par .id1 X) :=
    .trans (seq_right (.par .id1 .H) (par_seq_bot .Z .H))
      (par_seq_bot .H (.seq .Z .H))
  exact .trans (seq_left hasType_CNOT hctw) (.trans hprod hRHS)

/-- `CNOT` commutes with `id1 ⊗ X`! -/
theorem qc_CNOT_comm_id_X : QCEqv 2 (.seq CNOT (.par .id1 X)) (.seq (.par .id1 X) CNOT) := by
  have hX : QCEqv 2 (.par .id1 X) (conj (.par .id1 .H) (.par .id1 .Z)) :=
    (QCEqv.trans (seq_right (.par .id1 .H) (par_seq_bot .Z .H)) (par_seq_bot .H (.seq .Z .H))).symm
  exact .trans (seq_right hasType_CNOT hX)
    (.trans (conj_comm qc_id_H_invol qc_CZ_comm_id_Z) (seq_left hasType_CNOT hX.symm))

/-- `CNOT` commutes with `Z ⊗ id1`! -/
theorem qc_CNOT_comm_Z_id : QCEqv 2 (.seq CNOT (.par .Z .id1)) (.seq (.par .Z .id1) CNOT) := by
  have hZ : QCEqv 2 (.par .Z .id1) (conj (.par .id1 .H) (.par .Z .id1)) :=
    (conj_of_comm_invol qc_id_H_invol (par_comm_11 .Z .H)).symm
  exact .trans (seq_right hasType_CNOT hZ)
    (.trans (conj_comm qc_id_H_invol qc_CZ_comm_Z_id) (seq_left hasType_CNOT hZ.symm))

/-- `CNOT ∘ (X ⊗ id1) ∘ CNOT = X ⊗ X`! -/
theorem qc_CNOT_conj_X_id : QCEqv 2 (conj CNOT (.par X .id1)) (.par X X) := by
  -- From CNOT_top_white ∘ CNOT = id1 ⊗ X, i.e. (X⊗I) ∘ CNOT ∘ (X⊗I) ∘ CNOT = I ⊗ X!
  have h1 : QCEqv 2 (.seq (.par X .id1) (conj CNOT (.par X .id1))) (.par .id1 X) := by
    have a1 := seq_assoc hasType_CNOT (.par hasType_X .id1) hasType_CNOT
    have a2 := seq_assoc hasType_CNOT (.seq hasType_CNOT (.par hasType_X .id1)) (.par hasType_X .id1)
    exact .trans (seq_right (.par hasType_X .id1) a1).symm
      (.trans a2.symm qc_CNOT_top_white_CNOT)
  have h2 : QCEqv 2 (conj CNOT (.par X .id1)) (.seq (.par X .id1) (.par .id1 X)) :=
    (mul_invol_left_iff (hasType_conj hasType_CNOT (.par hasType_X .id1))
      (.par .id1 hasType_X) qc_X_id_invol).mp h1
  exact .trans h2 (par_top_bot_eq_par hasType_X hasType_X)

/-- `CNOT_up ∘ (id1 ⊗ X) ∘ CNOT_up = X ⊗ X`! -/
theorem qc_CNOT_up_conj_id_X : QCEqv 2 (conj CNOT_up (.par .id1 X)) (.par X X) := by
  have h1 := conj_eq .swap qc_CNOT_conj_X_id
  have hLHS : QCEqv 2 (conj .swap (conj CNOT (.par X .id1))) (conj CNOT_up (.par .id1 X)) := by
    have a1 := (conj_seq hasType_CNOT (.seq (.par hasType_X .id1) hasType_CNOT) qc_swap_invol).symm
    have a2 := (conj_seq (.par hasType_X .id1) hasType_CNOT qc_swap_invol).symm
    exact .trans a1 (.trans (seq_right (hasType_conj .swap hasType_CNOT) a2)
      (.seq_cong (.seq_cong (.refl hasType_CNOT_up) (swap_conj_top hasType_X)) (.refl hasType_CNOT_up)))
  exact .trans hLHS.symm (.trans h1 (swap_conj_both hasType_X hasType_X))

/-- `CNOT_up` commutes with `X ⊗ id1`! -/
theorem qc_CNOT_up_comm_X_id : QCEqv 2 (.seq CNOT_up (.par X .id1)) (.seq (.par X .id1) CNOT_up) := by
  have h1 := conj_comm qc_swap_invol qc_CNOT_comm_id_X
  exact .trans (.seq_cong (swap_conj_bot hasType_X).symm (.refl hasType_CNOT_up))
    (.trans h1 (.seq_cong (.refl hasType_CNOT_up) (swap_conj_bot hasType_X)))

/-- `(H ⊗ H) ∘ CNOT ∘ (H ⊗ H) = CNOT_up`! -/
lemma qc_HH_conj_CNOT : QCEqv 2 (conj (.par .H .H) CNOT) CNOT_up := by
  have hsplit : QCEqv 2 (.par .H .H) (.seq (.par .H .id1) (.par .id1 .H)) :=
    (par_top_bot_eq_par .H .H).symm
  have hsplit' : QCEqv 2 (.par .H .H) (.seq (.par .id1 .H) (.par .H .id1)) :=
    (par_bot_top_eq_par .H .H).symm
  have h1 : QCEqv 2 (conj (.par .H .H) CNOT) (conj (.par .H .id1) (conj (.par .id1 .H) CNOT)) := by
    have b : QCEqv 2 (conj (.par .H .H) CNOT)
        (.seq (.seq (.par .H .id1) (.par .id1 .H)) (.seq CNOT (.seq (.par .id1 .H) (.par .H .id1)))) :=
      .seq_cong (seq_right hasType_CNOT hsplit') hsplit
    have c1 := seq_assoc (.seq hasType_CNOT (.seq (.par .id1 .H) (.par .H .id1))) (.par .id1 .H) (.par .H .id1)
    have c2 := (seq_assoc (.par .H .id1) (.par .id1 .H) hasType_CNOT).symm
    have c3 := (seq_assoc (.par .H .id1) (.seq hasType_CNOT (.par .id1 .H)) (.par .id1 .H)).symm
    exact .trans b (.trans c1 (seq_right (.par .H .id1) (.trans (seq_right (.par .id1 .H) c2) c3)))
  exact .trans h1 (.trans (conj_eq (.par .H .id1) (conj_conj_self .CZ qc_id_H_invol))
    qc_CNOT_up_eq_H_CZ_H.symm)

/-- `CNOT ∘ (id1 ⊗ Z) ∘ CNOT = Z ⊗ Z`! -/
theorem qc_CNOT_conj_id_Z : QCEqv 2 (conj CNOT (.par .id1 .Z)) (.par .Z .Z) := by
  -- First prove CNOT_up ∘ (Z ⊗ I) ∘ CNOT_up = Z ⊗ Z by conjugating CNOT ∘ (X ⊗ I) ∘ CNOT = X ⊗ X by H ⊗ H!
  have hup : QCEqv 2 (conj CNOT_up (.par .Z .id1)) (.par .Z .Z) := by
    have hHX : QCEqv 2 (conj (.par .H .H) (.par X .id1)) (.par .Z .id1) := by
      have hL1 : QCEqv 1 (.seq .H (.seq X .H)) .Z := qc1_H_X_H_eq_Z
      have hR1 : QCEqv 1 (.seq .H (.seq .id1 .H)) .id1 := by
        apply one_qubit_completeness (.seq .H (.seq .id1 .H)) .id1
        simp only [evalMat]; apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, QMat.matH, QMat.matId1, QSqrt2.invSqrt2]
        all_goals (ext <;> norm_num)
      exact .trans (seq_right (.par .H .H) (interchange2 .H hasType_X .H .id1))
        (.trans (interchange2 (.seq hasType_X .H) .H (.seq .id1 .H) .H) (.par_cong hL1 hR1))
    have hHXX : QCEqv 2 (conj (.par .H .H) (.par X X)) (.par .Z .Z) := by
      exact .trans (seq_right (.par .H .H) (interchange2 .H hasType_X .H hasType_X))
        (.trans (interchange2 (.seq hasType_X .H) .H (.seq hasType_X .H) .H)
          (.par_cong qc1_H_X_H_eq_Z qc1_H_X_H_eq_Z))
    have h1 := conj_eq (.par .H .H) qc_CNOT_conj_X_id
    have s1 := (conj_seq hasType_CNOT (.seq (.par hasType_X .id1) hasType_CNOT) qc_H_H_invol).symm
    have s2 := (conj_seq (.par hasType_X .id1) hasType_CNOT qc_H_H_invol).symm
    have hLHS : QCEqv 2 (conj (.par .H .H) (conj CNOT (.par X .id1))) (conj CNOT_up (.par .Z .id1)) :=
      .trans s1 (.trans (seq_right (hasType_conj (.par .H .H) hasType_CNOT) s2)
        (.seq_cong (.seq_cong qc_HH_conj_CNOT hHX) qc_HH_conj_CNOT))
    exact .trans hLHS.symm (.trans h1 hHXX)
  -- Conjugate hup by swap!
  have h1 := conj_eq .swap hup
  have s1 := (conj_seq hasType_CNOT_up (.seq (.par .Z .id1) hasType_CNOT_up) qc_swap_invol).symm
  have s2 := (conj_seq (.par .Z .id1) hasType_CNOT_up qc_swap_invol).symm
  have hLHS : QCEqv 2 (conj .swap (conj CNOT_up (.par .Z .id1))) (conj CNOT (.par .id1 .Z)) :=
    .trans s1 (.trans (seq_right (hasType_conj .swap hasType_CNOT_up) s2)
      (.seq_cong (.seq_cong (conj_conj_self hasType_CNOT qc_swap_invol) (swap_conj_top .Z))
        (conj_conj_self hasType_CNOT qc_swap_invol)))
  exact .trans hLHS.symm (.trans h1 (swap_conj_both .Z .Z))

/-- **Key Appendix B.2 / C.2 Identity**: `CNOT ∘ CZ ∘ CNOT = CZ_bot_white`! -/
theorem qc_CNOT_conj_CZ : QCEqv 2 (conj CNOT .CZ) CZ_bot_white := by
  -- From I⊗Z = CZ_top_white ∘ CZ and CNOT commutes with CZ_top_white:
  -- Z⊗Z = CNOT ∘ (I⊗Z) ∘ CNOT = CZ_top_white ∘ (CNOT ∘ CZ ∘ CNOT)!
  have h1 : QCEqv 2 (.seq CZ_top_white (conj CNOT .CZ)) (.par .Z .Z) := by
    have a1 : QCEqv 2 (conj CNOT CZ_top_white) CZ_top_white :=
      conj_of_comm_invol qc_CNOT_invol qc_CNOT_comm_CZ_top_white.symm
    exact .trans (seq_left (hasType_conj hasType_CNOT .CZ) a1.symm)
      (.trans (conj_seq hasType_CZ_top_white .CZ qc_CNOT_invol)
        (.trans (conj_eq hasType_CNOT qc_CZ_top_white_CZ) qc_CNOT_conj_id_Z))
  -- Multiply both sides on the left by CZ_top_white:
  -- CNOT ∘ CZ ∘ CNOT = CZ_top_white ∘ (Z⊗Z) = CZ_top_white ∘ (I⊗Z) ∘ (Z⊗I) = CZ ∘ (Z⊗I) = CZ_bot_white!
  have h2 : QCEqv 2 (conj CNOT .CZ) (.seq CZ_top_white (.par .Z .Z)) :=
    (mul_invol_left_iff (hasType_conj hasType_CNOT .CZ) (.par .Z .Z) qc_CZ_top_white_invol).mp h1
  have h3 : QCEqv 2 (.seq CZ_top_white (.par .Z .Z)) (.seq .CZ (.par .Z .id1)) := by
    have hsplit : QCEqv 2 (.par .Z .Z) (.seq (.par .id1 .Z) (.par .Z .id1)) :=
      (par_bot_top_eq_par .Z .Z).symm
    have hcz : QCEqv 2 (.seq CZ_top_white (.par .id1 .Z)) .CZ :=
      (mul_invol_left_iff .CZ (.par .id1 .Z) qc_CZ_top_white_invol).mp qc_CZ_top_white_CZ |>.symm
    exact .trans (seq_right hasType_CZ_top_white hsplit)
      (.trans (seq_assoc (.par .Z .id1) (.par .id1 .Z) hasType_CZ_top_white).symm
        (seq_left (.par .Z .id1) hcz))
  have h4 : QCEqv 2 (.seq .CZ (.par .Z .id1)) CZ_bot_white := by
    have h := (mul_invol_right_iff hasType_CZ_bot_white (.par .Z .id1) qc_CZ_invol).mp qc_CZ_bot_white_CZ
    exact .trans qc_CZ_comm_Z_id h.symm
  exact .trans h2 (.trans h3 h4)

/-- Conjugate of `qc_CNOT_conj_CZ` by `swap`: `CNOT_up ∘ CZ ∘ CNOT_up = CZ_top_white`! -/
theorem qc_CNOT_up_conj_CZ : QCEqv 2 (conj CNOT_up .CZ) CZ_top_white := by
  have h1 := conj_eq .swap qc_CNOT_conj_CZ
  have s1 := (conj_seq hasType_CNOT (.seq .CZ hasType_CNOT) qc_swap_invol).symm
  have s2 := (conj_seq .CZ hasType_CNOT qc_swap_invol).symm
  have hLHS : QCEqv 2 (conj .swap (conj CNOT .CZ)) (conj CNOT_up .CZ) :=
    .trans s1 (.trans (seq_right (hasType_conj .swap hasType_CNOT) s2)
      (.seq_cong (.seq_cong (.refl hasType_CNOT_up) qc_swap_CZ_swap) (.refl hasType_CNOT_up)))
  exact .trans hLHS.symm (.trans h1 qc_swap_CZ_bot_white_swap)

/-- **Key Appendix B.2 Identity (from Eq `(8)`)**: `CNOT ∘ CNOT_up ∘ CNOT = swap`! -/
theorem qc_CNOT_CNOT_up_CNOT : QCEqv 2 (conj CNOT CNOT_up) .swap := by
  -- Expand CNOT = (I⊗H) ∘ CZ ∘ (I⊗H), CNOT_up = (H⊗I) ∘ CZ ∘ (H⊗I):
  -- CNOT ∘ CNOT_up ∘ CNOT = (I⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ ∘ (I⊗H)
  --                       = (I⊗H) ∘ [CZ ∘ (H⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ ∘ (H⊗H)] ∘ (H⊗I)
  --                       = (I⊗H) ∘ swap ∘ (H⊗I) = swap!
  have h8 : QCEqv 2 .swap
      (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))))) := by
    simpa [chain] using QCEqv.eq8
  -- Note eq8's RHS has (H⊗H) on the LEFT; invert eq8 via involutions!
  -- Actually even easier: (H⊗I) ∘ eq8_RHS ∘ (I⊗H)!
  -- Check: (H⊗I) ∘ (H⊗H) = I⊗H, and (CZ ∘ (I⊗H)) on the right!
  -- Wait: eq8_RHS = (H⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ.
  -- Multiply on LEFT by (H⊗I) and on RIGHT by (I⊗H):
  -- LHS = (H⊗I) ∘ swap ∘ (I⊗H) = swap ∘ (I⊗H) ∘ (I⊗H) = swap!
  -- RHS = (I⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ ∘ (I⊗H)
  --     = (I⊗H) ∘ CZ ∘ ((I⊗H) ∘ (H⊗I)) ∘ CZ ∘ ((H⊗I) ∘ (I⊗H)) ∘ CZ ∘ (I⊗H)
  --     = CNOT ∘ CNOT_up ∘ CNOT!!
  have hH_L : QCEqv 2 (.seq (.par .H .id1) (.par .H .H)) (.par .id1 .H) := by
    have p1 := interchange2 .H .H .H .id1
    have hR : QCEqv 1 (.seq .id1 .H) .H :=
      .prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H))
    exact .trans p1 (.par_cong qc1_H_invol hR)
  have hLHS : QCEqv 2 (.seq (.par .H .id1) (.seq .swap (.par .id1 .H))) .swap := by
    have hnat : QCEqv 2 (.seq .swap (.par .id1 .H)) (.seq (.par .H .id1) .swap) :=
      swap_nat_bot .H
    exact .trans (seq_right (.par .H .id1) hnat) (invol_cancel_left .swap qc_H_id_invol)
  -- Rewrite CNOT ∘ CNOT_up ∘ CNOT using CNOT_up = (H⊗I) ∘ CZ ∘ (H⊗I)
  have hstep1 : QCEqv 2 (conj CNOT CNOT_up)
      (.seq CNOT (.seq (conj (.par .H .id1) .CZ) CNOT)) :=
    conj_eq hasType_CNOT qc_CNOT_up_eq_H_CZ_H
  -- Collapse inner (I⊗H) ∘ (H⊗I) = H⊗H and (H⊗I) ∘ (I⊗H) = H⊗H
  have hprod : QCEqv 2
      (.seq (conj (.par .id1 .H) .CZ) (.seq (conj (.par .H .id1) .CZ) (conj (.par .id1 .H) .CZ)))
      (.seq (.par .id1 .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))))) := by
    -- Reassociate step by step
    have t1 : QCEqv 2 (.seq (.par .H .id1) (.seq (.par .id1 .H) (.seq .CZ (.par .id1 .H))))
        (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))) :=
      .trans (seq_assoc (.seq .CZ (.par .id1 .H)) (.par .id1 .H) (.par .H .id1)).symm
        (seq_left (.seq .CZ (.par .id1 .H)) (par_top_bot_eq_par .H .H))
    have t2 : QCEqv 2 (.seq (conj (.par .H .id1) .CZ) (conj (.par .id1 .H) .CZ))
        (.seq (.par .H .id1) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))) := by
      have a1 := seq_assoc (hasType_conj (.par .id1 .H) .CZ) (.seq .CZ (.par .H .id1)) (.par .H .id1)
      have a2 := seq_assoc (hasType_conj (.par .id1 .H) .CZ) (.par .H .id1) .CZ
      exact .trans a1 (seq_right (.par .H .id1) (.trans a2 (seq_right .CZ t1)))
    have t3 : QCEqv 2 (.seq (.par .id1 .H) (.seq (.par .H .id1)
        (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))))
        (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))) :=
      .trans (seq_assoc (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))) (.par .H .id1) (.par .id1 .H)).symm
        (seq_left (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))) (par_bot_top_eq_par .H .H))
    have a4 := seq_assoc (.seq (.par .H .id1) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))))
      (.par .id1 .H) .CZ
    exact .trans (seq_right hasType_CNOT t2)
      (.trans (seq_assoc (.seq (.par .H .id1) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))))
          (.seq .CZ (.par .id1 .H)) (.par .id1 .H))
        (seq_right (.par .id1 .H) (.trans a4 (seq_right .CZ t3))))
  -- Match with (H⊗I) ∘ eq8_RHS ∘ (I⊗H)
  have hRHS : QCEqv 2 (.seq (.par .H .id1) (.seq .swap (.par .id1 .H)))
      (.seq (.par .id1 .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))))) := by
    have s1 := seq_right (.par .H .id1) (seq_left (.par .id1 .H) h8)
    have b1 := seq_assoc (.par .id1 .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ)))) (.par .H .H)
    have b2 := seq_assoc (.par .id1 .H) (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))) .CZ
    have b3 := seq_assoc (.par .id1 .H) (.seq .CZ (.seq (.par .H .H) .CZ)) (.par .H .H)
    have b4 := seq_assoc (.par .id1 .H) (.seq (.par .H .H) .CZ) .CZ
    have b5 := seq_assoc (.par .id1 .H) .CZ (.par .H .H)
    have hreassoc : QCEqv 2
        (.seq (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))))) (.par .id1 .H))
        (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))))) :=
      .trans b1 (seq_right (.par .H .H) (.trans b2 (seq_right .CZ (.trans b3 (seq_right (.par .H .H) (.trans b4 (seq_right .CZ b5)))))))
    have hpull := (seq_assoc (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))))
      (.par .H .H) (.par .H .id1)).symm
    exact .trans s1 (.trans (seq_right (.par .H .id1) hreassoc)
      (.trans hpull (seq_left (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))))) hH_L)))
  exact .trans hstep1 (.trans hprod (.trans hRHS.symm hLHS))

/-- Conjugate of `CNOT ∘ CNOT_up ∘ CNOT = swap` by `swap`: `CNOT_up ∘ CNOT ∘ CNOT_up = swap`! -/
theorem qc_CNOT_up_CNOT_CNOT_up : QCEqv 2 (conj CNOT_up CNOT) .swap := by
  have h1 := conj_eq .swap qc_CNOT_CNOT_up_CNOT
  have s1 := (conj_seq hasType_CNOT (.seq hasType_CNOT_up hasType_CNOT) qc_swap_invol).symm
  have s2 := (conj_seq hasType_CNOT_up hasType_CNOT qc_swap_invol).symm
  have hLHS : QCEqv 2 (conj .swap (conj CNOT CNOT_up)) (conj CNOT_up CNOT) :=
    .trans s1 (.trans (seq_right (hasType_conj .swap hasType_CNOT) s2)
      (.seq_cong (.seq_cong (.refl hasType_CNOT_up) (conj_conj_self hasType_CNOT qc_swap_invol))
        (.refl hasType_CNOT_up)))
  have hsw : QCEqv 2 (conj .swap .swap) .swap :=
    conj_of_comm_invol qc_swap_invol (.refl (.seq .swap .swap))
  exact .trans hLHS.symm (.trans h1 hsw)

/-- `CNOT_up ∘ CNOT_top_white ∘ CNOT_up = (X ⊗ X) ∘ swap` (used for `d2` and `c5` on `{0, 3}`)! -/
theorem qc_CNOT_up_conj_CNOT_top_white :
    QCEqv 2 (conj CNOT_up CNOT_top_white) (.seq (.par X X) .swap) := by
  -- CNOT_top_white = (I⊗X) ∘ CNOT (from CNOT_top_white ∘ CNOT = I⊗X!)
  have hctw : QCEqv 2 CNOT_top_white (.seq (.par .id1 X) CNOT) :=
    (mul_invol_right_iff hasType_CNOT_top_white (.par .id1 hasType_X) qc_CNOT_invol).mp qc_CNOT_top_white_CNOT
  have h1 : QCEqv 2 (conj CNOT_up CNOT_top_white)
      (.seq (conj CNOT_up (.par .id1 X)) (conj CNOT_up CNOT)) :=
    .trans (conj_eq hasType_CNOT_up hctw)
      (conj_seq (.par .id1 hasType_X) hasType_CNOT qc_CNOT_up_invol).symm
  exact .trans h1 (.seq_cong qc_CNOT_up_CNOT_CNOT_up qc_CNOT_up_conj_id_X)

/-! ### B.2g: `(Z ⊗ id1)`, `(Z_white ⊗ id1)`, `CZ_both_white` Commutation with `CH`, & `d3_star` -/

/-- **`Z ⊗ id1 = (CH ∘ CZ)^4`** (from `Z⊗I = CZ_bot_white ∘ CZ`, `CZ_bot_white = CNOT ∘ CZ ∘ CNOT`, `CNOT = CH ∘ CZ ∘ CH`)! -/
theorem qc_Z_id_eq_CH_CZ_pow4 :
    QCEqv 2 (.par .Z .id1)
      (.seq (.seq .CH .CZ) (.seq (.seq .CH .CZ) (.seq (.seq .CH .CZ) (.seq .CH .CZ)))) := by
  -- Step 1: CZ_bot_white = (CH ∘ CZ ∘ CH) ∘ CZ ∘ (CH ∘ CZ ∘ CH)
  have hbot : QCEqv 2 CZ_bot_white (conj (conj .CH .CZ) .CZ) :=
    .trans qc_CNOT_conj_CZ.symm (conj_congr qc_CNOT_eq_CH_CZ_CH (.refl .CZ))
  -- Step 2: Z⊗I = CZ_bot_white ∘ CZ = conj (conj CH CZ) CZ ∘ CZ = (CH ∘ CZ)^4
  have h4 : QCEqv 2 (.seq (conj (conj .CH .CZ) .CZ) .CZ)
      (.seq (.seq .CH .CZ) (.seq (.seq .CH .CZ) (.seq (.seq .CH .CZ) (.seq .CH .CZ)))) := by
    -- Reassociate purely by PROP!
    have ha : HasType (.seq .CH .CZ) 2 := .seq .CH .CZ
    have hc : HasType (conj .CH .CZ) 2 := hasType_conj .CH .CZ
    -- conj (CH ∘ CZ ∘ CH) CZ ∘ CZ = ((CH ∘ (CZ ∘ CH)) ∘ (CZ ∘ (CH ∘ (CZ ∘ CH)))) ∘ CZ
    have p1 : QCEqv 2 (conj .CH .CZ) (.seq (.seq .CH .CZ) .CH) :=
      (seq_assoc .CH .CZ .CH).symm
    have s1 : QCEqv 2 (.seq (conj (conj .CH .CZ) .CZ) .CZ)
        (.seq (.seq (.seq (.seq .CH .CZ) .CH) (.seq .CZ (.seq (.seq .CH .CZ) .CH))) .CZ) :=
      seq_left .CZ (conj_congr p1 (.refl .CZ))
    -- Reassociate right-to-left:
    have r1 : QCEqv 2 (.seq (.seq .CZ (.seq (.seq .CH .CZ) .CH)) .CZ)
        (.seq .CZ (.seq (.seq .CH .CZ) (.seq .CH .CZ))) :=
      .trans (seq_assoc .CZ (.seq ha .CH) .CZ)
        (seq_right .CZ (seq_assoc .CZ .CH ha))
    have r2 : QCEqv 2 (.seq (.seq (.seq (.seq .CH .CZ) .CH) (.seq .CZ (.seq (.seq .CH .CZ) .CH))) .CZ)
        (.seq (.seq (.seq .CH .CZ) .CH) (.seq .CZ (.seq (.seq .CH .CZ) (.seq .CH .CZ)))) :=
      .trans (seq_assoc .CZ (.seq .CZ (.seq ha .CH)) (.seq ha .CH))
        (seq_right (.seq ha .CH) r1)
    have r3 : QCEqv 2 (.seq (.seq (.seq .CH .CZ) .CH) (.seq .CZ (.seq (.seq .CH .CZ) (.seq .CH .CZ))))
        (.seq (.seq .CH .CZ) (.seq (.seq .CH .CZ) (.seq (.seq .CH .CZ) (.seq .CH .CZ)))) :=
      .trans (seq_assoc (.seq .CZ (.seq ha ha)) .CH ha)
        (seq_right ha (seq_assoc (.seq ha ha) .CZ .CH).symm)
    exact .trans s1 (.trans r2 r3)
  exact .trans qc_CZ_bot_white_CZ.symm (.trans (seq_left .CZ hbot) h4)

/-- **`(Z ⊗ id1)` commutes with `CH`** (4-line proof from `Z ⊗ id1 = (CH ∘ CZ)^4`)! -/
theorem qc_Z_id_comm_CH : QCEqv 2 (.seq (.par .Z .id1) .CH) (.seq .CH (.par .Z .id1)) := by
  set p := Circ.seq .CH .CZ
  set q := Circ.seq .CZ .CH
  have hp : HasType p 2 := .seq .CH .CZ
  have hq : HasType q 2 := .seq .CZ .CH
  have hpq : QCEqv 2 (.seq p q) (idN 2) :=
    .trans (seq_assoc .CH .CZ (.seq .CH .CZ)).symm
      (.trans (seq_left .CH (.trans (seq_assoc .CZ .CZ .CH)
        (.trans (seq_right .CH qc_CZ_invol) (id_right .CH)))) qc_CH_invol)
  have hconj_p : QCEqv 2 (conj .CH p) q :=
    .trans (seq_right .CH (seq_assoc .CH .CZ .CH)) (invol_cancel_left hq qc_CH_invol)
  have hZ4 : QCEqv 2 (.par .Z .id1) (.seq p (.seq p (.seq p p))) := qc_Z_id_eq_CH_CZ_pow4
  -- Conjugate hZ4 by CH: conj CH (Z⊗I) = q^4
  have hconjZ : QCEqv 2 (conj .CH (.par .Z .id1)) (.seq q (.seq q (.seq q q))) := by
    have s1 := conj_eq .CH hZ4
    have s2 := (conj_seq hp (.seq hp (.seq hp hp)) qc_CH_invol).symm
    have s3 := (conj_seq hp (.seq hp hp) qc_CH_invol).symm
    have s4 := (conj_seq hp hp qc_CH_invol).symm
    exact .trans s1 (.trans s2 (.seq_cong
      (.trans s3 (.seq_cong (.trans s4 (.seq_cong hconj_p hconj_p)) hconj_p)) hconj_p))
  -- Show q^4 = p^4 because (p^4) ∘ (q^4) = id AND (p^4) ∘ (p^4) = (Z⊗I)² = id!
  have hp4q4 : QCEqv 2 (.seq (.seq p (.seq p (.seq p p))) (.seq q (.seq q (.seq q q)))) (idN 2) := by
    have a1 : QCEqv 2 (.seq (.seq p (.seq p (.seq p p))) (.seq q (.seq q (.seq q q))))
        (.seq p (.seq p (.seq p (.seq (.seq p q) (.seq q (.seq q q)))))) := by
      have t1 := seq_assoc (.seq hq (.seq hq (.seq hq hq))) (.seq hp (.seq hp hp)) hp
      have t2 := seq_assoc (.seq hq (.seq hq (.seq hq hq))) (.seq hp hp) hp
      have t3 := seq_assoc (.seq hq (.seq hq (.seq hq hq))) hp hp
      have t4 := (seq_assoc (.seq hq (.seq hq hq)) hq hp).symm
      exact .trans t1 (seq_right hp (.trans t2 (seq_right hp (.trans t3 (seq_right hp t4)))))
    have a2 : QCEqv 2 (.seq p (.seq p (.seq p (.seq q (.seq q q)))))
        (.seq p (.seq p (.seq (.seq p q) (.seq q q)))) :=
      seq_right hp (seq_right hp (seq_assoc (.seq hq hq) hq hp).symm)
    have a3 : QCEqv 2 (.seq p (.seq p (.seq q q))) (.seq p (.seq (.seq p q) q)) :=
      seq_right hp (seq_assoc hq hq hp).symm
    exact .trans a1
      (.trans (seq_right hp (seq_right hp (seq_right hp (.trans (seq_left (.seq hq (.seq hq hq)) hpq) (id_left (.seq hq (.seq hq hq)))))))
        (.trans a2
          (.trans (seq_right hp (seq_right hp (.trans (seq_left (.seq hq hq) hpq) (id_left (.seq hq hq)))))
            (.trans a3
              (.trans (seq_right hp (.trans (seq_left hq hpq) (id_left hq))) hpq)))))
  have hp4_invol : QCEqv 2 (.seq (.seq p (.seq p (.seq p p))) (.seq p (.seq p (.seq p p)))) (idN 2) :=
    .trans (.seq_cong hZ4.symm hZ4.symm) qc_Z_id_invol
  have hq4_eq_p4 : QCEqv 2 (.seq q (.seq q (.seq q q))) (.seq p (.seq p (.seq p p))) :=
    cancel_left_invol hp4_invol (.trans hp4q4 hp4_invol.symm)
  exact comm_of_conj_invol qc_CH_invol (.trans hconjZ (.trans hq4_eq_p4 hZ4.symm))

/-- **`(Z_white ⊗ id1)` commutes with `CH`**! -/
theorem qc_Z_white_id_comm_CH :
    QCEqv 2 (.seq (.par Z_white .id1) .CH) (.seq .CH (.par Z_white .id1)) := by
  -- Conjugate (Z⊗I) = (CH ∘ CZ)^4 by (X⊗I): (Z_white ⊗ I) = (CH_top_white ∘ CZ_top_white)^4!
  set p := Circ.seq CH_top_white CZ_top_white
  have hp : HasType p 2 := .seq hasType_CH_top_white hasType_CZ_top_white
  have hp_comm_CH : QCEqv 2 (.seq p .CH) (.seq .CH p) :=
    .trans (seq_assoc .CH hasType_CZ_top_white hasType_CH_top_white)
      (.trans (seq_right hasType_CH_top_white qc_CZ_top_white_comm_CH)
        (.trans (seq_assoc hasType_CZ_top_white .CH hasType_CH_top_white).symm
          (.trans (seq_left hasType_CZ_top_white qc_CH_comm_CH_top_white.symm)
            (seq_assoc hasType_CZ_top_white hasType_CH_top_white .CH))))
  have hZw4 : QCEqv 2 (.par Z_white .id1) (.seq p (.seq p (.seq p p))) := by
    have h1 := conj_eq (.par hasType_X .id1) qc_Z_id_eq_CH_CZ_pow4
    have hL : QCEqv 2 (conj (.par X .id1) (.par .Z .id1)) (.par Z_white .id1) :=
      .trans (seq_right (.par hasType_X .id1) (par_seq_top .Z hasType_X))
        (par_seq_top hasType_X (.seq .Z hasType_X))
    have hconj_step : QCEqv 2 (conj (.par X .id1) (.seq .CH .CZ)) p :=
      (conj_seq .CH .CZ qc_X_id_invol).symm
    have hp0 : HasType (.seq .CH .CZ) 2 := .seq .CH .CZ
    have s2 := (conj_seq hp0 (.seq hp0 (.seq hp0 hp0)) qc_X_id_invol).symm
    have s3 := (conj_seq hp0 (.seq hp0 hp0) qc_X_id_invol).symm
    have s4 := (conj_seq hp0 hp0 qc_X_id_invol).symm
    exact .trans hL.symm (.trans h1 (.trans s2 (.seq_cong
      (.trans s3 (.seq_cong (.trans s4 (.seq_cong hconj_step hconj_step)) hconj_step)) hconj_step)))
  -- Push CH across 4 copies of p!
  have hpush : QCEqv 2 (.seq (.seq p (.seq p (.seq p p))) .CH)
      (.seq .CH (.seq p (.seq p (.seq p p)))) := by
    have a1 := seq_assoc .CH (.seq hp (.seq hp hp)) hp
    have a2 := seq_assoc .CH (.seq hp hp) hp
    have a3 := seq_assoc .CH hp hp
    have t1 : QCEqv 2 (.seq (.seq p p) .CH) (.seq .CH (.seq p p)) :=
      .trans a3 (.trans (seq_right hp hp_comm_CH)
        (.trans (seq_assoc hp .CH hp).symm (.trans (seq_left hp hp_comm_CH) (seq_assoc hp hp .CH))))
    have t2 : QCEqv 2 (.seq (.seq p (.seq p p)) .CH) (.seq .CH (.seq p (.seq p p))) :=
      .trans a2 (.trans (seq_right hp t1)
        (.trans (seq_assoc (.seq hp hp) .CH hp).symm (.trans (seq_left (.seq hp hp) hp_comm_CH)
          (seq_assoc (.seq hp hp) hp .CH))))
    exact .trans a1 (.trans (seq_right hp t2)
      (.trans (seq_assoc (.seq hp (.seq hp hp)) .CH hp).symm
        (.trans (seq_left (.seq hp (.seq hp hp)) hp_comm_CH)
          (seq_assoc (.seq hp (.seq hp hp)) hp .CH))))
  exact .trans (seq_left .CH hZw4) (.trans hpush (seq_right .CH hZw4.symm))

/-- Conjugate of `qc_Z_white_id_comm_CH` by `X ⊗ id1`: `(Z ⊗ id1)` commutes with `CH_top_white`! -/
theorem qc_Z_id_comm_CH_top_white :
    QCEqv 2 (.seq (.par .Z .id1) CH_top_white) (.seq CH_top_white (.par .Z .id1)) := by
  have h1 := conj_comm qc_X_id_invol qc_Z_white_id_comm_CH
  have hXZ : QCEqv 2 (conj (.par X .id1) (.par Z_white .id1)) (.par .Z .id1) := by
    have hL : QCEqv 2 (conj (.par X .id1) (.par .Z .id1)) (.par Z_white .id1) :=
      .trans (seq_right (.par hasType_X .id1) (par_seq_top .Z hasType_X))
        (par_seq_top hasType_X (.seq .Z hasType_X))
    exact conj_symm_invol qc_X_id_invol hL
  exact .trans (.seq_cong (.refl hasType_CH_top_white) hXZ.symm)
    (.trans h1 (.seq_cong hXZ (.refl hasType_CH_top_white)))

/-- **`(negI1 ⊗ id1)` commutes with `CH_top_white`** (since `negI1 = Z_white ∘ Z` and both commute with `CH_top_white`)! -/
theorem qc_negI_id_comm_CH_top_white :
    QCEqv 2 (.seq (.par negI1 .id1) CH_top_white) (.seq CH_top_white (.par negI1 .id1)) := by
  have hZw : QCEqv 2 (.seq (.par Z_white .id1) CH_top_white) (.seq CH_top_white (.par Z_white .id1)) := by
    have h1 := conj_comm qc_X_id_invol qc_Z_id_comm_CH
    have hL : QCEqv 2 (conj (.par X .id1) (.par .Z .id1)) (.par Z_white .id1) :=
      .trans (seq_right (.par hasType_X .id1) (par_seq_top .Z hasType_X))
        (par_seq_top hasType_X (.seq .Z hasType_X))
    exact .trans (.seq_cong (.refl hasType_CH_top_white) hL.symm)
      (.trans h1 (.seq_cong hL (.refl hasType_CH_top_white)))
  have hsplit : QCEqv 2 (.par negI1 .id1) (.seq (.par Z_white .id1) (.par .Z .id1)) :=
    .trans (par_top_of_qc1 qc1_negI_eq_Z_white_Z) (par_seq_top hasType_Z_white .Z).symm
  exact .trans (seq_left hasType_CH_top_white hsplit)
    (.trans (seq_assoc hasType_CH_top_white (.par .Z .id1) (.par hasType_Z_white .id1))
      (.trans (seq_right (.par hasType_Z_white .id1) qc_Z_id_comm_CH_top_white)
        (.trans (seq_assoc (.par .Z .id1) hasType_CH_top_white (.par hasType_Z_white .id1)).symm
          (.trans (seq_left (.par .Z .id1) hZw)
            (.trans (seq_assoc (.par .Z .id1) (.par hasType_Z_white .id1) hasType_CH_top_white)
              (seq_right hasType_CH_top_white hsplit.symm))))))

/-- **`CZ_both_white` commutes with `CH`**! -/
theorem qc_CZ_both_white_comm_CH :
    QCEqv 2 (.seq CZ_both_white .CH) (.seq .CH CZ_both_white) := by
  -- CZ_both_white = (Z_white ⊗ I) ∘ CZ_top_white (from CZ_both_white ∘ CZ_top_white = Z_white ⊗ I!)
  have hcbw : QCEqv 2 CZ_both_white (.seq (.par Z_white .id1) CZ_top_white) :=
    (mul_invol_right_iff hasType_CZ_both_white (.par hasType_Z_white .id1) qc_CZ_top_white_invol).mp
      qc_CZ_both_white_CZ_top_white
  exact .trans (seq_left .CH hcbw)
    (.trans (seq_assoc .CH hasType_CZ_top_white (.par hasType_Z_white .id1))
      (.trans (seq_right (.par hasType_Z_white .id1) qc_CZ_top_white_comm_CH)
        (.trans (seq_assoc hasType_CZ_top_white .CH (.par hasType_Z_white .id1)).symm
          (.trans (seq_left hasType_CZ_top_white qc_Z_white_id_comm_CH)
            (.trans (seq_assoc hasType_CZ_top_white (.par hasType_Z_white .id1) .CH)
              (seq_right .CH hcbw.symm))))))

/-- **`CZ_top_white` commutes with `CH_up_bot_white`** (Figure 7 Axiom `(b4*)` on `Fin 4`)! -/
theorem qc_CZ_top_white_comm_CH_up_bot_white :
    QCEqv 2 (.seq CZ_top_white CH_up_bot_white) (.seq CH_up_bot_white CZ_top_white) := by
  -- First conjugate CZ_both_white ∘ CH = CH ∘ CZ_both_white by (X⊗I):
  -- CZ_bot_white ∘ CH_top_white = CH_top_white ∘ CZ_bot_white
  have h1 : QCEqv 2 (.seq CZ_bot_white CH_top_white) (.seq CH_top_white CZ_bot_white) := by
    have c := conj_comm qc_X_id_invol qc_CZ_both_white_comm_CH
    exact .trans (.seq_cong (.refl hasType_CH_top_white) qc_X_id_CZ_both_white.symm)
      (.trans c (.seq_cong qc_X_id_CZ_both_white (.refl hasType_CH_top_white)))
  -- Then conjugate by swap!
  have h2 := conj_comm qc_swap_invol h1
  exact .trans (.seq_cong qc_swap_CH_top_white_swap.symm qc_swap_CZ_bot_white_swap.symm)
    (.trans h2 (.seq_cong qc_swap_CZ_bot_white_swap qc_swap_CH_top_white_swap))

/-- **`CNOT ∘ CH ∘ CNOT = (id1 ⊗ X) ∘ CH ∘ (id1 ⊗ X)`** (Figure 7 Axiom `(e2*)` on `(2, 3)`)! -/
theorem qc_CNOT_conj_CH : QCEqv 2 (conj CNOT .CH) (conj (.par .id1 X) .CH) := by
  -- (I⊗X) = CNOT_top_white ∘ CNOT = CNOT ∘ CNOT_top_white (since both are involutions and I⊗X is an involution!)
  have hcomm_cnot : QCEqv 2 (.seq CNOT_top_white CNOT) (.seq CNOT CNOT_top_white) :=
    comm_of_invol_prod qc_CNOT_top_white_invol qc_CNOT_invol
      (.trans (.seq_cong qc_CNOT_top_white_CNOT qc_CNOT_top_white_CNOT) qc_id_X_invol)
  have hIX1 : QCEqv 2 (.par .id1 X) (.seq CNOT CNOT_top_white) :=
    .trans qc_CNOT_top_white_CNOT.symm hcomm_cnot
  have hIX2 : QCEqv 2 (.par .id1 X) (.seq CNOT_top_white CNOT) :=
    qc_CNOT_top_white_CNOT.symm
  have h1 : QCEqv 2 (conj (.par .id1 X) .CH) (conj CNOT (conj CNOT_top_white .CH)) := by
    have s1 : QCEqv 2 (conj (.par .id1 X) .CH)
        (.seq (.seq CNOT CNOT_top_white) (.seq .CH (.seq CNOT_top_white CNOT))) :=
      .seq_cong (seq_right .CH hIX2) hIX1
    have a1 := seq_assoc (.seq .CH (.seq hasType_CNOT_top_white hasType_CNOT)) hasType_CNOT_top_white hasType_CNOT
    have a2 := (seq_assoc hasType_CNOT hasType_CNOT_top_white .CH).symm
    have a3 := (seq_assoc hasType_CNOT (.seq .CH hasType_CNOT_top_white) hasType_CNOT_top_white).symm
    exact .trans s1 (.trans a1 (seq_right hasType_CNOT (.trans (seq_right hasType_CNOT_top_white a2) a3)))
  have hmid : QCEqv 2 (conj CNOT_top_white .CH) .CH :=
    conj_of_comm_invol qc_CNOT_top_white_invol qc_CNOT_top_white_comm_CH.symm
  exact .trans (conj_eq hasType_CNOT hmid).symm h1.symm

/-- **`CNOT ∘ CH_up_bot_white ∘ CNOT = CNOT_up ∘ CH_top_white ∘ CNOT_up`**! -/
theorem qc_CNOT_conj_CH_up_bot_white :
    QCEqv 2 (conj CNOT CH_up_bot_white) (conj CNOT_up CH_top_white) := by
  -- CH_up_bot_white = swap ∘ CH_top_white ∘ swap
  -- CNOT ∘ swap = CNOT_up ∘ CNOT (from CNOT ∘ CNOT_up ∘ CNOT = swap!)
  have hcs : QCEqv 2 (.seq CNOT .swap) (.seq CNOT_up CNOT) :=
    (mul_invol_left_iff (.seq hasType_CNOT_up hasType_CNOT) .swap qc_CNOT_invol).mp
      qc_CNOT_CNOT_up_CNOT |>.symm
  have hsc : QCEqv 2 (.seq .swap CNOT) (.seq CNOT CNOT_up) :=
    (mul_invol_right_iff (.seq hasType_CNOT hasType_CNOT_up) .swap qc_CNOT_invol).mp
      (.trans (seq_assoc hasType_CNOT hasType_CNOT_up hasType_CNOT) qc_CNOT_CNOT_up_CNOT) |>.symm
  have h1 : QCEqv 2 (conj CNOT CH_up_bot_white)
      (.seq (.seq CNOT .swap) (.seq CH_top_white (.seq .swap CNOT))) := by
    have s1 := conj_eq hasType_CNOT qc_swap_CH_top_white_swap.symm
    have a1 := (seq_assoc (.seq hasType_CH_top_white (.seq .swap hasType_CNOT)) .swap hasType_CNOT).symm
    have a2 := seq_assoc hasType_CNOT .swap hasType_CH_top_white
    have a3 := seq_assoc hasType_CNOT (.seq hasType_CH_top_white .swap) .swap
    exact .trans s1 (.trans (seq_right hasType_CNOT (.trans a3 (seq_right .swap a2))) a1)
  have h2 : QCEqv 2 (.seq (.seq CNOT_up CNOT) (.seq CH_top_white (.seq CNOT CNOT_up)))
      (conj CNOT_up (conj CNOT CH_top_white)) := by
    have a1 := seq_assoc (.seq hasType_CH_top_white (.seq hasType_CNOT hasType_CNOT_up)) hasType_CNOT hasType_CNOT_up
    have a2 := (seq_assoc hasType_CNOT_up hasType_CNOT hasType_CH_top_white).symm
    have a3 := (seq_assoc hasType_CNOT_up (.seq hasType_CH_top_white hasType_CNOT) hasType_CNOT).symm
    exact .trans a1 (seq_right hasType_CNOT_up (.trans (seq_right hasType_CNOT a2) a3))
  have hmid : QCEqv 2 (conj CNOT CH_top_white) CH_top_white :=
    conj_of_comm_invol qc_CNOT_invol qc_CNOT_comm_CH_top_white.symm
  exact .trans h1 (.trans (.seq_cong (seq_right hasType_CH_top_white hsc) hcs)
    (.trans h2 (conj_eq hasType_CNOT_up hmid)))

/-- **`CZ ∘ CH = CH ∘ CNOT`** (Figure 7 Axiom `(d2)` on `(2, 3)`)! -/
theorem qc_CZ_CH_eq_CH_CNOT : QCEqv 2 (.seq .CZ .CH) (.seq .CH CNOT) :=
  .trans (invol_cancel_left (.seq .CZ .CH) qc_CH_invol).symm
    (seq_right .CH qc_CNOT_eq_CH_CZ_CH.symm)

/-- **Figure 7 Axiom `(d3*)` on 2 qubits (derived from Figure 4 Equation `(11)`!)**:
`CH_top_white ∘ (H⊗I) ∘ CH_top_white ∘ (Z_white⊗I) ∘ (H⊗I)`
`= (H⊗I) ∘ CH_top_white ∘ (Z_white⊗I) ∘ (H⊗I) ∘ CH_top_white`! -/
theorem qc_d3_star_2q :
    QCEqv 2
      (.seq CH_top_white (.seq (.par .H .id1) (.seq CH_top_white (.seq (.par Z_white .id1) (.par .H .id1)))))
      (.seq (.par .H .id1) (.seq CH_top_white (.seq (.par Z_white .id1) (.seq (.par .H .id1) CH_top_white)))) := by
  -- Conjugate Figure 4 Eq (11) by U := (Z ∘ X) ⊗ I, with inverse V := (X ∘ Z) ⊗ I!
  set U := Circ.par (.seq .Z X) .id1
  set V := Circ.par (.seq X .Z) .id1
  have hU : HasType U 2 := .par (.seq .Z hasType_X) .id1
  have hV : HasType V 2 := .par (.seq hasType_X .Z) .id1
  have hVU : QCEqv 2 (.seq V U) (idN 2) :=
    .trans (par_seq_top (.seq hasType_X .Z) (.seq .Z hasType_X)) (.trans (par_top_of_qc1 qc1_XZ_ZX) par_id2)
  have hUV_H : QCEqv 2 (.seq U (.seq (.par .H .id1) V)) (.seq (.par negI1 .id1) (.par .H .id1)) :=
    .trans (seq_right hU (par_seq_top .H (.seq hasType_X .Z)))
      (.trans (par_seq_top (.seq .Z hasType_X) (.seq .H (.seq hasType_X .Z)))
        (.trans (par_top_of_qc1 qc1_ZX_conj_H) (par_seq_top hasType_negI1 .H).symm))
  have hUV_Z : QCEqv 2 (.seq U (.seq (.par .Z .id1) V)) (.par Z_white .id1) :=
    .trans (seq_right hU (par_seq_top .Z (.seq hasType_X .Z)))
      (.trans (par_seq_top (.seq .Z hasType_X) (.seq .Z (.seq hasType_X .Z)))
        (par_top_of_qc1 qc1_ZX_conj_Z))
  have hUV_CH : QCEqv 2 (.seq U (.seq .CH V)) CH_top_white := by
    have hUsplit : QCEqv 2 U (.seq (.par .Z .id1) (.par X .id1)) :=
      (par_seq_top .Z hasType_X).symm
    have hVsplit : QCEqv 2 V (.seq (.par X .id1) (.par .Z .id1)) :=
      (par_seq_top hasType_X .Z).symm
    have a1 : QCEqv 2 (.seq U (.seq .CH V))
        (.seq (.seq (.par .Z .id1) (.par X .id1)) (.seq .CH (.seq (.par X .id1) (.par .Z .id1)))) :=
      .seq_cong (seq_right .CH hVsplit) hUsplit
    have a2 : QCEqv 2 (.seq (.seq (.par .Z .id1) (.par X .id1)) (.seq .CH (.seq (.par X .id1) (.par .Z .id1))))
        (conj (.par .Z .id1) CH_top_white) := by
      have p1 := seq_assoc (.seq .CH (.seq (.par hasType_X .id1) (.par .Z .id1))) (.par hasType_X .id1) (.par .Z .id1)
      have p2 := (seq_assoc (.par .Z .id1) (.par hasType_X .id1) .CH).symm
      have p3 := (seq_assoc (.par .Z .id1) (.seq .CH (.par hasType_X .id1)) (.par hasType_X .id1)).symm
      exact .trans p1 (seq_right (.par .Z .id1) (.trans (seq_right (.par hasType_X .id1) p2) p3))
    exact .trans a1 (.trans a2 (conj_of_comm_invol qc_Z_id_invol qc_Z_id_comm_CH_top_white.symm))
  -- Apply U (...) V to Figure 4 Eq (11)
  have h11 : QCEqv 2
      (.seq (.par .H .id1) (.seq .CH (.seq (.par .Z .id1) (.seq (.par .H .id1) .CH))))
      (.seq .CH (.seq (.par .H .id1) (.seq .CH (.seq (.par .Z .id1) (.par .H .id1))))) := by
    simpa [chain] using QCEqv.eq11
  have h11_conj : QCEqv 2
      (.seq U (.seq (.seq (.par .H .id1) (.seq .CH (.seq (.par .Z .id1) (.seq (.par .H .id1) .CH)))) V))
      (.seq U (.seq (.seq .CH (.seq (.par .H .id1) (.seq .CH (.seq (.par .Z .id1) (.par .H .id1))))) V)) :=
    seq_right hU (seq_left hV h11)
  -- Helper: distribute U (...) V across a 5-fold right-associated sequence
  have hdist5 : ∀ {a1 a2 a3 a4 a5 : Circ}
      (ha1 : HasType a1 2) (ha2 : HasType a2 2) (ha3 : HasType a3 2) (ha4 : HasType a4 2) (ha5 : HasType a5 2),
      QCEqv 2 (.seq U (.seq (.seq a1 (.seq a2 (.seq a3 (.seq a4 a5)))) V))
        (.seq (.seq U (.seq a1 V))
          (.seq (.seq U (.seq a2 V))
            (.seq (.seq U (.seq a3 V))
              (.seq (.seq U (.seq a4 V))
                (.seq U (.seq a5 V)))))) := by
    intro a1 a2 a3 a4 a5 ha1 ha2 ha3 ha4 ha5
    have s1 := (conj_inv_seq ha1 (.seq ha2 (.seq ha3 (.seq ha4 ha5))) hVU).symm
    have s2 := (conj_inv_seq ha2 (.seq ha3 (.seq ha4 ha5)) hVU).symm
    have s3 := (conj_inv_seq ha3 (.seq ha4 ha5) hVU).symm
    have s4 := (conj_inv_seq ha4 ha5 hVU).symm
    exact .trans s1 (seq_right (.seq hU (.seq ha1 hV))
      (.trans s2 (seq_right (.seq hU (.seq ha2 hV))
        (.trans s3 (seq_right (.seq hU (.seq ha3 hV)) s4)))))
  -- Pull two copies of (negI1 ⊗ id1) together and cancel them!
  have hN_comm_H : QCEqv 2 (.seq (.par negI1 .id1) (.par .H .id1)) (.seq (.par .H .id1) (.par negI1 .id1)) :=
    .trans (par_seq_top hasType_negI1 .H)
      (.trans (par_top_of_qc1 qc1_negI_comm_H) (par_seq_top .H hasType_negI1).symm)
  have hN_comm_Zw : QCEqv 2 (.seq (.par negI1 .id1) (.par Z_white .id1)) (.seq (.par Z_white .id1) (.par negI1 .id1)) :=
    .trans (par_seq_top hasType_negI1 hasType_Z_white)
      (.trans (par_top_of_qc1 qc1_negI_comm_Z_white) (par_seq_top hasType_Z_white hasType_negI1).symm)
  set N := Circ.par negI1 .id1
  set H1 := Circ.par .H .id1
  set Zw := Circ.par Z_white .id1
  set C := CH_top_white
  have hN : HasType N 2 := .par hasType_negI1 .id1
  have hH1 : HasType H1 2 := .par .H .id1
  have hZw : HasType Zw 2 := .par hasType_Z_white .id1
  have hC : HasType C 2 := hasType_CH_top_white
  -- Clean helper: cancel (N ∘ A) ∘ (B ∘ (N ∘ D)) = A ∘ (B ∘ D) when N commutes with A and B!
  have hcancel_N : ∀ {A B D : Circ} (hA : HasType A 2) (hB : HasType B 2) (hD : HasType D 2),
      QCEqv 2 (.seq N A) (.seq A N) → QCEqv 2 (.seq N B) (.seq B N) →
      QCEqv 2 (.seq (.seq N A) (.seq B (.seq N D))) (.seq A (.seq B D)) := by
    intro A B D hA hB hD hNA hNB
    have t1 : QCEqv 2 (.seq (.seq N A) (.seq B (.seq N D)))
        (.seq A (.seq N (.seq B (.seq N D)))) :=
      .trans (seq_left (.seq hB (.seq hN hD)) hNA) (seq_assoc (.seq hB (.seq hN hD)) hN hA)
    have t2 : QCEqv 2 (.seq N (.seq B (.seq N D))) (.seq B (.seq N (.seq N D))) :=
      .trans (seq_assoc (.seq hN hD) hB hN).symm
        (.trans (seq_left (.seq hN hD) hNB) (seq_assoc (.seq hN hD) hN hB))
    have t3 : QCEqv 2 (.seq N (.seq N D)) D := invol_cancel_left hD qc_negI_id_invol
    exact .trans t1 (seq_right hA (.trans t2 (seq_right hB t3)))
  -- Simplify conjugated LHS of eq11:
  -- (N ∘ H1) ∘ (C ∘ (Zw ∘ ((N ∘ H1) ∘ C))) = H1 ∘ (C ∘ (Zw ∘ (H1 ∘ C)))
  have hSimpL : QCEqv 2
      (.seq U (.seq (.seq H1 (.seq .CH (.seq (.par .Z .id1) (.seq H1 .CH)))) V))
      (.seq H1 (.seq C (.seq Zw (.seq H1 C)))) := by
    have d := hdist5 hH1 .CH (.par .Z .id1) hH1 .CH
    have sub : QCEqv 2
        (.seq (.seq U (.seq H1 V)) (.seq (.seq U (.seq .CH V)) (.seq (.seq U (.seq (.par .Z .id1) V))
          (.seq (.seq U (.seq H1 V)) (.seq U (.seq .CH V))))))
        (.seq (.seq N H1) (.seq C (.seq Zw (.seq (.seq N H1) C)))) :=
      .seq_cong (.seq_cong (.seq_cong (.seq_cong hUV_CH hUV_H) hUV_Z) hUV_CH) hUV_H
    have stepA : QCEqv 2 (.seq (.seq N H1) C) (.seq N (.seq H1 C)) := seq_assoc hC hH1 hN
    have stepB : QCEqv 2 (.seq C (.seq Zw (.seq N (.seq H1 C))))
        (.seq (.seq C Zw) (.seq N (.seq H1 C))) :=
      (seq_assoc (.seq hN (.seq hH1 hC)) hZw hC).symm
    have hNCZw : QCEqv 2 (.seq N (.seq C Zw)) (.seq (.seq C Zw) N) :=
      .trans (seq_assoc hZw hC hN).symm
        (.trans (seq_left hZw qc_negI_id_comm_CH_top_white)
          (.trans (seq_assoc hZw hN hC)
            (.trans (seq_right hC hN_comm_Zw) (seq_assoc hN hZw hC).symm)))
    have stepC := hcancel_N hH1 (.seq hC hZw) (.seq hH1 hC) hN_comm_H hNCZw
    exact .trans d (.trans sub
      (.trans (seq_right (.seq hN hH1) (seq_right hC (seq_right hZw stepA)))
        (.trans (seq_right (.seq hN hH1) stepB)
          (.trans stepC (seq_right hH1 (seq_assoc (.seq hH1 hC) hZw hC))))))
  -- Simplify conjugated RHS of eq11:
  -- C ∘ ((N ∘ H1) ∘ (C ∘ (Zw ∘ (N ∘ H1)))) = C ∘ (H1 ∘ (C ∘ (Zw ∘ H1)))
  have hSimpR : QCEqv 2
      (.seq U (.seq (.seq .CH (.seq H1 (.seq .CH (.seq (.par .Z .id1) H1)))) V))
      (.seq C (.seq H1 (.seq C (.seq Zw H1)))) := by
    have d := hdist5 .CH hH1 .CH (.par .Z .id1) hH1
    have sub : QCEqv 2
        (.seq (.seq U (.seq .CH V)) (.seq (.seq U (.seq H1 V)) (.seq (.seq U (.seq .CH V))
          (.seq (.seq U (.seq (.par .Z .id1) V)) (.seq U (.seq H1 V))))))
        (.seq C (.seq (.seq N H1) (.seq C (.seq Zw (.seq N H1))))) :=
      .seq_cong (.seq_cong (.seq_cong (.seq_cong hUV_H hUV_Z) hUV_CH) hUV_H) hUV_CH
    have hNCZw : QCEqv 2 (.seq N (.seq C Zw)) (.seq (.seq C Zw) N) :=
      .trans (seq_assoc hZw hC hN).symm
        (.trans (seq_left hZw qc_negI_id_comm_CH_top_white)
          (.trans (seq_assoc hZw hN hC)
            (.trans (seq_right hC hN_comm_Zw) (seq_assoc hN hZw hC).symm)))
    have stepB : QCEqv 2 (.seq C (.seq Zw (.seq N H1))) (.seq (.seq C Zw) (.seq N H1)) :=
      (seq_assoc (.seq hN hH1) hZw hC).symm
    have stepC := hcancel_N hH1 (.seq hC hZw) hH1 hN_comm_H hNCZw
    exact .trans d (.trans sub
      (seq_right hC (.trans (seq_right (.seq hN hH1) stepB)
        (.trans stepC (seq_right hH1 (seq_assoc hH1 hZw hC))))))
  exact .trans hSimpR.symm (.trans h11_conj.symm hSimpL)

end AppendixB

end Circ

end RealCliffordCH

end
