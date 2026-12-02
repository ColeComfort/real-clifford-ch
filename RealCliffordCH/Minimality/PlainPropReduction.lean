module

public import RealCliffordCH.Circuits.AppendixD
public import Mathlib.Tactic

@[expose] public section

/-!
# Plain-PROP Redundancies, Axiom Simplifications, and `CZ-anc` Equivalence

This module formalizes three exact equational equivalences over the plain PROP equational
theory `QCEqv` of Real-Clifford+CH quantum circuits (Clément 2026, Figure 4), with
**zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms**:

1. **Plain-PROP Redundancies (`QCEqvP13`)**:
   In the plain PROP (with zero meta-rules), 5 of the 18 finite axioms of Figure 4 are
   strictly redundant:
   - `(9)` ← `PROP + (1) + (8)` (`p13_derives_eq9`)
   - `(4)` ← `PROP + (1) + (2) + (6) + (8)` (`p13_derives_eq4`)
   - `(13)` ← `PROP + (4) + (5) + (15)` (`p13_derives_eq13`)
   - `(12)` ← `PROP + (4) + (5) + (9) + (15)` (`p13_derives_eq12`)
   - `(16)` ← `PROP + (1) + (2) + (4) + (6) + (9) + (10) + (12) + (14)` (`p13_derives_eq16`)
   yielding **`qcEqvP13_iff_qcEqv : QCEqvP13 n c1 c2 ↔ QCEqv n c1 c2`**.

2. **Simplified 13-Axiom Presentation (`QCEqvP13Prime`)**:
   Replacing `(11)` by `(11') : ((H ⊗ id1) ∘ CH)^4 = id1 ⊗ H` and replacing the 22-gate
   `PP`-macro axiom `(18)` by the 5-gate axiom
   `(18') : (CNOT ⊗ id1) ∘ (id1 ⊗ CH) ∘ (CNOT ⊗ id1) = CH_02 ∘ (id1 ⊗ CH)`
   yields **`qcEqvP13Prime_iff_qcEqv : QCEqvP13Prime n c1 c2 ↔ QCEqv n c1 c2`**.

3. **Unconditional `CZ-anc` Schema Equivalence (`QCEqvCZanc`)**:
   Over `(1)–(18)` alone, replacing the schema `(19)` (`k ≥ 4`) by the ancilla-`CZ`
   commutation schema `cz_anc (m ≥ 3) : (mcZ_anc m ⊗ id1) ∘ (idN m ⊗ CZ) = (idN m ⊗ CZ) ∘ (mcZ_anc m ⊗ id1)`
   yields **`qcEqvCZanc_iff_qcEqv : QCEqvCZanc n c1 c2 ↔ QCEqv n c1 c2`**.
-/

namespace RealCliffordCH.Circ.Minimality

open RealCliffordCH.Circ
open RealCliffordCH.Circ.AppendixB
open RealCliffordCH.Circ.AppendixD

/-! ### Part 1: Generic PROP Equational Calculus (`PROPTheory`) -/

/-- A congruence relation on `n`-qubit circuits extending `PROPEqv`. -/
class PROPTheory (R : ℕ → Circ → Circ → Prop) : Prop where
  prop : ∀ {n c1 c2}, PROPEqv n c1 c2 → R n c1 c2
  symm : ∀ {n c1 c2}, R n c1 c2 → R n c2 c1
  trans : ∀ {n c1 c2 c3}, R n c1 c2 → R n c2 c3 → R n c1 c3
  seq_cong : ∀ {n c1 c1' c2 c2'}, R n c1 c1' → R n c2 c2' → R n (.seq c2 c1) (.seq c2' c1')
  par_cong : ∀ {n1 n2 c1 c1' c2 c2'},
    R n1 c1 c1' → R n2 c2 c2' → R (n1 + n2) (.par c1 c2) (.par c1' c2')
  hasType_both : ∀ {n c1 c2}, R n c1 c2 → HasType c1 n ∧ HasType c2 n

instance : PROPTheory QCEqv where
  prop := QCEqv.prop
  symm := QCEqv.symm
  trans := QCEqv.trans
  seq_cong := QCEqv.seq_cong
  par_cong := QCEqv.par_cong
  hasType_both := QCEqv.hasType_both

section GenericPROP

variable {R : ℕ → Circ → Circ → Prop} [PROPTheory R]

private lemma r_prop {n c1 c2} (h : PROPEqv n c1 c2) : R n c1 c2 := PROPTheory.prop h
private lemma r_symm {n c1 c2} (h : R n c1 c2) : R n c2 c1 := PROPTheory.symm h
private lemma r_trans {n c1 c2 c3} (h1 : R n c1 c2) (h2 : R n c2 c3) : R n c1 c3 :=
  PROPTheory.trans h1 h2
private lemma r_seq_cong {n c1 c1' c2 c2'} (h1 : R n c1 c1') (h2 : R n c2 c2') :
    R n (.seq c2 c1) (.seq c2' c1') := PROPTheory.seq_cong h1 h2
private lemma r_par_cong {n1 n2 c1 c1' c2 c2'} (h1 : R n1 c1 c1') (h2 : R n2 c2 c2') :
    R (n1 + n2) (.par c1 c2) (.par c1' c2') := PROPTheory.par_cong h1 h2
private lemma r_hasType {n c1 c2} (h : R n c1 c2) : HasType c1 n ∧ HasType c2 n :=
  PROPTheory.hasType_both h

private lemma r_refl {n : ℕ} {c : Circ} (hc : HasType c n) : R n c c :=
  r_prop (.refl hc)

omit [PROPTheory R] in
private lemma r_cast {n1 n2 : ℕ} (h : n1 = n2) {c1 c2 : Circ} (heqv : R n1 c1 c2) :
    R n2 c1 c2 := h ▸ heqv

omit [PROPTheory R] in
private lemma r_cast_idN {n1 n2 : ℕ} (h : n1 = n2) {c1 : Circ} (heqv : R n1 c1 (idN n1)) :
    R n2 c1 (idN n2) := h ▸ heqv

private lemma r_seq_left {n : ℕ} {a b1 b2 : Circ} (ha : HasType a n) (hb : R n b1 b2) :
    R n (.seq b1 a) (.seq b2 a) :=
  r_seq_cong (r_refl ha) hb

private lemma r_seq_right {n : ℕ} {a1 a2 b : Circ} (hb : HasType b n) (ha : R n a1 a2) :
    R n (.seq b a1) (.seq b a2) :=
  r_seq_cong ha (r_refl hb)

private lemma r_seq_assoc {n : ℕ} {c1 c2 c3 : Circ}
    (h1 : HasType c1 n) (h2 : HasType c2 n) (h3 : HasType c3 n) :
    R n (.seq (.seq c3 c2) c1) (.seq c3 (.seq c2 c1)) :=
  r_prop (.seq_assoc h1 h2 h3)

private lemma r_id_left {n : ℕ} {c : Circ} (hc : HasType c n) : R n (.seq (idN n) c) c :=
  r_prop (.id_left hc)

private lemma r_id_right {n : ℕ} {c : Circ} (hc : HasType c n) : R n (.seq c (idN n)) c :=
  r_prop (.id_right hc)

private lemma r_conj_eq {n : ℕ} {x a b : Circ} (hx : HasType x n) (hab : R n a b) :
    R n (conj x a) (conj x b) :=
  r_seq_right hx (r_seq_left hx hab)

private lemma r_conj_congr {n : ℕ} {x y a b : Circ} (hxy : R n x y) (hab : R n a b) :
    R n (conj x a) (conj y b) :=
  r_seq_cong (r_seq_cong hxy hab) hxy

private lemma r_invol_cancel_left {n : ℕ} {x a : Circ} (ha : HasType a n)
    (hx : R n (.seq x x) (idN n)) :
    R n (.seq x (.seq x a)) a := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  exact r_trans (r_symm (r_seq_assoc ha hx1 hx1)) (r_trans (r_seq_left ha hx) (r_id_left ha))

private lemma r_invol_cancel_right {n : ℕ} {x a : Circ} (ha : HasType a n)
    (hx : R n (.seq x x) (idN n)) :
    R n (.seq (.seq a x) x) a := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  exact r_trans (r_seq_assoc hx1 hx1 ha) (r_trans (r_seq_right ha hx) (r_id_right ha))

private lemma r_cancel_left_invol {n : ℕ} {x a b : Circ}
    (hx : R n (.seq x x) (idN n)) (h : R n (.seq x a) (.seq x b)) :
    R n a b := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  have ha := hasType_seq_left (r_hasType h).1
  have hb := hasType_seq_left (r_hasType h).2
  exact r_trans (r_symm (r_invol_cancel_left ha hx))
    (r_trans (r_seq_right hx1 h) (r_invol_cancel_left hb hx))

private lemma r_cancel_right_invol {n : ℕ} {x a b : Circ}
    (hx : R n (.seq x x) (idN n)) (h : R n (.seq a x) (.seq b x)) :
    R n a b := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  have ha := hasType_seq_right (r_hasType h).1
  have hb := hasType_seq_right (r_hasType h).2
  exact r_trans (r_symm (r_invol_cancel_right ha hx))
    (r_trans (r_seq_left hx1 h) (r_invol_cancel_right hb hx))

private lemma r_cancel_left_inv {n : ℕ} {u v a b : Circ}
    (hvu : R n (.seq v u) (idN n)) (h : R n (.seq u a) (.seq u b)) :
    R n a b := by
  have hu := hasType_seq_left (r_hasType hvu).1
  have hv := hasType_seq_right (r_hasType hvu).1
  have ha := hasType_seq_left (r_hasType h).1
  have hb := hasType_seq_left (r_hasType h).2
  have h1 : R n (.seq v (.seq u a)) a :=
    r_trans (r_symm (r_seq_assoc ha hu hv)) (r_trans (r_seq_left ha hvu) (r_id_left ha))
  have h2 : R n (.seq v (.seq u b)) b :=
    r_trans (r_symm (r_seq_assoc hb hu hv)) (r_trans (r_seq_left hb hvu) (r_id_left hb))
  exact r_trans (r_symm h1) (r_trans (r_seq_right hv h) h2)

private lemma r_cancel_right_inv {n : ℕ} {u v a b : Circ}
    (huv : R n (.seq u v) (idN n)) (h : R n (.seq a u) (.seq b u)) :
    R n a b := by
  have hv := hasType_seq_left (r_hasType huv).1
  have hu := hasType_seq_right (r_hasType huv).1
  have ha := hasType_seq_right (r_hasType h).1
  have hb := hasType_seq_right (r_hasType h).2
  have h1 : R n (.seq (.seq a u) v) a :=
    r_trans (r_seq_assoc hv hu ha) (r_trans (r_seq_right ha huv) (r_id_right ha))
  have h2 : R n (.seq (.seq b u) v) b :=
    r_trans (r_seq_assoc hv hu hb) (r_trans (r_seq_right hb huv) (r_id_right hb))
  exact r_trans (r_symm h1) (r_trans (r_seq_left hv h) h2)

private lemma r_conj_seq {n : ℕ} {x a b : Circ}
    (ha : HasType a n) (hb : HasType b n) (hx : R n (.seq x x) (idN n)) :
    R n (.seq (conj x a) (conj x b)) (conj x (.seq a b)) := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  have h1 := r_seq_assoc (R := R) (.seq hx1 (.seq hb hx1)) (.seq ha hx1) hx1
  have h2 := r_seq_assoc (R := R) (.seq hx1 (.seq hb hx1)) hx1 ha
  have h3 := r_invol_cancel_left (.seq hb hx1) hx
  have h4 := r_symm (r_seq_assoc (R := R) hx1 hb ha)
  exact r_trans h1 (r_seq_right hx1 (r_trans h2 (r_trans (r_seq_right ha h3) h4)))

private lemma r_conj_invol {n : ℕ} {x a : Circ}
    (hx : R n (.seq x x) (idN n)) (ha : R n (.seq a a) (idN n)) :
    R n (.seq (conj x a) (conj x a)) (idN n) := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  have ha1 := hasType_seq_left (r_hasType ha).1
  exact r_trans (r_conj_seq ha1 ha1 hx)
    (r_trans (r_conj_eq hx1 ha) (r_trans (r_seq_right hx1 (r_id_left hx1)) hx))

private lemma r_conj_conj_self {n : ℕ} {x a : Circ} (ha : HasType a n)
    (hx : R n (.seq x x) (idN n)) :
    R n (conj x (conj x a)) a := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  have h1 := r_seq_right hx1 (r_seq_assoc (R := R) hx1 (.seq ha hx1) hx1)
  have h2 := r_invol_cancel_right ha hx
  exact r_trans h1 (r_trans (r_seq_right hx1 (r_seq_right hx1 h2)) (r_invol_cancel_left ha hx))

private lemma r_conj_comm {n : ℕ} {x a b : Circ}
    (hx : R n (.seq x x) (idN n)) (hab : R n (.seq a b) (.seq b a)) :
    R n (.seq (conj x a) (conj x b)) (.seq (conj x b) (conj x a)) := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  have ha1 := hasType_seq_right (r_hasType hab).1
  have hb1 := hasType_seq_left (r_hasType hab).1
  exact r_trans (r_conj_seq ha1 hb1 hx) (r_trans (r_conj_eq hx1 hab) (r_symm (r_conj_seq hb1 ha1 hx)))

private lemma r_comm_of_invol_prod {n : ℕ} {a b : Circ}
    (ha : R n (.seq a a) (idN n)) (hb : R n (.seq b b) (idN n))
    (hab : R n (.seq (.seq a b) (.seq a b)) (idN n)) :
    R n (.seq a b) (.seq b a) := by
  have ha1 := hasType_seq_left (r_hasType ha).1
  have hb1 := hasType_seq_left (r_hasType hb).1
  have h1 : R n (.seq a (.seq b (.seq a b))) (idN n) :=
    r_trans (r_symm (r_seq_assoc (.seq ha1 hb1) hb1 ha1)) hab
  have h2 : R n (.seq b (.seq a b)) a :=
    r_cancel_left_invol ha (r_trans h1 (r_symm ha))
  exact r_trans (r_symm (r_invol_cancel_left (.seq ha1 hb1) hb)) (r_seq_right hb1 h2)

private lemma r_comm_of_conj_invol {n : ℕ} {x a : Circ}
    (hx : R n (.seq x x) (idN n)) (h : R n (conj x a) a) :
    R n (.seq a x) (.seq x a) := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  have ha1 := (r_hasType h).2
  have h1 := r_seq_left hx1 h
  have h2 : R n (.seq (conj x a) x) (.seq x a) :=
    r_trans (r_seq_assoc hx1 (.seq ha1 hx1) hx1) (r_seq_right hx1 (r_invol_cancel_right ha1 hx))
  exact r_trans (r_symm h1) h2

private lemma r_conj_of_comm_invol {n : ℕ} {x a : Circ}
    (hx : R n (.seq x x) (idN n)) (h : R n (.seq a x) (.seq x a)) :
    R n (conj x a) a := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  have ha1 := hasType_seq_right (r_hasType h).1
  exact r_trans (r_seq_right hx1 h) (r_invol_cancel_left ha1 hx)

private lemma r_conj_symm_invol {n : ℕ} {x a b : Circ}
    (hx : R n (.seq x x) (idN n)) (h : R n (conj x a) b) :
    R n (conj x b) a := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  have ha1 : HasType a n := by
    have := (r_hasType h).1; cases this with | seq _ h2 => cases h2; assumption
  exact r_trans (r_conj_eq hx1 (r_symm h)) (r_conj_conj_self ha1 hx)

private lemma r_mul_invol_right_iff {n : ℕ} {x a b : Circ}
    (ha : HasType a n) (hb : HasType b n) (hx : R n (.seq x x) (idN n)) :
    R n (.seq a x) b ↔ R n a (.seq b x) := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  constructor
  · intro h; exact r_trans (r_symm (r_invol_cancel_right ha hx)) (r_seq_left hx1 h)
  · intro h; exact r_trans (r_seq_left hx1 h) (r_invol_cancel_right hb hx)

private lemma r_mul_invol_left_iff {n : ℕ} {x a b : Circ}
    (ha : HasType a n) (hb : HasType b n) (hx : R n (.seq x x) (idN n)) :
    R n (.seq x a) b ↔ R n a (.seq x b) := by
  have hx1 := hasType_seq_left (r_hasType hx).1
  constructor
  · intro h; exact r_trans (r_symm (r_invol_cancel_left ha hx)) (r_seq_right hx1 h)
  · intro h; exact r_trans (r_seq_right hx1 h) (r_invol_cancel_left hb hx)

private lemma r_conj_by_conj {n : ℕ} {x y a : Circ} (hx : HasType x n) (hy : HasType y n)
    (ha : HasType a n) :
    R n (conj (conj x y) a) (conj x (conj y (conj x a))) := by
  have hxy : HasType (conj x y) n := hasType_conj hx hy
  have h1 := r_seq_assoc (R := R) (.seq ha hxy) (.seq hy hx) hx
  have h2 := r_seq_assoc (R := R) (.seq ha hxy) hx hy
  have h3 : R n (.seq a (conj x y)) (.seq (.seq (.seq a x) y) x) :=
    r_trans (r_symm (r_seq_assoc (.seq hy hx) hx ha)) (r_symm (r_seq_assoc hx hy (.seq ha hx)))
  have h4 : R n (.seq x (.seq (.seq (.seq a x) y) x)) (.seq (.seq (conj x a) y) x) :=
    r_trans (r_symm (r_seq_assoc hx (.seq (.seq ha hx) hy) hx))
      (r_seq_left hx (r_symm (r_seq_assoc hy (.seq ha hx) hx)))
  have h5 : R n (.seq y (.seq (.seq (conj x a) y) x)) (.seq (conj y (conj x a)) x) :=
    r_symm (r_seq_assoc hx (.seq (hasType_conj hx ha) hy) hy)
  exact r_trans h1 (r_seq_right hx (r_trans h2 (r_trans (r_seq_right hy (r_trans (r_seq_right hx h3) h4)) h5)))

private lemma r_alt4_inv {n : ℕ} {a b : Circ}
    (ha : R n (.seq a a) (idN n)) (hb : R n (.seq b b) (idN n)) :
    R n (.seq (.seq a (.seq b (.seq a b))) (.seq b (.seq a (.seq b a)))) (idN n) := by
  have ha1 := hasType_seq_left (r_hasType ha).1
  have hb1 := hasType_seq_left (r_hasType hb).1
  have h1 : R n (.seq (.seq a (.seq b (.seq a b))) (.seq b (.seq a (.seq b a))))
      (.seq a (.seq b (.seq a (.seq b (.seq b (.seq a (.seq b a))))))) := by
    have t1 := r_seq_assoc (R := R) (.seq hb1 (.seq ha1 (.seq hb1 ha1))) (.seq hb1 (.seq ha1 hb1)) ha1
    have t2 := r_seq_assoc (R := R) (.seq hb1 (.seq ha1 (.seq hb1 ha1))) (.seq ha1 hb1) hb1
    have t3 := r_seq_assoc (R := R) (.seq hb1 (.seq ha1 (.seq hb1 ha1))) hb1 ha1
    exact r_trans t1 (r_seq_right ha1 (r_trans t2 (r_seq_right hb1 t3)))
  have s1 := r_invol_cancel_left (.seq ha1 (.seq hb1 ha1)) hb
  have s2 := r_invol_cancel_left (.seq hb1 ha1) ha
  have s3 := r_invol_cancel_left ha1 hb
  exact r_trans h1
    (r_trans (r_seq_right ha1 (r_seq_right hb1 (r_seq_right ha1 s1)))
      (r_trans (r_seq_right ha1 (r_seq_right hb1 s2))
        (r_trans (r_seq_right ha1 s3) ha)))

/-! #### 1b: 2-Qubit & `n`-Qubit Generic Wire-Lifting Combinators -/

private lemma r_par_id2 : R 2 (.par .id1 .id1) (idN 2) :=
  r_prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))

private lemma r_interchange2 {a1 a2 b1 b2 : Circ}
    (ha1 : HasType a1 1) (ha2 : HasType a2 1) (hb1 : HasType b1 1) (hb2 : HasType b2 1) :
    R 2 (.seq (.par a2 b2) (.par a1 b1)) (.par (.seq a2 a1) (.seq b2 b1)) :=
  r_prop (.symm (.interchange ha1 ha2 hb1 hb2))

private lemma r_par_seq_top {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    R 2 (.seq (.par a .id1) (.par b .id1)) (.par (.seq a b) .id1) :=
  r_trans (r_interchange2 hb ha .id1 .id1)
    (r_par_cong (r_refl (.seq ha hb))
      (r_prop (.trans (.seq_cong (.refl .id1) (.symm (.empty_left .id1))) (.id_left .id1))))

private lemma r_par_seq_bot {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    R 2 (.seq (.par .id1 a) (.par .id1 b)) (.par .id1 (.seq a b)) :=
  r_trans (r_interchange2 .id1 .id1 hb ha)
    (r_par_cong (r_prop (.trans (.seq_cong (.refl .id1) (.symm (.empty_left .id1))) (.id_left .id1)))
      (r_refl (.seq ha hb)))

private lemma r_par_top_bot_eq_par {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    R 2 (.seq (.par a .id1) (.par .id1 b)) (.par a b) := by
  have hidL : PROPEqv 1 (.seq .id1 b) b :=
    .trans (.seq_cong (.refl hb) (.symm (.empty_left .id1))) (.id_left hb)
  have hidR : PROPEqv 1 (.seq a .id1) a :=
    .trans (.seq_cong (.symm (.empty_left .id1)) (.refl ha)) (.id_right ha)
  exact r_trans (r_interchange2 .id1 ha hb .id1) (r_par_cong (r_prop hidR) (r_prop hidL))

private lemma r_par_bot_top_eq_par {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    R 2 (.seq (.par .id1 b) (.par a .id1)) (.par a b) := by
  have hidL : PROPEqv 1 (.seq .id1 a) a :=
    .trans (.seq_cong (.refl ha) (.symm (.empty_left .id1))) (.id_left ha)
  have hidR : PROPEqv 1 (.seq b .id1) b :=
    .trans (.seq_cong (.symm (.empty_left .id1)) (.refl hb)) (.id_right hb)
  exact r_trans (r_interchange2 ha .id1 .id1 hb) (r_par_cong (r_prop hidL) (r_prop hidR))

private lemma r_par_comm_11 {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    R 2 (.seq (.par a .id1) (.par .id1 b)) (.seq (.par .id1 b) (.par a .id1)) :=
  r_trans (r_par_top_bot_eq_par ha hb) (r_symm (r_par_bot_top_eq_par ha hb))

private lemma r_swap_invol : R 2 (.seq .swap .swap) (idN 2) :=
  r_trans (r_prop .swap_invol) r_par_id2

private lemma r_swap_nat_top {a : Circ} (ha : HasType a 1) :
    R 2 (.seq .swap (.par a .id1)) (.seq (.par .id1 a) .swap) :=
  r_trans (r_seq_left (.par ha .id1) (r_prop prop_sigma_one.symm))
    (r_trans (r_prop (.swap_nat ha)) (r_seq_right (.par .id1 ha) (r_prop prop_sigma_one)))

private lemma r_swap_nat_bot {b : Circ} (hb : HasType b 1) :
    R 2 (.seq .swap (.par .id1 b)) (.seq (.par b .id1) .swap) := by
  have h := r_swap_nat_top (R := R) hb
  have h1 : R 2 (.seq .swap (.seq (.par .id1 b) .swap)) (.par b .id1) :=
    r_trans (r_seq_right .swap (r_symm h)) (r_invol_cancel_left (.par hb .id1) r_swap_invol)
  exact (r_mul_invol_right_iff (.seq .swap (.par .id1 hb)) (.par hb .id1) r_swap_invol).mp
    (r_trans (r_seq_assoc .swap (.par .id1 hb) .swap) h1)

private lemma r_swap_nat_both {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    R 2 (.seq .swap (.par a b)) (.seq (.par b a) .swap) := by
  have h1 := r_seq_right .swap (r_symm (r_par_top_bot_eq_par (R := R) ha hb))
  have h2 := r_symm (r_seq_assoc (R := R) (.par .id1 hb) (.par ha .id1) .swap)
  have h3 := r_seq_left (.par .id1 hb) (r_swap_nat_top (R := R) ha)
  have h4 := r_seq_assoc (R := R) (.par .id1 hb) .swap (.par .id1 ha)
  have h5 := r_seq_right (.par .id1 ha) (r_swap_nat_bot (R := R) hb)
  have h6 := r_symm (r_seq_assoc (R := R) .swap (.par hb .id1) (.par .id1 ha))
  have h7 := r_seq_left .swap (r_par_bot_top_eq_par (R := R) hb ha)
  exact r_trans h1 (r_trans h2 (r_trans h3 (r_trans h4 (r_trans h5 (r_trans h6 h7)))))

private lemma r_swap_conj_both {a b : Circ} (ha : HasType a 1) (hb : HasType b 1) :
    R 2 (conj .swap (.par a b)) (.par b a) :=
  r_trans (r_symm (r_seq_assoc .swap (.par ha hb) .swap))
    (r_trans (r_seq_left .swap (r_swap_nat_both ha hb))
      (r_invol_cancel_right (.par hb ha) r_swap_invol))

private lemma r_swap_conj_top {a : Circ} (ha : HasType a 1) :
    R 2 (conj .swap (.par a .id1)) (.par .id1 a) :=
  r_swap_conj_both ha .id1

private lemma r_swap_conj_bot {a : Circ} (ha : HasType a 1) :
    R 2 (conj .swap (.par .id1 a)) (.par a .id1) :=
  r_swap_conj_both .id1 ha

private lemma r_par_top_invol {a : Circ} (ha : R 1 (.seq a a) .id1) :
    R 2 (.seq (.par a .id1) (.par a .id1)) (idN 2) := by
  have ha1 := hasType_seq_left (r_hasType ha).1
  exact r_trans (r_par_seq_top ha1 ha1) (r_trans (r_par_cong ha (r_refl .id1)) r_par_id2)

private lemma r_par_bot_invol {a : Circ} (ha : R 1 (.seq a a) .id1) :
    R 2 (.seq (.par .id1 a) (.par .id1 a)) (idN 2) := by
  have ha1 := hasType_seq_left (r_hasType ha).1
  exact r_trans (r_par_seq_bot ha1 ha1) (r_trans (r_par_cong (r_refl .id1) ha) r_par_id2)

private lemma r_par_both_invol {a b : Circ} (ha : R 1 (.seq a a) .id1)
    (hb : R 1 (.seq b b) .id1) :
    R 2 (.seq (.par a b) (.par a b)) (idN 2) := by
  have ha1 := hasType_seq_left (r_hasType ha).1
  have hb1 := hasType_seq_left (r_hasType hb).1
  exact r_trans (r_interchange2 ha1 ha1 hb1 hb1) (r_trans (r_par_cong ha hb) r_par_id2)

private lemma r_par_idN_left_seq {k m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 m) (h2 : HasType c2 m) :
    R (k + m) (.seq (.par (idN k) c2) (.par (idN k) c1)) (.par (idN k) (.seq c2 c1)) :=
  r_trans (r_prop (.symm (.interchange (hasType_idN k) (hasType_idN k) h1 h2)))
    (r_par_cong (r_prop (.id_left (hasType_idN k))) (r_refl (.seq h2 h1)))

private lemma r_par_idN_right_seq {k m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 k) (h2 : HasType c2 k) :
    R (k + m) (.seq (.par c2 (idN m)) (.par c1 (idN m))) (.par (.seq c2 c1) (idN m)) :=
  r_trans (r_prop (.symm (.interchange h1 h2 (hasType_idN m) (hasType_idN m))))
    (r_par_cong (r_refl (.seq h2 h1)) (r_prop (.id_left (hasType_idN m))))

private lemma r_par_idN_left_inv {k m : ℕ} {a b : Circ} (hab : R m (.seq a b) (idN m)) :
    R (k + m) (.seq (.par (idN k) a) (.par (idN k) b)) (idN (k + m)) := by
  have ha := hasType_seq_right (r_hasType hab).1
  have hb := hasType_seq_left (r_hasType hab).1
  exact r_trans (r_par_idN_left_seq hb ha)
    (r_trans (r_par_cong (r_refl (hasType_idN k)) hab) (r_prop (prop_idN_add k m)))

private lemma r_par_idN_right_inv {k m : ℕ} {a b : Circ} (hab : R k (.seq a b) (idN k)) :
    R (k + m) (.seq (.par a (idN m)) (.par b (idN m))) (idN (k + m)) := by
  have ha := hasType_seq_right (r_hasType hab).1
  have hb := hasType_seq_left (r_hasType hab).1
  exact r_trans (r_par_idN_right_seq hb ha)
    (r_trans (r_par_cong hab (r_refl (hasType_idN m))) (r_prop (prop_idN_add k m)))

private lemma r_par_idN_left_invol {k m : ℕ} {c : Circ} (hc : R m (.seq c c) (idN m)) :
    R (k + m) (.seq (.par (idN k) c) (.par (idN k) c)) (idN (k + m)) :=
  r_par_idN_left_inv hc

private lemma r_par_idN_right_invol {k m : ℕ} {c : Circ} (hc : R k (.seq c c) (idN k)) :
    R (k + m) (.seq (.par c (idN m)) (.par c (idN m))) (idN (k + m)) :=
  r_par_idN_right_inv hc

private lemma r_par_idN_left_comm {k m : ℕ} {a b : Circ} (h : R m (.seq a b) (.seq b a)) :
    R (k + m) (.seq (.par (idN k) a) (.par (idN k) b))
      (.seq (.par (idN k) b) (.par (idN k) a)) := by
  have ha := hasType_seq_right (r_hasType h).1
  have hb := hasType_seq_left (r_hasType h).1
  exact r_trans (r_par_idN_left_seq hb ha)
    (r_trans (r_par_cong (r_refl (hasType_idN k)) h) (r_symm (r_par_idN_left_seq ha hb)))

private lemma r_par_idN_right_comm {k m : ℕ} {a b : Circ} (h : R k (.seq a b) (.seq b a)) :
    R (k + m) (.seq (.par a (idN m)) (.par b (idN m)))
      (.seq (.par b (idN m)) (.par a (idN m))) := by
  have ha := hasType_seq_right (r_hasType h).1
  have hb := hasType_seq_left (r_hasType h).1
  exact r_trans (r_par_idN_right_seq hb ha)
    (r_trans (r_par_cong h (r_refl (hasType_idN m))) (r_symm (r_par_idN_right_seq ha hb)))

private lemma r_par_idN_left_conj {k m : ℕ} {x a : Circ} (hx : HasType x m) (ha : HasType a m) :
    R (k + m) (conj (.par (idN k) x) (.par (idN k) a)) (.par (idN k) (conj x a)) :=
  r_trans (r_seq_right (.par (hasType_idN k) hx) (r_par_idN_left_seq hx ha))
    (r_par_idN_left_seq (.seq ha hx) hx)

private lemma r_par_idN_right_conj {k m : ℕ} {x a : Circ} (hx : HasType x k) (ha : HasType a k) :
    R (k + m) (conj (.par x (idN m)) (.par a (idN m))) (.par (conj x a) (idN m)) :=
  r_trans (r_seq_right (.par hx (hasType_idN m)) (r_par_idN_right_seq hx ha))
    (r_par_idN_right_seq (.seq ha hx) hx)

private lemma r_par_left_right_eq_par {n1 n2 : ℕ} {a b : Circ}
    (ha : HasType a n1) (hb : HasType b n2) :
    R (n1 + n2) (.seq (.par a (idN n2)) (.par (idN n1) b)) (.par a b) :=
  r_trans (r_prop (.symm (.interchange (hasType_idN n1) ha hb (hasType_idN n2))))
    (r_par_cong (r_prop (.id_right ha)) (r_prop (.id_left hb)))

private lemma r_par_right_left_eq_par {n1 n2 : ℕ} {a b : Circ}
    (ha : HasType a n1) (hb : HasType b n2) :
    R (n1 + n2) (.seq (.par (idN n1) b) (.par a (idN n2))) (.par a b) :=
  r_trans (r_prop (.symm (.interchange ha (hasType_idN n1) (hasType_idN n2) hb)))
    (r_par_cong (r_prop (.id_left ha)) (r_prop (.id_right hb)))

private lemma r_par_disjoint_comm {n1 n2 : ℕ} {a b : Circ}
    (ha : HasType a n1) (hb : HasType b n2) :
    R (n1 + n2) (.seq (.par a (idN n2)) (.par (idN n1) b))
      (.seq (.par (idN n1) b) (.par a (idN n2))) :=
  r_trans (r_par_left_right_eq_par ha hb) (r_symm (r_par_right_left_eq_par ha hb))

private lemma r_id1_par_seq {c1 c2 : Circ} (h1 : HasType c1 2) (h2 : HasType c2 2) :
    R 3 (.seq (.par .id1 c2) (.par .id1 c1)) (.par .id1 (.seq c2 c1)) := by
  have h := r_par_idN_left_seq (R := R) (k := 1) h1 h2
  have he : R 1 (idN 1) .id1 := r_prop (.empty_left .id1)
  have hL := r_seq_cong (r_par_cong (r_symm he) (r_refl h1)) (r_par_cong (r_symm he) (r_refl h2))
  exact r_trans hL (r_trans h (r_par_cong he (r_refl (.seq h2 h1))))

private lemma r_par_id1_seq {c1 c2 : Circ} (h1 : HasType c1 2) (h2 : HasType c2 2) :
    R 3 (.seq (.par c2 .id1) (.par c1 .id1)) (.par (.seq c2 c1) .id1) := by
  have h := r_par_idN_right_seq (R := R) (m := 1) h1 h2
  have he : R 1 (idN 1) .id1 := r_prop (.empty_left .id1)
  have hL := r_seq_cong (r_par_cong (r_refl h1) (r_symm he)) (r_par_cong (r_refl h2) (r_symm he))
  exact r_trans hL (r_trans h (r_par_cong (r_refl (.seq h2 h1)) he))

private lemma r_id1_par_invol {c : Circ} (hc : R 2 (.seq c c) (idN 2)) :
    R 3 (.seq (.par .id1 c) (.par .id1 c)) (idN 3) := by
  have h1 := hasType_seq_left (r_hasType hc).1
  have hid3 : R 3 (.par .id1 (idN 2)) (idN 3) :=
    r_trans (r_par_cong (r_prop (.symm (.empty_left .id1))) (r_refl (hasType_idN 2)))
      (r_prop (prop_idN_add 1 2))
  exact r_trans (r_id1_par_seq h1 h1) (r_trans (r_par_cong (r_refl .id1) hc) hid3)

private lemma r_par_id1_invol {c : Circ} (hc : R 2 (.seq c c) (idN 2)) :
    R 3 (.seq (.par c .id1) (.par c .id1)) (idN 3) := by
  have h1 := hasType_seq_left (r_hasType hc).1
  exact r_trans (r_par_id1_seq h1 h1) (r_par_cong hc (r_refl .id1))

private lemma r_swap_id1_invol : R 3 (.seq (.par .swap .id1) (.par .swap .id1)) (idN 3) :=
  r_par_id1_invol r_swap_invol

private lemma r_id1_swap_invol : R 3 (.seq (.par .id1 .swap) (.par .id1 .swap)) (idN 3) :=
  r_id1_par_invol r_swap_invol

private lemma r_swap02_invol : R 3 (.seq swap02 swap02) (idN 3) := by
  unfold swap02 chain; exact r_conj_invol r_swap_id1_invol r_id1_swap_invol

private lemma r_sigma2_nat {g : Circ} (hg : HasType g 2) :
    R 3 (.seq (.seq (.par .swap .id1) (.par .id1 .swap)) (.par g .id1))
      (.seq (.par .id1 g) (.seq (.par .swap .id1) (.par .id1 .swap))) :=
  r_trans (r_seq_left (.par hg .id1) (r_prop prop_sigma_two.symm))
    (r_trans (r_prop (.swap_nat hg)) (r_seq_right (.par .id1 hg) (r_prop prop_sigma_two)))

private lemma r_swap_id1_conj_g02 {g : Circ} (hg : HasType g 2) :
    R 3 (conj (.par .swap .id1) (conj (.par .id1 .swap) (.par g .id1))) (.par .id1 g) := by
  have hsw1 : HasType (.par .swap .id1) 3 := .par .swap .id1
  have hsw2 : HasType (.par .id1 .swap) 3 := .par .id1 .swap
  have hg1 : HasType (.par g .id1) 3 := .par hg .id1
  have h1 : R 3
      (conj (.par .swap .id1) (conj (.par .id1 .swap) (.par g .id1)))
      (.seq (.seq (.seq (.par .swap .id1) (.par .id1 .swap)) (.par g .id1))
        (.seq (.par .id1 .swap) (.par .swap .id1))) := by
    have a1 := r_seq_assoc (R := R) hsw1 (.seq hg1 hsw2) hsw2
    have a2 := r_seq_assoc (R := R) hsw1 hsw2 hg1
    have a3 := r_symm (r_seq_assoc (R := R) (.seq hg1 (.seq hsw2 hsw1)) hsw2 hsw1)
    have a4 := r_symm (r_seq_assoc (R := R) (.seq hsw2 hsw1) hg1 (.seq hsw1 hsw2))
    exact r_trans (r_seq_right hsw1 (r_trans a1 (r_seq_right hsw2 a2))) (r_trans a3 a4)
  have hinv : R 3
      (.seq (.seq (.par .swap .id1) (.par .id1 .swap))
            (.seq (.par .id1 .swap) (.par .swap .id1))) (idN 3) :=
    r_trans (r_seq_assoc (.seq hsw2 hsw1) hsw2 hsw1)
      (r_trans (r_seq_right hsw1 (r_trans (r_symm (r_seq_assoc hsw1 hsw2 hsw2))
        (r_trans (r_seq_left hsw1 r_id1_swap_invol) (r_id_left hsw1)))) r_swap_id1_invol)
  exact r_trans h1 (r_trans (r_seq_left (.seq hsw2 hsw1) (r_sigma2_nat hg))
    (r_trans (r_seq_assoc (.seq hsw2 hsw1) (.seq hsw1 hsw2) (.par .id1 hg))
      (r_trans (r_seq_right (.par .id1 hg) hinv) (r_id_right (.par .id1 hg)))))

private lemma r_swap_id1_conj_CZ_02 : R 3 (conj (.par .swap .id1) CZ_02) (.par .id1 .CZ) := by
  unfold CZ_02 chain; exact r_swap_id1_conj_g02 .CZ

private lemma r_swap_id1_conj_id1_CZ : R 3 (conj (.par .swap .id1) (.par .id1 .CZ)) CZ_02 :=
  r_conj_symm_invol r_swap_id1_invol r_swap_id1_conj_CZ_02

private lemma r_swap_id1_conj_CH_02 : R 3 (conj (.par .swap .id1) CH_02) (.par .id1 .CH) := by
  unfold CH_02 chain; exact r_swap_id1_conj_g02 .CH

private lemma r_swap_id1_conj_id1_CH : R 3 (conj (.par .swap .id1) (.par .id1 .CH)) CH_02 :=
  r_conj_symm_invol r_swap_id1_invol r_swap_id1_conj_CH_02

/-! ### Part 2: Generic Plain-PROP Redundancy Derivations (`(9), (4), (13), (12), (16)`) -/

/-- **Redundancy of Eq `(9)`**: `swap ∘ CZ = CZ ∘ swap` follows purely from `PROP + (1) + (8)`! -/
theorem derive_eq9
    (heq1 : R 1 (chain 1 [.H, .H]) .id1)
    (heq8 : R 2 .swap (chain 2 [.CZ, .par .H .H, .CZ, .par .H .H, .CZ, .par .H .H])) :
    R 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ]) := by
  have h1 : R 1 (.seq .H .H) .id1 := by simpa [chain] using heq1
  have hHH : R 2 (.seq (.par .H .H) (.par .H .H)) (idN 2) := r_par_both_invol h1 h1
  have h8 : R 2 .swap
      (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))))) := by
    simpa [chain] using heq8
  have hnat : R 2 (.seq .swap (.par .H .H)) (.seq (.par .H .H) .swap) := r_swap_nat_both .H .H
  -- (H⊗H) ∘ swap ∘ CZ = swap ∘ (H⊗H) ∘ CZ, and expanding swap via (8):
  -- swap ∘ CZ = (H⊗H) ∘ (H⊗H) ∘ swap ∘ CZ = (H⊗H) ∘ swap ∘ (H⊗H) ∘ CZ
  --           = (H⊗H) ∘ ((H⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ) ∘ (H⊗H) ∘ CZ
  --           = CZ ∘ ((H⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ ∘ (H⊗H) ∘ CZ) = CZ ∘ swap!
  have hH_sw : R 2 (.seq (.par .H .H) .swap)
      (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ)))) :=
    r_trans (r_seq_right (.par .H .H) h8)
      (r_invol_cancel_left (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ)))) hHH)
  have hstep1 : R 2 (.seq .swap .CZ) (.seq (.par .H .H) (.seq .swap (.seq (.par .H .H) .CZ))) := by
    have a1 := r_symm (r_invol_cancel_left (.seq .swap .CZ) hHH)
    have a2 : R 2 (.seq (.par .H .H) (.seq .swap .CZ)) (.seq .swap (.seq (.par .H .H) .CZ)) :=
      r_trans (r_symm (r_seq_assoc .CZ .swap (.par .H .H)))
        (r_trans (r_seq_left .CZ (r_symm hnat)) (r_seq_assoc .CZ (.par .H .H) .swap))
    exact r_trans a1 (r_seq_right (.par .H .H) a2)
  have hstep2 : R 2 (.seq (.par .H .H) (.seq .swap (.seq (.par .H .H) .CZ)))
      (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ)))))) := by
    have b1 := r_symm (r_seq_assoc (R := R) (.seq (.par .H .H) .CZ) .swap (.par .H .H))
    have b2 := r_seq_left (.seq (.par .H .H) .CZ) hH_sw
    have b3 := r_seq_assoc (R := R) (.seq (.par .H .H) .CZ)
      (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))) .CZ
    have b4 := r_seq_assoc (R := R) (.seq (.par .H .H) .CZ)
      (.seq .CZ (.seq (.par .H .H) .CZ)) (.par .H .H)
    have b5 := r_seq_assoc (R := R) (.seq (.par .H .H) .CZ) (.seq (.par .H .H) .CZ) .CZ
    have b6 := r_seq_assoc (R := R) (.seq (.par .H .H) .CZ) .CZ (.par .H .H)
    exact r_trans b1 (r_trans b2 (r_trans b3 (r_seq_right .CZ
      (r_trans b4 (r_seq_right (.par .H .H) (r_trans b5 (r_seq_right .CZ b6)))))))
  change R 2 (.seq .swap .CZ) (.seq .CZ .swap)
  exact r_trans hstep1 (r_trans hstep2 (r_seq_right .CZ (r_symm h8)))

/-- **Redundancy of Eq `(4)`**: `CZ ∘ CZ = idN 2` follows purely from `PROP + (1) + (2) + (6) + (8)`! -/
theorem derive_eq4
    (heq1 : R 1 (chain 1 [.H, .H]) .id1)
    (heq2 : R 1 (chain 1 [.Z, .Z]) .id1)
    (heq6 : R 2 (chain 2 [.CZ, CZ_top_white]) (.par .id1 .Z))
    (heq8 : R 2 .swap (chain 2 [.CZ, .par .H .H, .CZ, .par .H .H, .CZ, .par .H .H])) :
    R 2 (chain 2 [.CZ, .CZ]) (idN 2) := by
  have hH1 : R 1 (.seq .H .H) .id1 := by simpa [chain] using heq1
  have hZ1 : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using heq2
  have hX1 : R 1 (.seq X X) .id1 := by
    unfold X chain
    have s1 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) (.seq .Z .H) .H
    have s2 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) .H .Z
    have s3 := r_symm (r_seq_assoc (R := R) (.seq .Z .H) .H .H)
    have s4 : R 1 (.seq .H (.seq .H (.seq .Z .H))) (.seq .Z .H) :=
      r_trans s3 (r_trans (r_seq_left (.seq .Z .H) hH1)
        (r_prop (.trans (.seq_cong (.refl (.seq .Z .H)) (.symm (.empty_left .id1))) (.id_left (.seq .Z .H)))))
    have s5 : R 1 (.seq .Z (.seq .Z .H)) .H :=
      r_trans (r_symm (r_seq_assoc .H .Z .Z))
        (r_trans (r_seq_left .H hZ1)
          (r_prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H))))
    exact r_trans s1 (r_trans (r_seq_right .H (r_trans s2 (r_trans (r_seq_right .Z s4) s5))) hH1)
  have hH0 : R 2 (.seq (.par .H .id1) (.par .H .id1)) (idN 2) := r_par_top_invol hH1
  have hH1_2 : R 2 (.seq (.par .id1 .H) (.par .id1 .H)) (idN 2) := r_par_bot_invol hH1
  have hX0 : R 2 (.seq (.par X .id1) (.par X .id1)) (idN 2) := r_par_top_invol hX1
  have hX1_2 : R 2 (.seq (.par .id1 X) (.par .id1 X)) (idN 2) := r_par_bot_invol hX1
  have h9 : R 2 (.seq .swap .CZ) (.seq .CZ .swap) := by
    simpa [chain] using derive_eq9 heq1 heq8
  have hsw_CZ : R 2 (conj .swap .CZ) .CZ := r_conj_of_comm_invol r_swap_invol (r_symm h9)
  have h6 : R 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by simpa [chain] using heq6
  -- 1. CZ ∘ X0 ∘ CZ = X0 ∘ Z1 (multiply eq6 on left by X0):
  have hCZ_X0_CZ : R 2 (.seq .CZ (.seq (.par X .id1) .CZ)) (.seq (.par X .id1) (.par .id1 .Z)) := by
    have a1 : R 2 (.seq (.par X .id1) (.seq CZ_top_white .CZ))
        (.seq .CZ (.seq (.par X .id1) .CZ)) := by
      unfold CZ_top_white chain
      have t1 := r_seq_assoc (R := R) .CZ (.seq .CZ (.par hasType_X .id1)) (.par hasType_X .id1)
      have t2 := r_seq_assoc (R := R) .CZ (.par hasType_X .id1) .CZ
      exact r_trans (r_seq_right (.par hasType_X .id1) (r_trans t1 (r_seq_right (.par hasType_X .id1) t2)))
        (r_invol_cancel_left (.seq .CZ (.seq (.par hasType_X .id1) .CZ)) hX0)
    exact r_trans (r_symm a1) (r_seq_right (.par hasType_X .id1) h6)
  -- 2. CZ ∘ Z1 = Z1 ∘ CZ (without CZ² = id!):
  -- CZ ∘ Z1 = CZ ∘ (X0 ∘ CZ ∘ X0 ∘ CZ) = (CZ ∘ X0 ∘ CZ) ∘ X0 ∘ CZ = (X0 ∘ Z1) ∘ X0 ∘ CZ = Z1 ∘ X0 ∘ X0 ∘ CZ = Z1 ∘ CZ!
  have hCZ_Z1 : R 2 (.seq .CZ (.par .id1 .Z)) (.seq (.par .id1 .Z) .CZ) := by
    have a1 := r_seq_right .CZ (r_symm h6)
    have a2 : R 2 (.seq .CZ (.seq CZ_top_white .CZ))
        (.seq (.seq .CZ (.seq (.par X .id1) .CZ)) (.seq (.par X .id1) .CZ)) := by
      unfold CZ_top_white chain
      have t1 := r_seq_assoc (R := R) .CZ (.seq .CZ (.par hasType_X .id1)) (.par hasType_X .id1)
      have t2 := r_seq_assoc (R := R) .CZ (.par hasType_X .id1) .CZ
      exact r_trans (r_seq_right .CZ (r_trans t1 (r_seq_right (.par hasType_X .id1) t2)))
        (r_trans (r_seq_right .CZ (r_symm (r_seq_assoc (.seq (.par hasType_X .id1) .CZ) .CZ (.par hasType_X .id1))))
          (r_symm (r_seq_assoc (.seq (.par hasType_X .id1) .CZ) (.seq (.par hasType_X .id1) .CZ) .CZ)))
    have a3 := r_seq_left (.seq (.par hasType_X .id1) .CZ) hCZ_X0_CZ
    have a4 : R 2 (.seq (.seq (.par X .id1) (.par .id1 .Z)) (.seq (.par X .id1) .CZ))
        (.seq (.par .id1 .Z) .CZ) :=
      r_trans (r_seq_left (.seq (.par hasType_X .id1) .CZ) (r_par_comm_11 hasType_X .Z))
        (r_trans (r_seq_assoc (.seq (.par hasType_X .id1) .CZ) (.par hasType_X .id1) (.par .id1 .Z))
          (r_seq_right (.par .id1 .Z) (r_invol_cancel_left .CZ hX0)))
    exact r_trans a1 (r_trans a2 (r_trans a3 a4))
  -- 3. CNOT ∘ X0 ∘ CNOT = X0 ∘ X1:
  have hCNOT_X0_CNOT : R 2 (conj CNOT (.par X .id1)) (.seq (.par X .id1) (.par .id1 X)) := by
    have hH1_X0 : R 2 (.seq (.par .id1 .H) (.par X .id1)) (.seq (.par X .id1) (.par .id1 .H)) :=
      r_symm (r_par_comm_11 hasType_X .H)
    have step1 : R 2 (conj CNOT (.par X .id1))
        (.seq (.par .id1 .H) (.seq (.seq .CZ (.seq (.par X .id1) .CZ)) (.par .id1 .H))) := by
      unfold CNOT chain
      -- conj (H1 ∘ CZ ∘ H1) X0 = H1 ∘ CZ ∘ (H1 ∘ X0 ∘ H1) ∘ CZ ∘ H1 = H1 ∘ CZ ∘ X0 ∘ CZ ∘ H1
      have hmid : R 2 (conj (.par .id1 .H) (.par X .id1)) (.par X .id1) :=
        r_conj_of_comm_invol hH1_2 (r_par_comm_11 hasType_X .H)
      have a1 := r_seq_assoc (R := R) (.seq (.par hasType_X .id1) hasType_CNOT) (.seq .CZ (.par .id1 .H)) (.par .id1 .H)
      have a2 := r_seq_assoc (R := R) (.seq (.par hasType_X .id1) hasType_CNOT) (.par .id1 .H) .CZ
      have a3 : R 2 (.seq (.par .id1 .H) (.seq (.par X .id1) (.seq (.par .id1 .H) (.seq .CZ (.par .id1 .H)))))
          (.seq (conj (.par .id1 .H) (.par X .id1)) (.seq .CZ (.par .id1 .H))) :=
        r_trans (r_seq_right (.par .id1 .H) (r_symm (r_seq_assoc (.seq .CZ (.par .id1 .H)) (.par .id1 .H) (.par hasType_X .id1))))
          (r_symm (r_seq_assoc (.seq .CZ (.par .id1 .H)) (.seq (.par hasType_X .id1) (.par .id1 .H)) (.par .id1 .H)))
      have a4 : R 2 (.seq (.par X .id1) (.seq .CZ (.par .id1 .H)))
          (.seq (.seq (.par X .id1) .CZ) (.par .id1 .H)) :=
        r_symm (r_seq_assoc (.par .id1 .H) .CZ (.par hasType_X .id1))
      exact r_trans a1 (r_seq_right (.par .id1 .H) (r_trans a2 (r_trans (r_seq_right .CZ
        (r_trans a3 (r_trans (r_seq_left (.seq .CZ (.par .id1 .H)) hmid) a4)))
        (r_symm (r_seq_assoc (.par .id1 .H) (.seq (.par hasType_X .id1) .CZ) .CZ)))))
    have step2 : R 2 (.seq (.par .id1 .H) (.seq (.seq (.par X .id1) (.par .id1 .Z)) (.par .id1 .H)))
        (.seq (.par X .id1) (.par .id1 X)) := by
      have b1 := r_seq_assoc (R := R) (.par .id1 .H) (.par .id1 .Z) (.par hasType_X .id1)
      have b2 := r_symm (r_seq_assoc (R := R) (.seq (.par .id1 .Z) (.par .id1 .H)) (.par hasType_X .id1) (.par .id1 .H))
      have b3 := r_seq_left (.seq (.par .id1 .Z) (.par .id1 .H)) hH1_X0
      have b4 := r_seq_assoc (R := R) (.seq (.par .id1 .Z) (.par .id1 .H)) (.par .id1 .H) (.par hasType_X .id1)
      have hX_bot : R 2 (conj (.par .id1 .H) (.par .id1 .Z)) (.par .id1 X) :=
        r_trans (r_seq_right (.par .id1 .H) (r_par_seq_bot .Z .H)) (r_par_seq_bot .H (.seq .Z .H))
      exact r_trans (r_seq_right (.par .id1 .H) b1)
        (r_trans b2 (r_trans b3 (r_trans b4 (r_seq_right (.par hasType_X .id1) hX_bot))))
    exact r_trans step1 (r_trans (r_seq_right (.par .id1 .H) (r_seq_left (.par .id1 .H) hCZ_X0_CZ)) step2)
  -- 4. CNOT_up ∘ X1 ∘ CNOT_up = X0 ∘ X1 (conjugate step 3 by swap):
  have hCNOTup_X1_CNOTup : R 2 (conj CNOT_up (.par .id1 X)) (.seq (.par X .id1) (.par .id1 X)) := by
    have h1 := r_conj_eq .swap hCNOT_X0_CNOT
    have s1 := r_symm (r_conj_seq hasType_CNOT (.seq (.par hasType_X .id1) hasType_CNOT) (r_swap_invol (R := R)))
    have s2 := r_symm (r_conj_seq (.par hasType_X .id1) hasType_CNOT (r_swap_invol (R := R)))
    have hL : R 2 (conj .swap (conj CNOT (.par X .id1))) (conj CNOT_up (.par .id1 X)) :=
      r_trans s1 (r_trans (r_seq_right (hasType_conj .swap hasType_CNOT) s2)
        (r_seq_cong (r_seq_cong (r_refl hasType_CNOT_up) (r_swap_conj_top hasType_X)) (r_refl hasType_CNOT_up)))
    have hR : R 2 (conj .swap (.seq (.par X .id1) (.par .id1 X))) (.seq (.par X .id1) (.par .id1 X)) :=
      r_trans (r_symm (r_conj_seq (.par hasType_X .id1) (.par .id1 hasType_X) r_swap_invol))
        (r_trans (r_seq_cong (r_swap_conj_bot hasType_X) (r_swap_conj_top hasType_X))
          (r_symm (r_par_comm_11 hasType_X hasType_X)))
    exact r_trans (r_symm hL) (r_trans h1 hR)
  -- 5. CNOT ∘ X1 = X1 ∘ CNOT (conjugate hCZ_Z1 by H1):
  have hCNOT_X1 : R 2 (.seq CNOT (.par .id1 X)) (.seq (.par .id1 X) CNOT) := by
    have hX_bot : R 2 (.par .id1 X) (conj (.par .id1 .H) (.par .id1 .Z)) :=
      r_symm (r_trans (r_seq_right (.par .id1 .H) (r_par_seq_bot .Z .H)) (r_par_seq_bot .H (.seq .Z .H)))
    exact r_trans (r_seq_right hasType_CNOT hX_bot)
      (r_trans (r_conj_comm hH1_2 hCZ_Z1) (r_seq_left hasType_CNOT (r_symm hX_bot)))
  -- 6. CNOT_up ∘ X0 = X0 ∘ CNOT_up (conjugate step 5 by swap):
  have hCNOTup_X0 : R 2 (.seq CNOT_up (.par X .id1)) (.seq (.par X .id1) CNOT_up) := by
    have h1 := r_conj_comm r_swap_invol hCNOT_X1
    exact r_trans (r_seq_cong (r_symm (r_swap_conj_bot hasType_X)) (r_refl hasType_CNOT_up))
      (r_trans h1 (r_seq_cong (r_refl hasType_CNOT_up) (r_swap_conj_bot hasType_X)))
  -- 7. CNOT_up = (H⊗I) ∘ CZ ∘ (H⊗I) and CNOT ∘ CNOT_up ∘ CNOT = swap:
  have hCNOTup_eq : R 2 CNOT_up (conj (.par .H .id1) .CZ) := by
    have a1 := r_symm (r_conj_seq (.par .id1 .H) (.seq .CZ (.par .id1 .H)) (r_swap_invol (R := R)))
    have a2 := r_symm (r_conj_seq .CZ (.par .id1 .H) (r_swap_invol (R := R)))
    exact r_trans a1 (r_trans (r_seq_right (hasType_conj .swap (.par .id1 .H)) a2)
      (r_seq_cong (r_seq_cong (r_swap_conj_bot .H) hsw_CZ) (r_swap_conj_bot .H)))
  have hCCC : R 2 (conj CNOT CNOT_up) .swap := by
    have h8 : R 2 .swap
        (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))))) := by
      simpa [chain] using heq8
    have hH_L : R 2 (.seq (.par .H .id1) (.par .H .H)) (.par .id1 .H) :=
      r_trans (r_interchange2 .H .H .H .id1)
        (r_par_cong hH1 (r_prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H))))
    have hLHS : R 2 (.seq (.par .H .id1) (.seq .swap (.par .id1 .H))) .swap :=
      r_trans (r_seq_right (.par .H .id1) (r_swap_nat_bot .H)) (r_invol_cancel_left .swap hH0)
    have hstep1 := r_conj_eq hasType_CNOT hCNOTup_eq
    have hprod : R 2
        (.seq (conj (.par .id1 .H) .CZ) (.seq (conj (.par .H .id1) .CZ) (conj (.par .id1 .H) .CZ)))
        (.seq (.par .id1 .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))))) := by
      have t1 : R 2 (.seq (.par .H .id1) (.seq (.par .id1 .H) (.seq .CZ (.par .id1 .H))))
          (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))) :=
        r_trans (r_symm (r_seq_assoc (.seq .CZ (.par .id1 .H)) (.par .id1 .H) (.par .H .id1)))
          (r_seq_left (.seq .CZ (.par .id1 .H)) (r_par_top_bot_eq_par .H .H))
      have t2 : R 2 (.seq (conj (.par .H .id1) .CZ) (conj (.par .id1 .H) .CZ))
          (.seq (.par .H .id1) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))) :=
        r_trans (r_seq_assoc (hasType_conj (.par .id1 .H) .CZ) (.seq .CZ (.par .H .id1)) (.par .H .id1))
          (r_seq_right (.par .H .id1) (r_trans (r_seq_assoc (hasType_conj (.par .id1 .H) .CZ) (.par .H .id1) .CZ)
            (r_seq_right .CZ t1)))
      have t3 : R 2 (.seq (.par .id1 .H) (.seq (.par .H .id1)
          (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))))
          (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))) :=
        r_trans (r_symm (r_seq_assoc (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))) (.par .H .id1) (.par .id1 .H)))
          (r_seq_left (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))) (r_par_bot_top_eq_par .H .H))
      exact r_trans (r_seq_right hasType_CNOT t2)
        (r_trans (r_seq_assoc (.seq (.par .H .id1) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))))
            (.seq .CZ (.par .id1 .H)) (.par .id1 .H))
          (r_seq_right (.par .id1 .H) (r_trans (r_seq_assoc (.seq (.par .H .id1) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))))
            (.par .id1 .H) .CZ) (r_seq_right .CZ t3))))
    have hRHS : R 2 (.seq (.par .H .id1) (.seq .swap (.par .id1 .H)))
        (.seq (.par .id1 .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))))) := by
      have s1 := r_seq_right (.par .H .id1) (r_seq_left (.par .id1 .H) h8)
      have b1 := r_seq_assoc (R := R) (.par .id1 .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ)))) (.par .H .H)
      have b2 := r_seq_assoc (R := R) (.par .id1 .H) (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))) .CZ
      have b3 := r_seq_assoc (R := R) (.par .id1 .H) (.seq .CZ (.seq (.par .H .H) .CZ)) (.par .H .H)
      have b4 := r_seq_assoc (R := R) (.par .id1 .H) (.seq (.par .H .H) .CZ) .CZ
      have b5 := r_seq_assoc (R := R) (.par .id1 .H) .CZ (.par .H .H)
      have hreassoc := r_trans b1 (r_seq_right (.par .H .H) (r_trans b2 (r_seq_right .CZ
        (r_trans b3 (r_seq_right (.par .H .H) (r_trans b4 (r_seq_right .CZ b5)))))))
      exact r_trans s1 (r_trans (r_seq_right (.par .H .id1) hreassoc)
        (r_trans (r_symm (r_seq_assoc (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H))))))
            (.par .H .H) (.par .H .id1)))
          (r_seq_left (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.par .id1 .H)))))) hH_L)))
    exact r_trans hstep1 (r_trans hprod (r_trans (r_symm hRHS) hLHS))
  -- 8. CNOT ∘ CNOT = idN 2 (the 5-step proof from verify_all_proofs.py!):
  -- CNOT² = X1 ∘ (X1 ∘ CNOT) ∘ CNOT = X1 ∘ CNOT ∘ X1 ∘ CNOT
  --       = X1 ∘ CNOT ∘ X0 ∘ (X0 ∘ X1) ∘ CNOT
  --       = X1 ∘ CNOT ∘ X0 ∘ (CNOT_up ∘ X1 ∘ CNOT_up) ∘ CNOT
  --       = X1 ∘ CNOT ∘ CNOT_up ∘ (X0 ∘ X1) ∘ CNOT_up ∘ CNOT
  --       = X1 ∘ (CNOT ∘ CNOT_up ∘ CNOT) ∘ X0 ∘ (CNOT ∘ CNOT_up ∘ CNOT)
  --       = X1 ∘ swap ∘ X0 ∘ swap = X1 ∘ X1 = idN 2!
  have hCNOT_invol : R 2 (.seq CNOT CNOT) (idN 2) := by
    have hC := hasType_CNOT
    have hCu := hasType_CNOT_up
    have hX0t : HasType (.par X .id1) 2 := .par hasType_X .id1
    have hX1t : HasType (.par .id1 X) 2 := .par .id1 hasType_X
    -- Start from X1 ∘ swap ∘ X0 ∘ swap = idN 2 and rewrite backwards!
    have e0 : R 2 (.seq (.par .id1 X) (conj .swap (.par X .id1))) (idN 2) :=
      r_trans (r_seq_right hX1t (r_swap_conj_top hasType_X)) hX1_2
    have e1 : R 2 (conj .swap (.par X .id1))
        (.seq CNOT (.seq CNOT_up (.seq (conj CNOT (.par X .id1)) (.seq CNOT_up CNOT)))) := by
      have s1 := r_symm (r_conj_congr hCCC (r_refl hX0t))
      -- Reassociate conj (CNOT ∘ CNOT_up ∘ CNOT) X0 = CNOT ∘ CNOT_up ∘ (CNOT ∘ X0 ∘ CNOT) ∘ CNOT_up ∘ CNOT
      have a1 := r_seq_assoc (R := R) (.seq hX0t (hasType_conj hC hCu)) (.seq hCu hC) hC
      have a2 := r_seq_assoc (R := R) (.seq hX0t (hasType_conj hC hCu)) hC hCu
      have a3 : R 2 (.seq CNOT (.seq (.par X .id1) (conj CNOT CNOT_up)))
          (.seq (conj CNOT (.par X .id1)) (.seq CNOT_up CNOT)) :=
        r_trans (r_seq_right hC (r_symm (r_seq_assoc (.seq hCu hC) hC hX0t)))
          (r_symm (r_seq_assoc (.seq hCu hC) (.seq hX0t hC) hC))
      exact r_trans s1 (r_trans a1 (r_seq_right hC (r_trans a2 (r_seq_right hCu a3))))
    have e2 : R 2 (.seq CNOT_up (.seq (conj CNOT (.par X .id1)) (.seq CNOT_up CNOT)))
        (.seq (.par X .id1) (.seq (conj CNOT_up (.par .id1 X)) CNOT)) := by
      have s1 := r_seq_right hCu (r_seq_left (.seq hCu hC) hCNOT_X0_CNOT)
      have s2 : R 2 (.seq CNOT_up (.seq (.seq (.par X .id1) (.par .id1 X)) (.seq CNOT_up CNOT)))
          (.seq (.seq CNOT_up (.par X .id1)) (.seq (.par .id1 X) (.seq CNOT_up CNOT))) :=
        r_trans (r_seq_right hCu (r_seq_assoc (.seq hCu hC) hX1t hX0t))
          (r_symm (r_seq_assoc (.seq hX1t (.seq hCu hC)) hX0t hCu))
      have s3 := r_seq_left (.seq hX1t (.seq hCu hC)) hCNOTup_X0
      have s4 : R 2 (.seq (.seq (.par X .id1) CNOT_up) (.seq (.par .id1 X) (.seq CNOT_up CNOT)))
          (.seq (.par X .id1) (.seq (conj CNOT_up (.par .id1 X)) CNOT)) :=
        r_trans (r_seq_assoc (.seq hX1t (.seq hCu hC)) hCu hX0t)
          (r_seq_right hX0t (r_trans (r_seq_right hCu (r_symm (r_seq_assoc hC hCu hX1t)))
            (r_symm (r_seq_assoc hC (.seq hX1t hCu) hCu))))
      exact r_trans s1 (r_trans s2 (r_trans s3 s4))
    have e3 : R 2 (.seq (.par X .id1) (.seq (conj CNOT_up (.par .id1 X)) CNOT))
        (.seq (.par .id1 X) CNOT) :=
      r_trans (r_seq_right hX0t (r_seq_left hC hCNOTup_X1_CNOTup))
        (r_trans (r_seq_right hX0t (r_seq_assoc hC hX1t hX0t))
          (r_invol_cancel_left (.seq hX1t hC) hX0))
    have e4 : R 2 (.seq (.par .id1 X) (.seq CNOT (.seq (.par .id1 X) CNOT)))
        (.seq CNOT CNOT) :=
      r_trans (r_symm (r_seq_assoc (.seq hX1t hC) hC hX1t))
        (r_trans (r_seq_left (.seq hX1t hC) (r_symm hCNOT_X1))
          (r_trans (r_seq_assoc (.seq hX1t hC) hX1t hC)
            (r_seq_right hC (r_invol_cancel_left hC hX1_2))))
    exact r_trans (r_symm e4)
      (r_trans (r_seq_right hX1t (r_seq_right hC (r_symm e3)))
        (r_trans (r_seq_right hX1t (r_seq_right hC (r_symm e2)))
          (r_trans (r_seq_right hX1t (r_symm e1)) e0)))
  -- 9. Finally CZ ∘ CZ = idN 2 by conjugating CNOT ∘ CNOT = idN 2 by id1 ⊗ H!
  change R 2 (.seq .CZ .CZ) (idN 2)
  have hCZ_eq : R 2 .CZ (conj (.par .id1 .H) CNOT) :=
    r_symm (r_conj_conj_self .CZ hH1_2)
  exact r_trans (r_seq_cong hCZ_eq hCZ_eq) (r_conj_invol hH1_2 hCNOT_invol)

/-- **Redundancy of Eq `(13)`**: `(id1 ⊗ CH) ∘ (CZ ⊗ id1) = (CZ ⊗ id1) ∘ (id1 ⊗ CH)`
follows purely from `PROP + (4) + (5) + (15)`! -/
theorem derive_eq13
    (heq4 : R 2 (chain 2 [.CZ, .CZ]) (idN 2))
    (heq5 : R 2 (chain 2 [.CH, .CH]) (idN 2))
    (heq15 : R 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (.par .CZ .id1)) :
    R 3 (chain 3 [.par .CZ .id1, .par .id1 .CH]) (chain 3 [.par .id1 .CH, .par .CZ .id1]) := by
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using heq4
  have hCH : R 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using heq5
  have hCZ01 : R 3 (.seq (.par .CZ .id1) (.par .CZ .id1)) (idN 3) := r_par_id1_invol hCZ
  have hCH12 : R 3 (.seq (.par .id1 .CH) (.par .id1 .CH)) (idN 3) := r_id1_par_invol hCH
  have hCZ02 : R 3 (.seq CZ_02 CZ_02) (idN 3) := by
    unfold CZ_02 chain; exact r_conj_invol r_id1_swap_invol hCZ01
  have hmc_inv1 : R 3 (.seq mcZX2 mcXZ2) (idN 3) := by
    unfold mcZX2 mcXZ2 chain; exact r_alt4_inv hCZ02 hCH12
  have hmc_sq : R 3 (.seq mcZX2 mcZX2) (.par .CZ .id1) := by
    have h15 : R 3
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
          (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))))))
        (.par .CZ .id1) := by simpa [chain] using heq15
    have hreassoc : R 3 (.seq mcZX2 mcZX2)
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
          (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH)))))))) := by
      unfold mcZX2 chain
      have hz := hasType_CZ_02
      have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
      have t1 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hh (.seq hz hh)) hz
      have t2 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hz hh) hh
      have t3 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) hh hz
      exact r_trans t1 (r_seq_right hz (r_trans t2 (r_seq_right hh t3)))
    exact r_trans hreassoc h15
  -- Derive mcXZ2² = CZ ⊗ id1 from mcZX2² = CZ ⊗ id1 and mcZX2 ∘ mcXZ2 = id:
  have hmcXZ_sq : R 3 (.seq mcXZ2 mcXZ2) (.par .CZ .id1) := by
    have h1 : R 3 (.seq (.par .CZ .id1) (.seq mcXZ2 mcXZ2)) (idN 3) :=
      r_trans (r_seq_left (.seq hasType_mcXZ2 hasType_mcXZ2) (r_symm hmc_sq))
        (r_trans (r_seq_assoc (.seq hasType_mcXZ2 hasType_mcXZ2) hasType_mcZX2 hasType_mcZX2)
          (r_trans (r_seq_right hasType_mcZX2
            (r_trans (r_symm (r_seq_assoc hasType_mcXZ2 hasType_mcXZ2 hasType_mcZX2))
              (r_trans (r_seq_left hasType_mcXZ2 hmc_inv1) (r_id_left hasType_mcXZ2))))
            hmc_inv1))
    exact r_cancel_left_invol hCZ01 (r_trans h1 (r_symm hCZ01))
  -- Now CH12 ∘ CZ01 = CH12 ∘ mcZX2² = (CH12 ∘ CZ02)^4 ∘ CH12 = mcXZ2² ∘ CH12 = CZ01 ∘ CH12!
  change R 3 (.seq (.par .id1 .CH) (.par .CZ .id1)) (.seq (.par .CZ .id1) (.par .id1 .CH))
  have hz := hasType_CZ_02
  have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
  have hslide : R 3 (.seq (.par .id1 .CH) (.seq mcZX2 mcZX2))
      (.seq (.seq mcXZ2 mcXZ2) (.par .id1 .CH)) := by
    -- Expand both sides to right-associated 9-fold sequence CH12 ∘ CZ02 ∘ ... ∘ CH12
    have hL : R 3 (.seq (.par .id1 .CH) (.seq mcZX2 mcZX2))
        (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02
          (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))))))) := by
      unfold mcZX2 chain
      have t1 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hh (.seq hz hh)) hz
      have t2 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hz hh) hh
      have t3 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) hh hz
      exact r_seq_right hh (r_trans t1 (r_seq_right hz (r_trans t2 (r_seq_right hh t3))))
    have hR : R 3 (.seq (.seq mcXZ2 mcXZ2) (.par .id1 .CH))
        (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02
          (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))))))) := by
      unfold mcXZ2 chain
      have a0 := r_seq_assoc (R := R) hh (.seq hh (.seq hz (.seq hh hz))) (.seq hh (.seq hz (.seq hh hz)))
      have a1 := r_seq_assoc (R := R) (.seq (.seq hh (.seq hz (.seq hh hz))) hh) (.seq hz (.seq hh hz)) hh
      have a2 := r_seq_assoc (R := R) (.seq (.seq hh (.seq hz (.seq hh hz))) hh) (.seq hh hz) hz
      have a3 := r_seq_assoc (R := R) (.seq (.seq hh (.seq hz (.seq hh hz))) hh) hz hh
      have b1 := r_seq_assoc (R := R) hh (.seq hz (.seq hh hz)) hh
      have b2 := r_seq_assoc (R := R) hh (.seq hh hz) hz
      have b3 := r_seq_assoc (R := R) hh hz hh
      have hmid := r_trans b1 (r_seq_right hh (r_trans b2 (r_seq_right hz b3)))
      exact r_trans a0 (r_trans a1 (r_seq_right hh (r_trans a2 (r_seq_right hz
        (r_trans a3 (r_seq_right hh (r_seq_right hz hmid)))))))
    exact r_trans hL (r_symm hR)
  exact r_trans (r_seq_right hh (r_symm hmc_sq)) (r_trans hslide (r_seq_left hh hmcXZ_sq))

/-- **Redundancy of Eq `(12)`**: `(id1 ⊗ CZ) ∘ (CZ ⊗ id1) = (CZ ⊗ id1) ∘ (id1 ⊗ CZ)`
follows purely from `PROP + (4) + (5) + (9) + (15)`! -/
theorem derive_eq12
    (heq4 : R 2 (chain 2 [.CZ, .CZ]) (idN 2))
    (heq5 : R 2 (chain 2 [.CH, .CH]) (idN 2))
    (heq9 : R 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ]))
    (heq15 : R 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (.par .CZ .id1)) :
    R 3 (chain 3 [.par .CZ .id1, .par .id1 .CZ]) (chain 3 [.par .id1 .CZ, .par .CZ .id1]) := by
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using heq4
  have hCH : R 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using heq5
  have h9 : R 2 (.seq .swap .CZ) (.seq .CZ .swap) := by simpa [chain] using heq9
  have hsw_CZ : R 2 (conj .swap .CZ) .CZ := r_conj_of_comm_invol r_swap_invol (r_symm h9)
  have hCZ01 : R 3 (.seq (.par .CZ .id1) (.par .CZ .id1)) (idN 3) := r_par_id1_invol hCZ
  have hCH12 : R 3 (.seq (.par .id1 .CH) (.par .id1 .CH)) (idN 3) := r_id1_par_invol hCH
  have hCZ02 : R 3 (.seq CZ_02 CZ_02) (idN 3) := by
    unfold CZ_02 chain; exact r_conj_invol r_id1_swap_invol hCZ01
  have hmc_inv1 : R 3 (.seq mcZX2 mcXZ2) (idN 3) := by
    unfold mcZX2 mcXZ2 chain; exact r_alt4_inv hCZ02 hCH12
  have hmc_sq : R 3 (.seq mcZX2 mcZX2) (.par .CZ .id1) := by
    have h15 : R 3
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
          (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))))))
        (.par .CZ .id1) := by simpa [chain] using heq15
    have hreassoc : R 3 (.seq mcZX2 mcZX2)
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
          (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH)))))))) := by
      unfold mcZX2 chain
      have hz := hasType_CZ_02
      have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
      have t1 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hh (.seq hz hh)) hz
      have t2 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hz hh) hh
      have t3 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) hh hz
      exact r_trans t1 (r_seq_right hz (r_trans t2 (r_seq_right hh t3)))
    exact r_trans hreassoc h15
  have hmcXZ_sq : R 3 (.seq mcXZ2 mcXZ2) (.par .CZ .id1) := by
    have h1 : R 3 (.seq (.par .CZ .id1) (.seq mcXZ2 mcXZ2)) (idN 3) :=
      r_trans (r_seq_left (.seq hasType_mcXZ2 hasType_mcXZ2) (r_symm hmc_sq))
        (r_trans (r_seq_assoc (.seq hasType_mcXZ2 hasType_mcXZ2) hasType_mcZX2 hasType_mcZX2)
          (r_trans (r_seq_right hasType_mcZX2
            (r_trans (r_symm (r_seq_assoc hasType_mcXZ2 hasType_mcXZ2 hasType_mcZX2))
              (r_trans (r_seq_left hasType_mcXZ2 hmc_inv1) (r_id_left hasType_mcXZ2))))
            hmc_inv1))
    exact r_cancel_left_invol hCZ01 (r_trans h1 (r_symm hCZ01))
  -- First prove CZ_02 commutes with CZ ⊗ id1 (same sliding trick as Eq (13)!):
  have hCZ02_comm_CZ01 : R 3 (.seq CZ_02 (.par .CZ .id1)) (.seq (.par .CZ .id1) CZ_02) := by
    have hz := hasType_CZ_02
    have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
    have hslide : R 3 (.seq CZ_02 (.seq mcXZ2 mcXZ2)) (.seq (.seq mcZX2 mcZX2) CZ_02) := by
      have hL : R 3 (.seq CZ_02 (.seq mcXZ2 mcXZ2))
          (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
            (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) CZ_02)))))))) := by
        unfold mcXZ2 chain
        have t1 := r_seq_assoc (R := R) (.seq hh (.seq hz (.seq hh hz))) (.seq hz (.seq hh hz)) hh
        have t2 := r_seq_assoc (R := R) (.seq hh (.seq hz (.seq hh hz))) (.seq hh hz) hz
        have t3 := r_seq_assoc (R := R) (.seq hh (.seq hz (.seq hh hz))) hz hh
        exact r_seq_right hz (r_trans t1 (r_seq_right hh (r_trans t2 (r_seq_right hz t3))))
      have hR : R 3 (.seq (.seq mcZX2 mcZX2) CZ_02)
          (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
            (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) CZ_02)))))))) := by
        unfold mcZX2 chain
        have a0 := r_seq_assoc (R := R) hz (.seq hz (.seq hh (.seq hz hh))) (.seq hz (.seq hh (.seq hz hh)))
        have a1 := r_seq_assoc (R := R) (.seq (.seq hz (.seq hh (.seq hz hh))) hz) (.seq hh (.seq hz hh)) hz
        have a2 := r_seq_assoc (R := R) (.seq (.seq hz (.seq hh (.seq hz hh))) hz) (.seq hz hh) hh
        have a3 := r_seq_assoc (R := R) (.seq (.seq hz (.seq hh (.seq hz hh))) hz) hh hz
        have b1 := r_seq_assoc (R := R) hz (.seq hh (.seq hz hh)) hz
        have b2 := r_seq_assoc (R := R) hz (.seq hz hh) hh
        have b3 := r_seq_assoc (R := R) hz hh hz
        have hmid := r_trans b1 (r_seq_right hz (r_trans b2 (r_seq_right hh b3)))
        exact r_trans a0 (r_trans a1 (r_seq_right hz (r_trans a2 (r_seq_right hh
          (r_trans a3 (r_seq_right hz (r_seq_right hh hmid)))))))
      exact r_trans hL (r_symm hR)
    exact r_trans (r_seq_right hz (r_symm hmcXZ_sq)) (r_trans hslide (r_seq_left hz hmc_sq))
  -- Now conjugate CZ_02 ∘ (CZ ⊗ id1) = (CZ ⊗ id1) ∘ CZ_02 by (swap ⊗ id1)!
  change R 3 (.seq (.par .id1 .CZ) (.par .CZ .id1)) (.seq (.par .CZ .id1) (.par .id1 .CZ))
  have hcz_fix : R 3 (conj (.par .swap .id1) (.par .CZ .id1)) (.par .CZ .id1) :=
    r_trans (r_seq_right (.par .swap .id1) (r_par_id1_seq .swap .CZ))
      (r_trans (r_par_id1_seq (.seq .CZ .swap) .swap) (r_par_cong hsw_CZ (r_refl .id1)))
  have hconj := r_conj_comm r_swap_id1_invol hCZ02_comm_CZ01
  exact r_trans (r_seq_cong (r_symm hcz_fix) (r_symm r_swap_id1_conj_CZ_02))
    (r_trans hconj (r_seq_cong r_swap_id1_conj_CZ_02 hcz_fix))

/-- **Redundancy of Eq `(16)`**: `CZ_W02` commutes with `(id1 ⊗ CH) ∘ CZ_02 ∘ (id1 ⊗ CH)`
follows purely from `PROP + (1) + (2) + (4) + (6) + (9) + (10) + (12) + (14)`! -/
theorem derive_eq16
    (heq1 : R 1 (chain 1 [.H, .H]) .id1)
    (heq2 : R 1 (chain 1 [.Z, .Z]) .id1)
    (heq4 : R 2 (chain 2 [.CZ, .CZ]) (idN 2))
    (heq6 : R 2 (chain 2 [.CZ, CZ_top_white]) (.par .id1 .Z))
    (heq9 : R 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ]))
    (heq10 : R 2 (chain 2 [.CH, CZ_top_white]) (chain 2 [CZ_top_white, .CH]))
    (heq12 : R 3 (chain 3 [.par .CZ .id1, .par .id1 .CZ]) (chain 3 [.par .id1 .CZ, .par .CZ .id1]))
    (heq14 : R 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ])) :
    R 3
      (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02]) := by
  have hH1 : R 1 (.seq .H .H) .id1 := by simpa [chain] using heq1
  have hZ1 : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using heq2
  have hX1 : R 1 (.seq X X) .id1 := by
    unfold X chain
    have s1 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) (.seq .Z .H) .H
    have s2 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) .H .Z
    have s4 : R 1 (.seq .H (.seq .H (.seq .Z .H))) (.seq .Z .H) :=
      r_trans (r_symm (r_seq_assoc (.seq .Z .H) .H .H))
        (r_trans (r_seq_left (.seq .Z .H) hH1)
          (r_prop (.trans (.seq_cong (.refl (.seq .Z .H)) (.symm (.empty_left .id1))) (.id_left (.seq .Z .H)))))
    have s5 : R 1 (.seq .Z (.seq .Z .H)) .H :=
      r_trans (r_symm (r_seq_assoc .H .Z .Z))
        (r_trans (r_seq_left .H hZ1)
          (r_prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H))))
    exact r_trans s1 (r_trans (r_seq_right .H (r_trans s2 (r_trans (r_seq_right .Z s4) s5))) hH1)
  have hX0 : R 2 (.seq (.par X .id1) (.par X .id1)) (idN 2) := r_par_top_invol hX1
  have hZ1_2 : R 2 (.seq (.par .id1 .Z) (.par .id1 .Z)) (idN 2) := r_par_bot_invol hZ1
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using heq4
  have hCZtw : R 2 (.seq CZ_top_white CZ_top_white) (idN 2) := r_conj_invol hX0 hCZ
  have h6 : R 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by simpa [chain] using heq6
  have h9 : R 2 (.seq .swap .CZ) (.seq .CZ .swap) := by simpa [chain] using heq9
  have hsw_CZ : R 2 (conj .swap .CZ) .CZ := r_conj_of_comm_invol r_swap_invol (r_symm h9)
  have h10 : R 2 (.seq CZ_top_white .CH) (.seq .CH CZ_top_white) := by simpa [chain] using heq10
  have h12 : R 3 (.seq (.par .id1 .CZ) (.par .CZ .id1)) (.seq (.par .CZ .id1) (.par .id1 .CZ)) := by
    simpa [chain] using heq12
  have hCZ_comm_CZtw : R 2 (.seq CZ_top_white .CZ) (.seq .CZ CZ_top_white) :=
    r_comm_of_invol_prod hCZtw hCZ (r_trans (r_seq_cong h6 h6) hZ1_2)
  -- 3-qubit commutators for W = CZ_W02:
  have hCZ01 : R 3 (.seq (.par .CZ .id1) (.par .CZ .id1)) (idN 3) := r_par_id1_invol hCZ
  have hCZ02 : R 3 (.seq CZ_02 CZ_02) (idN 3) := by
    unfold CZ_02 chain; exact r_conj_invol r_id1_swap_invol hCZ01
  -- (a) W commutes with CZ_02:
  have hW_CZ02 : R 3 (.seq CZ_W02 CZ_02) (.seq CZ_02 CZ_W02) := by
    have h1 : R 3 (.seq (.par CZ_top_white .id1) (.par .CZ .id1))
        (.seq (.par .CZ .id1) (.par CZ_top_white .id1)) :=
      r_trans (r_par_id1_seq .CZ hasType_CZ_top_white)
        (r_trans (r_par_cong hCZ_comm_CZtw (r_refl .id1))
          (r_symm (r_par_id1_seq hasType_CZ_top_white .CZ)))
    unfold CZ_W02 CZ_02 chain
    exact r_conj_comm r_id1_swap_invol h1
  -- (b) W commutes with CH_02 (from Eq (10) conjugated by id1 ⊗ swap):
  have hW_CH02 : R 3 (.seq CZ_W02 CH_02) (.seq CH_02 CZ_W02) := by
    have h1 : R 3 (.seq (.par CZ_top_white .id1) (.par .CH .id1))
        (.seq (.par .CH .id1) (.par CZ_top_white .id1)) :=
      r_trans (r_par_id1_seq .CH hasType_CZ_top_white)
        (r_trans (r_par_cong h10 (r_refl .id1))
          (r_symm (r_par_id1_seq hasType_CZ_top_white .CH)))
    unfold CZ_W02 CH_02 chain
    exact r_conj_comm r_id1_swap_invol h1
  -- (c) W commutes with id1 ⊗ CZ (conjugate Eq (12) by id1 ⊗ swap, then by X ⊗ idN 2):
  have hW_CZ12 : R 3 (.seq CZ_W02 (.par .id1 .CZ)) (.seq (.par .id1 .CZ) CZ_W02) := by
    -- First CZ_02 commutes with id1 ⊗ CZ (conjugate Eq (12) by id1 ⊗ swap):
    have hCZ02_CZ12 : R 3 (.seq CZ_02 (.par .id1 .CZ)) (.seq (.par .id1 .CZ) CZ_02) := by
      have hfix : R 3 (conj (.par .id1 .swap) (.par .id1 .CZ)) (.par .id1 .CZ) :=
        r_trans (r_seq_right (.par .id1 .swap) (r_id1_par_seq .swap .CZ))
          (r_trans (r_id1_par_seq (.seq .CZ .swap) .swap) (r_par_cong (r_refl .id1) hsw_CZ))
      have hc := r_conj_comm r_id1_swap_invol h12
      exact r_trans (r_seq_cong (r_symm hfix) (r_refl hasType_CZ_02))
        (r_trans (r_symm hc) (r_seq_cong (r_refl hasType_CZ_02) hfix))
    -- Conjugate by X ⊗ idN 2 (which fixes id1 ⊗ CZ and sends CZ_02 to CZ_W02!):
    have hX0_3 : R 3 (.seq (.par X (idN 2)) (.par X (idN 2))) (idN 3) :=
      r_trans (r_par_idN_right_seq hasType_X hasType_X)
        (r_trans (r_par_cong hX1 (r_refl (hasType_idN 2)))
          (r_trans (r_par_cong (r_prop (.symm (.empty_left .id1))) (r_refl (hasType_idN 2)))
            (r_prop (prop_idN_add 1 2))))
    have hX0_fix_CZ12 : R 3 (conj (.par X (idN 2)) (.par .id1 .CZ)) (.par .id1 .CZ) := by
      have h1 : R 3 (.par .id1 .CZ) (.par (idN 1) .CZ) :=
        r_par_cong (r_prop (.symm (.empty_left .id1))) (r_refl .CZ)
      have hcomm : R 3 (.seq (.par .id1 .CZ) (.par X (idN 2)))
          (.seq (.par X (idN 2)) (.par .id1 .CZ)) :=
        r_trans (r_seq_left (.par hasType_X (hasType_idN 2)) h1)
          (r_trans (r_symm (r_par_disjoint_comm hasType_X .CZ))
            (r_seq_right (.par hasType_X (hasType_idN 2)) (r_symm h1)))
      exact r_conj_of_comm_invol hX0_3 hcomm
    have hX0_fix_sw12 : R 3 (conj (.par X (idN 2)) (.par .id1 .swap)) (.par .id1 .swap) := by
      have h1 : R 3 (.par .id1 .swap) (.par (idN 1) .swap) :=
        r_par_cong (r_prop (.symm (.empty_left .id1))) (r_refl .swap)
      have hcomm : R 3 (.seq (.par .id1 .swap) (.par X (idN 2)))
          (.seq (.par X (idN 2)) (.par .id1 .swap)) :=
        r_trans (r_seq_left (.par hasType_X (hasType_idN 2)) h1)
          (r_trans (r_symm (r_par_disjoint_comm hasType_X .swap))
            (r_seq_right (.par hasType_X (hasType_idN 2)) (r_symm h1)))
      exact r_conj_of_comm_invol hX0_3 hcomm
    have hX0_eq : R 3 (.par X (idN 2)) (.par (.par X .id1) .id1) :=
      r_trans (r_par_cong (r_refl hasType_X) (r_prop (.par_cong (.empty_left .id1) (.refl .id1))))
        (r_prop (.symm (.par_assoc hasType_X .id1 .id1)))
    have hX0_CZ01 : R 3 (conj (.par X (idN 2)) (.par .CZ .id1)) (.par CZ_top_white .id1) :=
      r_trans (r_conj_congr hX0_eq (r_refl (.par .CZ .id1)))
        (r_trans (r_seq_right (.par (.par hasType_X .id1) .id1) (r_par_id1_seq (.par hasType_X .id1) .CZ))
          (r_par_id1_seq (.seq .CZ (.par hasType_X .id1)) (.par hasType_X .id1)))
    have hX0_CZ02 : R 3 (conj (.par X (idN 2)) CZ_02) CZ_W02 := by
      unfold CZ_02 CZ_W02 chain
      have hsw : HasType (.par .id1 .swap) 3 := .par .id1 .swap
      have hcz : HasType (.par .CZ .id1) 3 := .par .CZ .id1
      have s1 := r_symm (r_conj_seq hsw (.seq hcz hsw) hX0_3)
      have s2 := r_symm (r_conj_seq hcz hsw hX0_3)
      exact r_trans s1 (r_seq_cong (r_trans s2 (r_seq_cong hX0_fix_sw12 hX0_CZ01)) hX0_fix_sw12)
    have hconj := r_conj_comm hX0_3 hCZ02_CZ12
    exact r_trans (r_seq_cong (r_symm hX0_fix_CZ12) (r_symm hX0_CZ02))
      (r_trans hconj (r_seq_cong hX0_CZ02 hX0_fix_CZ12))
  -- (d) Therefore W commutes with mcZX2 = (id1 ⊗ CZ) ∘ CH_02 ∘ (id1 ⊗ CZ) ∘ CH_02 (by Eq (14))!
  have h14 : R 3 mcZX2 (.seq (.par .id1 .CZ) (.seq CH_02 (.seq (.par .id1 .CZ) CH_02))) := by
    simpa [mcZX2, chain] using heq14
  have hW_mcZX2 : R 3 (.seq CZ_W02 mcZX2) (.seq mcZX2 CZ_W02) := by
    set D := Circ.par .id1 .CZ
    set E := CH_02
    have hD : HasType D 3 := .par .id1 .CZ
    have hE : HasType E 3 := hasType_CH_02
    have hW : HasType CZ_W02 3 := hasType_CZ_W02
    have hDE : R 3 (.seq CZ_W02 (.seq D E)) (.seq (.seq D E) CZ_W02) :=
      r_trans (r_symm (r_seq_assoc hE hD hW))
        (r_trans (r_seq_left hE hW_CZ12)
          (r_trans (r_seq_assoc hE hW hD)
            (r_trans (r_seq_right hD hW_CH02) (r_symm (r_seq_assoc hW hE hD)))))
    have hDEDE : R 3 (.seq CZ_W02 (.seq D (.seq E (.seq D E))))
        (.seq (.seq D (.seq E (.seq D E))) CZ_W02) := by
      have hre : R 3 (.seq D (.seq E (.seq D E))) (.seq (.seq D E) (.seq D E)) :=
        r_symm (r_seq_assoc (.seq hD hE) hE hD)
      exact r_trans (r_seq_right hW hre)
        (r_trans (r_symm (r_seq_assoc (.seq hD hE) (.seq hD hE) hW))
          (r_trans (r_seq_left (.seq hD hE) hDE)
            (r_trans (r_seq_assoc (.seq hD hE) hW (.seq hD hE))
              (r_trans (r_seq_right (.seq hD hE) hDE)
                (r_trans (r_symm (r_seq_assoc hW (.seq hD hE) (.seq hD hE)))
                  (r_seq_left hW (r_symm hre)))))))
    exact r_trans (r_seq_right hW h14) (r_trans hDEDE (r_seq_left hW (r_symm h14)))
  -- (e) Cancel leading CZ_02 from mcZX2 = CZ_02 ∘ [(id1 ⊗ CH) ∘ CZ_02 ∘ (id1 ⊗ CH)]!
  set A := Circ.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))
  have hA : HasType A 3 := .seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH))
  have hW : HasType CZ_W02 3 := hasType_CZ_W02
  have hA_comm : R 3 (.seq A CZ_W02) (.seq CZ_W02 A) := by
    have h1 : R 3 (.seq CZ_02 (.seq A CZ_W02)) (.seq CZ_02 (.seq CZ_W02 A)) :=
      r_trans (r_symm (r_seq_assoc hW hA hasType_CZ_02))
        (r_trans (r_symm hW_mcZX2)
          (r_trans (r_symm (r_seq_assoc hA hasType_CZ_02 hW))
            (r_trans (r_seq_left hA hW_CZ02) (r_seq_assoc hA hW hasType_CZ_02))))
    exact r_cancel_left_invol hCZ02 h1
  -- Match exact chain association of Eq (16)!
  change R 3 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) CZ_W02)))
    (.seq CZ_W02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))
  have hre : R 3 (.seq A CZ_W02)
      (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) CZ_W02))) :=
    r_trans (r_seq_assoc hW (.seq hasType_CZ_02 (.par .id1 .CH)) (.par .id1 .CH))
      (r_seq_right (.par .id1 .CH) (r_seq_assoc hW (.par .id1 .CH) hasType_CZ_02))
  exact r_trans (r_symm hre) hA_comm

end GenericPROP

/-! ### Part 3: The 13-Axiom Plain-PROP Presentation `QCEqvP13` -/

/-- The reduced plain-PROP equational theory `P13` obtained from `QCEqv` by dropping the 5
redundant axioms `(4)`, `(9)`, `(12)`, `(13)`, `(16)`. -/
inductive QCEqvP13 : ℕ → Circ → Circ → Prop where
  | prop {n c1 c2} : PROPEqv n c1 c2 → QCEqvP13 n c1 c2
  | symm {n c1 c2} : QCEqvP13 n c1 c2 → QCEqvP13 n c2 c1
  | trans {n c1 c2 c3} : QCEqvP13 n c1 c2 → QCEqvP13 n c2 c3 → QCEqvP13 n c1 c3
  | seq_cong {n c1 c1' c2 c2'} :
      QCEqvP13 n c1 c1' → QCEqvP13 n c2 c2' → QCEqvP13 n (.seq c2 c1) (.seq c2' c1')
  | par_cong {n1 n2 c1 c1' c2 c2'} :
      QCEqvP13 n1 c1 c1' → QCEqvP13 n2 c2 c2' → QCEqvP13 (n1 + n2) (.par c1 c2) (.par c1' c2')
  | eq1 : QCEqvP13 1 (chain 1 [.H, .H]) .id1
  | eq2 : QCEqvP13 1 (chain 1 [.Z, .Z]) .id1
  | eq3 : QCEqvP13 1 (power 1 (chain 1 [.H, .Z]) 8) .id1
  | eq5 : QCEqvP13 2 (chain 2 [.CH, .CH]) (idN 2)
  | eq6 : QCEqvP13 2 (chain 2 [.CZ, CZ_top_white]) (.par .id1 .Z)
  | eq7 : QCEqvP13 2 (chain 2 [.CH, CH_top_white]) (.par .id1 .H)
  | eq8 : QCEqvP13 2 .swap (chain 2 [.CZ, .par .H .H, .CZ, .par .H .H, .CZ, .par .H .H])
  | eq10 : QCEqvP13 2 (chain 2 [.CH, CZ_top_white]) (chain 2 [CZ_top_white, .CH])
  | eq11 : QCEqvP13 2
      (chain 2 [.CH, .par .H .id1, .par .Z .id1, .CH, .par .H .id1])
      (chain 2 [.par .H .id1, .par .Z .id1, .CH, .par .H .id1, .CH])
  | eq14 : QCEqvP13 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ])
  | eq15 : QCEqvP13 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (.par .CZ .id1)
  | eq17 : QCEqvP13 3
      (chain 3 [CZ_W02, .par .id1 .CH, .par .CH .id1, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, .par .CH .id1, .par .id1 .CH, CZ_W02])
  | eq18 : QCEqvP13 3
      (chain 3 [.par .CZ .id1, .par .id1 PP])
      (chain 3 [.par .id1 PP, .par .CH .id1])
  | eq19 (k : ℕ) (hk : 4 ≤ k) : QCEqvP13 (k + 1)
      (chain (k + 1) [.par (idN k) .Z, mcZ_anc k])
      (chain (k + 1) [mcZ_anc k, .par (idN k) .Z])

lemma QCEqvP13.toQCEqv {n c1 c2} (h : QCEqvP13 n c1 c2) : QCEqv n c1 c2 := by
  induction h with
  | prop hp => exact .prop hp
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
  | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
  | eq1 => exact .eq1
  | eq2 => exact .eq2
  | eq3 => exact .eq3
  | eq5 => exact .eq5
  | eq6 => exact .eq6
  | eq7 => exact .eq7
  | eq8 => exact .eq8
  | eq10 => exact .eq10
  | eq11 => exact .eq11
  | eq14 => exact .eq14
  | eq15 => exact .eq15
  | eq17 => exact .eq17
  | eq18 => exact .eq18
  | eq19 k hk => exact .eq19 k hk

instance : PROPTheory QCEqvP13 where
  prop := QCEqvP13.prop
  symm := QCEqvP13.symm
  trans := QCEqvP13.trans
  seq_cong := QCEqvP13.seq_cong
  par_cong := QCEqvP13.par_cong
  hasType_both h := h.toQCEqv.hasType_both

theorem p13_derives_eq9 :
    QCEqvP13 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ]) :=
  derive_eq9 QCEqvP13.eq1 QCEqvP13.eq8

theorem p13_derives_eq4 :
    QCEqvP13 2 (chain 2 [.CZ, .CZ]) (idN 2) :=
  derive_eq4 QCEqvP13.eq1 QCEqvP13.eq2 QCEqvP13.eq6 QCEqvP13.eq8

theorem p13_derives_eq13 :
    QCEqvP13 3 (chain 3 [.par .CZ .id1, .par .id1 .CH]) (chain 3 [.par .id1 .CH, .par .CZ .id1]) :=
  derive_eq13 p13_derives_eq4 QCEqvP13.eq5 QCEqvP13.eq15

theorem p13_derives_eq12 :
    QCEqvP13 3 (chain 3 [.par .CZ .id1, .par .id1 .CZ]) (chain 3 [.par .id1 .CZ, .par .CZ .id1]) :=
  derive_eq12 p13_derives_eq4 QCEqvP13.eq5 p13_derives_eq9 QCEqvP13.eq15

theorem p13_derives_eq16 :
    QCEqvP13 3
      (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02]) :=
  derive_eq16 QCEqvP13.eq1 QCEqvP13.eq2 p13_derives_eq4 QCEqvP13.eq6 p13_derives_eq9
    QCEqvP13.eq10 p13_derives_eq12 QCEqvP13.eq14

/-- **Theorem (Plain-PROP Redundancy)**: `QCEqvP13` (13 finite axioms + Eq `(19)`) is
equivalently complete to `QCEqv` (18 finite axioms + Eq `(19)`). -/
theorem qcEqvP13_iff_qcEqv {n c1 c2} : QCEqvP13 n c1 c2 ↔ QCEqv n c1 c2 := by
  constructor
  · exact QCEqvP13.toQCEqv
  · intro h
    induction h with
    | prop hp => exact .prop hp
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
    | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
    | eq1 => exact .eq1
    | eq2 => exact .eq2
    | eq3 => exact .eq3
    | eq4 => exact p13_derives_eq4
    | eq5 => exact .eq5
    | eq6 => exact .eq6
    | eq7 => exact .eq7
    | eq8 => exact .eq8
    | eq9 => exact p13_derives_eq9
    | eq10 => exact .eq10
    | eq11 => exact .eq11
    | eq12 => exact p13_derives_eq12
    | eq13 => exact p13_derives_eq13
    | eq14 => exact .eq14
    | eq15 => exact .eq15
    | eq16 => exact p13_derives_eq16
    | eq17 => exact .eq17
    | eq18 => exact .eq18
    | eq19 k hk => exact .eq19 k hk

/-! ### Part 4: Simplified 13-Axiom Presentation `QCEqvP13Prime` (`(11')` and `(18')`) -/

/-- The simplified 13-axiom plain-PROP equational theory `P13'`:
same axioms as `QCEqvP13`, except:
- `(11)` is replaced by `(11') : ((H ⊗ id1) ∘ CH)^4 = id1 ⊗ H`, and
- `(18)` (22 gates using `PP`) is replaced by `(18') : (CNOT ⊗ id1) ∘ (id1 ⊗ CH) ∘ (CNOT ⊗ id1) = CH_02 ∘ (id1 ⊗ CH)`. -/
inductive QCEqvP13Prime : ℕ → Circ → Circ → Prop where
  | prop {n c1 c2} : PROPEqv n c1 c2 → QCEqvP13Prime n c1 c2
  | symm {n c1 c2} : QCEqvP13Prime n c1 c2 → QCEqvP13Prime n c2 c1
  | trans {n c1 c2 c3} : QCEqvP13Prime n c1 c2 → QCEqvP13Prime n c2 c3 → QCEqvP13Prime n c1 c3
  | seq_cong {n c1 c1' c2 c2'} :
      QCEqvP13Prime n c1 c1' → QCEqvP13Prime n c2 c2' → QCEqvP13Prime n (.seq c2 c1) (.seq c2' c1')
  | par_cong {n1 n2 c1 c1' c2 c2'} :
      QCEqvP13Prime n1 c1 c1' → QCEqvP13Prime n2 c2 c2' →
      QCEqvP13Prime (n1 + n2) (.par c1 c2) (.par c1' c2')
  | eq1 : QCEqvP13Prime 1 (chain 1 [.H, .H]) .id1
  | eq2 : QCEqvP13Prime 1 (chain 1 [.Z, .Z]) .id1
  | eq3 : QCEqvP13Prime 1 (power 1 (chain 1 [.H, .Z]) 8) .id1
  | eq5 : QCEqvP13Prime 2 (chain 2 [.CH, .CH]) (idN 2)
  | eq6 : QCEqvP13Prime 2 (chain 2 [.CZ, CZ_top_white]) (.par .id1 .Z)
  | eq7 : QCEqvP13Prime 2 (chain 2 [.CH, CH_top_white]) (.par .id1 .H)
  | eq8 : QCEqvP13Prime 2 .swap (chain 2 [.CZ, .par .H .H, .CZ, .par .H .H, .CZ, .par .H .H])
  | eq10 : QCEqvP13Prime 2 (chain 2 [.CH, CZ_top_white]) (chain 2 [CZ_top_white, .CH])
  | eq11' : QCEqvP13Prime 2 (power 2 (chain 2 [.CH, .par .H .id1]) 4) (.par .id1 .H)
  | eq14 : QCEqvP13Prime 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ])
  | eq15 : QCEqvP13Prime 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (.par .CZ .id1)
  | eq17 : QCEqvP13Prime 3
      (chain 3 [CZ_W02, .par .id1 .CH, .par .CH .id1, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, .par .CH .id1, .par .id1 .CH, CZ_W02])
  | eq18' : QCEqvP13Prime 3
      (chain 3 [.par CNOT .id1, .par .id1 .CH, .par CNOT .id1])
      (chain 3 [.par .id1 .CH, CH_02])
  | eq19 (k : ℕ) (hk : 4 ≤ k) : QCEqvP13Prime (k + 1)
      (chain (k + 1) [.par (idN k) .Z, mcZ_anc k])
      (chain (k + 1) [mcZ_anc k, .par (idN k) .Z])

lemma QCEqvP13Prime.hasType_both {n c1 c2} (h : QCEqvP13Prime n c1 c2) :
    HasType c1 n ∧ HasType c2 n := by
  induction h with
  | prop hp => exact hp.hasType_both
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | seq_cong _ _ ih1 ih2 => exact ⟨.seq ih2.1 ih1.1, .seq ih2.2 ih1.2⟩
  | par_cong _ _ ih1 ih2 => exact ⟨.par ih1.1 ih2.1, .par ih1.2 ih2.2⟩
  | eq1 => exact QCEqv.eq1.hasType_both
  | eq2 => exact QCEqv.eq2.hasType_both
  | eq3 => exact QCEqv.eq3.hasType_both
  | eq5 => exact QCEqv.eq5.hasType_both
  | eq6 => exact QCEqv.eq6.hasType_both
  | eq7 => exact QCEqv.eq7.hasType_both
  | eq8 => exact QCEqv.eq8.hasType_both
  | eq10 => exact QCEqv.eq10.hasType_both
  | eq11' =>
    exact ⟨hasType_power (by unfold chain; exact .seq (.par .H .id1) .CH) 4, .par .id1 .H⟩
  | eq14 => exact QCEqv.eq14.hasType_both
  | eq15 => exact QCEqv.eq15.hasType_both
  | eq17 => exact QCEqv.eq17.hasType_both
  | eq18' =>
    refine ⟨?_, ?_⟩ <;> unfold chain
    · exact .seq (.par hasType_CNOT .id1) (.seq (.par .id1 .CH) (.par hasType_CNOT .id1))
    · exact .seq hasType_CH_02 (.par .id1 .CH)
  | eq19 k hk => exact (QCEqv.eq19 k hk).hasType_both

instance : PROPTheory QCEqvP13Prime where
  prop := QCEqvP13Prime.prop
  symm := QCEqvP13Prime.symm
  trans := QCEqvP13Prime.trans
  seq_cong := QCEqvP13Prime.seq_cong
  par_cong := QCEqvP13Prime.par_cong
  hasType_both := QCEqvP13Prime.hasType_both

lemma QCEqvP13Prime.refl {n : ℕ} {c : Circ} (hc : HasType c n) : QCEqvP13Prime n c c :=
  .prop (.refl hc)

/-! #### 4a: Generic Helpers for `(11) ↔ (11')` and `(18) ↔ (18')` -/

section GenericPrime

variable {R : ℕ → Circ → Circ → Prop} [PROPTheory R]

/-- Pure-PROP reassociation: `power 2 ((H⊗I) ∘ CH) 4 = u ∘ CH ∘ u ∘ CH` where `u = conj (H⊗I) CH`. -/
private lemma r_pow4_H_CH_eq_ucuc :
    let h := Circ.par .H .id1
    let u := conj h .CH
    R 2 (power 2 (chain 2 [.CH, h]) 4) (.seq u (.seq .CH (.seq u .CH))) := by
  intro h u
  have hh : HasType h 2 := .par .H .id1
  have hp : HasType (.seq h .CH) 2 := .seq hh .CH
  have h1 : R 2 (power 2 (.seq h .CH) 4) (.seq (.seq h .CH) (.seq (.seq h .CH) (.seq (.seq h .CH) (.seq h .CH)))) := by
    unfold power
    exact r_seq_right hp (r_seq_right hp (r_seq_right hp (r_id_right hp)))
  have h2 : R 2 (.seq (.seq h .CH) (.seq (.seq h .CH) (.seq (.seq h .CH) (.seq h .CH))))
      (.seq h (.seq .CH (.seq h (.seq .CH (.seq h (.seq .CH (.seq h .CH))))))) :=
    r_trans (r_seq_assoc (.seq hp (.seq hp hp)) .CH hh)
      (r_seq_right hh (r_seq_right .CH
        (r_trans (r_seq_assoc (.seq hp hp) .CH hh)
          (r_seq_right hh (r_seq_right .CH (r_seq_assoc hp .CH hh))))))
  have h3 : R 2 (.seq u (.seq .CH (.seq u .CH)))
      (.seq h (.seq .CH (.seq h (.seq .CH (.seq h (.seq .CH (.seq h .CH))))))) := by
    have a1 := r_seq_assoc (R := R) (.seq .CH (.seq (.seq hh (.seq .CH hh)) .CH)) (.seq .CH hh) hh
    have a2 := r_seq_assoc (R := R) (.seq .CH (.seq (.seq hh (.seq .CH hh)) .CH)) hh .CH
    have a3 := r_seq_assoc (R := R) .CH (.seq .CH hh) hh
    have a4 := r_seq_assoc (R := R) .CH hh .CH
    exact r_trans a1 (r_seq_right hh (r_trans a2 (r_seq_right .CH (r_seq_right hh
      (r_seq_right .CH (r_trans a3 (r_seq_right hh a4)))))))
  change R 2 (power 2 (.seq h .CH) 4) (.seq u (.seq .CH (.seq u .CH)))
  exact r_trans h1 (r_trans h2 (r_symm h3))

/-- Generic derivation of `conj (Z ⊗ id1) u = (id1 ⊗ H) ∘ u` where `u = conj (H ⊗ id1) CH`,
from `eq1`, `eq5`, `eq7`. -/
private lemma r_zuz_eq_h1u
    (heq1 : R 1 (chain 1 [.H, .H]) .id1)
    (heq5 : R 2 (chain 2 [.CH, .CH]) (idN 2))
    (heq7 : R 2 (chain 2 [.CH, CH_top_white]) (.par .id1 .H)) :
    let h := Circ.par .H .id1
    let u := conj h .CH
    R 2 (conj (.par .Z .id1) u) (.seq (.par .id1 .H) u) := by
  intro h u
  have hH1 : R 1 (.seq .H .H) .id1 := by simpa [chain] using heq1
  have hH0 : R 2 (.seq h h) (idN 2) := r_par_top_invol hH1
  have hCH : R 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using heq5
  have hu_invol : R 2 (.seq u u) (idN 2) := r_conj_invol hH0 hCH
  have h7 : R 2 (.seq CH_top_white .CH) (.par .id1 .H) := by simpa [chain] using heq7
  have hh : HasType h 2 := .par .H .id1
  have hz : HasType (.par .Z .id1) 2 := .par .Z .id1
  have hu : HasType u 2 := hasType_conj hh .CH
  have hHXH : R 1 (conj .H X) .Z := by
    unfold X chain
    have a1 := r_seq_assoc (R := R) .H (.seq .Z .H) .H
    have a2 : R 1 (.seq .H (.seq .H (.seq (.seq .Z .H) .H))) (.seq (.seq .Z .H) .H) :=
      r_trans (r_symm (r_seq_assoc (.seq (.seq .Z .H) .H) .H .H))
        (r_trans (r_seq_left (.seq (.seq .Z .H) .H) hH1)
          (r_prop (.trans (.seq_cong (.refl (.seq (.seq .Z .H) .H)) (.symm (.empty_left .id1)))
            (.id_left (.seq (.seq .Z .H) .H)))))
    have a3 : R 1 (.seq (.seq .Z .H) .H) .Z :=
      r_trans (r_seq_assoc .H .H .Z)
        (r_trans (r_seq_right .Z hH1)
          (r_prop (.trans (.seq_cong (.symm (.empty_left .id1)) (.refl .Z)) (.id_right .Z))))
    exact r_trans (r_seq_right .H a1) (r_trans a2 a3)
  have hHX0 : R 2 (conj h (.par X .id1)) (.par .Z .id1) :=
    r_trans (r_seq_right hh (r_par_seq_top hasType_X .H))
      (r_trans (r_par_seq_top .H (.seq hasType_X .H)) (r_par_cong hHXH (r_refl .id1)))
  have hconj_CHtw : R 2 (conj h CH_top_white) (conj (.par .Z .id1) u) := by
    unfold CH_top_white chain
    have s1 := r_symm (r_conj_seq (.par hasType_X .id1) (.seq .CH (.par hasType_X .id1)) hH0)
    have s2 := r_symm (r_conj_seq .CH (.par hasType_X .id1) hH0)
    exact r_trans s1 (r_seq_cong (r_trans s2 (r_seq_cong hHX0 (r_refl hu))) hHX0)
  have h1 : R 2 (.seq (conj (.par .Z .id1) u) u) (.par .id1 .H) :=
    r_trans (r_seq_cong (r_refl hu) (r_symm hconj_CHtw))
      (r_trans (r_conj_seq hasType_CH_top_white .CH hH0)
        (r_trans (r_conj_eq hh h7) (r_conj_of_comm_invol hH0 (r_symm (r_par_comm_11 .H .H)))))
  exact (r_mul_invol_right_iff (hasType_conj hz hu) (.par .id1 .H) hu_invol).mp h1

/-- Generic derivation: `id1 ⊗ H` commutes with `u = conj (H ⊗ id1) CH` from `eq1, eq2, eq5, eq7`. -/
private lemma r_h1_comm_u
    (heq1 : R 1 (chain 1 [.H, .H]) .id1)
    (heq2 : R 1 (chain 1 [.Z, .Z]) .id1)
    (heq5 : R 2 (chain 2 [.CH, .CH]) (idN 2))
    (heq7 : R 2 (chain 2 [.CH, CH_top_white]) (.par .id1 .H)) :
    let u := conj (.par .H .id1) .CH
    R 2 (.seq (.par .id1 .H) u) (.seq u (.par .id1 .H)) := by
  intro u
  have hH1 : R 1 (.seq .H .H) .id1 := by simpa [chain] using heq1
  have hZ1 : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using heq2
  have hX1 : R 1 (.seq X X) .id1 := by
    unfold X chain
    have s1 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) (.seq .Z .H) .H
    have s2 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) .H .Z
    have s4 : R 1 (.seq .H (.seq .H (.seq .Z .H))) (.seq .Z .H) :=
      r_trans (r_symm (r_seq_assoc (.seq .Z .H) .H .H))
        (r_trans (r_seq_left (.seq .Z .H) hH1)
          (r_prop (.trans (.seq_cong (.refl (.seq .Z .H)) (.symm (.empty_left .id1))) (.id_left (.seq .Z .H)))))
    have s5 : R 1 (.seq .Z (.seq .Z .H)) .H :=
      r_trans (r_symm (r_seq_assoc .H .Z .Z))
        (r_trans (r_seq_left .H hZ1)
          (r_prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H))))
    exact r_trans s1 (r_trans (r_seq_right .H (r_trans s2 (r_trans (r_seq_right .Z s4) s5))) hH1)
  have hH0 : R 2 (.seq (.par .H .id1) (.par .H .id1)) (idN 2) := r_par_top_invol hH1
  have hH1_2 : R 2 (.seq (.par .id1 .H) (.par .id1 .H)) (idN 2) := r_par_bot_invol hH1
  have hX0 : R 2 (.seq (.par X .id1) (.par X .id1)) (idN 2) := r_par_top_invol hX1
  have hCH : R 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using heq5
  have hCHtw : R 2 (.seq CH_top_white CH_top_white) (idN 2) := r_conj_invol hX0 hCH
  have h7 : R 2 (.seq CH_top_white .CH) (.par .id1 .H) := by simpa [chain] using heq7
  have hcomm_CHtw : R 2 (.seq CH_top_white .CH) (.seq .CH CH_top_white) :=
    r_comm_of_invol_prod hCHtw hCH (r_trans (r_seq_cong h7 h7) hH1_2)
  have hH1_CH : R 2 (.seq (.par .id1 .H) .CH) (.seq .CH (.par .id1 .H)) :=
    r_trans (r_seq_left .CH (r_symm h7))
      (r_trans (r_seq_assoc .CH .CH hasType_CH_top_white)
        (r_trans (r_seq_right hasType_CH_top_white (r_symm (r_refl (.seq .CH .CH))))
          (r_trans (r_symm (r_seq_assoc .CH .CH hasType_CH_top_white))
            (r_trans (r_seq_left .CH hcomm_CHtw)
              (r_trans (r_seq_assoc .CH hasType_CH_top_white .CH)
                (r_seq_right .CH h7))))))
  have hH1_fix : R 2 (conj (.par .H .id1) (.par .id1 .H)) (.par .id1 .H) :=
    r_conj_of_comm_invol hH0 (r_symm (r_par_comm_11 .H .H))
  have hc := r_conj_comm hH0 hH1_CH
  exact r_trans (r_seq_cong (r_refl (hasType_conj (.par .H .id1) .CH)) (r_symm hH1_fix))
    (r_trans hc (r_seq_cong hH1_fix (r_refl (hasType_conj (.par .H .id1) .CH))))

/-- Generic equivalence between Eq `(11)` and `conj CH u = conj (Z ⊗ id1) u`
(where `u = conj (H ⊗ id1) CH`), given `eq1, eq2, eq5` and `[Z ⊗ id1, CH] = 1`. -/
private lemma r_eq11_iff_cuc_eq_zuz
    (heq1 : R 1 (chain 1 [.H, .H]) .id1)
    (heq2 : R 1 (chain 1 [.Z, .Z]) .id1)
    (heq5 : R 2 (chain 2 [.CH, .CH]) (idN 2))
    (hZ0_CH : R 2 (.seq (.par .Z .id1) .CH) (.seq .CH (.par .Z .id1))) :
    let h := Circ.par .H .id1
    let z := Circ.par .Z .id1
    let u := conj h .CH
    R 2 (chain 2 [.CH, h, z, .CH, h]) (chain 2 [h, z, .CH, h, .CH]) ↔
    R 2 (conj .CH u) (conj z u) := by
  intro h z u
  have hH1 : R 1 (.seq .H .H) .id1 := by simpa [chain] using heq1
  have hZ1 : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using heq2
  have hH0 : R 2 (.seq h h) (idN 2) := r_par_top_invol hH1
  have hZ0 : R 2 (.seq z z) (idN 2) := r_par_top_invol hZ1
  have hCH : R 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using heq5
  have hh : HasType h 2 := .par .H .id1
  have hz : HasType z 2 := .par .Z .id1
  have hu : HasType u 2 := hasType_conj hh .CH
  have hLHS : R 2 (.seq z (.seq h (.seq (.seq (chain 2 [.CH, h, z, .CH, h]) h) .CH))) (conj .CH u) := by
    change R 2 (.seq z (.seq h (.seq (.seq (.seq h (.seq .CH (.seq z (.seq h .CH)))) h) .CH))) (conj .CH u)
    have a1 : R 2 (.seq (.seq h (.seq .CH (.seq z (.seq h .CH)))) h)
        (.seq h (.seq .CH (.seq z u))) :=
      r_trans (r_seq_assoc hh (.seq .CH (.seq hz (.seq hh .CH))) hh)
        (r_seq_right hh (r_trans (r_seq_assoc hh (.seq hz (.seq hh .CH)) .CH)
          (r_seq_right .CH (r_trans (r_seq_assoc hh (.seq hh .CH) hz)
            (r_seq_right hz (r_seq_assoc hh .CH hh))))))
    have a2 : R 2 (.seq h (.seq (.seq h (.seq .CH (.seq z u))) .CH))
        (.seq .CH (.seq z (.seq u .CH))) :=
      r_trans (r_seq_right hh (r_seq_assoc .CH (.seq .CH (.seq hz hu)) hh))
        (r_trans (r_invol_cancel_left (.seq (.seq .CH (.seq hz hu)) .CH) hH0)
          (r_trans (r_seq_assoc .CH (.seq hz hu) .CH)
            (r_seq_right .CH (r_seq_assoc .CH hu hz))))
    have a3 : R 2 (.seq .CH (.seq z (.seq u .CH))) (.seq z (conj .CH u)) :=
      r_trans (r_symm (r_seq_assoc (.seq hu .CH) hz .CH))
        (r_trans (r_seq_left (.seq hu .CH) (r_symm hZ0_CH))
          (r_seq_assoc (.seq hu .CH) .CH hz))
    exact r_trans (r_seq_right hz (r_seq_right hh (r_seq_left .CH a1)))
      (r_trans (r_seq_right hz a2)
        (r_trans (r_seq_right hz a3) (r_invol_cancel_left (hasType_conj .CH hu) hZ0)))
  have hRHS : R 2 (.seq z (.seq h (.seq (.seq (chain 2 [h, z, .CH, h, .CH]) h) .CH))) (conj z u) := by
    change R 2 (.seq z (.seq h (.seq (.seq (.seq .CH (.seq h (.seq .CH (.seq z h)))) h) .CH))) (conj z u)
    have b1 : R 2 (.seq (.seq .CH (.seq h (.seq .CH (.seq z h)))) h)
        (.seq .CH (.seq h (.seq .CH z))) :=
      r_trans (r_seq_assoc hh (.seq hh (.seq .CH (.seq hz hh))) .CH)
        (r_seq_right .CH (r_trans (r_seq_assoc hh (.seq .CH (.seq hz hh)) hh)
          (r_seq_right hh (r_trans (r_seq_assoc hh (.seq hz hh) .CH)
            (r_seq_right .CH (r_invol_cancel_right hz hH0))))))
    have b2 : R 2 (.seq h (.seq (.seq .CH (.seq h (.seq .CH z))) .CH))
        (.seq u (.seq .CH (.seq z .CH))) :=
      r_trans (r_seq_right hh (r_trans (r_seq_assoc .CH (.seq hh (.seq .CH hz)) .CH)
        (r_seq_right .CH (r_trans (r_seq_assoc .CH (.seq .CH hz) hh)
          (r_seq_right hh (r_seq_assoc .CH hz .CH))))))
        (r_trans (r_seq_right hh (r_symm (r_seq_assoc (.seq .CH (.seq hz .CH)) hh .CH)))
          (r_symm (r_seq_assoc (.seq .CH (.seq hz .CH)) (.seq .CH hh) hh)))
    have b3 : R 2 (.seq .CH (.seq z .CH)) z :=
      r_trans (r_seq_right .CH hZ0_CH) (r_invol_cancel_left hz hCH)
    exact r_trans (r_seq_right hz (r_seq_right hh (r_seq_left .CH b1)))
      (r_trans (r_seq_right hz b2) (r_seq_right hz (r_seq_right hu b3)))
  constructor
  · intro h11
    exact r_trans (r_symm hLHS) (r_trans (r_seq_right hz (r_seq_right hh (r_seq_left .CH (r_seq_left hh h11)))) hRHS)
  · intro hcuz
    have hmid : R 2 (.seq z (.seq h (.seq (.seq (chain 2 [.CH, h, z, .CH, h]) h) .CH)))
        (.seq z (.seq h (.seq (.seq (chain 2 [h, z, .CH, h, .CH]) h) .CH))) :=
      r_trans hLHS (r_trans hcuz (r_symm hRHS))
    exact r_cancel_right_invol hH0 (r_cancel_right_invol hCH
      (r_cancel_left_invol hH0 (r_cancel_left_invol hZ0 hmid)))

/-- Generic 3-qubit Step 1, Step 3, and Step 3' for the `(18) ↔ (18')` equivalence!
Let `A := (id1 ⊗ (H ⊗ Z)) ∘ (id1 ⊗ CH)`. Then:
1. `A ∘ (CZ ⊗ id1) = (CNOT ⊗ id1) ∘ A`
2. `A ∘ ((CZ ⊗ id1) ∘ (idN 2 ⊗ Z) ∘ CH_02 ∘ (idN 2 ⊗ Z)) = CH_02 ∘ A`
3. `(id1 ⊗ swap) ∘ CH_02 = (CH ⊗ id1) ∘ (id1 ⊗ swap)`. -/
private lemma r_eq18_steps
    (heq1 : R 1 (chain 1 [.H, .H]) .id1)
    (heq2 : R 1 (chain 1 [.Z, .Z]) .id1)
    (heq4 : R 2 (chain 2 [.CZ, .CZ]) (idN 2))
    (heq5 : R 2 (chain 2 [.CH, .CH]) (idN 2))
    (heq6 : R 2 (chain 2 [.CZ, CZ_top_white]) (.par .id1 .Z))
    (heq10 : R 2 (chain 2 [.CH, CZ_top_white]) (chain 2 [CZ_top_white, .CH]))
    (heq12 : R 3 (chain 3 [.par .CZ .id1, .par .id1 .CZ]) (chain 3 [.par .id1 .CZ, .par .CZ .id1]))
    (heq13 : R 3 (chain 3 [.par .CZ .id1, .par .id1 .CH]) (chain 3 [.par .id1 .CH, .par .CZ .id1]))
    (heq14 : R 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ]))
    (heq15 : R 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (.par .CZ .id1))
    (heq9 : R 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ]))
    (hCH02_CH12 : R 3 (.seq CH_02 (.par .id1 .CH)) (.seq (.par .id1 .CH) CH_02)) :
    let A := Circ.seq (.par .id1 (.par .H .Z)) (.par .id1 .CH)
    let Ainv := Circ.seq (.par .id1 .CH) (.par .id1 (.par .H .Z))
    let Z2 := Circ.par (idN 2) .Z
    R 3 (.seq Ainv A) (idN 3) ∧
    R 3 (.seq A Ainv) (idN 3) ∧
    R 3 (.seq A (.par .CZ .id1)) (.seq (.par CNOT .id1) A) ∧
    R 3 (.seq A (.seq (.par .CZ .id1) (conj Z2 CH_02))) (.seq CH_02 A) ∧
    R 3 (.seq (.par .id1 .swap) CH_02) (.seq (.par .CH .id1) (.par .id1 .swap)) ∧
    R 3 (.par .id1 PP) (.seq (.par .id1 .swap) (.seq A (.seq A A))) := by
  intro A Ainv Z2
  have hH1 : R 1 (.seq .H .H) .id1 := by simpa [chain] using heq1
  have hZ1 : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using heq2
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using heq4
  have hCH : R 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using heq5
  have h6 : R 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by simpa [chain] using heq6
  have h9 : R 2 (.seq .swap .CZ) (.seq .CZ .swap) := by simpa [chain] using heq9
  have hsw_CZ : R 2 (conj .swap .CZ) .CZ := r_conj_of_comm_invol r_swap_invol (r_symm h9)
  have h10 : R 2 (.seq CZ_top_white .CH) (.seq .CH CZ_top_white) := by simpa [chain] using heq10
  have h12 : R 3 (.seq (.par .id1 .CZ) (.par .CZ .id1)) (.seq (.par .CZ .id1) (.par .id1 .CZ)) := by
    simpa [chain] using heq12
  have h13 : R 3 (.seq (.par .id1 .CH) (.par .CZ .id1)) (.seq (.par .CZ .id1) (.par .id1 .CH)) := by
    simpa [chain] using heq13
  have h14 : R 3 mcZX2 (.seq (.par .id1 .CZ) (.seq CH_02 (.seq (.par .id1 .CZ) CH_02))) := by
    simpa [mcZX2, chain] using heq14
  -- Basic 3-qubit involutions:
  have hCZ01 : R 3 (.seq (.par .CZ .id1) (.par .CZ .id1)) (idN 3) := r_par_id1_invol hCZ
  have hCZ12 : R 3 (.seq (.par .id1 .CZ) (.par .id1 .CZ)) (idN 3) := r_id1_par_invol hCZ
  have hCH01 : R 3 (.seq (.par .CH .id1) (.par .CH .id1)) (idN 3) := r_par_id1_invol hCH
  have hCH12 : R 3 (.seq (.par .id1 .CH) (.par .id1 .CH)) (idN 3) := r_id1_par_invol hCH
  have hCZ02 : R 3 (.seq CZ_02 CZ_02) (idN 3) := by
    unfold CZ_02 chain; exact r_conj_invol r_id1_swap_invol hCZ01
  have hCH02 : R 3 (.seq CH_02 CH_02) (idN 3) := by
    unfold CH_02 chain; exact r_conj_invol r_id1_swap_invol hCH01
  have hHZ : R 2 (.seq (.par .H .Z) (.par .H .Z)) (idN 2) := r_par_both_invol hH1 hZ1
  have hHZ12 : R 3 (.seq (.par .id1 (.par .H .Z)) (.par .id1 (.par .H .Z))) (idN 3) :=
    r_id1_par_invol hHZ
  have hH1_3 : R 3 (.seq (.par (.par .id1 .H) .id1) (.par (.par .id1 .H) .id1)) (idN 3) :=
    r_par_id1_invol (r_par_bot_invol hH1)
  have hZ2_invol : R 3 (.seq Z2 Z2) (idN 3) :=
    r_par_idN_left_invol (k := 2) (r_trans hZ1 (r_prop (.symm (.empty_left .id1))))
  have hA_t : HasType A 3 := .seq (.par .id1 (.par .H .Z)) (.par .id1 .CH)
  have hAinv_t : HasType Ainv 3 := .seq (.par .id1 .CH) (.par .id1 (.par .H .Z))
  have hZ2_t : HasType Z2 3 := .par (hasType_idN 2) .Z
  have hH1_t : HasType (.par (.par .id1 .H) .id1) 3 := .par (.par .id1 .H) .id1
  -- (0) Ainv ∘ A = idN 3 and A ∘ Ainv = idN 3:
  have hAinv_A : R 3 (.seq Ainv A) (idN 3) :=
    r_trans (r_seq_assoc hA_t (.par .id1 (.par .H .Z)) (.par .id1 .CH))
      (r_trans (r_seq_right (.par .id1 .CH) (r_invol_cancel_left (.par .id1 .CH) hHZ12)) hCH12)
  have hA_Ainv : R 3 (.seq A Ainv) (idN 3) :=
    r_trans (r_seq_assoc hAinv_t (.par .id1 .CH) (.par .id1 (.par .H .Z)))
      (r_trans (r_seq_right (.par .id1 (.par .H .Z)) (r_invol_cancel_left (.par .id1 (.par .H .Z)) hCH12)) hHZ12)
  -- Split id1 ⊗ (H ⊗ Z) = (id1 ⊗ H) ⊗ id1 ∘ (idN 2 ⊗ Z) = (idN 2 ⊗ Z) ∘ ((id1 ⊗ H) ⊗ id1):
  have hH1_eq : R 3 (.par (.par .id1 .H) .id1) (.par .id1 (.par .H .id1)) :=
    r_prop (.par_assoc .id1 .H .id1)
  have hZ2_eq : R 3 Z2 (.par .id1 (.par .id1 .Z)) :=
    r_trans (r_par_cong (r_prop (.par_cong (.empty_left .id1) (.refl .id1))) (r_refl .Z))
      (r_prop (.par_assoc .id1 .id1 .Z))
  have hHZ12_split1 : R 3 (.par .id1 (.par .H .Z)) (.seq (.par (.par .id1 .H) .id1) Z2) :=
    r_trans (r_par_cong (r_refl .id1) (r_symm (r_par_top_bot_eq_par .H .Z)))
      (r_trans (r_symm (r_id1_par_seq (.par .id1 .Z) (.par .H .id1)))
        (r_seq_cong (r_symm hZ2_eq) (r_symm hH1_eq)))
  have hHZ12_split2 : R 3 (.par .id1 (.par .H .Z)) (.seq Z2 (.par (.par .id1 .H) .id1)) :=
    r_trans (r_par_cong (r_refl .id1) (r_symm (r_par_bot_top_eq_par .H .Z)))
      (r_trans (r_symm (r_id1_par_seq (.par .H .id1) (.par .id1 .Z)))
        (r_seq_cong (r_symm hH1_eq) (r_symm hZ2_eq)))
  -- Z2 commutes with CZ ⊗ id1:
  have hCZ01_Z2 : R 3 (.seq (.par .CZ .id1) Z2) (.seq Z2 (.par .CZ .id1)) := by
    have hcz : R 3 (.par .CZ .id1) (.par .CZ (idN 1)) :=
      r_par_cong (r_refl .CZ) (r_prop (.symm (.empty_left .id1)))
    exact r_trans (r_seq_left hZ2_t hcz)
      (r_trans (r_par_disjoint_comm .CZ .Z) (r_seq_right hZ2_t (r_symm hcz)))
  -- H1_3 commutes with CH_02:
  have hH1_CH02 : R 3 (.seq (.par (.par .id1 .H) .id1) CH_02) (.seq CH_02 (.par (.par .id1 .H) .id1)) := by
    have hH1_sw : R 3 (conj (.par .id1 .swap) (.par .id1 (.par .H .id1))) (.par .id1 (.par .id1 .H)) :=
      r_trans (r_seq_right (.par .id1 .swap) (r_id1_par_seq .swap (.par .H .id1)))
        (r_trans (r_id1_par_seq (.seq (.par .H .id1) .swap) .swap)
          (r_par_cong (r_refl .id1) (r_swap_conj_top .H)))
    have hH2_eq : R 3 (.par .id1 (.par .id1 .H)) (.par (idN 2) .H) :=
      r_trans (r_prop (.symm (.par_assoc .id1 .id1 .H)))
        (r_par_cong (r_prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))) (r_refl .H))
    have hH2_CH01 : R 3 (.seq (.par .id1 (.par .id1 .H)) (.par .CH .id1))
        (.seq (.par .CH .id1) (.par .id1 (.par .id1 .H))) := by
      have hch : R 3 (.par .CH .id1) (.par .CH (idN 1)) :=
        r_par_cong (r_refl .CH) (r_prop (.symm (.empty_left .id1)))
      exact r_trans (r_seq_cong hch hH2_eq)
        (r_trans (r_symm (r_par_disjoint_comm .CH .H)) (r_seq_cong (r_symm hH2_eq) (r_symm hch)))
    have hH1_conj := r_conj_comm r_id1_swap_invol hH2_CH01
    have hback : R 3 (conj (.par .id1 .swap) (.par .id1 (.par .id1 .H))) (.par (.par .id1 .H) .id1) :=
      r_trans (r_conj_symm_invol r_id1_swap_invol hH1_sw) (r_symm hH1_eq)
    unfold CH_02 chain
    exact r_trans (r_seq_cong (r_refl hasType_CH_02) (r_symm hback))
      (r_trans hH1_conj (r_seq_cong hback (r_refl hasType_CH_02)))
  -- (1) Step 1: A ∘ (CZ ⊗ id1) = (CNOT ⊗ id1) ∘ A!
  have hStep1 : R 3 (.seq A (.par .CZ .id1)) (.seq (.par CNOT .id1) A) := by
    have hCNOT01 : R 3 (.par CNOT .id1) (conj (.par (.par .id1 .H) .id1) (.par .CZ .id1)) :=
      r_symm (r_trans (r_seq_right hH1_t (r_par_id1_seq (.par .id1 .H) .CZ))
        (r_par_id1_seq (.seq .CZ (.par .id1 .H)) (.par .id1 .H)))
    -- Push CZ01 left past CH12 (Eq 13), past Z2 (disjoint), then H1 ∘ CZ01 = CNOT01 ∘ H1!
    have hH1_CZ : R 3 (.seq (.par (.par .id1 .H) .id1) (.par .CZ .id1))
        (.seq (.par CNOT .id1) (.par (.par .id1 .H) .id1)) :=
      r_trans (r_symm (r_invol_cancel_right (.seq hH1_t (.par .CZ .id1)) hH1_3))
        (r_seq_left hH1_t (r_trans (r_seq_assoc hH1_t (.par .CZ .id1) hH1_t) (r_symm hCNOT01)))
    have s1 : R 3 (.seq A (.par .CZ .id1))
        (.seq (.par .id1 (.par .H .Z)) (.seq (.par .CZ .id1) (.par .id1 .CH))) :=
      r_trans (r_seq_assoc (.par .CZ .id1) (.par .id1 .CH) (.par .id1 (.par .H .Z)))
        (r_seq_right (.par .id1 (.par .H .Z)) h13)
    have s2 : R 3 (.seq (.par .id1 (.par .H .Z)) (.par .CZ .id1))
        (.seq (.par CNOT .id1) (.par .id1 (.par .H .Z))) :=
      r_trans (r_seq_left (.par .CZ .id1) hHZ12_split1)
        (r_trans (r_seq_assoc (.par .CZ .id1) hZ2_t hH1_t)
          (r_trans (r_seq_right hH1_t (r_symm hCZ01_Z2))
            (r_trans (r_symm (r_seq_assoc hZ2_t (.par .CZ .id1) hH1_t))
              (r_trans (r_seq_left hZ2_t hH1_CZ)
                (r_trans (r_seq_assoc hZ2_t hH1_t (.par hasType_CNOT .id1))
                  (r_seq_right (.par hasType_CNOT .id1) (r_symm hHZ12_split1)))))))
    exact r_trans s1
      (r_trans (r_symm (r_seq_assoc (.par .id1 .CH) (.par .CZ .id1) (.par .id1 (.par .H .Z))))
        (r_trans (r_seq_left (.par .id1 .CH) s2)
          (r_seq_assoc (.par .id1 .CH) (.par .id1 (.par .H .Z)) (.par hasType_CNOT .id1))))
  -- (2) Step 3 + Step 3': A ∘ (CZ01 ∘ Z2 ∘ CH_02 ∘ Z2) = CH_02 ∘ A!
  -- First prove Z2 ∘ CH_02 ∘ Z2 = CZ_02 ∘ CH_02 ∘ CZ_02 (2-qubit Eq (6) + (10) lifted to wires (0,2))!
  have hZ2_CH02_Z2 : R 3 (conj Z2 CH_02) (conj CZ_02 CH_02) := by
    -- On 2 qubits: conj (id1 ⊗ Z) CH = conj CZ CH!
    have h2q : R 2 (conj (.par .id1 .Z) .CH) (conj .CZ .CH) := by
      have hX1 : R 1 (.seq X X) .id1 := by
        unfold X chain
        have s1 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) (.seq .Z .H) .H
        have s2 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) .H .Z
        have s4 : R 1 (.seq .H (.seq .H (.seq .Z .H))) (.seq .Z .H) :=
          r_trans (r_symm (r_seq_assoc (.seq .Z .H) .H .H))
            (r_trans (r_seq_left (.seq .Z .H) hH1)
              (r_prop (.trans (.seq_cong (.refl (.seq .Z .H)) (.symm (.empty_left .id1))) (.id_left (.seq .Z .H)))))
        have s5 : R 1 (.seq .Z (.seq .Z .H)) .H :=
          r_trans (r_symm (r_seq_assoc .H .Z .Z))
            (r_trans (r_seq_left .H hZ1)
              (r_prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H))))
        exact r_trans s1 (r_trans (r_seq_right .H (r_trans s2 (r_trans (r_seq_right .Z s4) s5))) hH1)
      have hCZtw : R 2 (.seq CZ_top_white CZ_top_white) (idN 2) :=
        r_conj_invol (r_par_top_invol hX1) hCZ
      have hcomm : R 2 (.seq CZ_top_white .CZ) (.seq .CZ CZ_top_white) :=
        r_comm_of_invol_prod hCZtw hCZ (r_trans (r_seq_cong h6 h6) (r_par_bot_invol hZ1))
      have hZ_R : R 2 (.par .id1 .Z) (.seq .CZ CZ_top_white) := r_trans (r_symm h6) hcomm
      have hmid : R 2 (conj CZ_top_white .CH) .CH := r_conj_of_comm_invol hCZtw (r_symm h10)
      have a1 : R 2 (conj (.par .id1 .Z) .CH) (conj .CZ (conj CZ_top_white .CH)) := by
        have s0 := r_seq_cong (r_seq_right .CH (r_symm h6)) hZ_R
        have p1 := r_seq_assoc (R := R) (.seq .CH (.seq hasType_CZ_top_white .CZ)) hasType_CZ_top_white .CZ
        have p2 := r_symm (r_seq_assoc (R := R) .CZ hasType_CZ_top_white .CH)
        have p3 := r_symm (r_seq_assoc (R := R) .CZ (.seq .CH hasType_CZ_top_white) hasType_CZ_top_white)
        exact r_trans s0 (r_trans p1 (r_seq_right .CZ (r_trans (r_seq_right hasType_CZ_top_white p2) p3)))
      exact r_trans a1 (r_conj_eq .CZ hmid)
    -- Lift to 3 qubits on (0,1), then conjugate by id1 ⊗ swap!
    have h3_01 : R 3 (conj (.par (.par .id1 .Z) .id1) (.par .CH .id1))
        (conj (.par .CZ .id1) (.par .CH .id1)) :=
      r_trans (r_seq_right (.par (.par .id1 .Z) .id1) (r_par_id1_seq (.par .id1 .Z) .CH))
        (r_trans (r_par_id1_seq (.seq .CH (.par .id1 .Z)) (.par .id1 .Z))
          (r_trans (r_par_cong h2q (r_refl .id1))
            (r_symm (r_trans (r_seq_right (.par .CZ .id1) (r_par_id1_seq .CZ .CH))
              (r_par_id1_seq (.seq .CH .CZ) .CZ)))))
    have hswZ1 : R 3 (conj (.par .id1 .swap) (.par (.par .id1 .Z) .id1)) Z2 :=
      r_trans (r_conj_eq (.par .id1 .swap) (r_prop (.par_assoc .id1 .Z .id1)))
        (r_trans (r_seq_right (.par .id1 .swap) (r_id1_par_seq .swap (.par .Z .id1)))
          (r_trans (r_id1_par_seq (.seq (.par .Z .id1) .swap) .swap)
            (r_trans (r_par_cong (r_refl .id1) (r_swap_conj_top .Z)) (r_symm hZ2_eq))))
    have hc := r_conj_eq (.par .id1 .swap) h3_01
    have sL1 := r_symm (r_conj_seq (.par (.par .id1 .Z) .id1) (.seq (.par .CH .id1) (.par (.par .id1 .Z) .id1)) (r_id1_swap_invol (R := R)))
    have sL2 := r_symm (r_conj_seq (.par .CH .id1) (.par (.par .id1 .Z) .id1) (r_id1_swap_invol (R := R)))
    have sR1 := r_symm (r_conj_seq (.par .CZ .id1) (.seq (.par .CH .id1) (.par .CZ .id1)) (r_id1_swap_invol (R := R)))
    have sR2 := r_symm (r_conj_seq (.par .CH .id1) (.par .CZ .id1) (r_id1_swap_invol (R := R)))
    have hL : R 3 (conj (.par .id1 .swap) (conj (.par (.par .id1 .Z) .id1) (.par .CH .id1))) (conj Z2 CH_02) :=
      r_trans sL1 (r_seq_cong (r_trans sL2 (r_seq_cong hswZ1 (r_refl hasType_CH_02))) hswZ1)
    have hR : R 3 (conj (.par .id1 .swap) (conj (.par .CZ .id1) (.par .CH .id1))) (conj CZ_02 CH_02) :=
      r_trans sR1 (r_seq_cong (r_trans sR2 (r_seq_cong (r_refl hasType_CZ_02) (r_refl hasType_CH_02))) (r_refl hasType_CZ_02))
    exact r_trans (r_symm hL) (r_trans hc hR)
  -- mcZX2 / mcXZ2 helpers from eq14, eq15:
  have hmc_inv1 : R 3 (.seq mcZX2 mcXZ2) (idN 3) := by
    unfold mcZX2 mcXZ2 chain; exact r_alt4_inv hCZ02 hCH12
  have hmc_inv2 : R 3 (.seq mcXZ2 mcZX2) (idN 3) := by
    unfold mcZX2 mcXZ2 chain; exact r_alt4_inv hCH12 hCZ02
  have hmc_sq : R 3 (.seq mcZX2 mcZX2) (.par .CZ .id1) := by
    have h15 : R 3
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
          (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))))))
        (.par .CZ .id1) := by simpa [chain] using heq15
    have hreassoc : R 3 (.seq mcZX2 mcZX2)
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
          (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH)))))))) := by
      unfold mcZX2 chain
      have hz := hasType_CZ_02
      have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
      have t1 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hh (.seq hz hh)) hz
      have t2 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hz hh) hh
      have t3 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) hh hz
      exact r_trans t1 (r_seq_right hz (r_trans t2 (r_seq_right hh t3)))
    exact r_trans hreassoc h15
  have hmcXZ_sq : R 3 (.seq mcXZ2 mcXZ2) (.par .CZ .id1) := by
    have h1 : R 3 (.seq (.par .CZ .id1) (.seq mcXZ2 mcXZ2)) (idN 3) :=
      r_trans (r_seq_left (.seq hasType_mcXZ2 hasType_mcXZ2) (r_symm hmc_sq))
        (r_trans (r_seq_assoc (.seq hasType_mcXZ2 hasType_mcXZ2) hasType_mcZX2 hasType_mcZX2)
          (r_trans (r_seq_right hasType_mcZX2
            (r_trans (r_symm (r_seq_assoc hasType_mcXZ2 hasType_mcXZ2 hasType_mcZX2))
              (r_trans (r_seq_left hasType_mcXZ2 hmc_inv1) (r_id_left hasType_mcXZ2))))
            hmc_inv1))
    exact r_cancel_left_invol hCZ01 (r_trans h1 (r_symm hCZ01))
  -- mcXZ2 ∘ CZ_02 ∘ mcZX2 = CZ01 ∘ CZ_02:
  have hconj_CZ02 : R 3 (.seq mcXZ2 (.seq CZ_02 mcZX2)) (.seq (.par .CZ .id1) CZ_02) := by
    have h1 : R 3 (.seq CZ_02 (.seq mcZX2 CZ_02)) mcXZ2 := by
      unfold mcZX2 mcXZ2 chain
      have hz := hasType_CZ_02
      have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
      have a1 := r_seq_assoc (R := R) hz (.seq hh (.seq hz hh)) hz
      have a2 := r_seq_assoc (R := R) hz (.seq hz hh) hh
      have a3 := r_seq_assoc (R := R) hz hh hz
      exact r_trans (r_seq_right hz (r_trans a1 (r_seq_right hz (r_trans a2 (r_seq_right hh a3)))))
        (r_invol_cancel_left (.seq hh (.seq hz (.seq hh hz))) hCZ02)
    have h2 : R 3 (.seq (.seq mcXZ2 (.seq CZ_02 mcZX2)) CZ_02) (.par .CZ .id1) :=
      r_trans (r_seq_assoc hasType_CZ_02 (.seq hasType_CZ_02 hasType_mcZX2) hasType_mcXZ2)
        (r_trans (r_seq_right hasType_mcXZ2 (r_seq_assoc hasType_CZ_02 hasType_mcZX2 hasType_CZ_02))
          (r_trans (r_seq_right hasType_mcXZ2 h1) hmcXZ_sq))
    exact (r_mul_invol_right_iff (.seq hasType_mcXZ2 (.seq hasType_CZ_02 hasType_mcZX2))
      (.par .CZ .id1) hCZ02).mp h2
  -- mcXZ2 ∘ CH_02 ∘ mcZX2 = CZ01 ∘ CH_02 (using eq14):
  have hconj_CH02 : R 3 (.seq mcXZ2 (.seq CH_02 mcZX2)) (.seq (.par .CZ .id1) CH_02) := by
    have h14_inv : R 3 (.seq CH_02 (.seq (.par .id1 .CZ) (.seq CH_02 (.par .id1 .CZ)))) mcXZ2 := by
      have hprod : R 3 (.seq mcZX2 (.seq CH_02 (.seq (.par .id1 .CZ) (.seq CH_02 (.par .id1 .CZ))))) (idN 3) :=
        r_trans (r_seq_left (.seq hasType_CH_02 (.seq (.par .id1 .CZ) (.seq hasType_CH_02 (.par .id1 .CZ)))) h14)
          (r_alt4_inv hCZ12 hCH02)
      exact r_cancel_left_inv hmc_inv2 (r_trans hprod (r_symm hmc_inv1))
    have h1 : R 3 (.seq CH_02 (.seq mcZX2 CH_02)) mcXZ2 := by
      have hz : HasType (.par .id1 .CZ) 3 := .par .id1 .CZ
      have he := hasType_CH_02
      have hre : R 3 (.seq (.seq (.par .id1 .CZ) (.seq CH_02 (.seq (.par .id1 .CZ) CH_02))) CH_02)
          (.seq (.par .id1 .CZ) (.seq CH_02 (.par .id1 .CZ))) :=
        r_trans (r_seq_assoc he (.seq he (.seq hz he)) hz)
          (r_seq_right hz (r_trans (r_seq_assoc he (.seq hz he) he)
            (r_seq_right he (r_invol_cancel_right hz hCH02))))
      exact r_trans (r_seq_right he (r_seq_left he h14)) (r_trans (r_seq_right he hre) h14_inv)
    have h2 : R 3 (.seq (.seq mcXZ2 (.seq CH_02 mcZX2)) CH_02) (.par .CZ .id1) :=
      r_trans (r_seq_assoc hasType_CH_02 (.seq hasType_CH_02 hasType_mcZX2) hasType_mcXZ2)
        (r_trans (r_seq_right hasType_mcXZ2 (r_seq_assoc hasType_CH_02 hasType_mcZX2 hasType_CH_02))
          (r_trans (r_seq_right hasType_mcXZ2 h1) hmcXZ_sq))
    exact (r_mul_invol_right_iff (.seq hasType_mcXZ2 (.seq hasType_CH_02 hasType_mcZX2))
      (.par .CZ .id1) hCH02).mp h2
  -- CZ01 commutes with CZ_02 and CH_02 (conjugate eq12 and eq13 by swap ⊗ id1):
  have hcz_fix : R 3 (conj (.par .swap .id1) (.par .CZ .id1)) (.par .CZ .id1) :=
    r_trans (r_seq_right (.par .swap .id1) (r_par_id1_seq .swap .CZ))
      (r_trans (r_par_id1_seq (.seq .CZ .swap) .swap) (r_par_cong hsw_CZ (r_refl .id1)))
  have hCZ01_CZ02 : R 3 (.seq (.par .CZ .id1) CZ_02) (.seq CZ_02 (.par .CZ .id1)) :=
    r_trans (r_seq_cong (r_symm r_swap_id1_conj_id1_CZ) (r_symm hcz_fix))
      (r_trans (r_symm (r_conj_comm r_swap_id1_invol h12))
        (r_seq_cong hcz_fix r_swap_id1_conj_id1_CZ))
  have hCZ01_CH02 : R 3 (.seq (.par .CZ .id1) CH_02) (.seq CH_02 (.par .CZ .id1)) :=
    r_trans (r_seq_cong (r_symm r_swap_id1_conj_id1_CH) (r_symm hcz_fix))
      (r_trans (r_symm (r_conj_comm r_swap_id1_invol h13))
        (r_seq_cong hcz_fix r_swap_id1_conj_id1_CH))
  -- Step 3: conj (id1 ⊗ CH) (conj CZ_02 CH_02) = (CZ ⊗ id1) ∘ (conj CZ_02 CH_02)!
  have hStep3 : R 3 (conj (.par .id1 .CH) (conj CZ_02 CH_02))
      (.seq (.par .CZ .id1) (conj CZ_02 CH_02)) := by
    have hz := hasType_CZ_02
    have he := hasType_CH_02
    have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
    -- First rewrite LHS = mcXZ2 ∘ (conj CZ_02 CH_02) ∘ mcZX2!
    have hL_eq : R 3 (conj (.par .id1 .CH) (conj CZ_02 CH_02))
        (.seq mcXZ2 (.seq (conj CZ_02 CH_02) mcZX2)) := by
      -- conj CH12 (CZ02 ∘ CH02 ∘ CZ02) = CH12 ∘ CZ02 ∘ CH12 ∘ CH02 ∘ CH12 ∘ CZ02 ∘ CH12
      --   = (CH12 ∘ CZ02 ∘ CH12 ∘ CZ02) ∘ CZ02 ∘ CH02 ∘ CZ02 ∘ (CZ02 ∘ CH12 ∘ CZ02 ∘ CH12)
      --   = mcXZ2 ∘ (conj CZ_02 CH_02) ∘ mcZX2!
      have m1 : R 3 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq CH_02 (.seq CZ_02 (.par .id1 .CH)))))
          (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
            (.seq CH_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))))) := by
        have c1 : R 3 CH_02 (conj (.par .id1 .CH) CH_02) :=
          r_symm (r_conj_of_comm_invol hCH12 hCH02_CH12)
        have c2 := r_seq_left (.seq hz hh) c1
        have c3 : R 3 (.seq (conj (.par .id1 .CH) CH_02) (.seq CZ_02 (.par .id1 .CH)))
            (.seq (.par .id1 .CH) (.seq CH_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))) :=
          r_trans (r_seq_assoc (.seq hz hh) (.seq he hh) hh)
            (r_seq_right hh (r_seq_assoc (.seq hz hh) hh he))
        exact r_seq_right hh (r_seq_right hz (r_trans c2 c3))
      have m2 : R 3 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
          (.seq CH_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH)))))))
          (.seq mcXZ2 (.seq (conj CZ_02 CH_02) mcZX2)) := by
        -- Insert CZ_02² before CH_02 and after CH_02!
        have ins1 : R 3 (.seq CH_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))
            (.seq CZ_02 (.seq CZ_02 (.seq CH_02 (.seq CZ_02 mcZX2)))) := by
          have p1 := r_symm (r_invol_cancel_left (.seq hh (.seq hz hh)) hCZ02)
          exact r_trans (r_seq_right he p1) (r_symm (r_invol_cancel_left (.seq he (.seq hz (.seq hz (.seq hh (.seq hz hh))))) hCZ02))
        have reL : R 3 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
            (.seq CZ_02 (.seq CZ_02 (.seq CH_02 (.seq CZ_02 mcZX2)))))))
            (.seq mcXZ2 (.seq (conj CZ_02 CH_02) mcZX2)) := by
          unfold mcXZ2 chain
          have a1 := r_symm (r_seq_assoc (R := R) (.seq hz (.seq he (.seq hz hasType_mcZX2))) hz hh)
          have a2 := r_symm (r_seq_assoc (R := R) (.seq hz (.seq he (.seq hz hasType_mcZX2))) (.seq hh hz) hz)
          have a3 := r_symm (r_seq_assoc (R := R) (.seq hz (.seq he (.seq hz hasType_mcZX2))) (.seq hz (.seq hh hz)) hh)
          have b1 := r_symm (r_seq_assoc (R := R) hasType_mcZX2 hz he)
          have b2 := r_symm (r_seq_assoc (R := R) hasType_mcZX2 (.seq he hz) hz)
          exact r_trans (r_seq_right hh (r_seq_right hz a1))
            (r_trans (r_seq_right hh a2) (r_trans a3 (r_seq_right hasType_mcXZ2
              (r_trans (r_seq_right hz b1) b2))))
        exact r_trans (r_seq_right hh (r_seq_right hz (r_seq_right hh ins1))) reL
      have m0 : R 3 (conj (.par .id1 .CH) (conj CZ_02 CH_02))
          (.seq (.par .id1 .CH) (.seq CZ_02 (.seq CH_02 (.seq CZ_02 (.par .id1 .CH))))) :=
        r_seq_right hh (r_trans (r_seq_assoc hh (.seq he hz) hz) (r_seq_right hz (r_seq_assoc hh hz he)))
      exact r_trans m0 (r_trans m1 m2)
    -- Distribute mcXZ2 ∘ (_) ∘ mcZX2 over conj CZ_02 CH_02 = CZ_02 ∘ (CH_02 ∘ CZ_02):
    have hdist : R 3 (.seq mcXZ2 (.seq (conj CZ_02 CH_02) mcZX2))
        (.seq (.seq mcXZ2 (.seq CZ_02 mcZX2))
          (.seq (.seq mcXZ2 (.seq CH_02 mcZX2))
            (.seq mcXZ2 (.seq CZ_02 mcZX2)))) := by
      have c1 : R 3 (.seq (.seq mcXZ2 (.seq CZ_02 mcZX2)) (.seq mcXZ2 (.seq (.seq CH_02 CZ_02) mcZX2)))
          (.seq mcXZ2 (.seq (conj CZ_02 CH_02) mcZX2)) := by
        have p1 := r_seq_assoc (R := R) (.seq hasType_mcXZ2 (.seq (.seq he hz) hasType_mcZX2)) (.seq hz hasType_mcZX2) hasType_mcXZ2
        have p2 := r_seq_assoc (R := R) (.seq hasType_mcXZ2 (.seq (.seq he hz) hasType_mcZX2)) hasType_mcZX2 hz
        have p3 : R 3 (.seq mcZX2 (.seq mcXZ2 (.seq (.seq CH_02 CZ_02) mcZX2))) (.seq (.seq CH_02 CZ_02) mcZX2) :=
          r_trans (r_symm (r_seq_assoc (.seq (.seq he hz) hasType_mcZX2) hasType_mcXZ2 hasType_mcZX2))
            (r_trans (r_seq_left (.seq (.seq he hz) hasType_mcZX2) hmc_inv1) (r_id_left (.seq (.seq he hz) hasType_mcZX2)))
        exact r_trans p1 (r_seq_right hasType_mcXZ2 (r_trans p2 (r_trans (r_seq_right hz p3)
          (r_symm (r_seq_assoc hasType_mcZX2 (.seq he hz) hz)))))
      have c2 : R 3 (.seq (.seq mcXZ2 (.seq CH_02 mcZX2)) (.seq mcXZ2 (.seq CZ_02 mcZX2)))
          (.seq mcXZ2 (.seq (.seq CH_02 CZ_02) mcZX2)) := by
        have p1 := r_seq_assoc (R := R) (.seq hasType_mcXZ2 (.seq hz hasType_mcZX2)) (.seq he hasType_mcZX2) hasType_mcXZ2
        have p2 := r_seq_assoc (R := R) (.seq hasType_mcXZ2 (.seq hz hasType_mcZX2)) hasType_mcZX2 he
        have p3 : R 3 (.seq mcZX2 (.seq mcXZ2 (.seq CZ_02 mcZX2))) (.seq CZ_02 mcZX2) :=
          r_trans (r_symm (r_seq_assoc (.seq hz hasType_mcZX2) hasType_mcXZ2 hasType_mcZX2))
            (r_trans (r_seq_left (.seq hz hasType_mcZX2) hmc_inv1) (r_id_left (.seq hz hasType_mcZX2)))
        exact r_trans p1 (r_seq_right hasType_mcXZ2 (r_trans p2 (r_trans (r_seq_right he p3)
          (r_symm (r_seq_assoc hasType_mcZX2 hz he)))))
      exact r_trans (r_symm c1) (r_seq_right (.seq hasType_mcXZ2 (.seq hz hasType_mcZX2)) (r_symm c2))
    -- Simplify (CZ01 ∘ CZ02) ∘ ((CZ01 ∘ CH02) ∘ (CZ01 ∘ CZ02)) = CZ01 ∘ (CZ02 ∘ CH02 ∘ CZ02)!
    have hsimp : R 3
        (.seq (.seq (.par .CZ .id1) CZ_02)
          (.seq (.seq (.par .CZ .id1) CH_02) (.seq (.par .CZ .id1) CZ_02)))
        (.seq (.par .CZ .id1) (conj CZ_02 CH_02)) := by
      have hcz : HasType (.par .CZ .id1) 3 := .par .CZ .id1
      -- Cancel first two CZ01s, then pull third CZ01 to the front!
      have t1 : R 3 (.seq (.seq (.par .CZ .id1) CH_02) (.seq (.par .CZ .id1) CZ_02))
          (.seq (.par .CZ .id1) (.seq (.par .CZ .id1) (.seq CH_02 CZ_02))) :=
        r_trans (r_seq_assoc (.seq hcz hz) he hcz)
          (r_seq_right hcz (r_trans (r_symm (r_seq_assoc hz hcz he))
            (r_trans (r_seq_left hz (r_symm hCZ01_CH02)) (r_seq_assoc hz he hcz))))
      have t2 : R 3 (.seq (.seq (.par .CZ .id1) CH_02) (.seq (.par .CZ .id1) CZ_02))
          (.seq CH_02 CZ_02) :=
        r_trans t1 (r_invol_cancel_left (.seq he hz) hCZ01)
      exact r_trans (r_seq_right (.seq hcz hz) t2) (r_seq_assoc (.seq he hz) hz hcz)
    exact r_trans hL_eq (r_trans hdist
      (r_trans (r_seq_cong (r_seq_cong hconj_CZ02 hconj_CH02) hconj_CZ02) hsimp))
  -- Step 3': A ∘ (CZ01 ∘ conj Z2 CH_02) = CH_02 ∘ A!
  have hStep3p : R 3 (.seq A (.seq (.par .CZ .id1) (conj Z2 CH_02))) (.seq CH_02 A) := by
    have hcz : HasType (.par .CZ .id1) 3 := .par .CZ .id1
    have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
    -- First: CH12 ∘ (CZ01 ∘ conj Z2 CH_02) = (conj Z2 CH_02) ∘ CH12!
    have hCH12_push : R 3 (.seq (.par .id1 .CH) (.seq (.par .CZ .id1) (conj Z2 CH_02)))
        (.seq (conj Z2 CH_02) (.par .id1 .CH)) := by
      have s1 : R 3 (.seq (.par .id1 .CH) (.seq (.par .CZ .id1) (conj Z2 CH_02)))
          (.seq (.par .CZ .id1) (.seq (.par .id1 .CH) (conj CZ_02 CH_02))) :=
        r_trans (r_symm (r_seq_assoc (hasType_conj hZ2_t hasType_CH_02) hcz hh))
          (r_trans (r_seq_left (hasType_conj hZ2_t hasType_CH_02) h13)
            (r_trans (r_seq_assoc (hasType_conj hZ2_t hasType_CH_02) hh hcz)
              (r_seq_right hcz (r_seq_right hh hZ2_CH02_Z2))))
      have s2 : R 3 (.seq (.par .id1 .CH) (conj CZ_02 CH_02))
          (.seq (.seq (.par .CZ .id1) (conj CZ_02 CH_02)) (.par .id1 .CH)) :=
        (r_mul_invol_right_iff (.seq hh (hasType_conj hasType_CZ_02 hasType_CH_02))
          (.seq hcz (hasType_conj hasType_CZ_02 hasType_CH_02)) hCH12).mp
          (r_trans (r_seq_assoc hh (hasType_conj hasType_CZ_02 hasType_CH_02) hh) hStep3)
      exact r_trans s1 (r_trans (r_seq_right hcz s2)
        (r_trans (r_symm (r_seq_assoc hh (.seq hcz (hasType_conj hasType_CZ_02 hasType_CH_02)) hcz))
          (r_trans (r_seq_left hh (r_invol_cancel_left (hasType_conj hasType_CZ_02 hasType_CH_02) hCZ01))
            (r_seq_left hh (r_symm hZ2_CH02_Z2)))))
    -- Now multiply on left by id1 ⊗ (H ⊗ Z) = H1_3 ∘ Z2:
    -- (H1_3 ∘ Z2) ∘ (Z2 ∘ CH_02 ∘ Z2) = H1_3 ∘ CH_02 ∘ Z2 = CH_02 ∘ H1_3 ∘ Z2!
    have hHZ_push : R 3 (.seq (.par .id1 (.par .H .Z)) (conj Z2 CH_02))
        (.seq CH_02 (.par .id1 (.par .H .Z))) :=
      r_trans (r_seq_left (hasType_conj hZ2_t hasType_CH_02) hHZ12_split1)
        (r_trans (r_seq_assoc (hasType_conj hZ2_t hasType_CH_02) hZ2_t hH1_t)
          (r_trans (r_seq_right hH1_t (r_invol_cancel_left (.seq hasType_CH_02 hZ2_t) hZ2_invol))
            (r_trans (r_symm (r_seq_assoc hZ2_t hasType_CH_02 hH1_t))
              (r_trans (r_seq_left hZ2_t hH1_CH02)
                (r_trans (r_seq_assoc hZ2_t hH1_t hasType_CH_02)
                  (r_seq_right hasType_CH_02 (r_symm hHZ12_split1)))))))
    exact r_trans (r_seq_assoc (.seq hcz (hasType_conj hZ2_t hasType_CH_02)) hh (.par .id1 (.par .H .Z)))
      (r_trans (r_seq_right (.par .id1 (.par .H .Z)) hCH12_push)
        (r_trans (r_symm (r_seq_assoc hh (hasType_conj hZ2_t hasType_CH_02) (.par .id1 (.par .H .Z))))
          (r_trans (r_seq_left hh hHZ_push)
            (r_seq_assoc hh (.par .id1 (.par .H .Z)) hasType_CH_02))))
  -- (3) (id1 ⊗ swap) ∘ CH_02 = (CH ⊗ id1) ∘ (id1 ⊗ swap):
  have hS12_CH02 : R 3 (.seq (.par .id1 .swap) CH_02) (.seq (.par .CH .id1) (.par .id1 .swap)) := by
    unfold CH_02 chain
    exact r_invol_cancel_left (.seq (.par .CH .id1) (.par .id1 .swap)) r_id1_swap_invol
  -- (4) id1 ⊗ PP = (id1 ⊗ swap) ∘ A ∘ A ∘ A:
  have hPP12 : R 3 (.par .id1 PP) (.seq (.par .id1 .swap) (.seq A (.seq A A))) := by
    unfold PP chain
    have h1 := r_symm (r_id1_par_seq (R := R) (.seq (.par .H .Z) (.seq .CH (.seq (.par .H .Z) (.seq .CH (.seq (.par .H .Z) .CH))))) .swap)
    have h2 := r_symm (r_id1_par_seq (R := R) (.seq .CH (.seq (.par .H .Z) (.seq .CH (.seq (.par .H .Z) .CH)))) (.par .H .Z))
    have h3 := r_symm (r_id1_par_seq (R := R) (.seq (.par .H .Z) (.seq .CH (.seq (.par .H .Z) .CH))) .CH)
    have h4 := r_symm (r_id1_par_seq (R := R) (.seq .CH (.seq (.par .H .Z) .CH)) (.par .H .Z))
    have h5 := r_symm (r_id1_par_seq (R := R) (.seq (.par .H .Z) .CH) .CH)
    have h6 := r_symm (r_id1_par_seq (R := R) .CH (.par .H .Z))
    have hraw : R 3 (.par .id1 PP)
        (.seq (.par .id1 .swap) (.seq (.par .id1 (.par .H .Z)) (.seq (.par .id1 .CH)
          (.seq (.par .id1 (.par .H .Z)) (.seq (.par .id1 .CH)
            (.seq (.par .id1 (.par .H .Z)) (.par .id1 .CH))))))) :=
      r_trans h1 (r_seq_right (.par .id1 .swap) (r_trans h2
        (r_seq_right (.par .id1 (.par .H .Z)) (r_trans h3
          (r_seq_right (.par .id1 .CH) (r_trans h4
            (r_seq_right (.par .id1 (.par .H .Z)) (r_trans h5
              (r_seq_right (.par .id1 .CH) h6)))))))))
    have hgroup : R 3 (.seq (.par .id1 (.par .H .Z)) (.seq (.par .id1 .CH)
        (.seq (.par .id1 (.par .H .Z)) (.seq (.par .id1 .CH)
          (.seq (.par .id1 (.par .H .Z)) (.par .id1 .CH))))))
        (.seq A (.seq A A)) :=
      r_trans (r_symm (r_seq_assoc (.seq (.par .id1 (.par .H .Z)) (.seq (.par .id1 .CH) hA_t))
        (.par .id1 .CH) (.par .id1 (.par .H .Z))))
        (r_seq_right hA_t (r_symm (r_seq_assoc hA_t (.par .id1 .CH) (.par .id1 (.par .H .Z)))))
    exact r_trans hraw (r_seq_right (.par .id1 .swap) hgroup)
  exact ⟨hAinv_A, hA_Ainv, hStep1, hStep3p, hS12_CH02, hPP12⟩

end GenericPrime

/-! #### 4b: `QCEqv` derives `(11')` and `(18')` (so `QCEqvP13Prime → QCEqv`) -/

/-- `QCEqv` derives `(11') : ((H ⊗ id1) ∘ CH)^4 = id1 ⊗ H`. -/
theorem qc_derives_eq11' :
    QCEqv 2 (power 2 (chain 2 [.CH, .par .H .id1]) 4) (.par .id1 .H) := by
  set h := Circ.par .H .id1
  set z := Circ.par .Z .id1
  set u := conj h .CH
  have hu : HasType u 2 := hasType_conj (.par .H .id1) .CH
  have hu_invol : QCEqv 2 (.seq u u) (idN 2) := conj_invol qc_H_id_invol qc_CH_invol
  have hcuc_eq_zuz : QCEqv 2 (conj .CH u) (conj z u) :=
    (r_eq11_iff_cuc_eq_zuz (R := QCEqv) QCEqv.eq1 QCEqv.eq2 QCEqv.eq5 qc_Z_id_comm_CH).mp QCEqv.eq11
  have hzuz : QCEqv 2 (conj z u) (.seq (.par .id1 .H) u) :=
    r_zuz_eq_h1u (R := QCEqv) QCEqv.eq1 QCEqv.eq5 QCEqv.eq7
  have hh1_u : QCEqv 2 (.seq (.par .id1 .H) u) (.seq u (.par .id1 .H)) :=
    r_h1_comm_u (R := QCEqv) QCEqv.eq1 QCEqv.eq2 QCEqv.eq5 QCEqv.eq7
  have hcuc : QCEqv 2 (conj .CH u) (.seq (.par .id1 .H) u) := .trans hcuc_eq_zuz hzuz
  exact .trans (r_pow4_H_CH_eq_ucuc (R := QCEqv))
    (.trans (seq_right hu hcuc)
      (.trans (seq_assoc hu (.par .id1 .H) hu).symm
        (.trans (seq_left hu hh1_u.symm)
          (.trans (seq_assoc hu hu (.par .id1 .H))
            (.trans (seq_right (.par .id1 .H) hu_invol) (id_right (.par .id1 .H)))))))

/-- Elementary 2-qubit derivation of `PP ∘ CH = CH_up ∘ PP` directly in `QCEqv 2`
(zero external hypotheses, via `K = CNOT ∘ CZ ∘ (H ⊗ id1)` and `u ∘ v ∘ u = v ∘ u ∘ v`). -/
private lemma qc_PP_CH_eq_CH_up_PP :
    QCEqv 2 (.seq PP .CH) (.seq CH_up PP) := by
  set H0 := Circ.par .H .id1
  set H1 := Circ.par .id1 .H
  set Z0 := Circ.par .Z .id1
  set Z1 := Circ.par .id1 .Z
  set u := conj H0 .CH
  set v := conj Z1 .CH
  have hH0 : HasType H0 2 := .par .H .id1
  have hH1 : HasType H1 2 := .par .id1 .H
  have hZ0 : HasType Z0 2 := .par .Z .id1
  have hZ1 : HasType Z1 2 := .par .id1 .Z
  have hu : HasType u 2 := hasType_conj hH0 .CH
  have hv : HasType v 2 := hasType_conj hZ1 .CH
  have hu_invol : QCEqv 2 (.seq u u) (idN 2) := conj_invol qc_H_id_invol qc_CH_invol
  have hv_invol : QCEqv 2 (.seq v v) (idN 2) := conj_invol qc_id_Z_invol qc_CH_invol
  -- 1. v = conj CZ CH (from Z1 = CZ_top_white ∘ CZ and [CZ_top_white, CH] = 1):
  have hv_CZ : QCEqv 2 v (conj .CZ .CH) := by
    have hZ_R : QCEqv 2 Z1 (.seq .CZ CZ_top_white) :=
      .trans qc_CZ_top_white_CZ.symm qc_CZ_comm_CZ_top_white.symm
    have hmid : QCEqv 2 (conj CZ_top_white .CH) .CH :=
      conj_of_comm_invol qc_CZ_top_white_invol qc_CZ_top_white_comm_CH.symm
    have a1 : QCEqv 2 (conj Z1 .CH) (conj .CZ (conj CZ_top_white .CH)) := by
      have s0 := QCEqv.seq_cong (seq_right .CH qc_CZ_top_white_CZ.symm) hZ_R
      have p1 := seq_assoc (.seq .CH (.seq hasType_CZ_top_white .CZ)) hasType_CZ_top_white .CZ
      have p2 := (seq_assoc .CZ hasType_CZ_top_white .CH).symm
      have p3 := (seq_assoc .CZ (.seq .CH hasType_CZ_top_white) hasType_CZ_top_white).symm
      exact .trans s0 (.trans p1 (seq_right .CZ (.trans (seq_right hasType_CZ_top_white p2) p3)))
    exact .trans a1 (conj_eq .CZ hmid)
  -- 2. CNOT ∘ CZ = CH ∘ v and CZ ∘ CNOT = v ∘ CH:
  have hCNOT_CZ : QCEqv 2 (.seq CNOT .CZ) (.seq .CH v) :=
    .trans (seq_left .CZ qc_CNOT_eq_CH_CZ_CH)
      (.trans (seq_assoc .CZ (.seq .CZ .CH) .CH)
        (.trans (seq_right .CH (seq_assoc .CZ .CH .CZ)) (seq_right .CH hv_CZ.symm)))
  have hCZ_CNOT : QCEqv 2 (.seq .CZ CNOT) (.seq v .CH) :=
    .trans (seq_right .CZ qc_CNOT_eq_CH_CZ_CH)
      (.trans (seq_right .CZ (AppendixB.seq_assoc .CH .CZ .CH).symm)
        (.trans (AppendixB.seq_assoc .CH (.seq .CH .CZ) .CZ).symm
          (seq_left .CH hv_CZ.symm)))
  -- 3. conj CH v = Z0 ∘ v (from Z0 = (CH ∘ CZ)^4 = (CH ∘ v) ∘ (CH ∘ v)):
  have hZ0_eq_cv2 : QCEqv 2 Z0 (.seq (.seq .CH v) (.seq .CH v)) := by
    have hcv : QCEqv 2 (.seq .CH v) (.seq (.seq .CH .CZ) (.seq .CH .CZ)) :=
      .trans (seq_right .CH hv_CZ)
        (AppendixB.seq_assoc (.seq .CH .CZ) .CZ .CH).symm
    have hre : QCEqv 2 (.seq (.seq .CH .CZ) (.seq (.seq .CH .CZ) (.seq (.seq .CH .CZ) (.seq .CH .CZ))))
        (.seq (.seq (.seq .CH .CZ) (.seq .CH .CZ)) (.seq (.seq .CH .CZ) (.seq .CH .CZ))) :=
      (AppendixB.seq_assoc (.seq (.seq .CH .CZ) (.seq .CH .CZ)) (.seq .CH .CZ) (.seq .CH .CZ)).symm
    exact .trans qc_Z_id_eq_CH_CZ_pow4 (.trans hre (.seq_cong hcv.symm hcv.symm))
  have hcvc : QCEqv 2 (conj .CH v) (.seq Z0 v) := by
    have h1 : QCEqv 2 (.seq (conj .CH v) v) Z0 :=
      .trans (AppendixB.seq_assoc hv (.seq hv .CH) .CH)
        (.trans (seq_right .CH (AppendixB.seq_assoc hv .CH hv))
          (.trans (AppendixB.seq_assoc (.seq .CH hv) hv .CH).symm hZ0_eq_cv2.symm))
    exact (mul_invol_right_iff (hasType_conj .CH hv) hZ0 hv_invol).mp h1
  -- 4. Z0 commutes with v (since Z0 commutes with Z1 and CH):
  have hZ0_v : QCEqv 2 (.seq Z0 v) (.seq v Z0) :=
    .trans (AppendixB.seq_assoc (.seq .CH hZ1) hZ1 hZ0).symm
      (.trans (seq_left (.seq .CH hZ1) (par_comm_11 .Z .Z))
        (.trans (AppendixB.seq_assoc (.seq .CH hZ1) hZ0 hZ1)
          (.trans (seq_right hZ1 (.trans (AppendixB.seq_assoc hZ1 .CH hZ0).symm
            (.trans (seq_left hZ1 qc_Z_id_comm_CH)
              (.trans (AppendixB.seq_assoc hZ1 hZ0 .CH)
                (.trans (seq_right .CH (par_comm_11 .Z .Z)) (AppendixB.seq_assoc hZ0 hZ1 .CH).symm)))))
            (AppendixB.seq_assoc hZ0 (.seq .CH hZ1) hZ1).symm)))
  -- 5. conj CH u = conj Z0 u (from Eq (11)):
  have hcuc : QCEqv 2 (conj .CH u) (conj Z0 u) :=
    (r_eq11_iff_cuc_eq_zuz (R := QCEqv) QCEqv.eq1 QCEqv.eq2 QCEqv.eq5 qc_Z_id_comm_CH).mp QCEqv.eq11
  -- 6. conj CH (conj v u) = conj v u:
  have hCH_vuv : QCEqv 2 (conj .CH (conj v u)) (conj v u) := by
    have s1 := (conj_seq hv (.seq hu hv) qc_CH_invol).symm
    have s2 := (conj_seq hu hv qc_CH_invol).symm
    have h1 : QCEqv 2 (conj .CH (conj v u)) (.seq (.seq Z0 v) (.seq (conj Z0 u) (.seq v Z0))) :=
      .trans s1 (.seq_cong (.trans s2 (.seq_cong (.trans hcvc hZ0_v) hcuc)) hcvc)
    have h2 : QCEqv 2 (.seq (.seq Z0 v) (.seq (conj Z0 u) (.seq v Z0)))
        (.seq Z0 (.seq Z0 (.seq v (.seq u (.seq v (.seq Z0 Z0)))))) := by
      have p1 := AppendixB.seq_assoc (.seq (hasType_conj hZ0 hu) (.seq hv hZ0)) hv hZ0
      have p2 : QCEqv 2 (.seq v (.seq (conj Z0 u) (.seq v Z0)))
          (.seq Z0 (.seq v (.seq u (.seq v (.seq Z0 Z0))))) :=
        .trans (seq_right hv (AppendixB.seq_assoc (.seq hv hZ0) (.seq hu hZ0) hZ0))
          (.trans (AppendixB.seq_assoc (.seq (.seq hu hZ0) (.seq hv hZ0)) hZ0 hv).symm
            (.trans (seq_left (.seq (.seq hu hZ0) (.seq hv hZ0)) hZ0_v.symm)
              (.trans (AppendixB.seq_assoc (.seq (.seq hu hZ0) (.seq hv hZ0)) hv hZ0)
                (seq_right hZ0 (seq_right hv
                  (.trans (AppendixB.seq_assoc (.seq hv hZ0) hZ0 hu)
                    (seq_right hu (.trans (AppendixB.seq_assoc hZ0 hv hZ0).symm
                      (.trans (seq_left hZ0 hZ0_v) (AppendixB.seq_assoc hZ0 hZ0 hv))))))))))
      exact .trans p1 (seq_right hZ0 p2)
    have h3 : QCEqv 2 (.seq Z0 (.seq Z0 (.seq v (.seq u (.seq v (.seq Z0 Z0)))))) (conj v u) :=
      .trans (invol_cancel_left (.seq hv (.seq hu (.seq hv (.seq hZ0 hZ0)))) qc_Z_id_invol)
        (seq_right hv (seq_right hu (.trans (seq_right hv qc_Z_id_invol) (id_right hv))))
    exact .trans h1 (.trans h2 h3)
  -- 7. Let K = CNOT ∘ (CZ ∘ H0), Kinv = H0 ∘ (CZ ∘ CNOT). Then K ∘ CH ∘ Kinv = conj v u!
  set K := Circ.seq CNOT (.seq .CZ H0)
  set Kinv := Circ.seq H0 (.seq .CZ CNOT)
  have hK : HasType K 2 := .seq hasType_CNOT (.seq .CZ hH0)
  have hKinv : HasType Kinv 2 := .seq hH0 (.seq .CZ hasType_CNOT)
  have hK_CH_Kinv : QCEqv 2 (.seq K (.seq .CH Kinv)) (conj v u) := by
    have hK_re : QCEqv 2 K (.seq (.seq CNOT .CZ) H0) := (AppendixB.seq_assoc hH0 .CZ hasType_CNOT).symm
    have h1 : QCEqv 2 (.seq K (.seq .CH Kinv))
        (.seq (.seq CNOT .CZ) (.seq u (.seq .CZ CNOT))) :=
      .trans (seq_left (.seq .CH hKinv) hK_re)
        (.trans (AppendixB.seq_assoc (.seq .CH hKinv) hH0 (.seq hasType_CNOT .CZ))
          (seq_right (.seq hasType_CNOT .CZ)
            (.trans (seq_right hH0 (AppendixB.seq_assoc (.seq .CZ hasType_CNOT) hH0 .CH).symm)
              (AppendixB.seq_assoc (.seq .CZ hasType_CNOT) (.seq .CH hH0) hH0).symm)))
    have h2 : QCEqv 2 (.seq (.seq .CH v) (.seq u (.seq v .CH))) (conj .CH (conj v u)) :=
      .trans (AppendixB.seq_assoc (.seq hu (.seq hv .CH)) hv .CH)
        (seq_right .CH (.trans (seq_right hv (AppendixB.seq_assoc .CH hv hu).symm)
          (AppendixB.seq_assoc .CH (.seq hu hv) hv).symm))
    exact .trans h1 (.trans (.seq_cong (seq_right hu hCZ_CNOT) hCNOT_CZ) (.trans h2 hCH_vuv))
  -- 8. Key Clifford identity: K ∘ (conj CZ_top_white H1) ∘ Kinv = H ⊗ Z!
  have hK_mid : QCEqv 2 (.seq K (.seq (conj CZ_top_white H1) Kinv)) (.par .H .Z) := by
    -- (a) conj H0 CZ_top_white = conj Z0 CNOT_up:
    have hH0_CZtw : QCEqv 2 (conj H0 CZ_top_white) (conj Z0 CNOT_up) := by
      have hH0X0 : QCEqv 2 (conj H0 (.par X .id1)) Z0 :=
        .trans (seq_right hH0 (par_seq_top hasType_X .H))
          (.trans (par_seq_top .H (.seq hasType_X .H)) (par_top_of_qc1 qc1_H_X_H_eq_Z))
      have s1 := (conj_seq (.par hasType_X .id1) (.seq .CZ (.par hasType_X .id1)) qc_H_id_invol).symm
      have s2 := (conj_seq .CZ (.par hasType_X .id1) qc_H_id_invol).symm
      exact .trans s1 (.seq_cong (.trans s2 (.seq_cong hH0X0 qc_CNOT_up_eq_H_CZ_H.symm)) hH0X0)
    -- (b) conj H0 (conj CZ_top_white H1) = conj Z0 (conj CNOT_up H1):
    have hstepA : QCEqv 2 (conj H0 (conj CZ_top_white H1)) (conj Z0 (conj CNOT_up H1)) := by
      have hH0_H1 : QCEqv 2 (conj H0 H1) H1 := conj_of_comm_invol qc_H_id_invol (par_comm_11 .H .H).symm
      have s1 := (conj_seq hasType_CZ_top_white (.seq hH1 hasType_CZ_top_white) qc_H_id_invol).symm
      have s2 := (conj_seq hH1 hasType_CZ_top_white qc_H_id_invol).symm
      have h1 : QCEqv 2 (conj H0 (conj CZ_top_white H1)) (conj (conj Z0 CNOT_up) H1) :=
        .trans s1 (.seq_cong (.trans s2 (.seq_cong hH0_CZtw hH0_H1)) hH0_CZtw)
      have hZ0_H1 : QCEqv 2 (conj Z0 H1) H1 := conj_of_comm_invol qc_Z_id_invol (par_comm_11 .Z .H).symm
      exact .trans h1 (.trans (conj_by_conj hZ0 hasType_CNOT_up hH1)
        (conj_eq hZ0 (conj_eq hasType_CNOT_up hZ0_H1)))
    -- (c) CNOT ∘ CZ ∘ CNOT_up = swap ∘ CNOT ∘ CZ_top_white:
    have hCCC_id : QCEqv 2 (.seq CNOT (.seq .CZ CNOT_up))
        (.seq .swap (.seq CNOT CZ_top_white)) := by
      have h1 : QCEqv 2 (.seq .CZ CNOT_up) (.seq CNOT_up CZ_top_white) :=
        (mul_invol_left_iff (.seq .CZ hasType_CNOT_up) hasType_CZ_top_white
          qc_CNOT_up_invol).mp qc_CNOT_up_conj_CZ
      have h2 : QCEqv 2 (.seq CNOT CNOT_up) (.seq .swap CNOT) :=
        (mul_invol_right_iff (.seq hasType_CNOT hasType_CNOT_up) .swap qc_CNOT_invol).mp
          (.trans (AppendixB.seq_assoc hasType_CNOT hasType_CNOT_up hasType_CNOT) qc_CNOT_CNOT_up_CNOT)
      exact .trans (seq_right hasType_CNOT h1)
        (.trans (AppendixB.seq_assoc hasType_CZ_top_white hasType_CNOT_up hasType_CNOT).symm
          (.trans (seq_left hasType_CZ_top_white h2) (AppendixB.seq_assoc hasType_CZ_top_white hasType_CNOT .swap)))
    have hCCC_inv : QCEqv 2 (.seq CNOT_up (.seq .CZ CNOT))
        (.seq CZ_top_white (.seq CNOT .swap)) := by
      have h1 : QCEqv 2 (.seq CNOT_up .CZ) (.seq CZ_top_white CNOT_up) :=
        (mul_invol_right_iff (.seq hasType_CNOT_up .CZ) hasType_CZ_top_white qc_CNOT_up_invol).mp
          (.trans (AppendixB.seq_assoc hasType_CNOT_up .CZ hasType_CNOT_up) qc_CNOT_up_conj_CZ)
      have h2 : QCEqv 2 (.seq CNOT_up CNOT) (.seq CNOT .swap) :=
        (mul_invol_left_iff (.seq hasType_CNOT_up hasType_CNOT) .swap qc_CNOT_invol).mp
          qc_CNOT_CNOT_up_CNOT
      exact .trans (AppendixB.seq_assoc hasType_CNOT .CZ hasType_CNOT_up).symm
        (.trans (seq_left hasType_CNOT h1)
          (.trans (AppendixB.seq_assoc hasType_CNOT hasType_CNOT_up hasType_CZ_top_white)
            (seq_right hasType_CZ_top_white h2)))
    -- (d) conj CZ_top_white (conj CNOT H1) = Z0 ∘ conj Z1 H1!
    have hstepD : QCEqv 2 (conj CZ_top_white (conj CNOT H1)) (.seq Z0 (conj Z1 H1)) := by
      -- First: conj CNOT H1 = CH_top_white ∘ (Z0 ∘ v)!
      have hCNOT_CH : QCEqv 2 (conj CNOT .CH) (.seq Z0 v) := by
        have a1 : QCEqv 2 (conj CNOT .CH) (conj .CH (conj .CZ .CH)) := by
          have s1 := conj_congr qc_CNOT_eq_CH_CZ_CH (.refl .CH)
          have t1 := AppendixB.seq_assoc (.seq .CH (hasType_conj .CH .CZ)) (.seq .CZ .CH) .CH
          have t2 := AppendixB.seq_assoc (.seq .CH (hasType_conj .CH .CZ)) .CH .CZ
          have t3 := invol_cancel_left (hasType_conj .CH .CZ) qc_CH_invol
          exact .trans s1 (.trans t1 (seq_right .CH (.trans t2 (.trans (seq_right .CZ t3)
            (.trans (seq_right .CZ (AppendixB.seq_assoc .CH .CZ .CH).symm)
              (AppendixB.seq_assoc .CH (.seq .CH .CZ) .CZ).symm)))))
        exact .trans a1 (.trans (conj_eq .CH hv_CZ.symm) hcvc)
      have hCNOT_H1 : QCEqv 2 (conj CNOT H1) (.seq CH_top_white (.seq Z0 v)) :=
        .trans (conj_eq hasType_CNOT qc_CH_top_white_CH.symm)
          (.trans (conj_seq hasType_CH_top_white .CH qc_CNOT_invol).symm
            (.seq_cong hCNOT_CH (conj_of_comm_invol qc_CNOT_invol qc_CNOT_comm_CH_top_white.symm)))
      -- Second: conj CZ_top_white CH_top_white = conj Z1 CH_top_white (conjugate hv_CZ by X ⊗ id1)!
      have hCZtw_CHtw : QCEqv 2 (conj CZ_top_white CH_top_white) (conj Z1 CH_top_white) := by
        have hX0_Z1 : QCEqv 2 (conj (.par X .id1) Z1) Z1 :=
          conj_of_comm_invol qc_X_id_invol (par_comm_11 hasType_X .Z).symm
        have hc := conj_eq (.par hasType_X .id1) hv_CZ
        have sL1 := (conj_seq hZ1 (.seq .CH hZ1) qc_X_id_invol).symm
        have sL2 := (conj_seq .CH hZ1 qc_X_id_invol).symm
        have sR1 := (conj_seq .CZ (.seq .CH .CZ) qc_X_id_invol).symm
        have sR2 := (conj_seq .CH .CZ qc_X_id_invol).symm
        have hL : QCEqv 2 (conj (.par X .id1) v) (conj Z1 CH_top_white) :=
          .trans sL1 (.seq_cong (.trans sL2 (.seq_cong hX0_Z1 (.refl hasType_CH_top_white))) hX0_Z1)
        have hR : QCEqv 2 (conj (.par X .id1) (conj .CZ .CH)) (conj CZ_top_white CH_top_white) :=
          .trans sR1 (.seq_cong (.trans sR2 (.seq_cong (.refl hasType_CZ_top_white) (.refl hasType_CH_top_white))) (.refl hasType_CZ_top_white))
        exact .trans hR.symm (.trans hc.symm hL)
      -- Third: CZ_top_white commutes with Z0 and with v (since CZ_top_white commutes with Z1 and CH):
      have hCZtw_Z0 : QCEqv 2 (.seq CZ_top_white Z0) (.seq Z0 CZ_top_white) := by
        have hsp : QCEqv 2 CZ_top_white (.seq Z1 .CZ) :=
          (mul_invol_right_iff hasType_CZ_top_white hZ1 qc_CZ_invol).mp qc_CZ_top_white_CZ
        exact .trans (seq_left hZ0 hsp)
          (.trans (AppendixB.seq_assoc hZ0 .CZ hZ1)
            (.trans (seq_right hZ1 qc_CZ_comm_Z_id)
              (.trans (AppendixB.seq_assoc .CZ hZ0 hZ1).symm
                (.trans (seq_left .CZ (par_comm_11 .Z .Z).symm)
                  (.trans (AppendixB.seq_assoc .CZ hZ1 hZ0) (seq_right hZ0 hsp.symm))))))
      have hCZtw_Z1 : QCEqv 2 (.seq CZ_top_white Z1) (.seq Z1 CZ_top_white) := by
        have hsp : QCEqv 2 CZ_top_white (.seq Z1 .CZ) :=
          (mul_invol_right_iff hasType_CZ_top_white hZ1 qc_CZ_invol).mp qc_CZ_top_white_CZ
        exact .trans (seq_left hZ1 hsp)
          (.trans (AppendixB.seq_assoc hZ1 .CZ hZ1)
            (.trans (seq_right hZ1 qc_CZ_comm_id_Z) (seq_right hZ1 hsp.symm)))
      have hCZtw_v : QCEqv 2 (.seq CZ_top_white v) (.seq v CZ_top_white) :=
        .trans (seq_assoc (.seq .CH hZ1) hZ1 hasType_CZ_top_white).symm
          (.trans (seq_left (.seq .CH hZ1) hCZtw_Z1)
            (.trans (seq_assoc (.seq .CH hZ1) hasType_CZ_top_white hZ1)
              (.trans (seq_right hZ1 (.trans (seq_assoc hZ1 .CH hasType_CZ_top_white).symm
                (.trans (seq_left hZ1 qc_CZ_top_white_comm_CH)
                  (.trans (seq_assoc hZ1 hasType_CZ_top_white .CH)
                    (.trans (seq_right .CH hCZtw_Z1) (seq_assoc hasType_CZ_top_white hZ1 .CH).symm)))))
                (seq_assoc hasType_CZ_top_white (.seq .CH hZ1) hZ1).symm)))
      have hCZtw_Z0v : QCEqv 2 (conj CZ_top_white (.seq Z0 v)) (.seq Z0 v) :=
        .trans (conj_seq hZ0 hv qc_CZ_top_white_invol).symm
          (.seq_cong (conj_of_comm_invol qc_CZ_top_white_invol hCZtw_v.symm)
            (conj_of_comm_invol qc_CZ_top_white_invol hCZtw_Z0.symm))
      -- Combine!
      have hcomb : QCEqv 2 (conj CZ_top_white (conj CNOT H1))
          (.seq (conj Z1 CH_top_white) (.seq Z0 v)) :=
        .trans (conj_eq hasType_CZ_top_white hCNOT_H1)
          (.trans (conj_seq hasType_CH_top_white (.seq hZ0 hv) qc_CZ_top_white_invol).symm
            (.seq_cong hCZtw_Z0v hCZtw_CHtw))
      -- Pull Z0 to front and combine conj Z1 CH_top_white ∘ conj Z1 CH = conj Z1 H1!
      have hZ0_CHtw : QCEqv 2 (.seq (conj Z1 CH_top_white) Z0) (.seq Z0 (conj Z1 CH_top_white)) :=
        .trans (seq_assoc hZ0 (.seq hasType_CH_top_white hZ1) hZ1)
          (.trans (seq_right hZ1 (.trans (seq_assoc hZ0 hZ1 hasType_CH_top_white)
            (.trans (seq_right hasType_CH_top_white (par_comm_11 .Z .Z).symm)
              (.trans (seq_assoc hZ1 hZ0 hasType_CH_top_white).symm
                (.trans (seq_left hZ1 qc_Z_id_comm_CH_top_white.symm)
                  (seq_assoc hZ1 hasType_CH_top_white hZ0))))))
            (.trans (seq_assoc (.seq hasType_CH_top_white hZ1) hZ0 hZ1).symm
              (.trans (seq_left (.seq hasType_CH_top_white hZ1) (par_comm_11 .Z .Z).symm)
                (seq_assoc (.seq hasType_CH_top_white hZ1) hZ1 hZ0))))
      exact .trans hcomb
        (.trans (seq_assoc hv hZ0 (hasType_conj hZ1 hasType_CH_top_white)).symm
          (.trans (seq_left hv hZ0_CHtw)
            (.trans (seq_assoc hv (hasType_conj hZ1 hasType_CH_top_white) hZ0)
              (seq_right hZ0 (.trans (conj_seq hasType_CH_top_white .CH qc_id_Z_invol)
                (conj_eq hZ1 qc_CH_top_white_CH))))))
    -- (e) Put together K ∘ conj CZ_top_white H1 ∘ Kinv!
    -- First peel off outer H0: K ∘ x ∘ Kinv = (CNOT ∘ CZ) ∘ (conj H0 x) ∘ (CZ ∘ CNOT)
    have hpeel : QCEqv 2 (.seq K (.seq (conj CZ_top_white H1) Kinv))
        (.seq (.seq CNOT .CZ) (.seq (conj H0 (conj CZ_top_white H1)) (.seq .CZ CNOT))) := by
      have hK_re : QCEqv 2 K (.seq (.seq CNOT .CZ) H0) := (seq_assoc hH0 .CZ hasType_CNOT).symm
      exact .trans (seq_left (.seq (hasType_conj hasType_CZ_top_white hH1) hKinv) hK_re)
        (.trans (seq_assoc (.seq (hasType_conj hasType_CZ_top_white hH1) hKinv) hH0 (.seq hasType_CNOT .CZ))
          (seq_right (.seq hasType_CNOT .CZ)
            (.trans (seq_right hH0 (seq_assoc (.seq .CZ hasType_CNOT) hH0 (hasType_conj hasType_CZ_top_white hH1)).symm)
              (seq_assoc (.seq .CZ hasType_CNOT) (.seq (hasType_conj hasType_CZ_top_white hH1) hH0) hH0).symm)))
    -- CNOT ∘ CZ commutes with Z0!
    have hCCZ_Z0 : QCEqv 2 (.seq (.seq CNOT .CZ) Z0) (.seq Z0 (.seq CNOT .CZ)) :=
      .trans (seq_assoc hZ0 .CZ hasType_CNOT)
        (.trans (seq_right hasType_CNOT qc_CZ_comm_Z_id)
          (.trans (seq_assoc .CZ hZ0 hasType_CNOT).symm
            (.trans (seq_left .CZ qc_CNOT_comm_Z_id) (seq_assoc .CZ hasType_CNOT hZ0))))
    have hZ0_CCZ : QCEqv 2 (.seq Z0 (.seq .CZ CNOT)) (.seq (.seq .CZ CNOT) Z0) :=
      .trans (seq_assoc hasType_CNOT .CZ hZ0).symm
        (.trans (seq_left hasType_CNOT qc_CZ_comm_Z_id.symm)
          (.trans (seq_assoc hasType_CNOT hZ0 .CZ)
            (.trans (seq_right .CZ qc_CNOT_comm_Z_id.symm) (seq_assoc hZ0 hasType_CNOT .CZ).symm)))
    -- Push CNOT ∘ CZ across Z0, collapse with CNOT_up into swap ∘ CNOT ∘ CZ_top_white:
    have hmid1 : QCEqv 2 (.seq (.seq CNOT .CZ) (.seq (conj Z0 (conj CNOT_up H1)) (.seq .CZ CNOT)))
        (conj Z0 (.seq (.seq CNOT (.seq .CZ CNOT_up)) (.seq H1 (.seq CNOT_up (.seq .CZ CNOT))))) := by
      have t1 : QCEqv 2 (.seq (.seq CNOT .CZ) (.seq (conj Z0 (conj CNOT_up H1)) (.seq .CZ CNOT)))
          (conj Z0 (.seq (.seq CNOT .CZ) (.seq (conj CNOT_up H1) (.seq .CZ CNOT)))) := by
        have p1 := (seq_assoc (.seq (.seq (hasType_conj hasType_CNOT_up hH1) hZ0) (.seq .CZ hasType_CNOT)) hZ0 (.seq hasType_CNOT .CZ)).symm
        have p2 := seq_left (.seq (.seq (hasType_conj hasType_CNOT_up hH1) hZ0) (.seq .CZ hasType_CNOT)) hCCZ_Z0
        have p3 := seq_assoc (.seq (.seq (hasType_conj hasType_CNOT_up hH1) hZ0) (.seq .CZ hasType_CNOT)) (.seq hasType_CNOT .CZ) hZ0
        have p4 : QCEqv 2 (.seq (.seq (conj CNOT_up H1) Z0) (.seq .CZ CNOT))
            (.seq (conj CNOT_up H1) (.seq (.seq .CZ CNOT) Z0)) :=
          .trans (seq_assoc (.seq .CZ hasType_CNOT) hZ0 (hasType_conj hasType_CNOT_up hH1))
            (seq_right (hasType_conj hasType_CNOT_up hH1) hZ0_CCZ)
        have p5 : QCEqv 2 (.seq (.seq CNOT .CZ) (.seq (conj CNOT_up H1) (.seq (.seq .CZ CNOT) Z0)))
            (.seq (.seq (.seq CNOT .CZ) (.seq (conj CNOT_up H1) (.seq .CZ CNOT))) Z0) :=
          .trans (seq_right (.seq hasType_CNOT .CZ) (seq_assoc hZ0 (.seq .CZ hasType_CNOT) (hasType_conj hasType_CNOT_up hH1)).symm)
            (seq_assoc hZ0 (.seq (hasType_conj hasType_CNOT_up hH1) (.seq .CZ hasType_CNOT)) (.seq hasType_CNOT .CZ)).symm
        exact .trans (seq_right (.seq hasType_CNOT .CZ) (seq_assoc (.seq .CZ hasType_CNOT) (.seq (hasType_conj hasType_CNOT_up hH1) hZ0) hZ0))
          (.trans p1 (.trans p2 (.trans p3 (seq_right hZ0 (.trans (seq_right (.seq hasType_CNOT .CZ) p4) p5)))))
      have t2 : QCEqv 2 (.seq (.seq CNOT .CZ) (.seq (conj CNOT_up H1) (.seq .CZ CNOT)))
          (.seq (.seq CNOT (.seq .CZ CNOT_up)) (.seq H1 (.seq CNOT_up (.seq .CZ CNOT)))) := by
        have a1 := seq_assoc (.seq (hasType_conj hasType_CNOT_up hH1) (.seq .CZ hasType_CNOT)) .CZ hasType_CNOT
        have a2 := (seq_assoc (.seq (.seq hH1 hasType_CNOT_up) (.seq .CZ hasType_CNOT)) hasType_CNOT_up .CZ).symm
        have a3 := seq_assoc (.seq .CZ hasType_CNOT) (.seq hH1 hasType_CNOT_up) hasType_CNOT_up
        have a4 := (seq_assoc (.seq (.seq hH1 hasType_CNOT_up) (.seq .CZ hasType_CNOT)) (.seq .CZ hasType_CNOT_up) hasType_CNOT).symm
        have a5 := seq_assoc (.seq .CZ hasType_CNOT) hasType_CNOT_up hH1
        exact .trans a1 (.trans (seq_right hasType_CNOT (.trans (seq_right .CZ a3) a2))
          (.trans a4 (seq_right (.seq hasType_CNOT (.seq .CZ hasType_CNOT_up)) a5)))
      exact .trans t1 (conj_eq hZ0 t2)
    have hmid2 : QCEqv 2
        (.seq (.seq .swap (.seq CNOT CZ_top_white)) (.seq H1 (.seq CZ_top_white (.seq CNOT .swap))))
        (conj .swap (conj CNOT (conj CZ_top_white H1))) := by
      have a1 := AppendixB.seq_assoc (.seq hH1 (.seq hasType_CZ_top_white (.seq hasType_CNOT .swap))) (.seq hasType_CNOT hasType_CZ_top_white) .swap
      have a2 := AppendixB.seq_assoc (.seq hH1 (.seq hasType_CZ_top_white (.seq hasType_CNOT .swap))) hasType_CZ_top_white hasType_CNOT
      have a3 := (AppendixB.seq_assoc .swap hasType_CNOT hasType_CZ_top_white).symm
      have a4 := (AppendixB.seq_assoc .swap (.seq hasType_CZ_top_white hasType_CNOT) hH1).symm
      have a5 := (AppendixB.seq_assoc .swap (.seq hH1 (.seq hasType_CZ_top_white hasType_CNOT)) hasType_CZ_top_white).symm
      have a6 := (AppendixB.seq_assoc .swap (.seq hasType_CZ_top_white (.seq hH1 (.seq hasType_CZ_top_white hasType_CNOT))) hasType_CNOT).symm
      have b1 := (AppendixB.seq_assoc hasType_CNOT hasType_CZ_top_white hH1).symm
      have b2 := (AppendixB.seq_assoc hasType_CNOT (.seq hH1 hasType_CZ_top_white) hasType_CZ_top_white).symm
      exact .trans a1 (seq_right .swap (.trans a2
        (.trans (seq_right hasType_CNOT (seq_right hasType_CZ_top_white (.trans (seq_right hH1 a3) a4)))
          (.trans (seq_right hasType_CNOT a5)
            (.trans a6 (seq_left .swap (seq_right hasType_CNOT (.trans (seq_right hasType_CZ_top_white b1) b2))))))))
    have hcomm_C_CZtw : QCEqv 2 (conj CNOT (conj CZ_top_white H1)) (conj CZ_top_white (conj CNOT H1)) := by
      have s1 := (conj_seq hasType_CZ_top_white (.seq hH1 hasType_CZ_top_white) qc_CNOT_invol).symm
      have s2 := (conj_seq hH1 hasType_CZ_top_white qc_CNOT_invol).symm
      have hfix := conj_of_comm_invol qc_CNOT_invol qc_CNOT_comm_CZ_top_white.symm
      exact .trans s1 (.seq_cong (.trans s2 (.seq_cong hfix (.refl (hasType_conj hasType_CNOT hH1)))) hfix)
    -- Conjugate Z0 ∘ conj Z1 H1 by swap, then by Z0:
    have hfin : QCEqv 2 (conj Z0 (conj .swap (.seq Z0 (conj Z1 H1)))) (.par .H .Z) := by
      have hsw1 : QCEqv 2 (conj .swap (.seq Z0 (conj Z1 H1))) (.seq Z1 (conj Z0 H0)) := by
        have s1 := (conj_seq hZ0 (hasType_conj hZ1 hH1) qc_swap_invol).symm
        have s2 := (conj_seq hZ1 (.seq hH1 hZ1) qc_swap_invol).symm
        have s3 := (conj_seq hH1 hZ1 qc_swap_invol).symm
        exact .trans s1 (.seq_cong (.trans s2 (.seq_cong (.trans s3
          (.seq_cong (swap_conj_bot .Z) (swap_conj_bot .H))) (swap_conj_bot .Z))) (swap_conj_top .Z))
      have hZ0_fix : QCEqv 2 (conj Z0 Z1) Z1 := conj_of_comm_invol qc_Z_id_invol (par_comm_11 .Z .Z).symm
      exact .trans (conj_eq hZ0 hsw1)
        (.trans (conj_seq hZ1 (hasType_conj hZ0 hH0) qc_Z_id_invol).symm
          (.trans (.seq_cong (conj_conj_self hH0 qc_Z_id_invol) hZ0_fix) (par_bot_top_eq_par .H .Z)))
    exact .trans hpeel (.trans (seq_right (.seq hasType_CNOT .CZ) (seq_left (.seq .CZ hasType_CNOT) hstepA))
      (.trans hmid1 (.trans (conj_eq hZ0 (.trans (.seq_cong (seq_right hH1 hCCC_inv) hCCC_id) hmid2))
        (.trans (conj_eq hZ0 (conj_eq .swap (.trans hcomm_C_CZtw hstepD))) hfin))))
  -- 9. Since both CZ_top_white and H1 commute with CH, conj CZ_top_white H1 commutes with CH!
  have hH1_CH : QCEqv 2 (.seq H1 .CH) (.seq .CH H1) :=
    .trans (seq_left .CH qc_CH_top_white_CH.symm)
      (.trans (seq_assoc .CH .CH hasType_CH_top_white)
        (.trans (seq_assoc .CH .CH hasType_CH_top_white).symm
          (.trans (seq_left .CH qc_CH_comm_CH_top_white.symm)
            (.trans (seq_assoc .CH hasType_CH_top_white .CH) (seq_right .CH qc_CH_top_white_CH)))))
  have hmid_comm_CH : QCEqv 2 (.seq (conj CZ_top_white H1) .CH) (.seq .CH (conj CZ_top_white H1)) :=
    .trans (seq_assoc .CH (.seq hH1 hasType_CZ_top_white) hasType_CZ_top_white)
      (.trans (seq_right hasType_CZ_top_white (.trans (seq_assoc .CH hasType_CZ_top_white hH1)
        (.trans (seq_right hH1 qc_CZ_top_white_comm_CH)
          (.trans (seq_assoc hasType_CZ_top_white .CH hH1).symm
            (.trans (seq_left hasType_CZ_top_white hH1_CH)
              (seq_assoc hasType_CZ_top_white hH1 .CH))))))
        (.trans (seq_assoc (.seq hH1 hasType_CZ_top_white) .CH hasType_CZ_top_white).symm
          (.trans (seq_left (.seq hH1 hasType_CZ_top_white) qc_CZ_top_white_comm_CH)
            (seq_assoc (.seq hH1 hasType_CZ_top_white) hasType_CZ_top_white .CH))))
  -- 10. Conjugate hmid_comm_CH by K (with Kinv ∘ K = idN 2) -> (H ⊗ Z) commutes with (conj v u)!
  have hKinv_K : QCEqv 2 (.seq Kinv K) (idN 2) :=
    .trans (seq_assoc hK (.seq .CZ hasType_CNOT) hH0)
      (.trans (seq_right hH0 (.trans (seq_assoc hK hasType_CNOT .CZ)
        (.trans (seq_right .CZ (.trans (seq_assoc (.seq .CZ hH0) hasType_CNOT hasType_CNOT).symm
          (.trans (seq_left (.seq .CZ hH0) qc_CNOT_invol) (id_left (.seq .CZ hH0)))))
          (invol_cancel_left hH0 qc_CZ_invol)))) qc_H_id_invol)
  have hHZ_comm_vuv : QCEqv 2 (.seq (.par .H .Z) (conj v u)) (.seq (conj v u) (.par .H .Z)) := by
    have h1 := seq_right hK (seq_left hKinv hmid_comm_CH)
    have hL := conj_inv_seq (hasType_conj hasType_CZ_top_white hH1) .CH hKinv_K
    have hR := conj_inv_seq .CH (hasType_conj hasType_CZ_top_white hH1) hKinv_K
    exact .trans (.seq_cong hK_CH_Kinv.symm hK_mid.symm)
      (.trans hL (.trans h1 (.trans hR.symm (.seq_cong hK_mid hK_CH_Kinv))))
  -- 11. Therefore conj (H ⊗ Z) (conj v u) = conj v u, and conj (H ⊗ Z) swaps v ↔ u => u ∘ v ∘ u = v ∘ u ∘ v!
  have hHZ_v : QCEqv 2 (conj (.par .H .Z) v) u := by
    have h1 : QCEqv 2 (conj (.par .H .Z) v) (conj H0 (conj Z1 v)) := by
      have s0 := QCEqv.seq_cong (seq_right hv (par_bot_top_eq_par .H .Z).symm) (par_top_bot_eq_par .H .Z).symm
      have p1 := seq_assoc (.seq hv (.seq hZ1 hH0)) hZ1 hH0
      have p2 := (seq_assoc hH0 hZ1 hv).symm
      have p3 := (seq_assoc hH0 (.seq hv hZ1) hZ1).symm
      exact .trans s0 (.trans p1 (seq_right hH0 (.trans (seq_right hZ1 p2) p3)))
    exact .trans h1 (conj_eq hH0 (conj_conj_self .CH qc_id_Z_invol))
  have hHZ_u : QCEqv 2 (conj (.par .H .Z) u) v := by
    have h1 : QCEqv 2 (conj (.par .H .Z) u) (conj Z1 (conj H0 u)) := by
      have s0 := QCEqv.seq_cong (seq_right hu (par_top_bot_eq_par .H .Z).symm) (par_bot_top_eq_par .H .Z).symm
      have p1 := seq_assoc (.seq hu (.seq hH0 hZ1)) hH0 hZ1
      have p2 := (seq_assoc hZ1 hH0 hu).symm
      have p3 := (seq_assoc hZ1 (.seq hu hH0) hH0).symm
      exact .trans s0 (.trans p1 (seq_right hZ1 (.trans (seq_right hH0 p2) p3)))
    exact .trans h1 (conj_eq hZ1 (conj_conj_self .CH qc_H_id_invol))
  have hHZ_invol : QCEqv 2 (.seq (.par .H .Z) (.par .H .Z)) (idN 2) :=
    par_both_invol' qc1_H_invol qc1_Z_invol
  have huvu_eq_vuv : QCEqv 2 (conj u v) (conj v u) := by
    have s1 := (conj_seq hv (.seq hu hv) hHZ_invol).symm
    have s2 := (conj_seq hu hv hHZ_invol).symm
    have hLHS : QCEqv 2 (conj (.par .H .Z) (conj v u)) (conj u v) :=
      .trans s1 (.seq_cong (.trans s2 (.seq_cong hHZ_v hHZ_u)) hHZ_v)
    exact .trans hLHS.symm (conj_of_comm_invol hHZ_invol hHZ_comm_vuv.symm)
  -- 12. Deduce A2³ ∘ CH = CH ∘ A2³ (where A2 = (H ⊗ Z) ∘ CH), hence PP ∘ CH = CH_up ∘ PP!
  set A2 := Circ.seq (.par .H .Z) .CH
  have hA2 : HasType A2 2 := .seq (.par .H .Z) .CH
  have hA2_3 : QCEqv 2 (.seq A2 (.seq A2 A2)) (.seq H0 (.seq v (.seq u (.seq Z1 .CH)))) := by
    -- A2³ = (H0 ∘ Z1 ∘ CH) ∘ (Z1 ∘ H0 ∘ CH) ∘ (H0 ∘ Z1 ∘ CH) = H0 ∘ v ∘ u ∘ Z1 ∘ CH!
    have hA2_1 : QCEqv 2 A2 (.seq H0 (.seq Z1 .CH)) :=
      .trans (seq_left .CH (par_top_bot_eq_par .H .Z).symm) (seq_assoc .CH hZ1 hH0)
    have hA2_2 : QCEqv 2 A2 (.seq Z1 (.seq H0 .CH)) :=
      .trans (seq_left .CH (par_bot_top_eq_par .H .Z).symm) (seq_assoc .CH hH0 hZ1)
    have h1 := QCEqv.seq_cong (QCEqv.seq_cong hA2_1 hA2_2) hA2_1
    -- Reassociate (H0 ∘ (Z1 ∘ CH)) ∘ ((Z1 ∘ (H0 ∘ CH)) ∘ (H0 ∘ (Z1 ∘ CH))) = H0 ∘ (v ∘ (u ∘ (Z1 ∘ CH)))!
    have p1 : QCEqv 2 (.seq (.seq Z1 (.seq H0 .CH)) (.seq H0 (.seq Z1 .CH)))
        (.seq Z1 (.seq u (.seq Z1 .CH))) :=
      .trans (seq_assoc (.seq hH0 (.seq hZ1 .CH)) (.seq hH0 .CH) hZ1)
        (seq_right hZ1 (.trans (seq_assoc (.seq hH0 (.seq hZ1 .CH)) .CH hH0)
          (.trans (seq_right hH0 (seq_assoc (.seq hZ1 .CH) hH0 .CH).symm)
            (seq_assoc (.seq hZ1 .CH) (.seq .CH hH0) hH0).symm)))
    have p2 : QCEqv 2 (.seq (.seq H0 (.seq Z1 .CH)) (.seq Z1 (.seq u (.seq Z1 .CH))))
        (.seq H0 (.seq v (.seq u (.seq Z1 .CH)))) :=
      .trans (seq_assoc (.seq hZ1 (.seq hu (.seq hZ1 .CH))) (.seq hZ1 .CH) hH0)
        (seq_right hH0 (.trans (seq_assoc (.seq hZ1 (.seq hu (.seq hZ1 .CH))) .CH hZ1)
          (.trans (seq_right hZ1 (seq_assoc (.seq hu (.seq hZ1 .CH)) hZ1 .CH).symm)
            (seq_assoc (.seq hu (.seq hZ1 .CH)) (.seq .CH hZ1) hZ1).symm)))
    exact .trans h1 (.trans (seq_right (.seq hH0 (.seq hZ1 .CH)) p1) p2)
  have hA2_3_comm : QCEqv 2 (.seq (.seq A2 (.seq A2 A2)) .CH) (.seq .CH (.seq A2 (.seq A2 A2))) := by
    have hL : QCEqv 2 (.seq (.seq H0 (.seq v (.seq u (.seq Z1 .CH)))) .CH)
        (.seq H0 (.seq (.seq v u) Z1)) :=
      .trans (seq_assoc .CH (.seq hv (.seq hu (.seq hZ1 .CH))) hH0)
        (seq_right hH0 (.trans (seq_assoc .CH (.seq hu (.seq hZ1 .CH)) hv)
          (.trans (seq_right hv (.trans (seq_assoc .CH (.seq hZ1 .CH) hu)
            (seq_right hu (invol_cancel_right hZ1 qc_CH_invol))))
            (seq_assoc hZ1 hu hv).symm)))
    have hR : QCEqv 2 (.seq .CH (.seq H0 (.seq v (.seq u (.seq Z1 .CH)))))
        (.seq H0 (.seq (.seq u (.seq v (.seq u v))) Z1)) := by
      have insL : QCEqv 2 (.seq .CH (.seq H0 (.seq v (.seq u (.seq Z1 .CH)))))
          (.seq H0 (.seq u (.seq v (.seq u (.seq Z1 .CH))))) :=
        .trans (invol_cancel_left (.seq .CH (.seq hH0 (.seq hv (.seq hu (.seq hZ1 .CH))))) qc_H_id_invol).symm
          (seq_right hH0 (.trans (seq_right hH0 (AppendixB.seq_assoc (.seq hv (.seq hu (.seq hZ1 .CH))) hH0 .CH).symm)
            (AppendixB.seq_assoc (.seq hv (.seq hu (.seq hZ1 .CH))) (.seq .CH hH0) hH0).symm))
      have insR : QCEqv 2 (.seq Z1 .CH) (.seq v Z1) :=
        (mul_invol_right_iff (.seq hZ1 .CH) hv qc_id_Z_invol).mp (AppendixB.seq_assoc hZ1 .CH hZ1)
      have re : QCEqv 2 (.seq u (.seq v (.seq u (.seq v Z1)))) (.seq (.seq u (.seq v (.seq u v))) Z1) :=
        .trans (seq_right hu (seq_right hv (AppendixB.seq_assoc hZ1 hv hu).symm))
          (.trans (seq_right hu (AppendixB.seq_assoc hZ1 (.seq hu hv) hv).symm)
            (AppendixB.seq_assoc hZ1 (.seq hv (.seq hu hv)) hu).symm)
      exact .trans insL (seq_right hH0 (.trans (seq_right hu (seq_right hv (seq_right hu insR))) re))
    have hvu : QCEqv 2 (.seq v u) (.seq u (.seq v (.seq u v))) :=
      (mul_invol_left_iff (.seq hv hu) (hasType_conj hv hu) hu_invol).mp huvu_eq_vuv
    exact .trans (seq_left .CH hA2_3)
      (.trans hL (.trans (seq_right hH0 (seq_left hZ1 hvu))
        (.trans hR.symm (seq_right .CH hA2_3.symm))))
  -- Finally PP = swap ∘ A2³ and swap ∘ CH = CH_up ∘ swap!
  have hPP_eq : QCEqv 2 PP (.seq .swap (.seq A2 (.seq A2 A2))) := by
    unfold PP chain
    exact seq_right .swap (.trans (AppendixB.seq_assoc (.seq (.par .H .Z) (.seq .CH hA2)) .CH (.par .H .Z)).symm
      (seq_right hA2 (AppendixB.seq_assoc hA2 .CH (.par .H .Z)).symm))
  have hsw_CH : QCEqv 2 (.seq .swap .CH) (.seq CH_up .swap) :=
    (mul_invol_right_iff (.seq .swap .CH) hasType_CH_up qc_swap_invol).mp (AppendixB.seq_assoc .swap .CH .swap)
  exact .trans (seq_left .CH hPP_eq)
    (.trans (seq_assoc .CH (.seq hA2 (.seq hA2 hA2)) .swap)
      (.trans (seq_right .swap hA2_3_comm)
        (.trans (seq_assoc (.seq hA2 (.seq hA2 hA2)) .CH .swap).symm
          (.trans (seq_left (.seq hA2 (.seq hA2 hA2)) hsw_CH)
            (.trans (seq_assoc (.seq hA2 (.seq hA2 hA2)) .swap hasType_CH_up)
              (seq_right hasType_CH_up hPP_eq.symm))))))

/-- In `QCEqv 3`, `CH_02` commutes with `id1 ⊗ CH` (3-line corollary of `qc_PP_CH_eq_CH_up_PP`,
Eq `(13)`, and Eq `(18)`!). -/
private lemma qc_CH_02_comm_id1_CH :
    QCEqv 3 (.seq CH_02 (.par .id1 .CH)) (.seq (.par .id1 .CH) CH_02) := by
  -- PP is trivially invertible: PP = swap ∘ A2³, PPinv = A2inv³ ∘ swap!
  set A2 := Circ.seq (.par .H .Z) .CH
  set A2inv := Circ.seq .CH (.par .H .Z)
  have hA2 : HasType A2 2 := .seq (.par .H .Z) .CH
  have hA2inv : HasType A2inv 2 := .seq .CH (.par .H .Z)
  have hHZ_invol : QCEqv 2 (.seq (.par .H .Z) (.par .H .Z)) (idN 2) :=
    par_both_invol' qc1_H_invol qc1_Z_invol
  have hA2_inv : QCEqv 2 (.seq A2 A2inv) (idN 2) :=
    .trans (seq_assoc hA2inv .CH (.par .H .Z))
      (.trans (seq_right (.par .H .Z) (invol_cancel_left (.par .H .Z) qc_CH_invol)) hHZ_invol)
  set PPinv := Circ.seq (.seq A2inv (.seq A2inv A2inv)) .swap
  have hPP_eq : QCEqv 2 PP (.seq .swap (.seq A2 (.seq A2 A2))) := by
    unfold PP chain
    exact seq_right .swap (.trans (seq_assoc (.seq (.par .H .Z) (.seq .CH hA2)) .CH (.par .H .Z)).symm
      (seq_right hA2 (seq_assoc hA2 .CH (.par .H .Z)).symm))
  have hA3_inv : QCEqv 2 (.seq (.seq A2 (.seq A2 A2)) (.seq A2inv (.seq A2inv A2inv))) (idN 2) := by
    have s1 := seq_assoc (.seq hA2inv (.seq hA2inv hA2inv)) (.seq hA2 hA2) hA2
    have s2 := seq_assoc (.seq hA2inv (.seq hA2inv hA2inv)) hA2 hA2
    have s3 := (seq_assoc (.seq hA2inv hA2inv) hA2inv hA2).symm
    have s4 := (seq_assoc hA2inv hA2inv hA2).symm
    exact .trans s1 (.trans (seq_right hA2 (.trans s2 (.trans (seq_right hA2
      (.trans s3 (.trans (seq_left (.seq hA2inv hA2inv) hA2_inv) (id_left (.seq hA2inv hA2inv)))))
      (.trans s4 (.trans (seq_left hA2inv hA2_inv) (id_left hA2inv)))))) hA2_inv)
  have hPP_PPinv : QCEqv 2 (.seq PP PPinv) (idN 2) :=
    .trans (seq_left (.seq (.seq hA2inv (.seq hA2inv hA2inv)) .swap) hPP_eq)
      (.trans (seq_assoc (.seq (.seq hA2inv (.seq hA2inv hA2inv)) .swap) (.seq hA2 (.seq hA2 hA2)) .swap)
        (.trans (seq_right .swap (.trans (seq_assoc .swap (.seq hA2inv (.seq hA2inv hA2inv)) (.seq hA2 (.seq hA2 hA2))).symm
          (.trans (seq_left .swap hA3_inv) (id_left .swap)))) qc_swap_invol))
  have hPP12_inv : QCEqv 3 (.seq (.par .id1 PP) (.par .id1 PPinv)) (idN 3) := by
    have hid3 : QCEqv 3 (.par .id1 (idN 2)) (idN 3) :=
      .trans (.par_cong (.prop (.symm (.empty_left .id1))) (.refl (hasType_idN 2)))
        (.prop (prop_idN_add 1 2))
    exact .trans (qc_id1_par_seq (.seq (.seq hA2inv (.seq hA2inv hA2inv)) .swap) hasType_PP)
      (.trans (.par_cong (.refl .id1) hPP_PPinv) hid3)
  -- Push (id1 ⊗ PP) past (CZ ⊗ id1) ∘ (id1 ⊗ CH) = (id1 ⊗ CH) ∘ (CZ ⊗ id1) (Eq 13):
  have h18 : QCEqv 3 (.seq (.par .id1 PP) (.par .CZ .id1)) (.seq (.par .CH .id1) (.par .id1 PP)) := by
    simpa [chain] using QCEqv.eq18
  have hPP_CH : QCEqv 3 (.seq (.par .id1 PP) (.par .id1 .CH))
      (.seq (.par .id1 CH_up) (.par .id1 PP)) :=
    .trans (qc_id1_par_seq .CH hasType_PP)
      (.trans (.par_cong (.refl .id1) qc_PP_CH_eq_CH_up_PP)
        (qc_id1_par_seq hasType_PP hasType_CH_up).symm)
  have hCZ01_t : HasType (.par .CZ .id1) 3 := .par .CZ .id1
  have hCH01_t : HasType (.par .CH .id1) 3 := .par .CH .id1
  have hCH12_t : HasType (.par .id1 .CH) 3 := .par .id1 .CH
  have hPP12_t : HasType (.par .id1 PP) 3 := .par .id1 hasType_PP
  have hCHup12_t : HasType (.par .id1 CH_up) 3 := .par .id1 hasType_CH_up
  have hpushL : QCEqv 3 (.seq (.par .id1 PP) (.seq (.par .CZ .id1) (.par .id1 .CH)))
      (.seq (.seq (.par .CH .id1) (.par .id1 CH_up)) (.par .id1 PP)) :=
    .trans (r_seq_assoc (R := QCEqv) hCH12_t hCZ01_t hPP12_t).symm
      (.trans (seq_left hCH12_t h18)
        (.trans (r_seq_assoc (R := QCEqv) hCH12_t hPP12_t hCH01_t)
          (.trans (seq_right hCH01_t hPP_CH)
            (r_seq_assoc (R := QCEqv) hPP12_t hCHup12_t hCH01_t).symm)))
  have hpushR : QCEqv 3 (.seq (.par .id1 PP) (.seq (.par .id1 .CH) (.par .CZ .id1)))
      (.seq (.seq (.par .id1 CH_up) (.par .CH .id1)) (.par .id1 PP)) :=
    .trans (r_seq_assoc (R := QCEqv) hCZ01_t hCH12_t hPP12_t).symm
      (.trans (seq_left hCZ01_t hPP_CH)
        (.trans (r_seq_assoc (R := QCEqv) hCZ01_t hPP12_t hCHup12_t)
          (.trans (seq_right hCHup12_t h18)
            (r_seq_assoc (R := QCEqv) hPP12_t hCH01_t hCHup12_t).symm)))
  have hCH01_CHup : QCEqv 3 (.seq (.par .CH .id1) (.par .id1 CH_up))
      (.seq (.par .id1 CH_up) (.par .CH .id1)) :=
    r_cancel_right_inv (R := QCEqv) hPP12_inv
      (.trans hpushL.symm (.trans (seq_right hPP12_t qc_CZ_id1_comm_id1_CH.symm) hpushR))
  -- Conjugate hCH01_CHup by id1 ⊗ swap!
  have hsw_CHup : QCEqv 3 (conj (.par .id1 .swap) (.par .id1 CH_up)) (.par .id1 .CH) :=
    .trans (seq_right (.par .id1 .swap) (qc_id1_par_seq .swap hasType_CH_up))
      (.trans (qc_id1_par_seq (.seq hasType_CH_up .swap) .swap)
        (.par_cong (.refl .id1) (conj_conj_self .CH qc_swap_invol)))
  have hconj := conj_comm qc_id1_swap_invol hCH01_CHup
  exact .trans (.seq_cong hsw_CHup.symm (.refl hasType_CH_02))
    (.trans hconj (.seq_cong (.refl hasType_CH_02) hsw_CHup))

/-- `QCEqv` derives `(18') : (CNOT ⊗ id1) ∘ (id1 ⊗ CH) ∘ (CNOT ⊗ id1) = CH_02 ∘ (id1 ⊗ CH)`. -/
theorem qc_derives_eq18' :
    QCEqv 3
      (chain 3 [.par CNOT .id1, .par .id1 .CH, .par CNOT .id1])
      (chain 3 [.par .id1 .CH, CH_02]) := by
  set A := Circ.seq (.par .id1 (.par .H .Z)) (.par .id1 .CH)
  set Ainv := Circ.seq (.par .id1 .CH) (.par .id1 (.par .H .Z))
  set Z2 := Circ.par (idN 2) .Z
  have hA_t : HasType A 3 := .seq (.par .id1 (.par .H .Z)) (.par .id1 .CH)
  have hAinv_t : HasType Ainv 3 := .seq (.par .id1 .CH) (.par .id1 (.par .H .Z))
  have hZ2_t : HasType Z2 3 := .par (hasType_idN 2) .Z
  have hH1_t : HasType (.par (.par .id1 .H) .id1) 3 := .par (.par .id1 .H) .id1
  have hC01_t : HasType (.par CNOT .id1) 3 := .par hasType_CNOT .id1
  have hCH12_t : HasType (.par .id1 .CH) 3 := .par .id1 .CH
  have hCZ01_t : HasType (.par .CZ .id1) 3 := .par .CZ .id1
  have hCH01_t : HasType (.par .CH .id1) 3 := .par .CH .id1
  have hsw12_t : HasType (.par .id1 .swap) 3 := .par .id1 .swap
  have ⟨hAinv_A, hA_Ainv, hStep1, hStep3p, hS12_CH02, hPP12⟩ :=
    r_eq18_steps (R := QCEqv) QCEqv.eq1 QCEqv.eq2 QCEqv.eq4 QCEqv.eq5 QCEqv.eq6
      QCEqv.eq10 QCEqv.eq12 QCEqv.eq13 QCEqv.eq14 QCEqv.eq15 QCEqv.eq9 qc_CH_02_comm_id1_CH
  -- From Eq (18): S12 ∘ A ∘ A ∘ A ∘ CZ01 = CH01 ∘ S12 ∘ A ∘ A ∘ A
  -- Cancel S12 on left (using S12 ∘ CH02 = CH01 ∘ S12), use Step 1 on right & cancel A on right,
  -- use Step 3' on left & cancel A on left => Step 2: A ∘ CNOT01 = (CZ01 ∘ conj Z2 CH_02) ∘ A!
  have h18 : QCEqv 3 (.seq (.par .id1 PP) (.par .CZ .id1)) (.seq (.par .CH .id1) (.par .id1 PP)) := by
    simpa [chain] using QCEqv.eq18
  have hAAA_CZ : QCEqv 3 (.seq (.seq A (.seq A A)) (.par .CZ .id1))
      (.seq CH_02 (.seq A (.seq A A))) := by
    have h1 : QCEqv 3 (.seq (.par .id1 .swap) (.seq (.seq A (.seq A A)) (.par .CZ .id1)))
        (.seq (.par .id1 .swap) (.seq CH_02 (.seq A (.seq A A)))) :=
      .trans (r_seq_assoc (R := QCEqv) hCZ01_t (.seq hA_t (.seq hA_t hA_t)) hsw12_t).symm
        (.trans (seq_left hCZ01_t hPP12.symm)
          (.trans h18
            (.trans (seq_right hCH01_t hPP12)
              (.trans (r_seq_assoc (R := QCEqv) (.seq hA_t (.seq hA_t hA_t)) hsw12_t hCH01_t).symm
                (.trans (seq_left (.seq hA_t (.seq hA_t hA_t)) hS12_CH02.symm)
                  (r_seq_assoc (R := QCEqv) (.seq hA_t (.seq hA_t hA_t)) hasType_CH_02 hsw12_t))))))
    exact cancel_left_invol qc_id1_swap_invol h1
  have hStep2 : QCEqv 3 (.seq A (.par CNOT .id1))
      (.seq (.seq (.par .CZ .id1) (conj Z2 CH_02)) A) := by
    -- LHS: A ∘ (A ∘ CNOT01) ∘ A = A ∘ A ∘ (A ∘ CZ01) = (A ∘ A ∘ A) ∘ CZ01
    have hL : QCEqv 3 (.seq A (.seq (.seq A (.par CNOT .id1)) A))
        (.seq (.seq A (.seq A A)) (.par .CZ .id1)) :=
      .trans (seq_right hA_t (.trans (r_seq_assoc (R := QCEqv) hA_t hC01_t hA_t)
        (seq_right hA_t hStep1.symm)))
        (.trans (seq_right hA_t (r_seq_assoc (R := QCEqv) (.par .CZ .id1) hA_t hA_t).symm)
          (r_seq_assoc (R := QCEqv) (.par .CZ .id1) (.seq hA_t hA_t) hA_t).symm)
    -- RHS: A ∘ ((CZ01 ∘ conj Z2 CH_02) ∘ A) ∘ A = CH_02 ∘ (A ∘ A ∘ A)
    have hR : QCEqv 3 (.seq A (.seq (.seq (.seq (.par .CZ .id1) (conj Z2 CH_02)) A) A))
        (.seq CH_02 (.seq A (.seq A A))) :=
      .trans (seq_right hA_t (r_seq_assoc (R := QCEqv) hA_t hA_t (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02))))
        (.trans (r_seq_assoc (R := QCEqv) (.seq hA_t hA_t) (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02)) hA_t).symm
          (.trans (seq_left (.seq hA_t hA_t) hStep3p)
            (r_seq_assoc (R := QCEqv) (.seq hA_t hA_t) hA_t hasType_CH_02)))
    exact r_cancel_right_inv (R := QCEqv) hA_Ainv
      (r_cancel_left_inv (R := QCEqv) hAinv_A (.trans hL (.trans hAAA_CZ hR.symm)))
  -- Cancel id1 ⊗ (H ⊗ Z) on left of Step 2 to get CH12 ∘ CNOT01 ∘ CH12 = CNOT01 ∘ CH02!
  have hHZ_invol : QCEqv 3 (.seq (.par .id1 (.par .H .Z)) (.par .id1 (.par .H .Z))) (idN 3) :=
    qc_id1_par_invol (par_both_invol' qc1_H_invol qc1_Z_invol)
  have hZ2_invol : QCEqv 3 (.seq Z2 Z2) (idN 3) :=
    qc_par_idN_left_invol (k := 2) (.trans qc1_Z_invol (.prop (.symm (.empty_left .id1))))
  have hH1_invol : QCEqv 3 (.seq (.par (.par .id1 .H) .id1) (.par (.par .id1 .H) .id1)) (idN 3) :=
    qc_par_id1_invol qc_id_H_invol
  have hH1_eq : QCEqv 3 (.par (.par .id1 .H) .id1) (.par .id1 (.par .H .id1)) :=
    .prop (.par_assoc .id1 .H .id1)
  have hZ2_eq : QCEqv 3 Z2 (.par .id1 (.par .id1 .Z)) :=
    .trans (.par_cong (.prop (.par_cong (.empty_left .id1) (.refl .id1))) (.refl .Z))
      (.prop (.par_assoc .id1 .id1 .Z))
  have hHZ12_split : QCEqv 3 (.par .id1 (.par .H .Z)) (.seq (.par (.par .id1 .H) .id1) Z2) :=
    .trans (.par_cong (.refl .id1) (par_top_bot_eq_par .H .Z).symm)
      (.trans (qc_id1_par_seq (.par .id1 .Z) (.par .H .id1)).symm
        (.seq_cong hZ2_eq.symm hH1_eq.symm))
  have hCZ01_Z2 : QCEqv 3 (.seq (.par .CZ .id1) Z2) (.seq Z2 (.par .CZ .id1)) := by
    have hcz : QCEqv 3 (.par .CZ .id1) (.par .CZ (idN 1)) :=
      .par_cong (.refl .CZ) (.prop (.symm (.empty_left .id1)))
    exact .trans (seq_left hZ2_t hcz)
      (.trans (qc_par_disjoint_comm .CZ .Z) (seq_right hZ2_t hcz.symm))
  have hH1_CH02 : QCEqv 3 (.seq (.par (.par .id1 .H) .id1) CH_02) (.seq CH_02 (.par (.par .id1 .H) .id1)) := by
    have hH1_sw : QCEqv 3 (conj (.par .id1 .swap) (.par .id1 (.par .H .id1))) (.par .id1 (.par .id1 .H)) :=
      .trans (seq_right (.par .id1 .swap) (qc_id1_par_seq .swap (.par .H .id1)))
        (.trans (qc_id1_par_seq (.seq (.par .H .id1) .swap) .swap)
          (.par_cong (.refl .id1) (swap_conj_top .H)))
    have hH2_eq : QCEqv 3 (.par .id1 (.par .id1 .H)) (.par (idN 2) .H) :=
      .trans (.prop (.symm (.par_assoc .id1 .id1 .H)))
        (.par_cong (.prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))) (.refl .H))
    have hH2_CH01 : QCEqv 3 (.seq (.par .id1 (.par .id1 .H)) (.par .CH .id1))
        (.seq (.par .CH .id1) (.par .id1 (.par .id1 .H))) := by
      have hch : QCEqv 3 (.par .CH .id1) (.par .CH (idN 1)) :=
        .par_cong (.refl .CH) (.prop (.symm (.empty_left .id1)))
      exact .trans (.seq_cong hch hH2_eq)
        (.trans (qc_par_disjoint_comm .CH .H).symm (.seq_cong hH2_eq.symm hch.symm))
    have hback : QCEqv 3 (conj (.par .id1 .swap) (.par .id1 (.par .id1 .H))) (.par (.par .id1 .H) .id1) :=
      .trans (conj_symm_invol qc_id1_swap_invol hH1_sw) hH1_eq.symm
    unfold CH_02 chain
    exact .trans (.seq_cong (.refl hasType_CH_02) hback.symm)
      (.trans (conj_comm qc_id1_swap_invol hH2_CH01) (.seq_cong hback (.refl hasType_CH_02)))
  have hH1_Z2 : QCEqv 3 (.seq (.par (.par .id1 .H) .id1) Z2) (.seq Z2 (.par (.par .id1 .H) .id1)) :=
    .trans (.seq_cong hZ2_eq hH1_eq)
      (.trans (qc_id1_par_seq (.par .id1 .Z) (.par .H .id1))
        (.trans (.par_cong (.refl .id1) (par_comm_11 .H .Z))
          (.trans (qc_id1_par_seq (.par .H .id1) (.par .id1 .Z)).symm
            (.seq_cong hH1_eq.symm hZ2_eq.symm))))
  have hCNOT01 : QCEqv 3 (.par CNOT .id1) (conj (.par (.par .id1 .H) .id1) (.par .CZ .id1)) :=
    (QCEqv.trans (seq_right hH1_t (qc_par_id1_seq (.par .id1 .H) .CZ))
      (qc_par_id1_seq (.seq .CZ (.par .id1 .H)) (.par .id1 .H))).symm
  -- Multiply Step 2 on left by (id1 ⊗ (H ⊗ Z)) and on right by (id1 ⊗ CH):
  have hCH12_CNOT_CH12 : QCEqv 3 (conj (.par .id1 .CH) (.par CNOT .id1))
      (.seq (.par CNOT .id1) CH_02) := by
    have h1 : QCEqv 3 (conj (.par .id1 .CH) (.par CNOT .id1))
        (.seq (.par .id1 (.par .H .Z)) (.seq (.seq (.par .CZ .id1) (conj Z2 CH_02)) (.par .id1 (.par .H .Z)))) := by
      have p1 : QCEqv 3 (.seq (.par .id1 (.par .H .Z)) (.seq A (.seq (.par CNOT .id1) (.par .id1 .CH))))
          (conj (.par .id1 .CH) (.par CNOT .id1)) :=
        .trans (seq_right (.par .id1 (.par .H .Z))
          (r_seq_assoc (R := QCEqv) (.seq hC01_t hCH12_t) hCH12_t (.par .id1 (.par .H .Z))))
          (invol_cancel_left (hasType_conj hCH12_t hC01_t) hHZ_invol)
      have p2 : QCEqv 3 (.seq A (.seq (.par CNOT .id1) (.par .id1 .CH)))
          (.seq (.seq (.par .CZ .id1) (conj Z2 CH_02)) (.par .id1 (.par .H .Z))) :=
        .trans (r_seq_assoc (R := QCEqv) hCH12_t hC01_t hA_t).symm
          (.trans (seq_left hCH12_t hStep2)
            (.trans (r_seq_assoc (R := QCEqv) hCH12_t hA_t (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02)))
              (seq_right (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02))
                (invol_cancel_right (.par .id1 (.par .H .Z)) qc_id1_CH_invol))))
      exact .trans p1.symm (seq_right (.par .id1 (.par .H .Z)) p2)
    have h2 : QCEqv 3
        (.seq (.par .id1 (.par .H .Z)) (.seq (.seq (.par .CZ .id1) (conj Z2 CH_02)) (.par .id1 (.par .H .Z))))
        (.seq (.par CNOT .id1) CH_02) := by
      -- Substitute H⊗Z = H1 ∘ Z2 on left and Z2 ∘ H1 on right, cancel Z2², push H1 past CH_02!
      have hHZ_R : QCEqv 3 (.par .id1 (.par .H .Z)) (.seq Z2 (.par (.par .id1 .H) .id1)) :=
        .trans hHZ12_split hH1_Z2
      have hZ_mid : QCEqv 3 (.seq Z2 (.seq (.seq (.par .CZ .id1) (conj Z2 CH_02)) Z2))
          (.seq (.par .CZ .id1) CH_02) :=
        .trans (seq_right hZ2_t (r_seq_assoc (R := QCEqv) hZ2_t (hasType_conj hZ2_t hasType_CH_02) (.par .CZ .id1)))
          (.trans (r_seq_assoc (R := QCEqv) (.seq (hasType_conj hZ2_t hasType_CH_02) hZ2_t) (.par .CZ .id1) hZ2_t).symm
            (.trans (seq_left (.seq (hasType_conj hZ2_t hasType_CH_02) hZ2_t) hCZ01_Z2.symm)
              (.trans (r_seq_assoc (R := QCEqv) (.seq (hasType_conj hZ2_t hasType_CH_02) hZ2_t) hZ2_t (.par .CZ .id1))
                (seq_right (.par .CZ .id1)
                  (.trans (seq_right hZ2_t
                    (.trans (r_seq_assoc (R := QCEqv) hZ2_t (.seq hasType_CH_02 hZ2_t) hZ2_t)
                      (seq_right hZ2_t (invol_cancel_right hasType_CH_02 hZ2_invol))))
                    (invol_cancel_left hasType_CH_02 hZ2_invol))))))
      have hstepA : QCEqv 3
          (.seq (.seq (.par (.par .id1 .H) .id1) Z2)
            (.seq (.seq (.par .CZ .id1) (conj Z2 CH_02)) (.seq Z2 (.par (.par .id1 .H) .id1))))
          (conj (.par (.par .id1 .H) .id1) (.seq (.par .CZ .id1) CH_02)) :=
        .trans (r_seq_assoc (R := QCEqv) (.seq (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02)) (.seq hZ2_t hH1_t)) hZ2_t hH1_t)
          (seq_right hH1_t (.trans (seq_right hZ2_t (r_seq_assoc (R := QCEqv) hH1_t hZ2_t (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02))).symm)
            (.trans (r_seq_assoc (R := QCEqv) hH1_t (.seq (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02)) hZ2_t) hZ2_t).symm
              (seq_left hH1_t hZ_mid))))
      exact .trans (.seq_cong (seq_right (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02)) hHZ_R) hHZ12_split)
        (.trans hstepA (.trans (conj_seq (.par .CZ .id1) hasType_CH_02 hH1_invol).symm
          (.seq_cong (conj_of_comm_invol hH1_invol hH1_CH02.symm) hCNOT01.symm)))
    exact .trans h1 h2
  -- Finally, convert CH12 ∘ CNOT01 ∘ CH12 = CNOT01 ∘ CH02 to CNOT01 ∘ CH12 ∘ CNOT01 = CH02 ∘ CH12!
  have hCNOT01_invol : QCEqv 3 (.seq (.par CNOT .id1) (.par CNOT .id1)) (idN 3) :=
    qc_par_id1_invol qc_CNOT_invol
  have h2 : QCEqv 3 (conj (.par CNOT .id1) (.par .id1 .CH)) (.seq CH_02 (.par .id1 .CH)) := by
    have a1 : QCEqv 3 (.seq (.par .id1 .CH) (.par CNOT .id1))
        (.seq (.par CNOT .id1) (.seq CH_02 (.par .id1 .CH))) :=
      (mul_invol_right_iff (.seq hCH12_t hC01_t)
        (.seq hC01_t hasType_CH_02) qc_id1_CH_invol).mp
        (.trans (r_seq_assoc (R := QCEqv) hCH12_t hC01_t hCH12_t) hCH12_CNOT_CH12)
      |>.trans (r_seq_assoc (R := QCEqv) hCH12_t hasType_CH_02 hC01_t)
    exact (mul_invol_left_iff (.seq hCH12_t hC01_t)
      (.seq hasType_CH_02 hCH12_t) hCNOT01_invol).mpr a1
  simpa [chain] using h2

lemma QCEqvP13Prime.toQCEqv {n c1 c2} (h : QCEqvP13Prime n c1 c2) : QCEqv n c1 c2 := by
  induction h with
  | prop hp => exact .prop hp
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
  | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
  | eq1 => exact .eq1
  | eq2 => exact .eq2
  | eq3 => exact .eq3
  | eq5 => exact .eq5
  | eq6 => exact .eq6
  | eq7 => exact .eq7
  | eq8 => exact .eq8
  | eq10 => exact .eq10
  | eq11' => exact qc_derives_eq11'
  | eq14 => exact .eq14
  | eq15 => exact .eq15
  | eq17 => exact .eq17
  | eq18' => exact qc_derives_eq18'
  | eq19 k hk => exact .eq19 k hk

/-! #### 4c: `QCEqvP13Prime` derives `(9), (4), (13), (12), (16), (11), (18)` (so `QCEqv → QCEqvP13Prime`) -/

private theorem p13p_derives_eq9 :
    QCEqvP13Prime 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ]) :=
  derive_eq9 QCEqvP13Prime.eq1 QCEqvP13Prime.eq8

private theorem p13p_derives_eq4 :
    QCEqvP13Prime 2 (chain 2 [.CZ, .CZ]) (idN 2) :=
  derive_eq4 QCEqvP13Prime.eq1 QCEqvP13Prime.eq2 QCEqvP13Prime.eq6 QCEqvP13Prime.eq8

private theorem p13p_derives_eq13 :
    QCEqvP13Prime 3 (chain 3 [.par .CZ .id1, .par .id1 .CH]) (chain 3 [.par .id1 .CH, .par .CZ .id1]) :=
  derive_eq13 p13p_derives_eq4 QCEqvP13Prime.eq5 QCEqvP13Prime.eq15

private theorem p13p_derives_eq12 :
    QCEqvP13Prime 3 (chain 3 [.par .CZ .id1, .par .id1 .CZ]) (chain 3 [.par .id1 .CZ, .par .CZ .id1]) :=
  derive_eq12 p13p_derives_eq4 QCEqvP13Prime.eq5 p13p_derives_eq9 QCEqvP13Prime.eq15

private theorem p13p_derives_eq16 :
    QCEqvP13Prime 3
      (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02]) :=
  derive_eq16 QCEqvP13Prime.eq1 QCEqvP13Prime.eq2 p13p_derives_eq4 QCEqvP13Prime.eq6
    p13p_derives_eq9 QCEqvP13Prime.eq10 p13p_derives_eq12 QCEqvP13Prime.eq14

/-- Derive `(Z ⊗ id1) ∘ CH = CH ∘ (Z ⊗ id1)` purely in `QCEqvP13Prime` (without Eq `(11)`!),
via `Z ⊗ id1 = (CH ∘ CZ)^4`. -/
private lemma p13p_Z_id_comm_CH :
    QCEqvP13Prime 2 (.seq (.par .Z .id1) .CH) (.seq .CH (.par .Z .id1)) := by
  have hH1 : QCEqvP13Prime 1 (.seq .H .H) .id1 := by simpa [chain] using QCEqvP13Prime.eq1
  have hZ1 : QCEqvP13Prime 1 (.seq .Z .Z) .id1 := by simpa [chain] using QCEqvP13Prime.eq2
  have hX1 : QCEqvP13Prime 1 (.seq X X) .id1 := by
    unfold X chain
    have s1 := r_seq_assoc (R := QCEqvP13Prime) (.seq .H (.seq .Z .H)) (.seq .Z .H) .H
    have s2 := r_seq_assoc (R := QCEqvP13Prime) (.seq .H (.seq .Z .H)) .H .Z
    have s4 : QCEqvP13Prime 1 (.seq .H (.seq .H (.seq .Z .H))) (.seq .Z .H) :=
      .trans (r_symm (r_seq_assoc (.seq .Z .H) .H .H))
        (.trans (r_seq_left (.seq .Z .H) hH1)
          (.prop (.trans (.seq_cong (.refl (.seq .Z .H)) (.symm (.empty_left .id1))) (.id_left (.seq .Z .H)))))
    have s5 : QCEqvP13Prime 1 (.seq .Z (.seq .Z .H)) .H :=
      .trans (r_symm (r_seq_assoc .H .Z .Z))
        (.trans (r_seq_left .H hZ1)
          (.prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H))))
    exact .trans s1 (.trans (r_seq_right .H (.trans s2 (.trans (r_seq_right .Z s4) s5))) hH1)
  have hHXH : QCEqvP13Prime 1 (conj .H X) .Z := by
    unfold X chain
    have a1 : QCEqvP13Prime 1 (.seq .H (.seq (.seq .H (.seq .Z .H)) .H))
        (.seq (.seq .H .H) (.seq (.seq .Z .H) .H)) :=
      .trans (r_seq_right .H (r_seq_assoc .H (.seq .Z .H) .H))
        (r_symm (r_seq_assoc (.seq (.seq .Z .H) .H) .H .H))
    have a2 : QCEqvP13Prime 1 (.seq (.seq .H .H) (.seq (.seq .Z .H) .H)) (.seq (.seq .Z .H) .H) :=
      .trans (r_seq_left (.seq (.seq .Z .H) .H) hH1)
        (.prop (.trans (.seq_cong (.refl (.seq (.seq .Z .H) .H)) (.symm (.empty_left .id1)))
          (.id_left (.seq (.seq .Z .H) .H))))
    have a3 : QCEqvP13Prime 1 (.seq (.seq .Z .H) .H) .Z :=
      .trans (r_seq_assoc .H .H .Z)
        (.trans (r_seq_right .Z hH1)
          (.prop (.trans (.seq_cong (.symm (.empty_left .id1)) (.refl .Z)) (.id_right .Z))))
    exact .trans a1 (.trans a2 a3)
  have hH0 : QCEqvP13Prime 2 (.seq (.par .H .id1) (.par .H .id1)) (idN 2) := r_par_top_invol hH1
  have hH1_2 : QCEqvP13Prime 2 (.seq (.par .id1 .H) (.par .id1 .H)) (idN 2) := r_par_bot_invol hH1
  have hHH : QCEqvP13Prime 2 (.seq (.par .H .H) (.par .H .H)) (idN 2) := r_par_both_invol hH1 hH1
  have hZ0 : QCEqvP13Prime 2 (.seq (.par .Z .id1) (.par .Z .id1)) (idN 2) := r_par_top_invol hZ1
  have hZ1_2 : QCEqvP13Prime 2 (.seq (.par .id1 .Z) (.par .id1 .Z)) (idN 2) := r_par_bot_invol hZ1
  have hX0 : QCEqvP13Prime 2 (.seq (.par X .id1) (.par X .id1)) (idN 2) := r_par_top_invol hX1
  have hCZ : QCEqvP13Prime 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using p13p_derives_eq4
  have hCH : QCEqvP13Prime 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using QCEqvP13Prime.eq5
  have hCZtw : QCEqvP13Prime 2 (.seq CZ_top_white CZ_top_white) (idN 2) := r_conj_invol hX0 hCZ
  have hCHtw : QCEqvP13Prime 2 (.seq CH_top_white CH_top_white) (idN 2) := r_conj_invol hX0 hCH
  have hCNOT : QCEqvP13Prime 2 (.seq CNOT CNOT) (idN 2) := r_conj_invol hH1_2 hCZ
  have hCNOTup : QCEqvP13Prime 2 (.seq CNOT_up CNOT_up) (idN 2) := r_conj_invol r_swap_invol hCNOT
  have h6 : QCEqvP13Prime 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by simpa [chain] using QCEqvP13Prime.eq6
  have h7 : QCEqvP13Prime 2 (.seq CH_top_white .CH) (.par .id1 .H) := by simpa [chain] using QCEqvP13Prime.eq7
  have h9 : QCEqvP13Prime 2 (.seq .swap .CZ) (.seq .CZ .swap) := by simpa [chain] using p13p_derives_eq9
  have h10 : QCEqvP13Prime 2 (.seq CZ_top_white .CH) (.seq .CH CZ_top_white) := by simpa [chain] using QCEqvP13Prime.eq10
  have hsw_CZ : QCEqvP13Prime 2 (conj .swap .CZ) .CZ := r_conj_of_comm_invol r_swap_invol h9.symm
  -- 1. CNOT = CH ∘ CZ ∘ CH (from eq5, eq7, eq10):
  have hCH_comm_CHtw : QCEqvP13Prime 2 (.seq .CH CH_top_white) (.seq CH_top_white .CH) :=
    (r_comm_of_invol_prod hCHtw hCH (.trans (.seq_cong h7 h7) hH1_2)).symm
  have hCZ_comm_CHtw : QCEqvP13Prime 2 (.seq .CZ CH_top_white) (.seq CH_top_white .CZ) :=
    .trans (.seq_cong (.refl hasType_CH_top_white) (r_conj_conj_self .CZ hX0).symm)
      (.trans (r_conj_comm hX0 h10) (.seq_cong (r_conj_conj_self .CZ hX0) (.refl hasType_CH_top_white)))
  have hCNOT_eq : QCEqvP13Prime 2 CNOT (conj .CH .CZ) := by
    have hH_L : QCEqvP13Prime 2 (.par .id1 .H) (.seq .CH CH_top_white) := .trans h7.symm hCH_comm_CHtw.symm
    have s1 : QCEqvP13Prime 2 CNOT (.seq (.seq .CH CH_top_white) (.seq .CZ (.seq CH_top_white .CH))) :=
      .seq_cong (r_seq_right .CZ h7.symm) hH_L
    have s2 : QCEqvP13Prime 2 (.seq (.seq .CH CH_top_white) (.seq .CZ (.seq CH_top_white .CH)))
        (.seq .CH (.seq (conj CH_top_white .CZ) .CH)) :=
      .trans (r_seq_assoc (.seq .CZ (.seq hasType_CH_top_white .CH)) hasType_CH_top_white .CH)
        (r_seq_right .CH (.trans (r_seq_right hasType_CH_top_white (r_symm (r_seq_assoc .CH hasType_CH_top_white .CZ)))
          (r_symm (r_seq_assoc .CH (.seq .CZ hasType_CH_top_white) hasType_CH_top_white))))
    exact .trans s1 (.trans s2 (r_seq_right .CH (r_seq_left .CH (r_conj_of_comm_invol hCHtw hCZ_comm_CHtw))))
  -- 2. CNOT commutes with CZ_top_white:
  have hCZ_comm_CZtw : QCEqvP13Prime 2 (.seq .CZ CZ_top_white) (.seq CZ_top_white .CZ) :=
    (r_comm_of_invol_prod hCZtw hCZ (.trans (.seq_cong h6 h6) hZ1_2)).symm
  have hCNOT_comm_CZtw : QCEqvP13Prime 2 (.seq CNOT CZ_top_white) (.seq CZ_top_white CNOT) := by
    have h1 : QCEqvP13Prime 2 (conj CZ_top_white CNOT) CNOT :=
      .trans (r_conj_eq hasType_CZ_top_white hCNOT_eq)
        (.trans (r_symm (r_conj_seq .CH (.seq .CZ .CH) hCZtw))
          (.trans (r_seq_right (hasType_conj hasType_CZ_top_white .CH) (r_symm (r_conj_seq .CZ .CH hCZtw)))
            (.trans (.seq_cong (.seq_cong (r_conj_of_comm_invol hCZtw h10.symm)
              (r_conj_of_comm_invol hCZtw hCZ_comm_CZtw)) (r_conj_of_comm_invol hCZtw h10.symm))
              hCNOT_eq.symm)))
    exact r_comm_of_conj_invol hCZtw h1
  -- 3. CNOT ∘ (id1 ⊗ Z) ∘ CNOT = Z ⊗ Z:
  have hCNOT_X0 : QCEqvP13Prime 2 (conj CNOT (.par X .id1)) (.par X X) := by
    have hctw : QCEqvP13Prime 2 CNOT_top_white (conj (.par .id1 .H) CZ_top_white) := by
      have hcomm := r_conj_of_comm_invol hX0 (r_symm (r_par_comm_11 (R := QCEqvP13Prime) hasType_X .H))
      exact .trans (r_symm (r_conj_seq (.par .id1 .H) (.seq .CZ (.par .id1 .H)) hX0))
        (.trans (r_seq_right (hasType_conj (.par hasType_X .id1) (.par .id1 .H))
          (r_symm (r_conj_seq .CZ (.par .id1 .H) hX0)))
          (.seq_cong (.seq_cong hcomm (.refl hasType_CZ_top_white)) hcomm))
    have hctw_C : QCEqvP13Prime 2 (.seq CNOT_top_white CNOT) (.par .id1 X) :=
      .trans (r_seq_left hasType_CNOT hctw)
        (.trans (r_conj_seq hasType_CZ_top_white .CZ hH1_2)
          (.trans (r_conj_eq (.par .id1 .H) h6)
            (.trans (r_seq_right (.par .id1 .H) (r_par_seq_bot .Z .H)) (r_par_seq_bot .H (.seq .Z .H)))))
    have h1 : QCEqvP13Prime 2 (.seq (.par X .id1) (conj CNOT (.par X .id1))) (.par .id1 X) :=
      .trans (r_seq_right (.par hasType_X .id1) (r_symm (r_seq_assoc hasType_CNOT (.par hasType_X .id1) hasType_CNOT)))
        (.trans (r_symm (r_seq_assoc hasType_CNOT (.seq hasType_CNOT (.par hasType_X .id1)) (.par hasType_X .id1)))
          hctw_C)
    exact .trans ((r_mul_invol_left_iff (hasType_conj hasType_CNOT (.par hasType_X .id1))
      (.par .id1 hasType_X) hX0).mp h1) (r_par_top_bot_eq_par hasType_X hasType_X)
  have hCNOTup_eq : QCEqvP13Prime 2 CNOT_up (conj (.par .H .id1) .CZ) :=
    .trans (r_symm (r_conj_seq (.par .id1 .H) (.seq .CZ (.par .id1 .H)) r_swap_invol))
      (.trans (r_seq_right (hasType_conj .swap (.par .id1 .H)) (r_symm (r_conj_seq .CZ (.par .id1 .H) r_swap_invol)))
        (.seq_cong (.seq_cong (r_swap_conj_bot .H) hsw_CZ) (r_swap_conj_bot .H)))
  have hHH_CNOT : QCEqvP13Prime 2 (conj (.par .H .H) CNOT) CNOT_up := by
    have b := QCEqvP13Prime.seq_cong (r_seq_right hasType_CNOT (r_symm (r_par_bot_top_eq_par (R := QCEqvP13Prime) .H .H)))
      (r_symm (r_par_top_bot_eq_par (R := QCEqvP13Prime) .H .H))
    have h1 : QCEqvP13Prime 2 (conj (.par .H .H) CNOT) (conj (.par .H .id1) (conj (.par .id1 .H) CNOT)) :=
      .trans b (.trans (r_seq_assoc (.seq hasType_CNOT (.seq (.par .id1 .H) (.par .H .id1))) (.par .id1 .H) (.par .H .id1))
        (r_seq_right (.par .H .id1) (.trans (r_seq_right (.par .id1 .H) (r_symm (r_seq_assoc (.par .H .id1) (.par .id1 .H) hasType_CNOT)))
          (r_symm (r_seq_assoc (.par .H .id1) (.seq hasType_CNOT (.par .id1 .H)) (.par .id1 .H))))))
    exact .trans h1 (.trans (r_conj_eq (.par .H .id1) (r_conj_conj_self .CZ hH1_2)) hCNOTup_eq.symm)
  have hCNOT_idZ : QCEqvP13Prime 2 (conj CNOT (.par .id1 .Z)) (.par .Z .Z) := by
    have hup : QCEqvP13Prime 2 (conj CNOT_up (.par .Z .id1)) (.par .Z .Z) := by
      have hHX : QCEqvP13Prime 2 (conj (.par .H .H) (.par X .id1)) (.par .Z .id1) := by
        have hR1 : QCEqvP13Prime 1 (.seq .H (.seq .id1 .H)) .id1 :=
          .trans (r_seq_right .H (.prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H)))) hH1
        exact .trans (r_seq_right (.par .H .H) (r_interchange2 .H hasType_X .H .id1))
          (.trans (r_interchange2 (.seq hasType_X .H) .H (.seq .id1 .H) .H) (.par_cong hHXH hR1))
      have hHXX : QCEqvP13Prime 2 (conj (.par .H .H) (.par X X)) (.par .Z .Z) :=
        .trans (r_seq_right (.par .H .H) (r_interchange2 .H hasType_X .H hasType_X))
          (.trans (r_interchange2 (.seq hasType_X .H) .H (.seq hasType_X .H) .H) (.par_cong hHXH hHXH))
      have hL : QCEqvP13Prime 2 (conj (.par .H .H) (conj CNOT (.par X .id1))) (conj CNOT_up (.par .Z .id1)) :=
        .trans (r_symm (r_conj_seq hasType_CNOT (.seq (.par hasType_X .id1) hasType_CNOT) hHH))
          (.trans (r_seq_right (hasType_conj (.par .H .H) hasType_CNOT)
            (r_symm (r_conj_seq (.par hasType_X .id1) hasType_CNOT hHH)))
            (.seq_cong (.seq_cong hHH_CNOT hHX) hHH_CNOT))
      exact .trans hL.symm (.trans (r_conj_eq (.par .H .H) hCNOT_X0) hHXX)
    have hL : QCEqvP13Prime 2 (conj .swap (conj CNOT_up (.par .Z .id1))) (conj CNOT (.par .id1 .Z)) :=
      .trans (r_symm (r_conj_seq hasType_CNOT_up (.seq (.par .Z .id1) hasType_CNOT_up) r_swap_invol))
        (.trans (r_seq_right (hasType_conj .swap hasType_CNOT_up)
          (r_symm (r_conj_seq (.par .Z .id1) hasType_CNOT_up r_swap_invol)))
          (.seq_cong (.seq_cong (r_conj_conj_self hasType_CNOT r_swap_invol) (r_swap_conj_top .Z))
            (r_conj_conj_self hasType_CNOT r_swap_invol)))
    exact .trans hL.symm (.trans (r_conj_eq .swap hup) (r_swap_conj_both .Z .Z))
  -- 4. CZ_bot_white ∘ CZ = Z ⊗ id1 and CNOT ∘ CZ ∘ CNOT = CZ_bot_white:
  have hsw_CZtw : QCEqvP13Prime 2 (conj .swap CZ_top_white) CZ_bot_white :=
    .trans (r_symm (r_conj_seq (.par hasType_X .id1) (.seq .CZ (.par hasType_X .id1)) r_swap_invol))
      (.trans (r_seq_right (hasType_conj .swap (.par hasType_X .id1))
        (r_symm (r_conj_seq .CZ (.par hasType_X .id1) r_swap_invol)))
        (.seq_cong (.seq_cong (r_swap_conj_top hasType_X) hsw_CZ) (r_swap_conj_top hasType_X)))
  have hCZbw_CZ : QCEqvP13Prime 2 (.seq CZ_bot_white .CZ) (.par .Z .id1) :=
    .trans (.seq_cong hsw_CZ.symm hsw_CZtw.symm)
      (.trans (r_conj_seq hasType_CZ_top_white .CZ r_swap_invol)
        (.trans (r_conj_eq .swap h6) (r_swap_conj_bot .Z)))
  have hCZ_comm_Z0 : QCEqvP13Prime 2 (.seq .CZ (.par .Z .id1)) (.seq (.par .Z .id1) .CZ) := by
    have hCZbw_invol : QCEqvP13Prime 2 (.seq CZ_bot_white CZ_bot_white) (idN 2) :=
      r_conj_invol (r_par_bot_invol hX1) hCZ
    have hcomm : QCEqvP13Prime 2 (.seq .CZ CZ_bot_white) (.seq CZ_bot_white .CZ) :=
      (r_comm_of_invol_prod hCZbw_invol hCZ (.trans (.seq_cong hCZbw_CZ hCZbw_CZ) hZ0)).symm
    exact .trans (r_seq_right .CZ hCZbw_CZ.symm)
      (.trans (r_symm (r_seq_assoc .CZ hasType_CZ_bot_white .CZ))
        (.trans (r_seq_left .CZ hcomm) (r_seq_left .CZ hCZbw_CZ)))
  have hCNOT_CZ : QCEqvP13Prime 2 (conj CNOT .CZ) CZ_bot_white := by
    have h1 : QCEqvP13Prime 2 (.seq CZ_top_white (conj CNOT .CZ)) (.par .Z .Z) :=
      .trans (r_seq_left (hasType_conj hasType_CNOT .CZ)
        (r_conj_of_comm_invol hCNOT hCNOT_comm_CZtw.symm).symm)
        (.trans (r_conj_seq hasType_CZ_top_white .CZ hCNOT)
          (.trans (r_conj_eq hasType_CNOT h6) hCNOT_idZ))
    have h2 := (r_mul_invol_left_iff (hasType_conj hasType_CNOT .CZ) (.par .Z .Z) hCZtw).mp h1
    have h3 : QCEqvP13Prime 2 (.seq CZ_top_white (.par .Z .Z)) (.seq .CZ (.par .Z .id1)) :=
      .trans (r_seq_right hasType_CZ_top_white (r_symm (r_par_bot_top_eq_par (R := QCEqvP13Prime) .Z .Z)))
        (.trans (r_symm (r_seq_assoc (.par .Z .id1) (.par .id1 .Z) hasType_CZ_top_white))
          (r_seq_left (.par .Z .id1) ((r_mul_invol_left_iff .CZ (.par .id1 .Z) hCZtw).mp h6).symm))
    have h4 : QCEqvP13Prime 2 (.seq .CZ (.par .Z .id1)) CZ_bot_white :=
      .trans hCZ_comm_Z0 ((r_mul_invol_right_iff hasType_CZ_bot_white (.par .Z .id1) hCZ).mp hCZbw_CZ).symm
    exact .trans h2 (.trans h3 h4)
  -- 5. Z ⊗ id1 = (CH ∘ CZ)^4, hence (Z ⊗ id1) commutes with CH!
  set p := Circ.seq .CH .CZ
  set q := Circ.seq .CZ .CH
  have hp : HasType p 2 := .seq .CH .CZ
  have hq : HasType q 2 := .seq .CZ .CH
  have hZ4 : QCEqvP13Prime 2 (.par .Z .id1) (.seq p (.seq p (.seq p p))) := by
    have hbot : QCEqvP13Prime 2 CZ_bot_white (conj (conj .CH .CZ) .CZ) :=
      .trans hCNOT_CZ.symm (r_conj_congr hCNOT_eq (.refl .CZ))
    have h4 : QCEqvP13Prime 2 (.seq (conj (conj .CH .CZ) .CZ) .CZ) (.seq p (.seq p (.seq p p))) := by
      have p1 : QCEqvP13Prime 2 (conj .CH .CZ) (.seq p .CH) := r_symm (r_seq_assoc .CH .CZ .CH)
      have s1 := r_seq_left .CZ (r_conj_congr p1 (.refl .CZ))
      have r1 : QCEqvP13Prime 2 (.seq (.seq .CZ (.seq p .CH)) .CZ) (.seq .CZ (.seq p p)) :=
        .trans (r_seq_assoc .CZ (.seq hp .CH) .CZ) (r_seq_right .CZ (r_seq_assoc .CZ .CH hp))
      have r2 : QCEqvP13Prime 2 (.seq (.seq (.seq p .CH) (.seq .CZ (.seq p .CH))) .CZ)
          (.seq (.seq p .CH) (.seq .CZ (.seq p p))) :=
        .trans (r_seq_assoc .CZ (.seq .CZ (.seq hp .CH)) (.seq hp .CH)) (r_seq_right (.seq hp .CH) r1)
      have r3 : QCEqvP13Prime 2 (.seq (.seq p .CH) (.seq .CZ (.seq p p))) (.seq p (.seq p (.seq p p))) :=
        .trans (r_seq_assoc (.seq .CZ (.seq hp hp)) .CH hp)
          (r_seq_right hp (r_symm (r_seq_assoc (.seq hp hp) .CZ .CH)))
      exact .trans s1 (.trans r2 r3)
    exact .trans hCZbw_CZ.symm (.trans (r_seq_left .CZ hbot) h4)
  have hpq : QCEqvP13Prime 2 (.seq p q) (idN 2) :=
    .trans (r_symm (r_seq_assoc .CH .CZ hp))
      (.trans (r_seq_left .CH (.trans (r_seq_assoc .CZ .CZ .CH) (.trans (r_seq_right .CH hCZ) (r_id_right .CH)))) hCH)
  have hconj_p : QCEqvP13Prime 2 (conj .CH p) q :=
    .trans (r_seq_right .CH (r_seq_assoc .CH .CZ .CH)) (r_invol_cancel_left hq hCH)
  have hconjZ : QCEqvP13Prime 2 (conj .CH (.par .Z .id1)) (.seq q (.seq q (.seq q q))) :=
    .trans (r_conj_eq .CH hZ4)
      (.trans (r_symm (r_conj_seq hp (.seq hp (.seq hp hp)) hCH))
        (.seq_cong (.trans (r_symm (r_conj_seq hp (.seq hp hp) hCH))
          (.seq_cong (.trans (r_symm (r_conj_seq hp hp hCH)) (.seq_cong hconj_p hconj_p)) hconj_p)) hconj_p))
  have hp4q4 : QCEqvP13Prime 2 (.seq (.seq p (.seq p (.seq p p))) (.seq q (.seq q (.seq q q)))) (idN 2) := by
    have a1 : QCEqvP13Prime 2 (.seq (.seq p (.seq p (.seq p p))) (.seq q (.seq q (.seq q q))))
        (.seq p (.seq p (.seq p (.seq (.seq p q) (.seq q (.seq q q)))))) :=
      .trans (r_seq_assoc (.seq hq (.seq hq (.seq hq hq))) (.seq hp (.seq hp hp)) hp)
        (r_seq_right hp (.trans (r_seq_assoc (.seq hq (.seq hq (.seq hq hq))) (.seq hp hp) hp)
          (r_seq_right hp (.trans (r_seq_assoc (.seq hq (.seq hq (.seq hq hq))) hp hp)
            (r_seq_right hp (r_symm (r_seq_assoc (.seq hq (.seq hq hq)) hq hp)))))))
    exact .trans a1
      (.trans (r_seq_right hp (r_seq_right hp (r_seq_right hp (.trans (r_seq_left (.seq hq (.seq hq hq)) hpq) (r_id_left (.seq hq (.seq hq hq)))))))
        (.trans (r_seq_right hp (r_seq_right hp (r_symm (r_seq_assoc (.seq hq hq) hq hp))))
          (.trans (r_seq_right hp (r_seq_right hp (.trans (r_seq_left (.seq hq hq) hpq) (r_id_left (.seq hq hq)))))
            (.trans (r_seq_right hp (r_symm (r_seq_assoc hq hq hp)))
              (.trans (r_seq_right hp (.trans (r_seq_left hq hpq) (r_id_left hq))) hpq)))))
  have hp4_invol : QCEqvP13Prime 2 (.seq (.seq p (.seq p (.seq p p))) (.seq p (.seq p (.seq p p)))) (idN 2) :=
    .trans (.seq_cong hZ4.symm hZ4.symm) hZ0
  have hq4_eq_p4 : QCEqvP13Prime 2 (.seq q (.seq q (.seq q q))) (.seq p (.seq p (.seq p p))) :=
    r_cancel_left_invol hp4_invol (.trans hp4q4 hp4_invol.symm)
  exact r_comm_of_conj_invol hCH (.trans hconjZ (.trans hq4_eq_p4 hZ4.symm))

private theorem p13p_derives_eq11 :
    QCEqvP13Prime 2
      (chain 2 [.CH, .par .H .id1, .par .Z .id1, .CH, .par .H .id1])
      (chain 2 [.par .H .id1, .par .Z .id1, .CH, .par .H .id1, .CH]) := by
  set h := Circ.par .H .id1
  set z := Circ.par .Z .id1
  set u := conj h .CH
  have hH1 : QCEqvP13Prime 1 (.seq .H .H) .id1 := by simpa [chain] using QCEqvP13Prime.eq1
  have hH0 : QCEqvP13Prime 2 (.seq h h) (idN 2) := r_par_top_invol hH1
  have hCH : QCEqvP13Prime 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using QCEqvP13Prime.eq5
  have hu_invol : QCEqvP13Prime 2 (.seq u u) (idN 2) := r_conj_invol hH0 hCH
  have hu : HasType u 2 := hasType_conj (.par .H .id1) .CH
  have hucuc : QCEqvP13Prime 2 (.seq u (.seq .CH (.seq u .CH))) (.par .id1 .H) :=
    .trans (r_pow4_H_CH_eq_ucuc (R := QCEqvP13Prime)).symm QCEqvP13Prime.eq11'
  have hh1_u : QCEqvP13Prime 2 (.seq (.par .id1 .H) u) (.seq u (.par .id1 .H)) :=
    r_h1_comm_u (R := QCEqvP13Prime) QCEqvP13Prime.eq1 QCEqvP13Prime.eq2 QCEqvP13Prime.eq5 QCEqvP13Prime.eq7
  have hcuc : QCEqvP13Prime 2 (conj .CH u) (.seq (.par .id1 .H) u) :=
    .trans ((r_mul_invol_left_iff (hasType_conj .CH hu) (.par .id1 .H) hu_invol).mp hucuc) hh1_u.symm
  have hzuz : QCEqvP13Prime 2 (conj z u) (.seq (.par .id1 .H) u) :=
    r_zuz_eq_h1u (R := QCEqvP13Prime) QCEqvP13Prime.eq1 QCEqvP13Prime.eq5 QCEqvP13Prime.eq7
  exact (r_eq11_iff_cuc_eq_zuz (R := QCEqvP13Prime) QCEqvP13Prime.eq1 QCEqvP13Prime.eq2
    QCEqvP13Prime.eq5 p13p_Z_id_comm_CH).mpr (.trans hcuc hzuz.symm)

private theorem p13p_derives_eq18 :
    QCEqvP13Prime 3
      (chain 3 [.par .CZ .id1, .par .id1 PP])
      (chain 3 [.par .id1 PP, .par .CH .id1]) := by
  have hH1 : QCEqvP13Prime 1 (.seq .H .H) .id1 := by simpa [chain] using QCEqvP13Prime.eq1
  have hZ1 : QCEqvP13Prime 1 (.seq .Z .Z) .id1 := by simpa [chain] using QCEqvP13Prime.eq2
  have hCZ : QCEqvP13Prime 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using p13p_derives_eq4
  have hCH : QCEqvP13Prime 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using QCEqvP13Prime.eq5
  have hCNOT : QCEqvP13Prime 2 (.seq CNOT CNOT) (idN 2) := r_conj_invol (r_par_bot_invol hH1) hCZ
  have hCNOT01_invol : QCEqvP13Prime 3 (.seq (.par CNOT .id1) (.par CNOT .id1)) (idN 3) :=
    r_par_id1_invol hCNOT
  have hCH01 : QCEqvP13Prime 3 (.seq (.par .CH .id1) (.par .CH .id1)) (idN 3) := r_par_id1_invol hCH
  have hCH12 : QCEqvP13Prime 3 (.seq (.par .id1 .CH) (.par .id1 .CH)) (idN 3) := r_id1_par_invol hCH
  have hCH02 : QCEqvP13Prime 3 (.seq CH_02 CH_02) (idN 3) := by
    unfold CH_02 chain; exact r_conj_invol r_id1_swap_invol hCH01
  have h18' : QCEqvP13Prime 3 (conj (.par CNOT .id1) (.par .id1 .CH)) (.seq CH_02 (.par .id1 .CH)) := by
    simpa [chain] using QCEqvP13Prime.eq18'
  -- Immediately from (18'): CH_02 ∘ (id1 ⊗ CH) is an involution, so CH_02 commutes with id1 ⊗ CH!
  have hCH02_CH12 : QCEqvP13Prime 3 (.seq CH_02 (.par .id1 .CH)) (.seq (.par .id1 .CH) CH_02) :=
    r_comm_of_invol_prod hCH02 hCH12
      (.trans (.seq_cong h18'.symm h18'.symm) (r_conj_invol hCNOT01_invol hCH12))
  set A := Circ.seq (.par .id1 (.par .H .Z)) (.par .id1 .CH)
  set Z2 := Circ.par (idN 2) .Z
  have hA_t : HasType A 3 := .seq (.par .id1 (.par .H .Z)) (.par .id1 .CH)
  have hZ2_t : HasType Z2 3 := .par (hasType_idN 2) .Z
  have hH1_t : HasType (.par (.par .id1 .H) .id1) 3 := .par (.par .id1 .H) .id1
  have ⟨_, _, hStep1, hStep3p, hS12_CH02, hPP12⟩ :=
    r_eq18_steps (R := QCEqvP13Prime) QCEqvP13Prime.eq1 QCEqvP13Prime.eq2 p13p_derives_eq4
      QCEqvP13Prime.eq5 QCEqvP13Prime.eq6 QCEqvP13Prime.eq10 p13p_derives_eq12 p13p_derives_eq13
      QCEqvP13Prime.eq14 QCEqvP13Prime.eq15 p13p_derives_eq9 hCH02_CH12
  -- Derive Step 2: A ∘ (CNOT ⊗ id1) = ((CZ ⊗ id1) ∘ conj Z2 CH_02) ∘ A from (18')!
  have hStep2 : QCEqvP13Prime 3 (.seq A (.par CNOT .id1))
      (.seq (.seq (.par .CZ .id1) (conj Z2 CH_02)) A) := by
    have hH1_invol : QCEqvP13Prime 3 (.seq (.par (.par .id1 .H) .id1) (.par (.par .id1 .H) .id1)) (idN 3) :=
      r_par_id1_invol (r_par_bot_invol hH1)
    have hZ2_invol : QCEqvP13Prime 3 (.seq Z2 Z2) (idN 3) :=
      r_par_idN_left_invol (k := 2) (QCEqvP13Prime.trans hZ1 (.prop (.symm (.empty_left .id1))))
    have hH1_eq : QCEqvP13Prime 3 (.par (.par .id1 .H) .id1) (.par .id1 (.par .H .id1)) :=
      .prop (.par_assoc .id1 .H .id1)
    have hZ2_eq : QCEqvP13Prime 3 Z2 (.par .id1 (.par .id1 .Z)) :=
      .trans (.par_cong (.prop (.par_cong (.empty_left .id1) (.refl .id1))) (.refl .Z))
        (.prop (.par_assoc .id1 .id1 .Z))
    have hHZ12_split : QCEqvP13Prime 3 (.par .id1 (.par .H .Z)) (.seq (.par (.par .id1 .H) .id1) Z2) :=
      .trans (.par_cong (.refl .id1) (r_symm (r_par_top_bot_eq_par (R := QCEqvP13Prime) .H .Z)))
        (.trans (r_symm (r_id1_par_seq (R := QCEqvP13Prime) (.par .id1 .Z) (.par .H .id1)))
          (.seq_cong hZ2_eq.symm hH1_eq.symm))
    have hH1_Z2 : QCEqvP13Prime 3 (.seq (.par (.par .id1 .H) .id1) Z2) (.seq Z2 (.par (.par .id1 .H) .id1)) :=
      .trans (.seq_cong hZ2_eq hH1_eq)
        (.trans (r_id1_par_seq (.par .id1 .Z) (.par .H .id1))
          (.trans (.par_cong (.refl .id1) (r_par_comm_11 .H .Z))
            (.trans (r_symm (r_id1_par_seq (R := QCEqvP13Prime) (.par .H .id1) (.par .id1 .Z)))
              (.seq_cong hH1_eq.symm hZ2_eq.symm))))
    have hCZ01_Z2 : QCEqvP13Prime 3 (.seq (.par .CZ .id1) Z2) (.seq Z2 (.par .CZ .id1)) := by
      have hcz : QCEqvP13Prime 3 (.par .CZ .id1) (.par .CZ (idN 1)) :=
        .par_cong (.refl .CZ) (.prop (.symm (.empty_left .id1)))
      exact .trans (r_seq_left hZ2_t hcz)
        (.trans (r_par_disjoint_comm .CZ .Z) (r_seq_right hZ2_t hcz.symm))
    have hH1_CH02 : QCEqvP13Prime 3 (.seq (.par (.par .id1 .H) .id1) CH_02)
        (.seq CH_02 (.par (.par .id1 .H) .id1)) := by
      have hH1_sw : QCEqvP13Prime 3 (conj (.par .id1 .swap) (.par .id1 (.par .H .id1))) (.par .id1 (.par .id1 .H)) :=
        .trans (r_seq_right (.par .id1 .swap) (r_id1_par_seq .swap (.par .H .id1)))
          (.trans (r_id1_par_seq (.seq (.par .H .id1) .swap) .swap)
            (.par_cong (.refl .id1) (r_swap_conj_top .H)))
      have hH2_eq : QCEqvP13Prime 3 (.par .id1 (.par .id1 .H)) (.par (idN 2) .H) :=
        .trans (.prop (.symm (.par_assoc .id1 .id1 .H)))
          (.par_cong (.prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))) (.refl .H))
      have hH2_CH01 : QCEqvP13Prime 3 (.seq (.par .id1 (.par .id1 .H)) (.par .CH .id1))
          (.seq (.par .CH .id1) (.par .id1 (.par .id1 .H))) := by
        have hch : QCEqvP13Prime 3 (.par .CH .id1) (.par .CH (idN 1)) :=
          .par_cong (.refl .CH) (.prop (.symm (.empty_left .id1)))
        exact .trans (.seq_cong hch hH2_eq)
          (.trans (r_symm (r_par_disjoint_comm (R := QCEqvP13Prime) .CH .H)) (.seq_cong hH2_eq.symm hch.symm))
      have hback : QCEqvP13Prime 3 (conj (.par .id1 .swap) (.par .id1 (.par .id1 .H))) (.par (.par .id1 .H) .id1) :=
        .trans (r_conj_symm_invol r_id1_swap_invol hH1_sw) hH1_eq.symm
      unfold CH_02 chain
      exact .trans (.seq_cong (.refl hasType_CH_02) hback.symm)
        (.trans (r_conj_comm r_id1_swap_invol hH2_CH01) (.seq_cong hback (.refl hasType_CH_02)))
    have hCNOT01 : QCEqvP13Prime 3 (.par CNOT .id1) (conj (.par (.par .id1 .H) .id1) (.par .CZ .id1)) :=
      (QCEqvP13Prime.trans (r_seq_right hH1_t (r_par_id1_seq (.par .id1 .H) .CZ))
        (r_par_id1_seq (.seq .CZ (.par .id1 .H)) (.par .id1 .H))).symm
    -- From (18'): CH12 ∘ CNOT01 = (CNOT01 ∘ CH02) ∘ CH12!
    have hC01_t : HasType (.par CNOT .id1) 3 := .par hasType_CNOT .id1
    have hCH12_t : HasType (.par .id1 .CH) 3 := .par .id1 .CH
    have h18p_push : QCEqvP13Prime 3 (.seq (.par .id1 .CH) (.par CNOT .id1))
        (.seq (.seq (.par CNOT .id1) CH_02) (.par .id1 .CH)) := by
      have h1 : QCEqvP13Prime 3 (.seq (.par .id1 .CH) (.par CNOT .id1))
          (.seq (.par CNOT .id1) (.seq CH_02 (.par .id1 .CH))) :=
        (r_mul_invol_left_iff (.seq hCH12_t hC01_t)
          (.seq hasType_CH_02 hCH12_t) hCNOT01_invol).mp h18'
      exact .trans h1 (r_symm (r_seq_assoc hCH12_t hasType_CH_02 hC01_t))
    -- Push id1 ⊗ (H ⊗ Z) past (CNOT01 ∘ CH_02):
    have hHZ_push : QCEqvP13Prime 3 (.seq (.par .id1 (.par .H .Z)) (.seq (.par CNOT .id1) CH_02))
        (.seq (.seq (.par .CZ .id1) (conj Z2 CH_02)) (.par .id1 (.par .H .Z))) := by
      -- (H1 ∘ Z2) ∘ (H1 ∘ CZ01 ∘ H1) ∘ CH02 = (Z2 ∘ CZ01) ∘ H1 ∘ CH02 = CZ01 ∘ Z2 ∘ CH02 ∘ H1
      --   = CZ01 ∘ (Z2 ∘ CH02 ∘ Z2) ∘ (Z2 ∘ H1)!
      have s1 : QCEqvP13Prime 3 (.seq (.par .id1 (.par .H .Z)) (.seq (.par CNOT .id1) CH_02))
          (.seq Z2 (.seq (.par .CZ .id1) (.seq (.par (.par .id1 .H) .id1) CH_02))) :=
        .trans (r_seq_left (.seq (.par hasType_CNOT .id1) hasType_CH_02) (.trans hHZ12_split hH1_Z2))
          (.trans (r_seq_assoc (.seq (.par hasType_CNOT .id1) hasType_CH_02) hH1_t hZ2_t)
            (r_seq_right hZ2_t (.trans (r_seq_right hH1_t (r_seq_left hasType_CH_02 hCNOT01))
              (.trans (r_seq_right hH1_t (r_seq_assoc hasType_CH_02 (.seq (.par .CZ .id1) hH1_t) hH1_t))
                (.trans (r_invol_cancel_left (.seq (.seq (.par .CZ .id1) hH1_t) hasType_CH_02) hH1_invol)
                  (r_seq_assoc hasType_CH_02 hH1_t (.par .CZ .id1)))))))
      have s2 : QCEqvP13Prime 3 (.seq Z2 (.seq (.par .CZ .id1) (.seq (.par (.par .id1 .H) .id1) CH_02)))
          (.seq (.par .CZ .id1) (.seq Z2 (.seq CH_02 (.par (.par .id1 .H) .id1)))) :=
        .trans (r_symm (r_seq_assoc (.seq hH1_t hasType_CH_02) (.par .CZ .id1) hZ2_t))
          (.trans (r_seq_left (.seq hH1_t hasType_CH_02) hCZ01_Z2.symm)
            (.trans (r_seq_assoc (.seq hH1_t hasType_CH_02) hZ2_t (.par .CZ .id1))
              (r_seq_right (.par .CZ .id1) (r_seq_right hZ2_t hH1_CH02))))
      have s3 : QCEqvP13Prime 3 (.seq Z2 (.seq CH_02 (.par (.par .id1 .H) .id1)))
          (.seq (conj Z2 CH_02) (.par .id1 (.par .H .Z))) :=
        .trans (r_seq_right hZ2_t (r_seq_right hasType_CH_02 (r_symm (r_invol_cancel_left hH1_t hZ2_invol))))
          (.trans (r_seq_right hZ2_t (r_symm (r_seq_assoc (.seq hZ2_t hH1_t) hZ2_t hasType_CH_02)))
            (.trans (r_symm (r_seq_assoc (.seq hZ2_t hH1_t) (.seq hasType_CH_02 hZ2_t) hZ2_t))
              (r_seq_right (hasType_conj hZ2_t hasType_CH_02) (.trans hH1_Z2.symm hHZ12_split.symm))))
      exact .trans s1 (.trans s2 (.trans (r_seq_right (.par .CZ .id1) s3)
        (r_symm (r_seq_assoc (.par .id1 (.par .H .Z)) (hasType_conj hZ2_t hasType_CH_02) (.par .CZ .id1)))))
    exact .trans (r_seq_assoc (.par hasType_CNOT .id1) (.par .id1 .CH) (.par .id1 (.par .H .Z)))
      (.trans (r_seq_right (.par .id1 (.par .H .Z)) h18p_push)
        (.trans (r_symm (r_seq_assoc (.par .id1 .CH) (.seq (.par hasType_CNOT .id1) hasType_CH_02) (.par .id1 (.par .H .Z))))
          (.trans (r_seq_left (.par .id1 .CH) hHZ_push)
            (r_seq_assoc (.par .id1 .CH) (.par .id1 (.par .H .Z)) (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02))))))
  -- Combine Step 1, Step 2, Step 3', S12_CH02 => Eq (18)!
  change QCEqvP13Prime 3 (.seq (.par .id1 PP) (.par .CZ .id1)) (.seq (.par .CH .id1) (.par .id1 PP))
  have hpush3 : QCEqvP13Prime 3 (.seq (.seq A (.seq A A)) (.par .CZ .id1))
      (.seq CH_02 (.seq A (.seq A A))) :=
    .trans (r_seq_assoc (.par .CZ .id1) (.seq hA_t hA_t) hA_t)
      (.trans (r_seq_right hA_t (.trans (r_seq_assoc (.par .CZ .id1) hA_t hA_t)
        (.trans (r_seq_right hA_t hStep1)
          (.trans (r_symm (r_seq_assoc hA_t (.par hasType_CNOT .id1) hA_t))
            (.trans (r_seq_left hA_t hStep2)
              (r_seq_assoc hA_t hA_t (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02))))))))
        (.trans (r_symm (r_seq_assoc (.seq hA_t hA_t) (.seq (.par .CZ .id1) (hasType_conj hZ2_t hasType_CH_02)) hA_t))
          (.trans (r_seq_left (.seq hA_t hA_t) hStep3p)
            (r_seq_assoc (.seq hA_t hA_t) hA_t hasType_CH_02))))
  exact .trans (r_seq_left (.par .CZ .id1) hPP12)
    (.trans (r_seq_assoc (.par .CZ .id1) (.seq hA_t (.seq hA_t hA_t)) (.par .id1 .swap))
      (.trans (r_seq_right (.par .id1 .swap) hpush3)
        (.trans (r_symm (r_seq_assoc (.seq hA_t (.seq hA_t hA_t)) hasType_CH_02 (.par .id1 .swap)))
          (.trans (r_seq_left (.seq hA_t (.seq hA_t hA_t)) hS12_CH02)
            (.trans (r_seq_assoc (.seq hA_t (.seq hA_t hA_t)) (.par .id1 .swap) (.par .CH .id1))
              (r_seq_right (.par .CH .id1) hPP12.symm))))))

/-- **Theorem (Simplified 13-Axiom Presentation)**: `QCEqvP13Prime` (replacing `(11)` with `(11')`
and replacing the 22-gate `PP`-macro axiom `(18)` with the 5-gate axiom `(18')`) is equivalently
complete to `QCEqv`. -/
theorem qcEqvP13Prime_iff_qcEqv {n c1 c2} : QCEqvP13Prime n c1 c2 ↔ QCEqv n c1 c2 := by
  constructor
  · exact QCEqvP13Prime.toQCEqv
  · intro h
    induction h with
    | prop hp => exact .prop hp
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
    | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
    | eq1 => exact .eq1
    | eq2 => exact .eq2
    | eq3 => exact .eq3
    | eq4 => exact p13p_derives_eq4
    | eq5 => exact .eq5
    | eq6 => exact .eq6
    | eq7 => exact .eq7
    | eq8 => exact .eq8
    | eq9 => exact p13p_derives_eq9
    | eq10 => exact .eq10
    | eq11 => exact p13p_derives_eq11
    | eq12 => exact p13p_derives_eq12
    | eq13 => exact p13p_derives_eq13
    | eq14 => exact .eq14
    | eq15 => exact .eq15
    | eq16 => exact p13p_derives_eq16
    | eq17 => exact .eq17
    | eq18 => exact p13p_derives_eq18
    | eq19 k hk => exact .eq19 k hk

/-! ### Part 5: Unconditional `CZ-anc(m) (m ≥ 3) ↔ eq19(k) (k ≥ 4)` over `(1)–(18)` Alone

Replacing the infinite schema `(19)` (`mcZ_anc k` commutes with `idN k ⊗ Z` for `k ≥ 4`) by the
ancilla-CZ schema `cz_anc (m : ℕ) (hm : 3 ≤ m)` (`mcZ_anc m ⊗ id1` commutes with `idN m ⊗ CZ`)
yields an **unconditionally equivalent** equational theory over Figure 4 equations `(1)–(18)` alone.
-/

/-- The plain-PROP equational theory with Figure 4 equations `(1)–(18)` and `eq19` replaced by
`cz_anc (m ≥ 3) : (mcZ_anc m ⊗ id1) ∘ (idN m ⊗ CZ) = (idN m ⊗ CZ) ∘ (mcZ_anc m ⊗ id1)`. -/
inductive QCEqvCZanc : ℕ → Circ → Circ → Prop where
  | prop {n c1 c2} : PROPEqv n c1 c2 → QCEqvCZanc n c1 c2
  | symm {n c1 c2} : QCEqvCZanc n c1 c2 → QCEqvCZanc n c2 c1
  | trans {n c1 c2 c3} : QCEqvCZanc n c1 c2 → QCEqvCZanc n c2 c3 → QCEqvCZanc n c1 c3
  | seq_cong {n c1 c1' c2 c2'} :
      QCEqvCZanc n c1 c1' → QCEqvCZanc n c2 c2' →
      QCEqvCZanc n (.seq c2 c1) (.seq c2' c1')
  | par_cong {n1 n2 c1 c1' c2 c2'} :
      QCEqvCZanc n1 c1 c1' → QCEqvCZanc n2 c2 c2' →
      QCEqvCZanc (n1 + n2) (.par c1 c2) (.par c1' c2')
  | eq1 : QCEqvCZanc 1 (chain 1 [.H, .H]) .id1
  | eq2 : QCEqvCZanc 1 (chain 1 [.Z, .Z]) .id1
  | eq3 : QCEqvCZanc 1 (power 1 (chain 1 [.H, .Z]) 8) .id1
  | eq4 : QCEqvCZanc 2 (chain 2 [.CZ, .CZ]) (idN 2)
  | eq5 : QCEqvCZanc 2 (chain 2 [.CH, .CH]) (idN 2)
  | eq6 : QCEqvCZanc 2 (chain 2 [.CZ, CZ_top_white]) (.par .id1 .Z)
  | eq7 : QCEqvCZanc 2 (chain 2 [.CH, CH_top_white]) (.par .id1 .H)
  | eq8 : QCEqvCZanc 2 .swap (chain 2 [.CZ, .par .H .H, .CZ, .par .H .H, .CZ, .par .H .H])
  | eq9 : QCEqvCZanc 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ])
  | eq10 : QCEqvCZanc 2 (chain 2 [.CH, CZ_top_white]) (chain 2 [CZ_top_white, .CH])
  | eq11 : QCEqvCZanc 2
      (chain 2 [.CH, .par .H .id1, .par .Z .id1, .CH, .par .H .id1])
      (chain 2 [.par .H .id1, .par .Z .id1, .CH, .par .H .id1, .CH])
  | eq12 : QCEqvCZanc 3
      (chain 3 [.par .CZ .id1, .par .id1 .CZ])
      (chain 3 [.par .id1 .CZ, .par .CZ .id1])
  | eq13 : QCEqvCZanc 3
      (chain 3 [.par .CZ .id1, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, .par .CZ .id1])
  | eq14 : QCEqvCZanc 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ])
  | eq15 : QCEqvCZanc 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (.par .CZ .id1)
  | eq16 : QCEqvCZanc 3
      (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02])
  | eq17 : QCEqvCZanc 3
      (chain 3 [CZ_W02, .par .id1 .CH, .par .CH .id1, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, .par .CH .id1, .par .id1 .CH, CZ_W02])
  | eq18 : QCEqvCZanc 3
      (chain 3 [.par .CZ .id1, .par .id1 PP])
      (chain 3 [.par .id1 PP, .par .CH .id1])
  | cz_anc (m : ℕ) (hm : 3 ≤ m) :
      QCEqvCZanc (m + 2)
        (chain (m + 2) [.par (idN m) .CZ, .par (mcZ_anc m) .id1])
        (chain (m + 2) [.par (mcZ_anc m) .id1, .par (idN m) .CZ])

lemma QCEqvCZanc.hasType_both {n c1 c2} (h : QCEqvCZanc n c1 c2) :
    HasType c1 n ∧ HasType c2 n := by
  induction h with
  | prop hp => exact hp.hasType_both
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | seq_cong _ _ ih1 ih2 => exact ⟨.seq ih2.1 ih1.1, .seq ih2.2 ih1.2⟩
  | par_cong _ _ ih1 ih2 => exact ⟨.par ih1.1 ih2.1, .par ih1.2 ih2.2⟩
  | eq1 => exact QCEqv.eq1.hasType_both
  | eq2 => exact QCEqv.eq2.hasType_both
  | eq3 => exact QCEqv.eq3.hasType_both
  | eq4 => exact QCEqv.eq4.hasType_both
  | eq5 => exact QCEqv.eq5.hasType_both
  | eq6 => exact QCEqv.eq6.hasType_both
  | eq7 => exact QCEqv.eq7.hasType_both
  | eq8 => exact QCEqv.eq8.hasType_both
  | eq9 => exact QCEqv.eq9.hasType_both
  | eq10 => exact QCEqv.eq10.hasType_both
  | eq11 => exact QCEqv.eq11.hasType_both
  | eq12 => exact QCEqv.eq12.hasType_both
  | eq13 => exact QCEqv.eq13.hasType_both
  | eq14 => exact QCEqv.eq14.hasType_both
  | eq15 => exact QCEqv.eq15.hasType_both
  | eq16 => exact QCEqv.eq16.hasType_both
  | eq17 => exact QCEqv.eq17.hasType_both
  | eq18 => exact QCEqv.eq18.hasType_both
  | cz_anc m _ =>
    have h1 : HasType (.par (idN m) .CZ) (m + 2) := .par (n1 := m) (n2 := 2) (hasType_idN m) .CZ
    have h2 : HasType (.par (mcZ_anc m) .id1) (m + 2) :=
      .par (n1 := m + 1) (n2 := 1) (hasType_mcZ_anc m) .id1
    exact ⟨.seq h2 h1, .seq h1 h2⟩

instance : PROPTheory QCEqvCZanc where
  prop := QCEqvCZanc.prop
  symm := QCEqvCZanc.symm
  trans := QCEqvCZanc.trans
  seq_cong := QCEqvCZanc.seq_cong
  par_cong := QCEqvCZanc.par_cong
  hasType_both := QCEqvCZanc.hasType_both

lemma QCEqvCZanc.refl {n : ℕ} {c : Circ} (hc : HasType c n) : QCEqvCZanc n c c :=
  .prop (.refl hc)

/-- Syntactic formal inverse of any `Circ` (reversing sequential order; all 7 generators are
involutions under `PROP + (1) + (2) + (4) + (5)`). -/
def invCirc : Circ → Circ
  | .seq c2 c1 => .seq (invCirc c1) (invCirc c2)
  | .par c1 c2 => .par (invCirc c1) (invCirc c2)
  | c => c

lemma hasType_invCirc {c : Circ} {n : ℕ} (h : HasType c n) : HasType (invCirc c) n := by
  induction h with
  | empty => exact .empty
  | id1 => exact .id1
  | swap => exact .swap
  | H => exact .H
  | Z => exact .Z
  | CZ => exact .CZ
  | CH => exact .CH
  | seq _ _ ih2 ih1 => exact .seq ih1 ih2
  | par _ _ ih1 ih2 => exact .par ih1 ih2

/-- A plain-PROP equational theory containing the finite fragment of Figure 4 used by the
`CZ-anc(m) ↔ eq19(k)` equivalence (instantiated by both `QCEqv` and `QCEqvCZanc`). -/
class QCFinTheory (R : ℕ → Circ → Circ → Prop) : Prop extends PROPTheory R where
  eq1 : R 1 (chain 1 [.H, .H]) .id1
  eq2 : R 1 (chain 1 [.Z, .Z]) .id1
  eq4 : R 2 (chain 2 [.CZ, .CZ]) (idN 2)
  eq5 : R 2 (chain 2 [.CH, .CH]) (idN 2)
  eq6 : R 2 (chain 2 [.CZ, CZ_top_white]) (.par .id1 .Z)
  eq7 : R 2 (chain 2 [.CH, CH_top_white]) (.par .id1 .H)
  eq9 : R 2 (chain 2 [.CZ, .swap]) (chain 2 [.swap, .CZ])
  eq10 : R 2 (chain 2 [.CH, CZ_top_white]) (chain 2 [CZ_top_white, .CH])
  eq12 : R 3 (chain 3 [.par .CZ .id1, .par .id1 .CZ]) (chain 3 [.par .id1 .CZ, .par .CZ .id1])
  eq15 : R 3
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02])
      (.par .CZ .id1)
  eq16 : R 3
      (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH])
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02])

instance : QCFinTheory QCEqv where
  eq1 := QCEqv.eq1
  eq2 := QCEqv.eq2
  eq4 := QCEqv.eq4
  eq5 := QCEqv.eq5
  eq6 := QCEqv.eq6
  eq7 := QCEqv.eq7
  eq9 := QCEqv.eq9
  eq10 := QCEqv.eq10
  eq12 := QCEqv.eq12
  eq15 := QCEqv.eq15
  eq16 := QCEqv.eq16

instance : QCFinTheory QCEqvCZanc where
  eq1 := QCEqvCZanc.eq1
  eq2 := QCEqvCZanc.eq2
  eq4 := QCEqvCZanc.eq4
  eq5 := QCEqvCZanc.eq5
  eq6 := QCEqvCZanc.eq6
  eq7 := QCEqvCZanc.eq7
  eq9 := QCEqvCZanc.eq9
  eq10 := QCEqvCZanc.eq10
  eq12 := QCEqvCZanc.eq12
  eq15 := QCEqvCZanc.eq15
  eq16 := QCEqvCZanc.eq16

section GenericCZanc

variable {R : ℕ → Circ → Circ → Prop} [QCFinTheory R]

/-- Every well-typed circuit has a left inverse `invCirc c` in `R`. -/
private lemma r_invCirc_left {c : Circ} {n : ℕ} (h : HasType c n) :
    R n (.seq (invCirc c) c) (idN n) := by
  induction h with
  | empty => exact r_prop (.id_left .empty)
  | id1 =>
    exact r_prop (.trans (.seq_cong (.refl .id1) (.symm (.empty_left .id1)))
      (.trans (.id_left .id1) (.symm (.empty_left .id1))))
  | swap => exact r_swap_invol
  | H =>
    have hH : R 1 (.seq .H .H) .id1 := by simpa [chain] using QCFinTheory.eq1 (R := R)
    exact r_trans hH (r_prop (.symm (.empty_left .id1)))
  | Z =>
    have hZ : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using QCFinTheory.eq2 (R := R)
    exact r_trans hZ (r_prop (.symm (.empty_left .id1)))
  | CZ => simpa [chain, invCirc] using QCFinTheory.eq4 (R := R)
  | CH => simpa [chain, invCirc] using QCFinTheory.eq5 (R := R)
  | @seq m c2 c1 h2 h1 ih2 ih1 =>
    have hi1 := hasType_invCirc h1
    have hi2 := hasType_invCirc h2
    exact r_trans (r_seq_assoc (.seq h2 h1) hi2 hi1)
      (r_trans (r_seq_right hi1 (r_trans (r_symm (r_seq_assoc h1 h2 hi2))
        (r_trans (r_seq_left h1 ih2) (r_id_left h1)))) ih1)
  | @par n1 n2 c1 c2 h1 h2 ih1 ih2 =>
    have hi1 := hasType_invCirc h1
    have hi2 := hasType_invCirc h2
    exact r_trans (r_prop (.symm (.interchange h1 hi1 h2 hi2)))
      (r_trans (r_par_cong ih1 ih2) (r_prop (prop_idN_add n1 n2)))

/-- Every well-typed circuit has a right inverse `invCirc c` in `R`. -/
private lemma r_invCirc_right {c : Circ} {n : ℕ} (h : HasType c n) :
    R n (.seq c (invCirc c)) (idN n) := by
  induction h with
  | empty => exact r_prop (.id_left .empty)
  | id1 =>
    exact r_prop (.trans (.seq_cong (.refl .id1) (.symm (.empty_left .id1)))
      (.trans (.id_left .id1) (.symm (.empty_left .id1))))
  | swap => exact r_swap_invol
  | H =>
    have hH : R 1 (.seq .H .H) .id1 := by simpa [chain] using QCFinTheory.eq1 (R := R)
    exact r_trans hH (r_prop (.symm (.empty_left .id1)))
  | Z =>
    have hZ : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using QCFinTheory.eq2 (R := R)
    exact r_trans hZ (r_prop (.symm (.empty_left .id1)))
  | CZ => simpa [chain, invCirc] using QCFinTheory.eq4 (R := R)
  | CH => simpa [chain, invCirc] using QCFinTheory.eq5 (R := R)
  | @seq m c2 c1 h2 h1 ih2 ih1 =>
    have hi1 := hasType_invCirc h1
    have hi2 := hasType_invCirc h2
    exact r_trans (r_seq_assoc (.seq hi1 hi2) h1 h2)
      (r_trans (r_seq_right h2 (r_trans (r_symm (r_seq_assoc hi2 hi1 h1))
        (r_trans (r_seq_left hi2 ih1) (r_id_left hi2)))) ih2)
  | @par n1 n2 c1 c2 h1 h2 ih1 ih2 =>
    have hi1 := hasType_invCirc h1
    have hi2 := hasType_invCirc h2
    exact r_trans (r_prop (.symm (.interchange hi1 h1 hi2 h2)))
      (r_trans (r_par_cong ih1 ih2) (r_prop (prop_idN_add n1 n2)))

/-- Universal left cancellation in `QCFinTheory R`. -/
private lemma r_cancel_left_any {n : ℕ} {c a b : Circ} (hc : HasType c n)
    (h : R n (.seq c a) (.seq c b)) : R n a b :=
  r_cancel_left_inv (r_invCirc_left hc) h

/-- Universal right cancellation in `QCFinTheory R`. -/
private lemma r_cancel_right_any {n : ℕ} {c a b : Circ} (hc : HasType c n)
    (h : R n (.seq a c) (.seq b c)) : R n a b :=
  r_cancel_right_inv (r_invCirc_right hc) h

/-- `(19)` at index `k`: `mcZ_anc k` commutes with `idN k ⊗ Z`. -/
private def LastZComm (R : ℕ → Circ → Circ → Prop) (k : ℕ) : Prop :=
  R (k + 1) (.seq (mcZ_anc k) (.par (idN k) .Z)) (.seq (.par (idN k) .Z) (mcZ_anc k))

/-- `CZ-anc` at index `m`: `mcZ_anc m ⊗ id1` commutes with `idN m ⊗ CZ`. -/
private def CZAncComm (R : ℕ → Circ → Circ → Prop) (m : ℕ) : Prop :=
  R (m + 2) (.seq (.par (mcZ_anc m) .id1) (.par (idN m) .CZ))
    (.seq (.par (idN m) .CZ) (.par (mcZ_anc m) .id1))

/-- Last-control `Z` commutation for `mcZ_anc (k + 2)`: wire `k + 1` commutes with `mcZ_anc (k + 2)`. -/
private def CtrlZComm (R : ℕ → Circ → Circ → Prop) (k : ℕ) : Prop :=
  R (k + 3) (.seq (mcZ_anc (k + 2)) (.par (idN (k + 1)) (.par .Z .id1)))
    (.seq (.par (idN (k + 1)) (.par .Z .id1)) (mcZ_anc (k + 2)))

/-! #### 5a: 2-Qubit and 3-Qubit Helpers in `QCFinTheory R` -/

private lemma r_fin_X_invol : R 1 (.seq X X) .id1 := by
  have hH1 : R 1 (.seq .H .H) .id1 := by simpa [chain] using QCFinTheory.eq1 (R := R)
  have hZ1 : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using QCFinTheory.eq2 (R := R)
  unfold X chain
  have s1 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) (.seq .Z .H) .H
  have s2 := r_seq_assoc (R := R) (.seq .H (.seq .Z .H)) .H .Z
  have s4 : R 1 (.seq .H (.seq .H (.seq .Z .H))) (.seq .Z .H) :=
    r_trans (r_symm (r_seq_assoc (.seq .Z .H) .H .H))
      (r_trans (r_seq_left (.seq .Z .H) hH1)
        (r_prop (.trans (.seq_cong (.refl (.seq .Z .H)) (.symm (.empty_left .id1))) (.id_left (.seq .Z .H)))))
  have s5 : R 1 (.seq .Z (.seq .Z .H)) .H :=
    r_trans (r_symm (r_seq_assoc .H .Z .Z))
      (r_trans (r_seq_left .H hZ1)
        (r_prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H))))
  exact r_trans s1 (r_trans (r_seq_right .H (r_trans s2 (r_trans (r_seq_right .Z s4) s5))) hH1)

private lemma r_fin_CZ_comm_CZtw :
    R 2 (.seq .CZ CZ_top_white) (.seq CZ_top_white .CZ) := by
  have hZ1 : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using QCFinTheory.eq2 (R := R)
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using QCFinTheory.eq4 (R := R)
  have h6 : R 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by
    simpa [chain] using QCFinTheory.eq6 (R := R)
  have hCZtw : R 2 (.seq CZ_top_white CZ_top_white) (idN 2) :=
    r_conj_invol (r_par_top_invol r_fin_X_invol) hCZ
  exact r_symm (r_comm_of_invol_prod hCZtw hCZ
    (r_trans (r_seq_cong h6 h6) (r_par_bot_invol hZ1)))

private lemma r_fin_CZ_comm_id_Z :
    R 2 (.seq .CZ (.par .id1 .Z)) (.seq (.par .id1 .Z) .CZ) := by
  have h6 : R 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by
    simpa [chain] using QCFinTheory.eq6 (R := R)
  exact r_trans (r_seq_right .CZ (r_symm h6))
    (r_trans (r_symm (r_seq_assoc .CZ hasType_CZ_top_white .CZ))
      (r_trans (r_seq_left .CZ r_fin_CZ_comm_CZtw) (r_seq_left .CZ h6)))

private lemma r_fin_Z_id_comm_CH :
    R 2 (.seq (.par .Z .id1) .CH) (.seq .CH (.par .Z .id1)) := by
  have hH1 : R 1 (.seq .H .H) .id1 := by simpa [chain] using QCFinTheory.eq1 (R := R)
  have hZ1 : R 1 (.seq .Z .Z) .id1 := by simpa [chain] using QCFinTheory.eq2 (R := R)
  have hX1 : R 1 (.seq X X) .id1 := r_fin_X_invol
  have hHXH : R 1 (conj .H X) .Z := by
    unfold X chain
    have a1 : R 1 (.seq .H (.seq (.seq .H (.seq .Z .H)) .H))
        (.seq (.seq .H .H) (.seq (.seq .Z .H) .H)) :=
      r_trans (r_seq_right .H (r_seq_assoc .H (.seq .Z .H) .H))
        (r_symm (r_seq_assoc (.seq (.seq .Z .H) .H) .H .H))
    have a2 : R 1 (.seq (.seq .H .H) (.seq (.seq .Z .H) .H)) (.seq (.seq .Z .H) .H) :=
      r_trans (r_seq_left (.seq (.seq .Z .H) .H) hH1)
        (r_prop (.trans (.seq_cong (.refl (.seq (.seq .Z .H) .H)) (.symm (.empty_left .id1)))
          (.id_left (.seq (.seq .Z .H) .H))))
    have a3 : R 1 (.seq (.seq .Z .H) .H) .Z :=
      r_trans (r_seq_assoc .H .H .Z)
        (r_trans (r_seq_right .Z hH1)
          (r_prop (.trans (.seq_cong (.symm (.empty_left .id1)) (.refl .Z)) (.id_right .Z))))
    exact r_trans a1 (r_trans a2 a3)
  have hH1_2 : R 2 (.seq (.par .id1 .H) (.par .id1 .H)) (idN 2) := r_par_bot_invol hH1
  have hHH : R 2 (.seq (.par .H .H) (.par .H .H)) (idN 2) := r_par_both_invol hH1 hH1
  have hZ0 : R 2 (.seq (.par .Z .id1) (.par .Z .id1)) (idN 2) := r_par_top_invol hZ1
  have hX0 : R 2 (.seq (.par X .id1) (.par X .id1)) (idN 2) := r_par_top_invol hX1
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using QCFinTheory.eq4 (R := R)
  have hCH : R 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using QCFinTheory.eq5 (R := R)
  have hCZtw : R 2 (.seq CZ_top_white CZ_top_white) (idN 2) := r_conj_invol hX0 hCZ
  have hCHtw : R 2 (.seq CH_top_white CH_top_white) (idN 2) := r_conj_invol hX0 hCH
  have hCNOT : R 2 (.seq CNOT CNOT) (idN 2) := r_conj_invol hH1_2 hCZ
  have h6 : R 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by
    simpa [chain] using QCFinTheory.eq6 (R := R)
  have h7 : R 2 (.seq CH_top_white .CH) (.par .id1 .H) := by
    simpa [chain] using QCFinTheory.eq7 (R := R)
  have h9 : R 2 (.seq .swap .CZ) (.seq .CZ .swap) := by
    simpa [chain] using QCFinTheory.eq9 (R := R)
  have h10 : R 2 (.seq CZ_top_white .CH) (.seq .CH CZ_top_white) := by
    simpa [chain] using QCFinTheory.eq10 (R := R)
  have hsw_CZ : R 2 (conj .swap .CZ) .CZ := r_conj_of_comm_invol r_swap_invol (r_symm h9)
  have hCH_comm_CHtw : R 2 (.seq .CH CH_top_white) (.seq CH_top_white .CH) :=
    r_symm (r_comm_of_invol_prod hCHtw hCH (r_trans (r_seq_cong h7 h7) hH1_2))
  have hCZ_comm_CHtw : R 2 (.seq .CZ CH_top_white) (.seq CH_top_white .CZ) :=
    r_trans (r_seq_cong (r_refl hasType_CH_top_white) (r_symm (r_conj_conj_self .CZ hX0)))
      (r_trans (r_conj_comm hX0 h10) (r_seq_cong (r_conj_conj_self .CZ hX0) (r_refl hasType_CH_top_white)))
  have hCNOT_eq : R 2 CNOT (conj .CH .CZ) := by
    have hH_L : R 2 (.par .id1 .H) (.seq .CH CH_top_white) := r_trans (r_symm h7) (r_symm hCH_comm_CHtw)
    have s1 : R 2 CNOT (.seq (.seq .CH CH_top_white) (.seq .CZ (.seq CH_top_white .CH))) :=
      r_seq_cong (r_seq_right .CZ (r_symm h7)) hH_L
    have s2 : R 2 (.seq (.seq .CH CH_top_white) (.seq .CZ (.seq CH_top_white .CH)))
        (.seq .CH (.seq (conj CH_top_white .CZ) .CH)) :=
      r_trans (r_seq_assoc (.seq .CZ (.seq hasType_CH_top_white .CH)) hasType_CH_top_white .CH)
        (r_seq_right .CH (r_trans (r_seq_right hasType_CH_top_white (r_symm (r_seq_assoc .CH hasType_CH_top_white .CZ)))
          (r_symm (r_seq_assoc .CH (.seq .CZ hasType_CH_top_white) hasType_CH_top_white))))
    exact r_trans s1 (r_trans s2 (r_seq_right .CH (r_seq_left .CH (r_conj_of_comm_invol hCHtw hCZ_comm_CHtw))))
  have hCNOT_comm_CZtw : R 2 (.seq CNOT CZ_top_white) (.seq CZ_top_white CNOT) := by
    have h1 : R 2 (conj CZ_top_white CNOT) CNOT :=
      r_trans (r_conj_eq hasType_CZ_top_white hCNOT_eq)
        (r_trans (r_symm (r_conj_seq .CH (.seq .CZ .CH) hCZtw))
          (r_trans (r_seq_right (hasType_conj hasType_CZ_top_white .CH) (r_symm (r_conj_seq .CZ .CH hCZtw)))
            (r_trans (r_seq_cong (r_seq_cong (r_conj_of_comm_invol hCZtw (r_symm h10))
              (r_conj_of_comm_invol hCZtw r_fin_CZ_comm_CZtw)) (r_conj_of_comm_invol hCZtw (r_symm h10)))
              (r_symm hCNOT_eq))))
    exact r_comm_of_conj_invol hCZtw h1
  have hCNOT_X0 : R 2 (conj CNOT (.par X .id1)) (.par X X) := by
    have hctw : R 2 CNOT_top_white (conj (.par .id1 .H) CZ_top_white) := by
      have hcomm := r_conj_of_comm_invol hX0 (r_symm (r_par_comm_11 (R := R) hasType_X .H))
      exact r_trans (r_symm (r_conj_seq (.par .id1 .H) (.seq .CZ (.par .id1 .H)) hX0))
        (r_trans (r_seq_right (hasType_conj (.par hasType_X .id1) (.par .id1 .H))
          (r_symm (r_conj_seq .CZ (.par .id1 .H) hX0)))
          (r_seq_cong (r_seq_cong hcomm (r_refl hasType_CZ_top_white)) hcomm))
    have hctw_C : R 2 (.seq CNOT_top_white CNOT) (.par .id1 X) :=
      r_trans (r_seq_left hasType_CNOT hctw)
        (r_trans (r_conj_seq hasType_CZ_top_white .CZ hH1_2)
          (r_trans (r_conj_eq (.par .id1 .H) h6)
            (r_trans (r_seq_right (.par .id1 .H) (r_par_seq_bot .Z .H)) (r_par_seq_bot .H (.seq .Z .H)))))
    have h1 : R 2 (.seq (.par X .id1) (conj CNOT (.par X .id1))) (.par .id1 X) :=
      r_trans (r_seq_right (.par hasType_X .id1) (r_symm (r_seq_assoc hasType_CNOT (.par hasType_X .id1) hasType_CNOT)))
        (r_trans (r_symm (r_seq_assoc hasType_CNOT (.seq hasType_CNOT (.par hasType_X .id1)) (.par hasType_X .id1)))
          hctw_C)
    exact r_trans ((r_mul_invol_left_iff (hasType_conj hasType_CNOT (.par hasType_X .id1))
      (.par .id1 hasType_X) hX0).mp h1) (r_par_top_bot_eq_par hasType_X hasType_X)
  have hCNOTup_eq : R 2 CNOT_up (conj (.par .H .id1) .CZ) :=
    r_trans (r_symm (r_conj_seq (.par .id1 .H) (.seq .CZ (.par .id1 .H)) r_swap_invol))
      (r_trans (r_seq_right (hasType_conj .swap (.par .id1 .H)) (r_symm (r_conj_seq .CZ (.par .id1 .H) r_swap_invol)))
        (r_seq_cong (r_seq_cong (r_swap_conj_bot .H) hsw_CZ) (r_swap_conj_bot .H)))
  have hHH_CNOT : R 2 (conj (.par .H .H) CNOT) CNOT_up := by
    have b := r_seq_cong (r_seq_right hasType_CNOT (r_symm (r_par_bot_top_eq_par (R := R) .H .H)))
      (r_symm (r_par_top_bot_eq_par (R := R) .H .H))
    have h1 : R 2 (conj (.par .H .H) CNOT) (conj (.par .H .id1) (conj (.par .id1 .H) CNOT)) :=
      r_trans b (r_trans (r_seq_assoc (.seq hasType_CNOT (.seq (.par .id1 .H) (.par .H .id1))) (.par .id1 .H) (.par .H .id1))
        (r_seq_right (.par .H .id1) (r_trans (r_seq_right (.par .id1 .H) (r_symm (r_seq_assoc (.par .H .id1) (.par .id1 .H) hasType_CNOT)))
          (r_symm (r_seq_assoc (.par .H .id1) (.seq hasType_CNOT (.par .id1 .H)) (.par .id1 .H))))))
    exact r_trans h1 (r_trans (r_conj_eq (.par .H .id1) (r_conj_conj_self .CZ hH1_2)) (r_symm hCNOTup_eq))
  have hCNOT_idZ : R 2 (conj CNOT (.par .id1 .Z)) (.par .Z .Z) := by
    have hup : R 2 (conj CNOT_up (.par .Z .id1)) (.par .Z .Z) := by
      have hHX : R 2 (conj (.par .H .H) (.par X .id1)) (.par .Z .id1) := by
        have hR1 : R 1 (.seq .H (.seq .id1 .H)) .id1 :=
          r_trans (r_seq_right .H (r_prop (.trans (.seq_cong (.refl .H) (.symm (.empty_left .id1))) (.id_left .H)))) hH1
        exact r_trans (r_seq_right (.par .H .H) (r_interchange2 .H hasType_X .H .id1))
          (r_trans (r_interchange2 (.seq hasType_X .H) .H (.seq .id1 .H) .H) (r_par_cong hHXH hR1))
      have hHXX : R 2 (conj (.par .H .H) (.par X X)) (.par .Z .Z) :=
        r_trans (r_seq_right (.par .H .H) (r_interchange2 .H hasType_X .H hasType_X))
          (r_trans (r_interchange2 (.seq hasType_X .H) .H (.seq hasType_X .H) .H) (r_par_cong hHXH hHXH))
      have hL : R 2 (conj (.par .H .H) (conj CNOT (.par X .id1))) (conj CNOT_up (.par .Z .id1)) :=
        r_trans (r_symm (r_conj_seq hasType_CNOT (.seq (.par hasType_X .id1) hasType_CNOT) hHH))
          (r_trans (r_seq_right (hasType_conj (.par .H .H) hasType_CNOT)
            (r_symm (r_conj_seq (.par hasType_X .id1) hasType_CNOT hHH)))
            (r_seq_cong (r_seq_cong hHH_CNOT hHX) hHH_CNOT))
      exact r_trans (r_symm hL) (r_trans (r_conj_eq (.par .H .H) hCNOT_X0) hHXX)
    have hL : R 2 (conj .swap (conj CNOT_up (.par .Z .id1))) (conj CNOT (.par .id1 .Z)) :=
      r_trans (r_symm (r_conj_seq hasType_CNOT_up (.seq (.par .Z .id1) hasType_CNOT_up) r_swap_invol))
        (r_trans (r_seq_right (hasType_conj .swap hasType_CNOT_up)
          (r_symm (r_conj_seq (.par .Z .id1) hasType_CNOT_up r_swap_invol)))
          (r_seq_cong (r_seq_cong (r_conj_conj_self hasType_CNOT r_swap_invol) (r_swap_conj_top .Z))
            (r_conj_conj_self hasType_CNOT r_swap_invol)))
    exact r_trans (r_symm hL) (r_trans (r_conj_eq .swap hup) (r_swap_conj_both .Z .Z))
  have hsw_CZtw : R 2 (conj .swap CZ_top_white) CZ_bot_white :=
    r_trans (r_symm (r_conj_seq (.par hasType_X .id1) (.seq .CZ (.par hasType_X .id1)) r_swap_invol))
      (r_trans (r_seq_right (hasType_conj .swap (.par hasType_X .id1))
        (r_symm (r_conj_seq .CZ (.par hasType_X .id1) r_swap_invol)))
        (r_seq_cong (r_seq_cong (r_swap_conj_top hasType_X) hsw_CZ) (r_swap_conj_top hasType_X)))
  have hCZbw_CZ : R 2 (.seq CZ_bot_white .CZ) (.par .Z .id1) :=
    r_trans (r_seq_cong (r_symm hsw_CZ) (r_symm hsw_CZtw))
      (r_trans (r_conj_seq hasType_CZ_top_white .CZ r_swap_invol)
        (r_trans (r_conj_eq .swap h6) (r_swap_conj_bot .Z)))
  have hCZ_comm_Z0 : R 2 (.seq .CZ (.par .Z .id1)) (.seq (.par .Z .id1) .CZ) := by
    have hCZbw_invol : R 2 (.seq CZ_bot_white CZ_bot_white) (idN 2) :=
      r_conj_invol (r_par_bot_invol hX1) hCZ
    have hcomm : R 2 (.seq .CZ CZ_bot_white) (.seq CZ_bot_white .CZ) :=
      r_symm (r_comm_of_invol_prod hCZbw_invol hCZ (r_trans (r_seq_cong hCZbw_CZ hCZbw_CZ) hZ0))
    exact r_trans (r_seq_right .CZ (r_symm hCZbw_CZ))
      (r_trans (r_symm (r_seq_assoc .CZ hasType_CZ_bot_white .CZ))
        (r_trans (r_seq_left .CZ hcomm) (r_seq_left .CZ hCZbw_CZ)))
  have hCNOT_CZ : R 2 (conj CNOT .CZ) CZ_bot_white := by
    have h1 : R 2 (.seq CZ_top_white (conj CNOT .CZ)) (.par .Z .Z) :=
      r_trans (r_seq_left (hasType_conj hasType_CNOT .CZ)
        (r_symm (r_conj_of_comm_invol hCNOT (r_symm hCNOT_comm_CZtw))))
        (r_trans (r_conj_seq hasType_CZ_top_white .CZ hCNOT)
          (r_trans (r_conj_eq hasType_CNOT h6) hCNOT_idZ))
    have h2 := (r_mul_invol_left_iff (hasType_conj hasType_CNOT .CZ) (.par .Z .Z) hCZtw).mp h1
    have h3 : R 2 (.seq CZ_top_white (.par .Z .Z)) (.seq .CZ (.par .Z .id1)) :=
      r_trans (r_seq_right hasType_CZ_top_white (r_symm (r_par_bot_top_eq_par (R := R) .Z .Z)))
        (r_trans (r_symm (r_seq_assoc (.par .Z .id1) (.par .id1 .Z) hasType_CZ_top_white))
          (r_seq_left (.par .Z .id1) (r_symm ((r_mul_invol_left_iff .CZ (.par .id1 .Z) hCZtw).mp h6))))
    have h4 : R 2 (.seq .CZ (.par .Z .id1)) CZ_bot_white :=
      r_trans hCZ_comm_Z0 (r_symm ((r_mul_invol_right_iff hasType_CZ_bot_white (.par .Z .id1) hCZ).mp hCZbw_CZ))
    exact r_trans h2 (r_trans h3 h4)
  set p := Circ.seq .CH .CZ
  set q := Circ.seq .CZ .CH
  have hp : HasType p 2 := .seq .CH .CZ
  have hq : HasType q 2 := .seq .CZ .CH
  have hZ4 : R 2 (.par .Z .id1) (.seq p (.seq p (.seq p p))) := by
    have hbot : R 2 CZ_bot_white (conj (conj .CH .CZ) .CZ) :=
      r_trans (r_symm hCNOT_CZ) (r_conj_congr hCNOT_eq (r_refl .CZ))
    have h4 : R 2 (.seq (conj (conj .CH .CZ) .CZ) .CZ) (.seq p (.seq p (.seq p p))) := by
      have p1 : R 2 (conj .CH .CZ) (.seq p .CH) := r_symm (r_seq_assoc .CH .CZ .CH)
      have s1 := r_seq_left .CZ (r_conj_congr p1 (r_refl .CZ))
      have r1 : R 2 (.seq (.seq .CZ (.seq p .CH)) .CZ) (.seq .CZ (.seq p p)) :=
        r_trans (r_seq_assoc .CZ (.seq hp .CH) .CZ) (r_seq_right .CZ (r_seq_assoc .CZ .CH hp))
      have r2 : R 2 (.seq (.seq (.seq p .CH) (.seq .CZ (.seq p .CH))) .CZ)
          (.seq (.seq p .CH) (.seq .CZ (.seq p p))) :=
        r_trans (r_seq_assoc .CZ (.seq .CZ (.seq hp .CH)) (.seq hp .CH)) (r_seq_right (.seq hp .CH) r1)
      have r3 : R 2 (.seq (.seq p .CH) (.seq .CZ (.seq p p))) (.seq p (.seq p (.seq p p))) :=
        r_trans (r_seq_assoc (.seq .CZ (.seq hp hp)) .CH hp)
          (r_seq_right hp (r_symm (r_seq_assoc (.seq hp hp) .CZ .CH)))
      exact r_trans s1 (r_trans r2 r3)
    exact r_trans (r_symm hCZbw_CZ) (r_trans (r_seq_left .CZ hbot) h4)
  have hpq : R 2 (.seq p q) (idN 2) :=
    r_trans (r_symm (r_seq_assoc .CH .CZ hp))
      (r_trans (r_seq_left .CH (r_trans (r_seq_assoc .CZ .CZ .CH) (r_trans (r_seq_right .CH hCZ) (r_id_right .CH)))) hCH)
  have hconj_p : R 2 (conj .CH p) q :=
    r_trans (r_seq_right .CH (r_seq_assoc .CH .CZ .CH)) (r_invol_cancel_left hq hCH)
  have hconjZ : R 2 (conj .CH (.par .Z .id1)) (.seq q (.seq q (.seq q q))) :=
    r_trans (r_conj_eq .CH hZ4)
      (r_trans (r_symm (r_conj_seq hp (.seq hp (.seq hp hp)) hCH))
        (r_seq_cong (r_trans (r_symm (r_conj_seq hp (.seq hp hp) hCH))
          (r_seq_cong (r_trans (r_symm (r_conj_seq hp hp hCH)) (r_seq_cong hconj_p hconj_p)) hconj_p)) hconj_p))
  have hp4q4 : R 2 (.seq (.seq p (.seq p (.seq p p))) (.seq q (.seq q (.seq q q)))) (idN 2) := by
    have a1 : R 2 (.seq (.seq p (.seq p (.seq p p))) (.seq q (.seq q (.seq q q))))
        (.seq p (.seq p (.seq p (.seq (.seq p q) (.seq q (.seq q q)))))) :=
      r_trans (r_seq_assoc (.seq hq (.seq hq (.seq hq hq))) (.seq hp (.seq hp hp)) hp)
        (r_seq_right hp (r_trans (r_seq_assoc (.seq hq (.seq hq (.seq hq hq))) (.seq hp hp) hp)
          (r_seq_right hp (r_trans (r_seq_assoc (.seq hq (.seq hq (.seq hq hq))) hp hp)
            (r_seq_right hp (r_symm (r_seq_assoc (.seq hq (.seq hq hq)) hq hp)))))))
    exact r_trans a1
      (r_trans (r_seq_right hp (r_seq_right hp (r_seq_right hp (r_trans (r_seq_left (.seq hq (.seq hq hq)) hpq) (r_id_left (.seq hq (.seq hq hq)))))))
        (r_trans (r_seq_right hp (r_seq_right hp (r_symm (r_seq_assoc (.seq hq hq) hq hp))))
          (r_trans (r_seq_right hp (r_seq_right hp (r_trans (r_seq_left (.seq hq hq) hpq) (r_id_left (.seq hq hq)))))
            (r_trans (r_seq_right hp (r_symm (r_seq_assoc hq hq hp)))
              (r_trans (r_seq_right hp (r_trans (r_seq_left hq hpq) (r_id_left hq))) hpq)))))
  have hp4_invol : R 2 (.seq (.seq p (.seq p (.seq p p))) (.seq p (.seq p (.seq p p)))) (idN 2) :=
    r_trans (r_seq_cong (r_symm hZ4) (r_symm hZ4)) hZ0
  have hq4_eq_p4 : R 2 (.seq q (.seq q (.seq q q))) (.seq p (.seq p (.seq p p))) :=
    r_cancel_left_invol hp4_invol (r_trans hp4q4 (r_symm hp4_invol))
  exact r_comm_of_conj_invol hCH (r_trans hconjZ (r_trans hq4_eq_p4 (r_symm hZ4)))

private lemma r_fin_swap02_conj_CZ_id1 :
    R 3 (conj swap02 (.par .CZ .id1)) (.par .id1 .CZ) := by
  have h9 : R 2 (.seq .swap .CZ) (.seq .CZ .swap) := by
    simpa [chain] using QCFinTheory.eq9 (R := R)
  have hswCZ : R 2 (conj .swap .CZ) .CZ := r_conj_of_comm_invol r_swap_invol (r_symm h9)
  have h1 : R 3 (conj (.par .swap .id1) (.par .CZ .id1)) (.par .CZ .id1) :=
    r_trans (r_seq_right (.par .swap .id1) (r_par_id1_seq .swap .CZ))
      (r_trans (r_par_id1_seq (.seq .CZ .swap) .swap) (r_par_cong hswCZ (r_refl .id1)))
  have hsw1_t : HasType (.par .swap .id1) 3 := .par .swap .id1
  have hsw2_t : HasType (.par .id1 .swap) 3 := .par .id1 .swap
  have hCZ01_t : HasType (.par .CZ .id1) 3 := .par .CZ .id1
  have hby : R 3 (conj swap02 (.par .CZ .id1))
      (conj (.par .swap .id1) (conj (.par .id1 .swap) (conj (.par .swap .id1) (.par .CZ .id1)))) := by
    unfold swap02 chain; exact r_conj_by_conj hsw1_t hsw2_t hCZ01_t
  exact r_trans hby (r_trans (r_conj_eq hsw1_t (r_conj_eq hsw2_t h1)) r_swap_id1_conj_CZ_02)

private lemma r_fin_swap02_conj_id2_Z :
    R 3 (conj swap02 (.par (idN 2) .Z)) (.par .Z (idN 2)) := by
  have hsw1_t : HasType (.par .swap .id1) 3 := .par .swap .id1
  have hsw2_t : HasType (.par .id1 .swap) 3 := .par .id1 .swap
  have hZ2_t : HasType (.par (idN 2) .Z) 3 := .par (hasType_idN 2) .Z
  have hby : R 3 (conj swap02 (.par (idN 2) .Z))
      (conj (.par .swap .id1) (conj (.par .id1 .swap) (conj (.par .swap .id1) (.par (idN 2) .Z)))) := by
    unfold swap02 chain; exact r_conj_by_conj hsw1_t hsw2_t hZ2_t
  have hsw1_Z2 : R 3 (conj (.par .swap .id1) (.par (idN 2) .Z)) (.par (idN 2) .Z) := by
    have hs : R 3 (.par .swap .id1) (.par .swap (idN 1)) :=
      r_par_cong (r_refl .swap) (r_prop (.symm (.empty_left .id1)))
    have hcomm : R 3 (.seq (.par (idN 2) .Z) (.par .swap .id1))
        (.seq (.par .swap .id1) (.par (idN 2) .Z)) :=
      r_trans (r_seq_right hZ2_t hs)
        (r_trans (r_symm (r_par_disjoint_comm (R := R) .swap .Z)) (r_seq_left hZ2_t (r_symm hs)))
    exact r_conj_of_comm_invol r_swap_id1_invol hcomm
  have hZ2_eq : R 3 (.par (idN 2) .Z) (.par .id1 (.par .id1 .Z)) :=
    r_trans (r_par_cong (r_prop (.par_cong (.empty_left .id1) (.refl .id1))) (r_refl .Z))
      (r_prop (.par_assoc .id1 .id1 .Z))
  have hsw2_Z2 : R 3 (conj (.par .id1 .swap) (.par (idN 2) .Z)) (.par (.par .id1 .Z) .id1) :=
    r_trans (r_conj_eq hsw2_t hZ2_eq)
      (r_trans (r_seq_right hsw2_t (r_id1_par_seq .swap (.par .id1 .Z)))
        (r_trans (r_id1_par_seq (.seq (.par .id1 .Z) .swap) .swap)
          (r_trans (r_par_cong (r_refl .id1) (r_swap_conj_bot .Z))
            (r_prop (.symm (.par_assoc .id1 .Z .id1))))))
  have hsw1_Z1 : R 3 (conj (.par .swap .id1) (.par (.par .id1 .Z) .id1)) (.par .Z (idN 2)) :=
    r_trans (r_seq_right hsw1_t (r_par_id1_seq .swap (.par .id1 .Z)))
      (r_trans (r_par_id1_seq (.seq (.par .id1 .Z) .swap) .swap)
        (r_trans (r_par_cong (r_swap_conj_bot .Z) (r_refl .id1))
          (r_trans (r_prop (.par_assoc .Z .id1 .id1))
            (r_par_cong (r_refl .Z) (r_prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1)))))))
  exact r_trans hby (r_trans (r_conj_eq hsw1_t (r_conj_eq hsw2_t hsw1_Z2))
    (r_trans (r_conj_eq hsw1_t hsw2_Z2) hsw1_Z1))

private lemma r_fin_Z1_3_comm_swap02 :
    R 3 (.seq swap02 (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) swap02) := by
  have hsw1_t : HasType (.par .swap .id1) 3 := .par .swap .id1
  have hsw2_t : HasType (.par .id1 .swap) 3 := .par .id1 .swap
  have hZ1_t : HasType (.par .id1 (.par .Z .id1)) 3 := .par .id1 (.par .Z .id1)
  have hZ1_eq : R 3 (.par .id1 (.par .Z .id1)) (.par (.par .id1 .Z) .id1) :=
    r_prop (.symm (.par_assoc .id1 .Z .id1))
  have hsw1_Z1 : R 3 (conj (.par .swap .id1) (.par .id1 (.par .Z .id1))) (.par .Z (idN 2)) :=
    r_trans (r_conj_eq hsw1_t hZ1_eq)
      (r_trans (r_seq_right hsw1_t (r_par_id1_seq .swap (.par .id1 .Z)))
        (r_trans (r_par_id1_seq (.seq (.par .id1 .Z) .swap) .swap)
          (r_trans (r_par_cong (r_swap_conj_bot .Z) (r_refl .id1))
            (r_trans (r_prop (.par_assoc .Z .id1 .id1))
              (r_par_cong (r_refl .Z) (r_prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))))))))
  have hsw2_Z0 : R 3 (conj (.par .id1 .swap) (.par .Z (idN 2))) (.par .Z (idN 2)) := by
    have hs : R 3 (.par .id1 .swap) (.par (idN 1) .swap) :=
      r_par_cong (r_prop (.symm (.empty_left .id1))) (r_refl .swap)
    have hZ0_t : HasType (.par .Z (idN 2)) 3 := .par .Z (hasType_idN 2)
    have hcomm : R 3 (.seq (.par .Z (idN 2)) (.par .id1 .swap))
        (.seq (.par .id1 .swap) (.par .Z (idN 2))) :=
      r_trans (r_seq_right hZ0_t hs)
        (r_trans (r_par_disjoint_comm .Z .swap) (r_seq_left hZ0_t (r_symm hs)))
    exact r_conj_of_comm_invol r_id1_swap_invol hcomm
  have hconj : R 3 (conj swap02 (.par .id1 (.par .Z .id1))) (.par .id1 (.par .Z .id1)) := by
    have hby : R 3 (conj swap02 (.par .id1 (.par .Z .id1)))
        (conj (.par .swap .id1) (conj (.par .id1 .swap) (conj (.par .swap .id1) (.par .id1 (.par .Z .id1))))) := by
      unfold swap02 chain; exact r_conj_by_conj hsw1_t hsw2_t hZ1_t
    exact r_trans hby (r_trans (r_conj_eq hsw1_t (r_conj_eq hsw2_t hsw1_Z1))
      (r_trans (r_conj_eq hsw1_t hsw2_Z0)
        (r_conj_symm_invol r_swap_id1_invol hsw1_Z1)))
  exact r_symm (r_comm_of_conj_invol r_swap02_invol hconj)

private lemma r_fin_Z1_3_comm_CZ_02 :
    R 3 (.seq CZ_02 (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) CZ_02) := by
  have hsw2_t : HasType (.par .id1 .swap) 3 := .par .id1 .swap
  have hZ2_t : HasType (.par (idN 2) .Z) 3 := .par (hasType_idN 2) .Z
  have hZ2_eq : R 3 (.par .id1 (.par .id1 .Z)) (.par (idN 2) .Z) :=
    r_trans (r_prop (.symm (.par_assoc .id1 .id1 .Z)))
      (r_par_cong (r_prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))) (r_refl .Z))
  have hsw_Z1 : R 3 (conj (.par .id1 .swap) (.par .id1 (.par .Z .id1))) (.par (idN 2) .Z) :=
    r_trans (r_seq_right hsw2_t (r_id1_par_seq .swap (.par .Z .id1)))
      (r_trans (r_id1_par_seq (.seq (.par .Z .id1) .swap) .swap)
        (r_trans (r_par_cong (r_refl .id1) (r_swap_conj_top .Z)) hZ2_eq))
  have hCZ_Z2 : R 3 (.seq (.par .CZ .id1) (.par (idN 2) .Z))
      (.seq (.par (idN 2) .Z) (.par .CZ .id1)) := by
    have hcz : R 3 (.par .CZ .id1) (.par .CZ (idN 1)) :=
      r_par_cong (r_refl .CZ) (r_prop (.symm (.empty_left .id1)))
    exact r_trans (r_seq_left hZ2_t hcz)
      (r_trans (r_par_disjoint_comm .CZ .Z) (r_seq_right hZ2_t (r_symm hcz)))
  have hback := r_conj_symm_invol r_id1_swap_invol hsw_Z1
  unfold CZ_02 chain
  exact r_trans (r_seq_right hasType_CZ_02 (r_symm hback))
    (r_trans (r_conj_comm r_id1_swap_invol hCZ_Z2) (r_seq_left hasType_CZ_02 hback))

private lemma r_fin_Z1_3_comm_id1_CH :
    R 3 (.seq (.par .id1 .CH) (.par .id1 (.par .Z .id1)))
      (.seq (.par .id1 (.par .Z .id1)) (.par .id1 .CH)) :=
  r_trans (r_id1_par_seq (.par .Z .id1) .CH)
    (r_trans (r_par_cong (r_refl .id1) (r_symm r_fin_Z_id_comm_CH))
      (r_symm (r_id1_par_seq .CH (.par .Z .id1))))

private lemma r_fin_Z1_3_comm_mcZX2 :
    R 3 (.seq mcZX2 (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) mcZX2) := by
  have hZ1_t : HasType (.par .id1 (.par .Z .id1)) 3 := .par .id1 (.par .Z .id1)
  have hCH12_t : HasType (.par .id1 .CH) 3 := .par .id1 .CH
  have hcz := r_fin_Z1_3_comm_CZ_02 (R := R)
  have hch := r_fin_Z1_3_comm_id1_CH (R := R)
  have step : ∀ {a b : Circ}, HasType a 3 → HasType b 3 →
      R 3 (.seq a (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) a) →
      R 3 (.seq b (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) b) →
      R 3 (.seq (.seq a b) (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) (.seq a b)) :=
    fun ha hb hca hcb =>
      r_trans (r_seq_assoc hZ1_t hb ha)
        (r_trans (r_seq_right ha hcb)
          (r_trans (r_symm (r_seq_assoc hb hZ1_t ha))
            (r_trans (r_seq_left hb hca) (r_seq_assoc hb ha hZ1_t))))
  unfold mcZX2 chain
  exact step hasType_CZ_02 (.seq hCH12_t (.seq hasType_CZ_02 hCH12_t)) hcz
    (step hCH12_t (.seq hasType_CZ_02 hCH12_t) hch
      (step hasType_CZ_02 hCH12_t hcz hch))

private lemma r_fin_Z1_3_comm_mcXZ2 :
    R 3 (.seq mcXZ2 (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) mcXZ2) := by
  have hZ1_t : HasType (.par .id1 (.par .Z .id1)) 3 := .par .id1 (.par .Z .id1)
  have hCH12_t : HasType (.par .id1 .CH) 3 := .par .id1 .CH
  have hcz := r_fin_Z1_3_comm_CZ_02 (R := R)
  have hch := r_fin_Z1_3_comm_id1_CH (R := R)
  have step : ∀ {a b : Circ}, HasType a 3 → HasType b 3 →
      R 3 (.seq a (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) a) →
      R 3 (.seq b (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) b) →
      R 3 (.seq (.seq a b) (.par .id1 (.par .Z .id1))) (.seq (.par .id1 (.par .Z .id1)) (.seq a b)) :=
    fun ha hb hca hcb =>
      r_trans (r_seq_assoc hZ1_t hb ha)
        (r_trans (r_seq_right ha hcb)
          (r_trans (r_symm (r_seq_assoc hb hZ1_t ha))
            (r_trans (r_seq_left hb hca) (r_seq_assoc hb ha hZ1_t))))
  unfold mcXZ2 chain
  exact step hCH12_t (.seq hasType_CZ_02 (.seq hCH12_t hasType_CZ_02)) hch
    (step hasType_CZ_02 (.seq hCH12_t hasType_CZ_02) hcz
      (step hCH12_t hasType_CZ_02 hch hcz))

private lemma r_fin_mcZX2_mcXZ2_inv : R 3 (.seq mcZX2 mcXZ2) (idN 3) := by
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using QCFinTheory.eq4 (R := R)
  have hCH : R 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using QCFinTheory.eq5 (R := R)
  have hCZ02 : R 3 (.seq CZ_02 CZ_02) (idN 3) := by
    unfold CZ_02 chain; exact r_conj_invol r_id1_swap_invol (r_par_id1_invol hCZ)
  unfold mcZX2 mcXZ2 chain
  exact r_alt4_inv hCZ02 (r_id1_par_invol hCH)

private lemma r_fin_mcXZ2_mcZX2_inv : R 3 (.seq mcXZ2 mcZX2) (idN 3) := by
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using QCFinTheory.eq4 (R := R)
  have hCH : R 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using QCFinTheory.eq5 (R := R)
  have hCZ02 : R 3 (.seq CZ_02 CZ_02) (idN 3) := by
    unfold CZ_02 chain; exact r_conj_invol r_id1_swap_invol (r_par_id1_invol hCZ)
  unfold mcZX2 mcXZ2 chain
  exact r_alt4_inv (r_id1_par_invol hCH) hCZ02

private lemma r_fin_mcZX2_sq : R 3 (.seq mcZX2 mcZX2) (.par .CZ .id1) := by
  have h15 : R 3
      (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))))))
      (.par .CZ .id1) := by
    simpa [chain] using QCFinTheory.eq15 (R := R)
  have hre : R 3 (.seq mcZX2 mcZX2)
      (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH)))))))) := by
    unfold mcZX2 chain
    have hz := hasType_CZ_02
    have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
    have t1 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hh (.seq hz hh)) hz
    have t2 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) (.seq hz hh) hh
    have t3 := r_seq_assoc (R := R) (.seq hz (.seq hh (.seq hz hh))) hh hz
    exact r_trans t1 (r_seq_right hz (r_trans t2 (r_seq_right hh t3)))
  exact r_trans hre h15

private lemma r_fin_mcXZ2_comm_CZ_id1 :
    R 3 (.seq mcXZ2 (.par .CZ .id1)) (.seq (.par .CZ .id1) mcXZ2) := by
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using QCFinTheory.eq4 (R := R)
  have hCZ01_invol : R 3 (.seq (.par .CZ .id1) (.par .CZ .id1)) (idN 3) := r_par_id1_invol hCZ
  have hZX_eq : R 3 mcZX2 (.seq (.par .CZ .id1) mcXZ2) := by
    have h1 := r_seq_left hasType_mcXZ2 (r_fin_mcZX2_sq (R := R))
    have h2 : R 3 (.seq (.seq mcZX2 mcZX2) mcXZ2) mcZX2 :=
      r_trans (r_seq_assoc hasType_mcXZ2 hasType_mcZX2 hasType_mcZX2)
        (r_trans (r_seq_right hasType_mcZX2 r_fin_mcZX2_mcXZ2_inv) (r_id_right hasType_mcZX2))
    exact r_trans (r_symm h2) h1
  have h1 : R 3 (.seq mcXZ2 (.par .CZ .id1)) mcZX2 :=
    r_trans (r_seq_right hasType_mcXZ2 (r_symm r_fin_mcZX2_sq))
      (r_trans (r_symm (r_seq_assoc hasType_mcZX2 hasType_mcZX2 hasType_mcXZ2))
        (r_trans (r_seq_left hasType_mcZX2 r_fin_mcXZ2_mcZX2_inv) (r_id_left hasType_mcZX2)))
  have _ := hCZ01_invol
  exact r_trans h1 hZX_eq

private lemma r_fin_mcXZ2_conj_id2_Z :
    R 3 (.seq mcXZ2 (.seq (.par (idN 2) .Z) mcZX2)) (.seq (.par .CZ .id1) (.par (idN 2) .Z)) := by
  have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using QCFinTheory.eq4 (R := R)
  have hCZ01_invol : R 3 (.seq (.par .CZ .id1) (.par .CZ .id1)) (idN 3) := r_par_id1_invol hCZ
  have hCZ02_invol : R 3 (.seq CZ_02 CZ_02) (idN 3) := by
    unfold CZ_02 chain; exact r_conj_invol r_id1_swap_invol hCZ01_invol
  have h6 : R 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by
    simpa [chain] using QCFinTheory.eq6 (R := R)
  have h9 : R 2 (.seq .swap .CZ) (.seq .CZ .swap) := by
    simpa [chain] using QCFinTheory.eq9 (R := R)
  have h12 : R 3 (.seq (.par .id1 .CZ) (.par .CZ .id1)) (.seq (.par .CZ .id1) (.par .id1 .CZ)) := by
    simpa [chain] using QCFinTheory.eq12 (R := R)
  have h16 : R 3
      (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) CZ_W02)))
      (.seq CZ_W02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH)))) := by
    simpa [chain] using QCFinTheory.eq16 (R := R)
  have hCZ01_t : HasType (.par .CZ .id1) 3 := .par .CZ .id1
  have hCH12_t : HasType (.par .id1 .CH) 3 := .par .id1 .CH
  have hZ2_t : HasType (.par (idN 2) .Z) 3 := .par (hasType_idN 2) .Z
  have hsw1_t : HasType (.par .swap .id1) 3 := .par .swap .id1
  have hsw2_t : HasType (.par .id1 .swap) 3 := .par .id1 .swap
  -- 1. CZ_W02 ∘ CZ_02 = idN 2 ⊗ Z:
  have hW02_02 : R 3 (.seq CZ_W02 CZ_02) (.par (idN 2) .Z) := by
    have h1 : R 3 (.seq (.par CZ_top_white .id1) (.par .CZ .id1)) (.par (.par .id1 .Z) .id1) :=
      r_trans (r_par_id1_seq .CZ hasType_CZ_top_white) (r_par_cong h6 (r_refl .id1))
    have hL : R 3 (.seq CZ_W02 CZ_02)
        (conj (.par .id1 .swap) (.seq (.par CZ_top_white .id1) (.par .CZ .id1))) := by
      unfold CZ_W02 CZ_02 chain
      exact r_conj_seq (.par hasType_CZ_top_white .id1) hCZ01_t r_id1_swap_invol
    have hR : R 3 (conj (.par .id1 .swap) (.par (.par .id1 .Z) .id1)) (.par (idN 2) .Z) := by
      have ha : R 3 (.par (.par .id1 .Z) .id1) (.par .id1 (.par .Z .id1)) :=
        r_prop (.par_assoc .id1 .Z .id1)
      have hb : R 3 (.par .id1 (.par .id1 .Z)) (.par (idN 2) .Z) :=
        r_trans (r_prop (.symm (.par_assoc .id1 .id1 .Z)))
          (r_par_cong (r_prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))) (r_refl .Z))
      exact r_trans (r_conj_eq hsw2_t ha)
        (r_trans (r_seq_right hsw2_t (r_id1_par_seq .swap (.par .Z .id1)))
          (r_trans (r_id1_par_seq (.seq (.par .Z .id1) .swap) .swap)
            (r_trans (r_par_cong (r_refl .id1) (r_swap_conj_top .Z)) hb)))
    exact r_trans hL (r_trans (r_conj_eq hsw2_t h1) hR)
  -- 2. CZ_W02 commutes with CZ_02 and CZ ⊗ id1:
  have hW02_comm_02 : R 3 (.seq CZ_W02 CZ_02) (.seq CZ_02 CZ_W02) := by
    have h1 : R 3 (.seq (.par CZ_top_white .id1) (.par .CZ .id1))
        (.seq (.par .CZ .id1) (.par CZ_top_white .id1)) :=
      r_trans (r_par_id1_seq .CZ hasType_CZ_top_white)
        (r_trans (r_par_cong (r_symm r_fin_CZ_comm_CZtw) (r_refl .id1))
          (r_symm (r_par_id1_seq hasType_CZ_top_white .CZ)))
    unfold CZ_W02 CZ_02 chain; exact r_conj_comm r_id1_swap_invol h1
  have hCZ01_comm_02 : R 3 (.seq (.par .CZ .id1) CZ_02) (.seq CZ_02 (.par .CZ .id1)) := by
    have hswCZ : R 2 (conj .swap .CZ) .CZ := r_conj_of_comm_invol r_swap_invol (r_symm h9)
    have hcz : R 3 (conj (.par .swap .id1) (.par .CZ .id1)) (.par .CZ .id1) :=
      r_trans (r_seq_right hsw1_t (r_par_id1_seq .swap .CZ))
        (r_trans (r_par_id1_seq (.seq .CZ .swap) .swap) (r_par_cong hswCZ (r_refl .id1)))
    exact r_trans (r_seq_cong (r_symm r_swap_id1_conj_id1_CZ) (r_symm hcz))
      (r_trans (r_symm (r_conj_comm r_swap_id1_invol h12))
        (r_seq_cong hcz r_swap_id1_conj_id1_CZ))
  have hW02_comm_CZ01 : R 3 (.seq CZ_W02 (.par .CZ .id1)) (.seq (.par .CZ .id1) CZ_W02) := by
    have hsplit : R 3 CZ_W02 (.seq (.par (idN 2) .Z) CZ_02) :=
      (r_mul_invol_right_iff hasType_CZ_W02 hZ2_t hCZ02_invol).mp hW02_02
    have hZcomm : R 3 (.seq (.par (idN 2) .Z) (.par .CZ .id1))
        (.seq (.par .CZ .id1) (.par (idN 2) .Z)) := by
      have hcz : R 3 (.par .CZ .id1) (.par .CZ (idN 1)) :=
        r_par_cong (r_refl .CZ) (r_prop (.symm (.empty_left .id1)))
      exact r_trans (r_seq_right hZ2_t hcz)
        (r_trans (r_symm (r_par_disjoint_comm (R := R) .CZ .Z)) (r_seq_left hZ2_t (r_symm hcz)))
    exact r_trans (r_seq_left hCZ01_t hsplit)
      (r_trans (r_seq_assoc hCZ01_t hasType_CZ_02 hZ2_t)
        (r_trans (r_seq_right hZ2_t (r_symm hCZ01_comm_02))
          (r_trans (r_symm (r_seq_assoc hasType_CZ_02 hCZ01_t hZ2_t))
            (r_trans (r_seq_left hasType_CZ_02 hZcomm)
              (r_trans (r_seq_assoc hasType_CZ_02 hZ2_t hCZ01_t)
                (r_seq_right hCZ01_t (r_symm hsplit)))))))
  -- 3. CZ_W02 commutes with mcXZ2, and mcXZ2 ∘ CZ_02 ∘ mcZX2 = (CZ ⊗ id1) ∘ CZ_02:
  set A := Circ.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))
  have hA : HasType A 3 := .seq hCH12_t (.seq hasType_CZ_02 hCH12_t)
  have hXZ_A : R 3 mcXZ2 (.seq A CZ_02) := by
    unfold mcXZ2 chain
    exact r_symm (r_trans (r_seq_assoc hasType_CZ_02 (.seq hasType_CZ_02 hCH12_t) hCH12_t)
      (r_seq_right hCH12_t (r_seq_assoc hasType_CZ_02 hCH12_t hasType_CZ_02)))
  have hW02_comm_mcXZ2 : R 3 (.seq CZ_W02 mcXZ2) (.seq mcXZ2 CZ_W02) := by
    have hA_comm : R 3 (.seq CZ_W02 A) (.seq A CZ_W02) := by
      have hre : R 3 (.seq A CZ_W02)
          (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) CZ_W02))) :=
        r_trans (r_seq_assoc hasType_CZ_W02 (.seq hasType_CZ_02 hCH12_t) hCH12_t)
          (r_seq_right hCH12_t (r_seq_assoc hasType_CZ_W02 hCH12_t hasType_CZ_02))
      exact r_trans (r_symm h16) (r_symm hre)
    exact r_trans (r_seq_right hasType_CZ_W02 hXZ_A)
      (r_trans (r_symm (r_seq_assoc hasType_CZ_02 hA hasType_CZ_W02))
        (r_trans (r_seq_left hasType_CZ_02 hA_comm)
          (r_trans (r_seq_assoc hasType_CZ_02 hasType_CZ_W02 hA)
            (r_trans (r_seq_right hA hW02_comm_02)
              (r_trans (r_symm (r_seq_assoc hasType_CZ_W02 hasType_CZ_02 hA))
                (r_seq_left hasType_CZ_W02 (r_symm hXZ_A)))))))
  have hmcXZ2_sq : R 3 (.seq mcXZ2 mcXZ2) (.par .CZ .id1) := by
    have hXZ_eq : R 3 mcXZ2 (.seq (.par .CZ .id1) mcZX2) := by
      have hZX_eq : R 3 mcZX2 (.seq (.par .CZ .id1) mcXZ2) :=
        r_trans (r_symm (r_trans (r_seq_assoc hasType_mcXZ2 hasType_mcZX2 hasType_mcZX2)
          (r_trans (r_seq_right hasType_mcZX2 r_fin_mcZX2_mcXZ2_inv) (r_id_right hasType_mcZX2))))
          (r_seq_left hasType_mcXZ2 r_fin_mcZX2_sq)
      exact (r_mul_invol_left_iff hasType_mcXZ2 hasType_mcZX2 hCZ01_invol).mp (r_symm hZX_eq)
    exact r_trans (r_seq_right hasType_mcXZ2 hXZ_eq)
      (r_trans (r_symm (r_seq_assoc hasType_mcZX2 hCZ01_t hasType_mcXZ2))
        (r_trans (r_seq_left hasType_mcZX2 r_fin_mcXZ2_comm_CZ_id1)
          (r_trans (r_seq_assoc hasType_mcZX2 hasType_mcXZ2 hCZ01_t)
            (r_trans (r_seq_right hCZ01_t r_fin_mcXZ2_mcZX2_inv) (r_id_right hCZ01_t)))))
  have hmcXZ2_CZ02 : R 3 (.seq mcXZ2 (.seq CZ_02 mcZX2)) (.seq (.par .CZ .id1) CZ_02) := by
    have hZX : R 3 mcZX2 (.seq CZ_02 A) := by unfold mcZX2 chain; exact r_refl (.seq hasType_CZ_02 hA)
    have h1 : R 3 (.seq CZ_02 mcZX2) A :=
      r_trans (r_seq_right hasType_CZ_02 hZX) (r_invol_cancel_left hA hCZ02_invol)
    have h2 : R 3 (.seq mcXZ2 A) (.seq (.seq mcXZ2 mcXZ2) CZ_02) :=
      r_trans (r_symm (r_invol_cancel_right (.seq hasType_mcXZ2 hA) hCZ02_invol))
        (r_trans (r_seq_left hasType_CZ_02 (r_seq_assoc hasType_CZ_02 hA hasType_mcXZ2))
          (r_seq_left hasType_CZ_02 (r_seq_right hasType_mcXZ2 (r_symm hXZ_A))))
    exact r_trans (r_seq_right hasType_mcXZ2 h1) (r_trans h2 (r_seq_left hasType_CZ_02 hmcXZ2_sq))
  -- 4. Combine: mcXZ2 ∘ (idN 2 ⊗ Z) ∘ mcZX2 = (CZ ⊗ id1) ∘ (idN 2 ⊗ Z)!
  exact r_trans (r_seq_right hasType_mcXZ2 (r_seq_left hasType_mcZX2 (r_symm hW02_02)))
    (r_trans (r_seq_right hasType_mcXZ2 (r_seq_assoc hasType_mcZX2 hasType_CZ_02 hasType_CZ_W02))
      (r_trans (r_symm (r_seq_assoc (.seq hasType_CZ_02 hasType_mcZX2) hasType_CZ_W02 hasType_mcXZ2))
        (r_trans (r_seq_left (.seq hasType_CZ_02 hasType_mcZX2) (r_symm hW02_comm_mcXZ2))
          (r_trans (r_seq_assoc (.seq hasType_CZ_02 hasType_mcZX2) hasType_mcXZ2 hasType_CZ_W02)
            (r_trans (r_seq_right hasType_CZ_W02 hmcXZ2_CZ02)
              (r_trans (r_symm (r_seq_assoc hasType_CZ_02 hCZ01_t hasType_CZ_W02))
                (r_trans (r_seq_left hasType_CZ_02 hW02_comm_CZ01)
                  (r_trans (r_seq_assoc hasType_CZ_02 hasType_CZ_W02 hCZ01_t)
                    (r_seq_right hCZ01_t hW02_02)))))))))

/-! #### 5b: Control-Wire Lemma and the Core 4-Line Equivalence `LastZComm (k + 3) ↔ CZAncComm (k + 2)` -/

/-- Base case `k = 0`: wire `1` commutes with `mcZ_anc 2 = CZ ⊗ id1`. -/
private lemma r_ctrlZComm_0 : CtrlZComm R 0 := by
  unfold CtrlZComm mcZ_anc
  have hCZ01_t : HasType (.par .CZ .id1) 3 := .par .CZ .id1
  have hZ1_eq : R 3 (.par (idN 1) (.par .Z .id1)) (.par (.par .id1 .Z) .id1) :=
    r_trans (r_par_cong (n1 := 1) (n2 := 2) (r_prop (.empty_left .id1)) (r_refl (.par .Z .id1)))
      (r_prop (.symm (.par_assoc .id1 .Z .id1)))
  have hcomm : R 3 (.seq (.par .CZ .id1) (.par (.par .id1 .Z) .id1))
      (.seq (.par (.par .id1 .Z) .id1) (.par .CZ .id1)) :=
    r_trans (r_par_id1_seq (.par .id1 .Z) .CZ)
      (r_trans (r_par_cong r_fin_CZ_comm_id_Z (r_refl .id1))
        (r_symm (r_par_id1_seq .CZ (.par .id1 .Z))))
  exact r_trans (r_seq_right hCZ01_t hZ1_eq)
    (r_trans hcomm (r_seq_left hCZ01_t (r_symm hZ1_eq)))

/-- Inductive step: `LastZComm R (j + 2) → CtrlZComm R (j + 1)` (wire `j + 2` commutes with `mcZ_anc (j + 3)`). -/
private lemma r_ctrlZComm_succ (j : ℕ) (hlast : LastZComm R (j + 2)) : CtrlZComm R (j + 1) := by
  unfold CtrlZComm
  set g1 := Circ.par (idN (j + 1)) mcZX2
  set sw := Circ.par (idN (j + 1)) swap02
  set m2 := Circ.par (mcZ_anc (j + 2)) .id1
  set g2 := Circ.seq sw (.seq m2 sw)
  set g3 := Circ.par (idN (j + 1)) mcXZ2
  set Zmid := Circ.par (idN (j + 2)) (.par .Z .id1)
  have hg1 : HasType g1 (j + 4) := .par (n1 := j + 1) (n2 := 3) (hasType_idN (j + 1)) hasType_mcZX2
  have hsw : HasType sw (j + 4) := .par (n1 := j + 1) (n2 := 3) (hasType_idN (j + 1)) hasType_swap02
  have hm2 : HasType m2 (j + 4) := .par (n1 := j + 3) (n2 := 1) (hasType_mcZ_anc (j + 2)) .id1
  have hg2 : HasType g2 (j + 4) := .seq hsw (.seq hm2 hsw)
  have hg3 : HasType g3 (j + 4) := .par (n1 := j + 1) (n2 := 3) (hasType_idN (j + 1)) hasType_mcXZ2
  have hZmid : HasType Zmid (j + 4) := .par (n1 := j + 2) (n2 := 2) (hasType_idN (j + 2)) (.par .Z .id1)
  -- Two PROP views of Zmid: bottom 3 wires `idN (j + 1) ⊗ (id1 ⊗ Z ⊗ id1)` and top `((idN (j + 2) ⊗ Z) ⊗ id1)`.
  have hZmid_bot : R (j + 4) Zmid (.par (idN (j + 1)) (.par .id1 (.par .Z .id1))) :=
    r_prop (.par_assoc (hasType_idN (j + 1)) .id1 (.par .Z .id1))
  have hZmid_top : R (j + 4) Zmid (.par (.par (idN (j + 2)) .Z) .id1) :=
    r_prop (.symm (.par_assoc (hasType_idN (j + 2)) .Z .id1))
  have comm_g1 : R (j + 4) (.seq g1 Zmid) (.seq Zmid g1) :=
    r_trans (r_seq_right hg1 hZmid_bot)
      (r_trans (r_par_idN_left_comm (k := j + 1) r_fin_Z1_3_comm_mcZX2)
        (r_seq_left hg1 (r_symm hZmid_bot)))
  have comm_g3 : R (j + 4) (.seq g3 Zmid) (.seq Zmid g3) :=
    r_trans (r_seq_right hg3 hZmid_bot)
      (r_trans (r_par_idN_left_comm (k := j + 1) r_fin_Z1_3_comm_mcXZ2)
        (r_seq_left hg3 (r_symm hZmid_bot)))
  have comm_sw : R (j + 4) (.seq sw Zmid) (.seq Zmid sw) :=
    r_trans (r_seq_right hsw hZmid_bot)
      (r_trans (r_par_idN_left_comm (k := j + 1) r_fin_Z1_3_comm_swap02)
        (r_seq_left hsw (r_symm hZmid_bot)))
  have comm_m2 : R (j + 4) (.seq m2 Zmid) (.seq Zmid m2) := by
    have hpar : R (j + 4) (.seq (.par (mcZ_anc (j + 2)) (idN 1)) (.par (.par (idN (j + 2)) .Z) (idN 1)))
        (.seq (.par (.par (idN (j + 2)) .Z) (idN 1)) (.par (mcZ_anc (j + 2)) (idN 1))) :=
      r_par_idN_right_comm (m := 1) hlast
    have he : R 1 (idN 1) .id1 := r_prop (.empty_left .id1)
    have h3 : R (j + 4) (.seq m2 (.par (.par (idN (j + 2)) .Z) .id1))
        (.seq (.par (.par (idN (j + 2)) .Z) .id1) m2) :=
      r_trans (r_seq_cong (r_par_cong (n1 := j + 3) (n2 := 1) (r_refl (.par (n1 := j + 2) (n2 := 1) (hasType_idN (j + 2)) .Z)) (r_symm he))
          (r_par_cong (n1 := j + 3) (n2 := 1) (r_refl (hasType_mcZ_anc (j + 2))) (r_symm he)))
        (r_trans hpar (r_seq_cong (r_par_cong (n1 := j + 3) (n2 := 1) (r_refl (hasType_mcZ_anc (j + 2))) he)
          (r_par_cong (n1 := j + 3) (n2 := 1) (r_refl (.par (n1 := j + 2) (n2 := 1) (hasType_idN (j + 2)) .Z)) he)))
    exact r_trans (r_seq_right hm2 hZmid_top) (r_trans h3 (r_seq_left hm2 (r_symm hZmid_top)))
  have step : ∀ {a b : Circ}, HasType a (j + 4) → HasType b (j + 4) →
      R (j + 4) (.seq a Zmid) (.seq Zmid a) → R (j + 4) (.seq b Zmid) (.seq Zmid b) →
      R (j + 4) (.seq (.seq a b) Zmid) (.seq Zmid (.seq a b)) :=
    fun ha hb hca hcb =>
      r_trans (r_seq_assoc hZmid hb ha)
        (r_trans (r_seq_right ha hcb)
          (r_trans (r_symm (r_seq_assoc hb hZmid ha))
            (r_trans (r_seq_left hb hca) (r_seq_assoc hb ha hZmid))))
  have comm_g2 : R (j + 4) (.seq g2 Zmid) (.seq Zmid g2) :=
    step hsw (.seq hm2 hsw) comm_sw (step hm2 hsw comm_m2 comm_sw)
  change R (j + 4) (.seq (.seq g2 (.seq g3 (.seq g2 g1))) Zmid)
    (.seq Zmid (.seq g2 (.seq g3 (.seq g2 g1))))
  exact step hg2 (.seq hg3 (.seq hg2 hg1)) comm_g2
    (step hg3 (.seq hg2 hg1) comm_g3 (step hg2 hg1 comm_g2 comm_g1))

/-- **Core Unconditional Equivalence (valid for ALL `k : ℕ`)**:
Given `CtrlZComm R k` (wire `k + 1` commutes with `mcZ_anc (k + 2)`),
`LastZComm R (k + 3)` (Eq `(19)` at `k + 3`) holds **if and only if**
`CZAncComm R (k + 2)` (`CZ-anc` at `k + 2`) holds! -/
private theorem r_last_Z_comm_iff_cz_anc (k : ℕ) (hctrl : CtrlZComm R k) :
    LastZComm R (k + 3) ↔ CZAncComm R (k + 2) := by
  set g1 := Circ.par (idN (k + 1)) mcZX2
  set sw := Circ.par (idN (k + 1)) swap02
  set m2 := Circ.par (mcZ_anc (k + 2)) .id1
  set g2 := Circ.seq sw (.seq m2 sw)
  set g3 := Circ.par (idN (k + 1)) mcXZ2
  set Z_C := Circ.par (idN (k + 3)) .Z
  set CZ_AB := Circ.par (idN (k + 1)) (.par .CZ .id1)
  have hg1 : HasType g1 (k + 4) := .par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hasType_mcZX2
  have hsw : HasType sw (k + 4) := .par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hasType_swap02
  have hm2 : HasType m2 (k + 4) := .par (n1 := k + 3) (n2 := 1) (hasType_mcZ_anc (k + 2)) .id1
  have hg2 : HasType g2 (k + 4) := .seq hsw (.seq hm2 hsw)
  have hg3 : HasType g3 (k + 4) := .par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hasType_mcXZ2
  have hZ_C : HasType Z_C (k + 4) := .par (n1 := k + 3) (n2 := 1) (hasType_idN (k + 3)) .Z
  have hCZ_AB : HasType CZ_AB (k + 4) := .par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) (.par .CZ .id1)
  have hsw_invol : R (k + 4) (.seq sw sw) (idN (k + 4)) := r_par_idN_left_invol r_swap02_invol
  have hZ_C_bot : R (k + 4) Z_C (.par (idN (k + 1)) (.par (idN 2) .Z)) := by
    have hid : PROPEqv (k + 3) (idN (k + 3)) (.par (idN (k + 1)) (idN 2)) :=
      (prop_idN_add (k + 1) 2).symm
    exact r_trans (r_par_cong (n1 := k + 3) (n2 := 1) (r_prop hid) (r_refl .Z))
      (r_prop (.par_assoc (hasType_idN (k + 1)) (hasType_idN 2) .Z))
  -- Step 1: Z_C commutes with g2 (via hctrl conjugated by sw)!
  have hZ_C_comm_g2 : R (k + 4) (.seq g2 Z_C) (.seq Z_C g2) := by
    have hswZ : R (k + 4) (conj sw Z_C) (.par (idN (k + 1)) (.par .Z (idN 2))) :=
      r_trans (r_conj_eq hsw hZ_C_bot)
        (r_trans (r_par_idN_left_conj hasType_swap02 (.par (hasType_idN 2) .Z))
          (r_par_cong (n1 := k + 1) (n2 := 3) (r_refl (hasType_idN (k + 1))) r_fin_swap02_conj_id2_Z))
    have hZctrl_eq : R (k + 4) (.par (idN (k + 1)) (.par .Z (idN 2)))
        (.par (.par (idN (k + 1)) (.par .Z .id1)) .id1) := by
      have a1 : PROPEqv 3 (.par .Z (idN 2)) (.par (.par .Z .id1) .id1) :=
        .trans (.par_cong (.refl .Z) (.par_cong (.empty_left .id1) (.refl .id1)))
          (.symm (.par_assoc .Z .id1 .id1))
      exact r_prop (.trans (.par_cong (n1 := k + 1) (n2 := 3) (.refl (hasType_idN (k + 1))) a1)
        (.symm (.par_assoc (hasType_idN (k + 1)) (.par .Z .id1) .id1)))
    have hm2_comm : R (k + 4) (.seq m2 (.par (idN (k + 1)) (.par .Z (idN 2))))
        (.seq (.par (idN (k + 1)) (.par .Z (idN 2))) m2) := by
      have hpar := r_par_idN_right_comm (m := 1) hctrl
      have he : R 1 (idN 1) .id1 := r_prop (.empty_left .id1)
      have htop : R (k + 4) (.seq m2 (.par (.par (idN (k + 1)) (.par .Z .id1)) .id1))
          (.seq (.par (.par (idN (k + 1)) (.par .Z .id1)) .id1) m2) :=
        r_trans (r_seq_cong (r_par_cong (n1 := k + 3) (n2 := 1) (r_refl (.par (n1 := k + 1) (n2 := 2) (hasType_idN (k + 1)) (.par .Z .id1))) (r_symm he))
            (r_par_cong (n1 := k + 3) (n2 := 1) (r_refl (hasType_mcZ_anc (k + 2))) (r_symm he)))
          (r_trans hpar (r_seq_cong (r_par_cong (n1 := k + 3) (n2 := 1) (r_refl (hasType_mcZ_anc (k + 2))) he)
            (r_par_cong (n1 := k + 3) (n2 := 1) (r_refl (.par (n1 := k + 1) (n2 := 2) (hasType_idN (k + 1)) (.par .Z .id1))) he)))
      exact r_trans (r_seq_right hm2 hZctrl_eq) (r_trans htop (r_seq_left hm2 (r_symm hZctrl_eq)))
    have hconj := r_conj_comm hsw_invol hm2_comm
    exact r_trans (r_seq_right hg2 (r_trans (r_symm (r_conj_conj_self hZ_C hsw_invol)) (r_conj_eq hsw hswZ)))
      (r_trans hconj (r_seq_left hg2 (r_trans (r_conj_eq hsw (r_symm hswZ)) (r_conj_conj_self hZ_C hsw_invol))))
  -- Step 2: Lift g3 ∘ Z_C ∘ g1 = CZ_AB ∘ Z_C, yielding g3 ∘ (CZ_AB ∘ Z_C) = Z_C ∘ g3 and g1 ∘ Z_C = (CZ_AB ∘ Z_C) ∘ g1!
  have hg3_Z_g1 : R (k + 4) (.seq g3 (.seq Z_C g1)) (.seq CZ_AB Z_C) :=
    r_trans (r_seq_right hg3 (r_seq_left hg1 hZ_C_bot))
      (r_trans (r_seq_right hg3 (r_par_idN_left_seq hasType_mcZX2 (.par (hasType_idN 2) .Z)))
        (r_trans (r_par_idN_left_seq (.seq (.par (hasType_idN 2) .Z) hasType_mcZX2) hasType_mcXZ2)
          (r_trans (r_par_cong (n1 := k + 1) (n2 := 3) (r_refl (hasType_idN (k + 1))) r_fin_mcXZ2_conj_id2_Z)
            (r_trans (r_symm (r_par_idN_left_seq (.par (hasType_idN 2) .Z) (.par .CZ .id1)))
              (r_seq_right hCZ_AB (r_symm hZ_C_bot))))))
  have hg1_g3 : R (k + 4) (.seq g1 g3) (idN (k + 4)) := r_par_idN_left_inv r_fin_mcZX2_mcXZ2_inv
  have hg3_g1 : R (k + 4) (.seq g3 g1) (idN (k + 4)) := r_par_idN_left_inv r_fin_mcXZ2_mcZX2_inv
  have hCZ_invol : R (k + 4) (.seq CZ_AB CZ_AB) (idN (k + 4)) := by
    have hCZ : R 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using QCFinTheory.eq4 (R := R)
    exact r_par_idN_left_invol (r_par_id1_invol hCZ)
  have hCZ_comm_g3 : R (k + 4) (.seq CZ_AB g3) (.seq g3 CZ_AB) :=
    r_par_idN_left_comm (r_symm r_fin_mcXZ2_comm_CZ_id1)
  have hpush_g3 : R (k + 4) (.seq g3 (.seq CZ_AB Z_C)) (.seq Z_C g3) := by
    have h1 : R (k + 4) (.seq CZ_AB (.seq g3 (.seq Z_C g1))) Z_C :=
      r_trans (r_seq_right hCZ_AB hg3_Z_g1) (r_invol_cancel_left hZ_C hCZ_invol)
    have h2 : R (k + 4) (.seq g3 (.seq CZ_AB (.seq Z_C g1))) Z_C :=
      r_trans (r_symm (r_seq_assoc (.seq hZ_C hg1) hCZ_AB hg3))
        (r_trans (r_seq_left (.seq hZ_C hg1) (r_symm hCZ_comm_g3))
          (r_trans (r_seq_assoc (.seq hZ_C hg1) hg3 hCZ_AB) h1))
    have h3 : R (k + 4) (.seq g3 (.seq (.seq CZ_AB Z_C) g1)) Z_C :=
      r_trans (r_seq_right hg3 (r_seq_assoc hg1 hZ_C hCZ_AB)) h2
    have hL : R (k + 4) (.seq (.seq g3 (.seq (.seq CZ_AB Z_C) g1)) g3) (.seq g3 (.seq CZ_AB Z_C)) :=
      r_trans (r_seq_assoc hg3 (.seq (.seq hCZ_AB hZ_C) hg1) hg3)
        (r_seq_right hg3 (r_trans (r_seq_assoc hg3 hg1 (.seq hCZ_AB hZ_C))
          (r_trans (r_seq_right (.seq hCZ_AB hZ_C) hg1_g3) (r_id_right (.seq hCZ_AB hZ_C)))))
    exact r_trans (r_symm hL) (r_seq_left hg3 h3)
  have hpush_g1 : R (k + 4) (.seq g1 Z_C) (.seq (.seq CZ_AB Z_C) g1) := by
    have h1 : R (k + 4) (.seq g3 (.seq g1 Z_C)) (.seq g3 (.seq (.seq CZ_AB Z_C) g1)) :=
      r_trans (r_trans (r_symm (r_seq_assoc hZ_C hg1 hg3)) (r_trans (r_seq_left hZ_C hg3_g1) (r_id_left hZ_C)))
        (r_symm (r_trans (r_symm (r_seq_assoc hg1 (.seq hCZ_AB hZ_C) hg3))
          (r_trans (r_seq_left hg1 hpush_g3)
            (r_trans (r_seq_assoc hg1 hg3 hZ_C) (r_trans (r_seq_right hZ_C hg3_g1) (r_id_right hZ_C))))))
    exact r_cancel_left_inv hg1_g3 h1
  -- Step 3: Rewrite BOTH sides of LastZComm (k + 3) with identical prefix (g2 ∘ g3) and suffix (Z_C ∘ g1)!
  have hLHS : R (k + 4) (.seq (mcZ_anc (k + 3)) Z_C)
      (.seq (.seq g2 g3) (.seq (.seq g2 CZ_AB) (.seq Z_C g1))) := by
    change R (k + 4) (.seq (.seq g2 (.seq g3 (.seq g2 g1))) Z_C)
      (.seq (.seq g2 g3) (.seq (.seq g2 CZ_AB) (.seq Z_C g1)))
    have a1 : R (k + 4) (.seq (.seq g2 (.seq g3 (.seq g2 g1))) Z_C)
        (.seq (.seq g2 g3) (.seq g2 (.seq g1 Z_C))) :=
      r_trans (r_seq_assoc hZ_C (.seq hg3 (.seq hg2 hg1)) hg2)
        (r_trans (r_seq_right hg2 (r_trans (r_seq_assoc hZ_C (.seq hg2 hg1) hg3)
          (r_seq_right hg3 (r_seq_assoc hZ_C hg1 hg2))))
          (r_symm (r_seq_assoc (.seq hg2 (.seq hg1 hZ_C)) hg3 hg2)))
    have a2 : R (k + 4) (.seq g2 (.seq (.seq CZ_AB Z_C) g1))
        (.seq (.seq g2 CZ_AB) (.seq Z_C g1)) :=
      r_trans (r_seq_right hg2 (r_seq_assoc hg1 hZ_C hCZ_AB))
        (r_symm (r_seq_assoc (.seq hZ_C hg1) hCZ_AB hg2))
    exact r_trans a1 (r_seq_right (.seq hg2 hg3) (r_trans (r_seq_right hg2 hpush_g1) a2))
  have hRHS : R (k + 4) (.seq Z_C (mcZ_anc (k + 3)))
      (.seq (.seq g2 g3) (.seq (.seq CZ_AB g2) (.seq Z_C g1))) := by
    change R (k + 4) (.seq Z_C (.seq g2 (.seq g3 (.seq g2 g1))))
      (.seq (.seq g2 g3) (.seq (.seq CZ_AB g2) (.seq Z_C g1)))
    have b1 : R (k + 4) (.seq Z_C (.seq g2 (.seq g3 (.seq g2 g1))))
        (.seq g2 (.seq (.seq Z_C g3) (.seq g2 g1))) :=
      r_trans (r_symm (r_seq_assoc (.seq hg3 (.seq hg2 hg1)) hg2 hZ_C))
        (r_trans (r_seq_left (.seq hg3 (.seq hg2 hg1)) (r_symm hZ_C_comm_g2))
          (r_trans (r_seq_assoc (.seq hg3 (.seq hg2 hg1)) hZ_C hg2)
            (r_seq_right hg2 (r_symm (r_seq_assoc (.seq hg2 hg1) hg3 hZ_C)))))
    have b2 : R (k + 4) (.seq (.seq g3 (.seq CZ_AB Z_C)) (.seq g2 g1))
        (.seq g3 (.seq (.seq CZ_AB g2) (.seq Z_C g1))) :=
      r_trans (r_seq_assoc (.seq hg2 hg1) (.seq hCZ_AB hZ_C) hg3)
        (r_seq_right hg3
          (r_trans (r_seq_assoc (.seq hg2 hg1) hZ_C hCZ_AB)
            (r_trans (r_seq_right hCZ_AB
              (r_trans (r_symm (r_seq_assoc hg1 hg2 hZ_C))
                (r_trans (r_seq_left hg1 (r_symm hZ_C_comm_g2))
                  (r_seq_assoc hg1 hZ_C hg2))))
              (r_symm (r_seq_assoc (.seq hZ_C hg1) hg2 hCZ_AB)))))
    exact r_trans b1 (r_trans (r_seq_right hg2 (r_seq_left (.seq hg2 hg1) (r_symm hpush_g3)))
      (r_trans (r_seq_right hg2 b2)
        (r_symm (r_seq_assoc (.seq (.seq hCZ_AB hg2) (.seq hZ_C hg1)) hg3 hg2))))
  -- Step 4: Conjugate `g2 ∘ CZ_AB = CZ_AB ∘ g2` by `sw` to get `CZAncComm R (k + 2)`!
  have hsw_CZ_AB : R (k + 4) (conj sw CZ_AB) (.par (idN (k + 2)) .CZ) :=
    r_trans (r_par_idN_left_conj hasType_swap02 (.par .CZ .id1))
      (r_trans (r_par_cong (n1 := k + 1) (n2 := 3) (r_refl (hasType_idN (k + 1))) r_fin_swap02_conj_CZ_id1)
        (r_prop (.symm (.par_assoc (hasType_idN (k + 1)) .id1 .CZ))))
  have hsw_g2 : R (k + 4) (conj sw g2) m2 := r_conj_conj_self hm2 hsw_invol
  have hmid_iff : R (k + 4) (.seq g2 CZ_AB) (.seq CZ_AB g2) ↔ CZAncComm R (k + 2) := by
    constructor
    · intro hcomm
      exact r_trans (r_seq_cong (r_symm hsw_CZ_AB) (r_symm hsw_g2))
        (r_trans (r_conj_comm hsw_invol hcomm) (r_seq_cong hsw_g2 hsw_CZ_AB))
    · intro hcz
      have hconj := r_conj_comm hsw_invol hcz
      have hback_CZ := r_conj_symm_invol hsw_invol hsw_CZ_AB
      have hback_g2 : R (k + 4) (conj sw m2) g2 := r_refl hg2
      exact r_trans (r_seq_cong (r_symm hback_CZ) (r_symm hback_g2))
        (r_trans hconj (r_seq_cong hback_g2 hback_CZ))
  constructor
  · intro hlast
    have h1 : R (k + 4) (.seq (.seq g2 g3) (.seq (.seq g2 CZ_AB) (.seq Z_C g1)))
        (.seq (.seq g2 g3) (.seq (.seq CZ_AB g2) (.seq Z_C g1))) :=
      r_trans (r_symm hLHS) (r_trans hlast hRHS)
    have h2 : R (k + 4) (.seq g2 CZ_AB) (.seq CZ_AB g2) :=
      r_cancel_right_any (.seq hZ_C hg1) (r_cancel_left_any (.seq hg2 hg3) h1)
    exact hmid_iff.mp h2
  · intro hcz
    have h2 : R (k + 4) (.seq g2 CZ_AB) (.seq CZ_AB g2) := hmid_iff.mpr hcz
    exact r_trans hLHS (r_trans (r_seq_right (.seq hg2 hg3) (r_seq_left (.seq hZ_C hg1) h2)) (r_symm hRHS))

/-- Disjoint-wire base case: `LastZComm R 2` (`mcZ_anc 2 = CZ ⊗ id1` commutes with `idN 2 ⊗ Z`). -/
private lemma r_lastZComm_2 : LastZComm R 2 := by
  unfold LastZComm mcZ_anc
  have hcz : R 3 (.par .CZ .id1) (.par .CZ (idN 1)) :=
    r_par_cong (r_refl .CZ) (r_prop (.symm (.empty_left .id1)))
  exact r_trans (r_seq_left (.par (hasType_idN 2) .Z) hcz)
    (r_trans (r_par_disjoint_comm .CZ .Z) (r_seq_right (.par (hasType_idN 2) .Z) (r_symm hcz)))

/-- Disjoint-wire base case: `CZAncComm R 2` (`(CZ ⊗ id1) ⊗ id1` commutes with `idN 2 ⊗ CZ`). -/
private lemma r_czAncComm_2 : CZAncComm R 2 := by
  unfold CZAncComm mcZ_anc
  have hm2 : R 4 (.par (.par .CZ .id1) .id1) (.par .CZ (idN 2)) :=
    r_trans (r_prop (.par_assoc .CZ .id1 .id1))
      (r_par_cong (r_refl .CZ) (r_prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))))
  exact r_trans (r_seq_left (.par (hasType_idN 2) .CZ) hm2)
    (r_trans (r_par_disjoint_comm .CZ .CZ) (r_seq_right (.par (hasType_idN 2) .CZ) (r_symm hm2)))

/-- 4-qubit base case `LastZComm R 3`, derived unconditionally from `r_last_Z_comm_iff_cz_anc 0`! -/
private lemma r_lastZComm_3 : LastZComm R 3 :=
  (r_last_Z_comm_iff_cz_anc 0 r_ctrlZComm_0).mpr r_czAncComm_2

end GenericCZanc

/-! #### 5c: `QCEqvCZanc ↔ QCEqv` -/

lemma QCEqvCZanc.toQCEqv {n c1 c2} (h : QCEqvCZanc n c1 c2) : QCEqv n c1 c2 := by
  induction h with
  | prop hp => exact .prop hp
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
  | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
  | eq1 => exact .eq1
  | eq2 => exact .eq2
  | eq3 => exact .eq3
  | eq4 => exact .eq4
  | eq5 => exact .eq5
  | eq6 => exact .eq6
  | eq7 => exact .eq7
  | eq8 => exact .eq8
  | eq9 => exact .eq9
  | eq10 => exact .eq10
  | eq11 => exact .eq11
  | eq12 => exact .eq12
  | eq13 => exact .eq13
  | eq14 => exact .eq14
  | eq15 => exact .eq15
  | eq16 => exact .eq16
  | eq17 => exact .eq17
  | eq18 => exact .eq18
  | cz_anc m hm =>
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    have hctrl : CtrlZComm QCEqv (j + 1) :=
      r_ctrlZComm_succ j (AppendixD.qc_mcZ_anc_comm_last_Z (j + 2))
    have hcz : CZAncComm QCEqv (j + 3) :=
      (r_last_Z_comm_iff_cz_anc (R := QCEqv) (j + 1) hctrl).mp
        (AppendixD.qc_mcZ_anc_comm_last_Z (j + 4))
    simpa [chain, CZAncComm] using hcz

/-- Strong induction on `k ≥ 2`: `QCEqvCZanc` derives `LastZComm QCEqvCZanc k` for ALL `k ≥ 2`! -/
private theorem czanc_derives_lastZComm (k : ℕ) (hk : 2 ≤ k) : LastZComm QCEqvCZanc k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 => omega
    | 2 => exact r_lastZComm_2
    | 3 => exact r_lastZComm_3
    | j + 4 =>
      have hprev : LastZComm QCEqvCZanc (j + 2) := ih (j + 2) (by omega) (by omega)
      have hctrl : CtrlZComm QCEqvCZanc (j + 1) := r_ctrlZComm_succ j hprev
      have hcz : CZAncComm QCEqvCZanc (j + 3) := by
        simpa [chain, CZAncComm] using QCEqvCZanc.cz_anc (j + 3) (by omega)
      exact (r_last_Z_comm_iff_cz_anc (R := QCEqvCZanc) (j + 1) hctrl).mpr hcz

/-- **Theorem (Unconditional `CZ-anc ↔ eq19` Equivalence)**: Replacing the infinite schema `(19)`
by `cz_anc (m ≥ 3)` yields an equational theory equivalent to `QCEqv` over `(1)–(18)` alone. -/
theorem qcEqvCZanc_iff_qcEqv {n c1 c2} : QCEqvCZanc n c1 c2 ↔ QCEqv n c1 c2 := by
  constructor
  · exact QCEqvCZanc.toQCEqv
  · intro h
    induction h with
    | prop hp => exact .prop hp
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
    | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
    | eq1 => exact .eq1
    | eq2 => exact .eq2
    | eq3 => exact .eq3
    | eq4 => exact .eq4
    | eq5 => exact .eq5
    | eq6 => exact .eq6
    | eq7 => exact .eq7
    | eq8 => exact .eq8
    | eq9 => exact .eq9
    | eq10 => exact .eq10
    | eq11 => exact .eq11
    | eq12 => exact .eq12
    | eq13 => exact .eq13
    | eq14 => exact .eq14
    | eq15 => exact .eq15
    | eq16 => exact .eq16
    | eq17 => exact .eq17
    | eq18 => exact .eq18
    | eq19 k hk =>
      simpa [chain, LastZComm] using czanc_derives_lastZComm k (by omega)

end RealCliffordCH.Circ.Minimality

end

