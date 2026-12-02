module

public import RealCliffordCH.Circuits.SeqCircuits
public import RealCliffordCH.Circuits.AppendixD
public import Mathlib.Tactic

@[expose] public section

/-!
# Group Structure on `QCCirc n`, Wire Routing, and Strong-Induction Lifting

This module equips the quotient `QCCirc n` (circuits modulo Figure 4 + PROP) with a full
Lean `Group` instance and monoid-homomorphism wire-placement/routing combinators:
1. **Syntactic circuit inverse `Circ.rev`** (`hasType_rev`, `rev_rev`, `qc_rev_left`, `qc_rev_right`),
   yielding **`instance : Group (QCCirc n)`** so all circuit algebra uses `group` / `rw` / `calc`
   with zero manual `seq_assoc` boilerplate.
2. **Tensor product & placement homomorphisms** (`QCCirc.par`, `QCCirc.cast`, `QCCirc.placeHom`,
   `QCCirc.parLeftHom`, `QCCirc.parRightHom`) and exact semantic homomorphisms
   (`evalMat_one`, `evalMat_mul`, `evalMat_par`, `evalMat_cast`).
3. **Strong-Induction Lifting (`CompleteAt`)**:
   - `QCCirc.eq_of_complete`: `CompleteAt n → x.evalMat = y.evalMat → x = y`
   - `QCCirc.place_eq_of_complete`: lifts any `m`-qubit semantic equality to `placeHom n k m`
   - `QCCirc.eq_of_conj_par_id1` / `eq_of_conj_id1_par`: given `CompleteAt (n - 1)` and ANY
     wire-routing conjugator `p : QCCirc n` reducing both sides to `x' ⊗ id1` and `y' ⊗ id1`
     (or `id1 ⊗ x'` and `id1 ⊗ y'`), `x.evalMat = y.evalMat → x = y`!
   - All Figure 13 / Appendix D.1 2-qubit equations (`(111)–(116)`, including `PP² = id2`)
     derived in 2 lines from `CompleteAt 2`.
4. **Wire-permutation algebra in `QCCirc n`**:
   - Adjacent swaps `sAdj` (`sAdj_mul_self`, `sAdj_comm`, `sAdj_braid`),
   - Exact inverse pair `mDown` / `mUp` (`mDown_mul_mUp`, `mUp_mul_mDown`, `mDown_inv`, `mUp_inv`),
   - Control layers `cLayer`, `cCtrlLay` (`cLayer_mul_self`, `cCtrlLay_mul_self`, `of_conjCtrl`).
-/

namespace RealCliffordCH

namespace Circ

open AppendixB AppendixD

/-! ### 1. Syntactic Inverse `Circ.rev` and `Group (QCCirc n)` -/

/-- Syntactic reverse (exact inverse in `QCEqv`, since every elementary generator is self-inverse). -/
def rev : Circ → Circ
  | .empty => .empty
  | .id1 => .id1
  | .swap => .swap
  | .H => .H
  | .Z => .Z
  | .CZ => .CZ
  | .CH => .CH
  | .seq c2 c1 => .seq (rev c1) (rev c2)
  | .par c1 c2 => .par (rev c1) (rev c2)

lemma hasType_rev {n : ℕ} {c : Circ} (hc : HasType c n) : HasType (rev c) n := by
  induction hc with
  | empty => exact .empty
  | id1 => exact .id1
  | swap => exact .swap
  | H => exact .H
  | Z => exact .Z
  | CZ => exact .CZ
  | CH => exact .CH
  | seq _ _ ih2 ih1 => exact .seq ih1 ih2
  | par _ _ ih1 ih2 => exact .par ih1 ih2

lemma rev_rev (c : Circ) : rev (rev c) = c := by
  induction c with
  | empty => rfl
  | id1 => rfl
  | swap => rfl
  | H => rfl
  | Z => rfl
  | CZ => rfl
  | CH => rfl
  | seq c2 c1 ih2 ih1 => simp [rev, ih1, ih2]
  | par c1 c2 ih1 ih2 => simp [rev, ih1, ih2]

lemma qc_rev_left {n : ℕ} {c : Circ} (hc : HasType c n) :
    QCEqv n (.seq (rev c) c) (idN n) := by
  induction hc with
  | empty => exact .prop (.id_left .empty)
  | id1 =>
    exact .prop (.trans (.seq_cong (.refl .id1) (.symm (.empty_left .id1)))
      (.trans (.id_left .id1) (.symm (.empty_left .id1))))
  | swap => exact qc_swap_invol
  | H => exact .trans qc1_H_invol (.prop (.symm (.empty_left .id1)))
  | Z => exact .trans qc1_Z_invol (.prop (.symm (.empty_left .id1)))
  | CZ => exact qc_CZ_invol
  | CH => exact qc_CH_invol
  | @seq m c2 c1 h2 h1 ih2 ih1 =>
    simp only [rev]
    have h1' := hasType_rev h1
    have h2' := hasType_rev h2
    exact .trans (AppendixB.seq_assoc (.seq h2 h1) h2' h1')
      (.trans (seq_right h1' (.trans (AppendixB.seq_assoc h1 h2 h2').symm
        (.trans (seq_left h1 ih2) (id_left h1)))) ih1)
  | @par n1 n2 c1 c2 h1 h2 ih1 ih2 =>
    simp only [rev]
    exact .trans (.prop (.symm (.interchange h1 (hasType_rev h1) h2 (hasType_rev h2))))
      (.trans (.par_cong ih1 ih2) (.prop (prop_idN_add n1 n2)))

lemma qc_rev_right {n : ℕ} {c : Circ} (hc : HasType c n) :
    QCEqv n (.seq c (rev c)) (idN n) := by
  have h := qc_rev_left (hasType_rev hc)
  simpa [rev_rev] using h

namespace QCCirc

/-- Canonical embedding of a typed circuit into `QCCirc n`. -/
def of {n : ℕ} (c : Circ) (hc : HasType c n) : QCCirc n :=
  Quotient.mk (qcSetoid n) ⟨c, hc⟩

lemma of_eq_iff {n : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n) (h2 : HasType c2 n) :
    of c1 h1 = of c2 h2 ↔ QCEqv n c1 c2 :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Identity element `1` in `QCCirc n`. -/
def one (n : ℕ) : QCCirc n := of (idN n) (hasType_idN n)

/-- Sequential composition `y * x = y ∘ x` in `QCCirc n`. -/
def mul {n : ℕ} : QCCirc n → QCCirc n → QCCirc n :=
  Quotient.lift₂ (fun y x => of (.seq y.1 x.1) (.seq y.2 x.2))
    (fun _ _ _ _ hy hx => Quotient.sound (.seq_cong hx hy))

/-- Inverse `x⁻¹ = rev x` in `QCCirc n`. -/
def inv {n : ℕ} : QCCirc n → QCCirc n :=
  Quotient.lift (fun x => of (rev x.1) (hasType_rev x.2))
    (fun ⟨c1, h1⟩ ⟨c2, h2⟩ h => by
      apply Quotient.sound
      have hr1 := hasType_rev h1
      have hr2 := hasType_rev h2
      have step1 : QCEqv n (rev c1) (.seq (rev c1) (.seq c2 (rev c2))) :=
        .trans (id_right hr1).symm (seq_right hr1 (qc_rev_right h2).symm)
      have step2 : QCEqv n (.seq (rev c1) (.seq c2 (rev c2))) (.seq (.seq (rev c1) c1) (rev c2)) :=
        .trans (AppendixB.seq_assoc hr2 h2 hr1).symm (seq_left hr2 (seq_right hr1 h.symm))
      have step3 : QCEqv n (.seq (.seq (rev c1) c1) (rev c2)) (rev c2) :=
        .trans (seq_left hr2 (qc_rev_left h1)) (id_left hr2)
      exact .trans step1 (.trans step2 step3))

instance (n : ℕ) : Group (QCCirc n) where
  one := one n
  mul := mul
  inv := inv
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun ⟨z, hz⟩ ⟨y, hy⟩ ⟨x, hx⟩ => ?_
    exact Quotient.sound (.prop (.seq_assoc hx hy hz))
  one_mul a := by
    refine Quotient.inductionOn a fun ⟨c, hc⟩ => ?_
    exact Quotient.sound (.prop (.id_left hc))
  mul_one a := by
    refine Quotient.inductionOn a fun ⟨c, hc⟩ => ?_
    exact Quotient.sound (.prop (.id_right hc))
  inv_mul_cancel a := by
    refine Quotient.inductionOn a fun ⟨c, hc⟩ => ?_
    exact Quotient.sound (qc_rev_left hc)

lemma of_idN (n : ℕ) : of (idN n) (hasType_idN n) = 1 := rfl

lemma of_seq {n : ℕ} {c2 c1 : Circ} (h2 : HasType c2 n) (h1 : HasType c1 n) :
    of (.seq c2 c1) (.seq h2 h1) = of c2 h2 * of c1 h1 := rfl

lemma of_rev {n : ℕ} {c : Circ} (hc : HasType c n) :
    of (rev c) (hasType_rev hc) = (of c hc)⁻¹ := rfl

lemma of_chain_two {n : ℕ} {g1 g2 : Circ} (h1 : HasType g1 n) (h2 : HasType g2 n)
    (ht : HasType (chain n [g1, g2]) n) :
    of (chain n [g1, g2]) ht = of g2 h2 * of g1 h1 := rfl

lemma of_chain_three {n : ℕ} {g1 g2 g3 : Circ}
    (h1 : HasType g1 n) (h2 : HasType g2 n) (h3 : HasType g3 n)
    (ht : HasType (chain n [g1, g2, g3]) n) :
    of (chain n [g1, g2, g3]) ht = of g3 h3 * of g2 h2 * of g1 h1 := by
  change of (.seq g3 (.seq g2 g1)) _ = of g3 h3 * of g2 h2 * of g1 h1
  rw [of_seq h3 (.seq h2 h1), of_seq h2 h1, mul_assoc]

lemma of_chain_four {n : ℕ} {g1 g2 g3 g4 : Circ}
    (h1 : HasType g1 n) (h2 : HasType g2 n) (h3 : HasType g3 n) (h4 : HasType g4 n)
    (ht : HasType (chain n [g1, g2, g3, g4]) n) :
    of (chain n [g1, g2, g3, g4]) ht = of g4 h4 * of g3 h3 * of g2 h2 * of g1 h1 := by
  change of (.seq g4 (.seq g3 (.seq g2 g1))) _ = _
  rw [of_seq h4 (.seq h3 (.seq h2 h1)), of_seq h3 (.seq h2 h1), of_seq h2 h1]
  group

lemma of_chain_five {n : ℕ} {g1 g2 g3 g4 g5 : Circ}
    (h1 : HasType g1 n) (h2 : HasType g2 n) (h3 : HasType g3 n) (h4 : HasType g4 n) (h5 : HasType g5 n)
    (ht : HasType (chain n [g1, g2, g3, g4, g5]) n) :
    of (chain n [g1, g2, g3, g4, g5]) ht = of g5 h5 * of g4 h4 * of g3 h3 * of g2 h2 * of g1 h1 := by
  change of (.seq g5 (.seq g4 (.seq g3 (.seq g2 g1)))) _ = _
  rw [of_seq h5 (.seq h4 (.seq h3 (.seq h2 h1))), of_seq h4 (.seq h3 (.seq h2 h1)),
      of_seq h3 (.seq h2 h1), of_seq h2 h1]
  group

/-! ### 2. Tensor Product, Cast, Placement Homomorphisms, and Exact Semantics -/

/-- Parallel composition `x ⊗ y` on `QCCirc`. -/
def par {n1 n2 : ℕ} : QCCirc n1 → QCCirc n2 → QCCirc (n1 + n2) :=
  Quotient.lift₂ (fun x y => of (.par x.1 y.1) (.par x.2 y.2))
    (fun _ _ _ _ hx hy => Quotient.sound (.par_cong hx hy))

lemma of_par {n1 n2 : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n1) (h2 : HasType c2 n2) :
    of (.par c1 c2) (.par h1 h2) = par (of c1 h1) (of c2 h2) := rfl

lemma par_one_one (n1 n2 : ℕ) : par (1 : QCCirc n1) (1 : QCCirc n2) = 1 :=
  Quotient.sound (.prop (prop_idN_add n1 n2))

lemma par_mul {n1 n2 : ℕ} (a2 a1 : QCCirc n1) (b2 b1 : QCCirc n2) :
    par (a2 * a1) (b2 * b1) = par a2 b2 * par a1 b1 := by
  refine Quotient.inductionOn₂ a2 a1 fun ⟨c2, hc2⟩ ⟨c1, hc1⟩ => ?_
  refine Quotient.inductionOn₂ b2 b1 fun ⟨d2, hd2⟩ ⟨d1, hd1⟩ => ?_
  exact Quotient.sound (.prop (.interchange hc1 hc2 hd1 hd2))

lemma par_inv {n1 n2 : ℕ} (a : QCCirc n1) (b : QCCirc n2) :
    par a⁻¹ b⁻¹ = (par a b)⁻¹ := by
  refine Quotient.inductionOn₂ a b fun ⟨c1, h1⟩ ⟨c2, h2⟩ => rfl

lemma par_disjoint_comm {n1 n2 : ℕ} (a : QCCirc n1) (b : QCCirc n2) :
    par a 1 * par 1 b = par 1 b * par a 1 := by
  rw [← par_mul, ← par_mul, mul_one, one_mul, one_mul, mul_one]

/-- Arity cast isomorphism `QCCirc n1 ≃* QCCirc n2` along `h : n1 = n2`. -/
def cast {n1 n2 : ℕ} (h : n1 = n2) : QCCirc n1 ≃* QCCirc n2 :=
  h ▸ MulEquiv.refl (QCCirc n1)

@[simp] lemma cast_rfl {n : ℕ} (x : QCCirc n) : cast rfl x = x := rfl

lemma cast_trans {n1 n2 n3 : ℕ} (h1 : n1 = n2) (h2 : n2 = n3) (x : QCCirc n1) :
    cast h2 (cast h1 x) = cast (h1.trans h2) x := by
  subst h1 h2; rfl

lemma cast_of {n1 n2 : ℕ} (h : n1 = n2) {c : Circ} (hc : HasType c n1) :
    cast h (of c hc) = of c (h ▸ hc) := by
  subst h; rfl

/-- Left-padded tensor homomorphism `x ↦ 1_k ⊗ x`. -/
def parLeftHom (k m : ℕ) : QCCirc m →* QCCirc (k + m) where
  toFun x := par (1 : QCCirc k) x
  map_one' := par_one_one k m
  map_mul' x y := by rw [← par_mul, mul_one]

/-- Right-padded tensor homomorphism `x ↦ x ⊗ 1_l`. -/
def parRightHom (m l : ℕ) : QCCirc m →* QCCirc (m + l) where
  toFun x := par x (1 : QCCirc l)
  map_one' := par_one_one m l
  map_mul' x y := by rw [← par_mul, mul_one]

/-- Placement group homomorphism `placeHom n k m hkm : QCCirc m →* QCCirc n`. -/
def placeHom (n k m : ℕ) (hkm : k + m ≤ n) : QCCirc m →* QCCirc n :=
  (cast (show k + m + (n - k - m) = n by omega)).toMonoidHom.comp
    ((parRightHom (k + m) (n - k - m)).comp (parLeftHom k m))

lemma placeHom_of {n k m : ℕ} (hkm : k + m ≤ n) {c : Circ} (hc : HasType c m) :
    placeHom n k m hkm (of c hc) = of (place n k m c) (hasType_place hc hkm) := by
  unfold placeHom parRightHom parLeftHom
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
  change cast (show k + m + (n - k - m) = n by omega)
    (of (.par (.par (idN k) c) (idN (n - k - m))) (.par (.par (hasType_idN k) hc) (hasType_idN _))) = _
  rw [cast_of]
  rfl

private lemma prop_cast {n1 n2 : ℕ} (h : n1 = n2) {c1 c2 : Circ} (hp : PROPEqv n1 c1 c2) :
    PROPEqv n2 c1 c2 := h ▸ hp

private lemma hasType_cast {n1 n2 : ℕ} (h : n1 = n2) {c : Circ} (hc : HasType c n1) :
    HasType c n2 := h ▸ hc

/-- Associativity of `par` in `QCCirc`. -/
lemma par_assoc {n1 n2 n3 : ℕ} (a : QCCirc n1) (b : QCCirc n2) (c : QCCirc n3) :
    cast (Nat.add_assoc n1 n2 n3) (par (par a b) c) = par a (par b c) := by
  refine Quotient.inductionOn₃ a b c fun ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ => ?_
  change cast (Nat.add_assoc n1 n2 n3) (of (.par (.par x y) z) (.par (.par hx hy) hz)) =
    of (.par x (.par y z)) (.par hx (.par hy hz))
  rw [cast_of]
  exact Quotient.sound (.prop (prop_cast (Nat.add_assoc n1 n2 n3) (PROPEqv.par_assoc hx hy hz)))

lemma par_empty_left {n : ℕ} (a : QCCirc n) :
    cast (Nat.zero_add n) (par (1 : QCCirc 0) a) = a := by
  refine Quotient.inductionOn a fun ⟨x, hx⟩ => ?_
  change cast (Nat.zero_add n) (of (.par .empty x) (.par .empty hx)) = of x hx
  rw [cast_of]
  exact Quotient.sound (.prop (.empty_left hx))

lemma par_empty_right {n : ℕ} (a : QCCirc n) :
    par a (1 : QCCirc 0) = a := by
  refine Quotient.inductionOn a fun ⟨x, hx⟩ => ?_
  exact Quotient.sound (.prop (.empty_right hx))

lemma placeHom_zero_full {n : ℕ} (a : QCCirc n) :
    placeHom n 0 n (by omega) a = a := by
  refine Quotient.inductionOn a fun ⟨c, hc⟩ => ?_
  change placeHom n 0 n (by omega) (of c hc) = of c hc
  rw [placeHom_of, of_eq_iff]
  unfold place
  have hsub : n - 0 - n = 0 := by omega
  rw [hsub]
  have h1 : PROPEqv (0 + n) (.par (.par .empty c) .empty) (.par .empty c) :=
    .empty_right (.par .empty hc)
  have h1' : PROPEqv n (.par (.par .empty c) .empty) (.par .empty c) := by
    simpa [Nat.zero_add] using h1
  exact .prop (.trans h1' (.empty_left hc))

/-- Disjoint placements commute: if `k1 + m1 ≤ k2`, then `placeHom n k1 m1` and `placeHom n k2 m2` commute! -/
lemma placeHom_disjoint_comm {n k1 m1 k2 m2 : ℕ}
    (h1 : k1 + m1 ≤ k2) (h2 : k2 + m2 ≤ n)
    (a : QCCirc m1) (b : QCCirc m2) :
    placeHom n k1 m1 (by omega) a * placeHom n k2 m2 h2 b =
    placeHom n k2 m2 h2 b * placeHom n k1 m1 (by omega) a := by
  let mid := k2 - k1 - m1
  let r := n - k2 - m2
  have hn : k2 + (n - k2) = n := by omega
  have ha_eq : placeHom n k1 m1 (by omega) a =
      cast hn (par (cast (show k1 + m1 + mid = k2 by omega) (par (par 1 a) (1 : QCCirc mid)))
        (1 : QCCirc (n - k2))) := by
    have hsub : n - k1 - m1 = mid + (n - k2) := by omega
    refine Quotient.inductionOn a fun ⟨c, hc⟩ => ?_
    change placeHom n k1 m1 (by omega) (of c hc) =
      cast hn (par (cast (show k1 + m1 + mid = k2 by omega)
        (of (.par (.par (idN k1) c) (idN mid)) (.par (.par (hasType_idN k1) hc) (hasType_idN mid))))
        (of (idN (n - k2)) (hasType_idN (n - k2))))
    rw [placeHom_of, cast_of, ← of_par, cast_of, of_eq_iff]
    unfold place
    have hid : PROPEqv (n - k1 - m1) (idN (n - k1 - m1)) (.par (idN mid) (idN (n - k2))) :=
      prop_cast hsub.symm (by rw [hsub]; exact (prop_idN_add mid (n - k2)).symm)
    have h1' : PROPEqv (k1 + m1 + (n - k1 - m1))
        (.par (.par (idN k1) c) (idN (n - k1 - m1)))
        (.par (.par (idN k1) c) (.par (idN mid) (idN (n - k2)))) :=
      .par_cong (.refl (.par (hasType_idN k1) hc)) hid
    have h2' : PROPEqv (k1 + m1 + mid + (n - k2))
        (.par (.par (idN k1) c) (.par (idN mid) (idN (n - k2))))
        (.par (.par (.par (idN k1) c) (idN mid)) (idN (n - k2))) :=
      .symm (PROPEqv.par_assoc (.par (hasType_idN k1) hc) (hasType_idN mid) (hasType_idN (n - k2)))
    exact .prop (.trans (prop_cast (by omega) h1') (prop_cast (by omega) h2'))
  have hb_eq : placeHom n k2 m2 h2 b =
      cast hn (par (1 : QCCirc k2) (cast (show m2 + r = n - k2 by omega) (par b (1 : QCCirc r)))) := by
    refine Quotient.inductionOn b fun ⟨d, hd⟩ => ?_
    change placeHom n k2 m2 h2 (of d hd) =
      cast hn (par (of (idN k2) (hasType_idN k2))
        (cast (show m2 + r = n - k2 by omega) (of (.par d (idN r)) (.par hd (hasType_idN r)))))
    rw [placeHom_of, cast_of, ← of_par, cast_of, of_eq_iff]
    unfold place
    exact .prop (prop_cast (by omega) (PROPEqv.par_assoc (hasType_idN k2) hd (hasType_idN r)))
  rw [ha_eq, hb_eq, ← map_mul, ← map_mul, par_disjoint_comm]

/-- Nested placement composition: placing at `(k2, m2)` inside `(k1, m1)` equals placing at `(k1 + k2, m2)`. -/
lemma placeHom_comp {n k1 m1 k2 m2 : ℕ}
    (h1 : k1 + m1 ≤ n) (h2 : k2 + m2 ≤ m1) (a : QCCirc m2) :
    placeHom n k1 m1 h1 (placeHom m1 k2 m2 h2 a) =
    placeHom n (k1 + k2) m2 (by omega) a := by
  refine Quotient.inductionOn a fun ⟨c, hc⟩ => ?_
  change placeHom n k1 m1 h1 (placeHom m1 k2 m2 h2 (of c hc)) =
    placeHom n (k1 + k2) m2 (by omega) (of c hc)
  rw [placeHom_of, placeHom_of, placeHom_of, of_eq_iff]
  unfold place
  have hr : n - (k1 + k2) - m2 = (m1 - k2 - m2) + (n - k1 - m1) := by omega
  have hA : PROPEqv (k1 + m1)
      (.par (idN k1) (.par (.par (idN k2) c) (idN (m1 - k2 - m2))))
      (.par (.par (idN (k1 + k2)) c) (idN (m1 - k2 - m2))) := by
    have p1 := prop_cast (show k1 + (k2 + m2) + (m1 - k2 - m2) = k1 + m1 by omega)
      (PROPEqv.par_assoc (hasType_idN k1) (.par (hasType_idN k2) hc) (hasType_idN (m1 - k2 - m2))).symm
    have p2 := prop_cast (show k1 + k2 + m2 = k1 + (k2 + m2) by omega)
      (PROPEqv.par_assoc (hasType_idN k1) (hasType_idN k2) hc).symm
    have p3 := prop_cast (show k1 + k2 + m2 = k1 + (k2 + m2) by omega)
      (PROPEqv.par_cong (prop_idN_add k1 k2) (.refl hc))
    have hmid : PROPEqv (k1 + (k2 + m2)) (.par (idN k1) (.par (idN k2) c)) (.par (idN (k1 + k2)) c) :=
      .trans p2 p3
    have hstep := prop_cast (show k1 + (k2 + m2) + (m1 - k2 - m2) = k1 + m1 by omega)
      (PROPEqv.par_cong hmid (.refl (hasType_idN (m1 - k2 - m2))))
    exact .trans p1 hstep
  have hB : PROPEqv n
      (.par (.par (idN k1) (.par (.par (idN k2) c) (idN (m1 - k2 - m2)))) (idN (n - k1 - m1)))
      (.par (.par (.par (idN (k1 + k2)) c) (idN (m1 - k2 - m2))) (idN (n - k1 - m1))) :=
    prop_cast (show k1 + m1 + (n - k1 - m1) = n by omega)
      (PROPEqv.par_cong hA (.refl (hasType_idN (n - k1 - m1))))
  have hC : PROPEqv n
      (.par (.par (.par (idN (k1 + k2)) c) (idN (m1 - k2 - m2))) (idN (n - k1 - m1)))
      (.par (.par (idN (k1 + k2)) c) (idN (n - (k1 + k2) - m2))) := by
    have p1 := prop_cast (show k1 + k2 + m2 + (m1 - k2 - m2) + (n - k1 - m1) = n by omega)
      (PROPEqv.par_assoc (.par (hasType_idN (k1 + k2)) hc)
        (hasType_idN (m1 - k2 - m2)) (hasType_idN (n - k1 - m1)))
    have hid : PROPEqv ((m1 - k2 - m2) + (n - k1 - m1))
        (.par (idN (m1 - k2 - m2)) (idN (n - k1 - m1))) (idN (n - (k1 + k2) - m2)) := by
      rw [hr]; exact prop_idN_add (m1 - k2 - m2) (n - k1 - m1)
    have p2 := prop_cast (show k1 + k2 + m2 + ((m1 - k2 - m2) + (n - k1 - m1)) = n by omega)
      (PROPEqv.par_cong (.refl (.par (hasType_idN (k1 + k2)) hc)) hid)
    exact .trans p1 p2
  exact .prop (.trans hB hC)

/-! ### 3. Semantics on `QCCirc n` and Strong-Induction Lifting (`CompleteAt`) -/

@[simp] lemma evalMat_of {n : ℕ} {c : Circ} (hc : HasType c n) :
    (of c hc).evalMat = Circ.evalMat c n := rfl

@[simp] lemma evalMat_one (n : ℕ) : (1 : QCCirc n).evalMat = 1 :=
  Circ.evalMat_idN n

@[simp] lemma evalMat_mul {n : ℕ} (a b : QCCirc n) :
    (a * b).evalMat = a.evalMat * b.evalMat := by
  refine Quotient.inductionOn₂ a b fun ⟨c2, h2⟩ ⟨c1, h1⟩ => ?_
  exact Circ.evalMat_seq c2 c1 n

lemma evalMat_par {n1 n2 : ℕ} (a : QCCirc n1) (b : QCCirc n2) :
    (par a b).evalMat = QMat.kron a.evalMat b.evalMat := by
  refine Quotient.inductionOn₂ a b fun ⟨c1, h1⟩ ⟨c2, h2⟩ => ?_
  exact Circ.evalMat_par h1 h2

lemma evalMat_cast {n1 n2 : ℕ} (h : n1 = n2) (a : QCCirc n1) :
    (cast h a).evalMat = QMat.ofArity n1 n2 a.evalMat := by
  subst h; simp

/-- `QMat.kron A 1 = QMat.kron B 1 → A = B` (injectivity of tensoring with identity on the right). -/
lemma kron_right_one_inj {n1 n2 : ℕ} {A B : QMat n1}
    (h : QMat.kron A (1 : QMat n2) = QMat.kron B (1 : QMat n2)) : A = B := by
  apply Matrix.ext; intro i j
  let z : Fin (2 ^ n2) := ⟨0, Nat.two_pow_pos n2⟩
  have hij := congrFun (congrFun h (QMat.splitEquiv n1 n2 (i, z))) (QMat.splitEquiv n1 n2 (j, z))
  rw [QMat.kron_apply, QMat.kron_apply] at hij
  simp only [Equiv.symm_apply_apply] at hij
  simpa [Matrix.one_apply] using hij

/-- `QMat.kron 1 A = QMat.kron 1 B → A = B` (injectivity of tensoring with identity on the left). -/
lemma kron_left_one_inj {n1 n2 : ℕ} {A B : QMat n2}
    (h : QMat.kron (1 : QMat n1) A = QMat.kron (1 : QMat n1) B) : A = B := by
  apply Matrix.ext; intro i j
  let z : Fin (2 ^ n1) := ⟨0, Nat.two_pow_pos n1⟩
  have hij := congrFun (congrFun h (QMat.splitEquiv n1 n2 (z, i))) (QMat.splitEquiv n1 n2 (z, j))
  rw [QMat.kron_apply, QMat.kron_apply] at hij
  simp only [Equiv.symm_apply_apply] at hij
  simpa [Matrix.one_apply] using hij

lemma ofArity_inj {m n : ℕ} (h : m = n) {A B : QMat m}
    (heq : QMat.ofArity m n A = QMat.ofArity m n B) : A = B := by
  subst h; simpa using heq

/-- **Direct completeness on `QCCirc n`**: if `CompleteAt n`, then equal matrices imply equal `QCCirc n`! -/
theorem eq_of_complete {n : ℕ} (h : CompleteAt n) {a b : QCCirc n}
    (hsem : a.evalMat = b.evalMat) : a = b := by
  refine Quotient.inductionOn₂ a b (fun ⟨c1, h1⟩ ⟨c2, h2⟩ hsem => ?_) hsem
  exact Quotient.sound (h c1 c2 h1 h2 hsem)

/-- **Placed completeness lift**: any `m`-qubit semantic equality lifts to `placeHom n k m`. -/
theorem place_eq_of_complete {n k m : ℕ} (hkm : k + m ≤ n) (h : CompleteAt m)
    {a b : QCCirc m} (hsem : a.evalMat = b.evalMat) :
    placeHom n k m hkm a = placeHom n k m hkm b :=
  congrArg (placeHom n k m hkm) (eq_of_complete h hsem)

/-- **Master Strong-Induction Wire-Skipping Lift (`CompleteAt (n - 1)` → `QCCirc n`)**:
If two `n`-qubit circuits `a, b` with equal semantics can both be conjugated by ANY `p : QCCirc n`
to leave the bottom wire untouched (`p * a * p⁻¹ = cast h (par a' 1)` and `p * b * p⁻¹ = cast h (par b' 1)`),
then `CompleteAt (n - 1)` IMMEDIATELY proves `a = b`! -/
theorem eq_of_conj_par_id1 {n : ℕ} (hn : 1 ≤ n) (hIH : CompleteAt (n - 1))
    {a b p : QCCirc n} {a' b' : QCCirc (n - 1)}
    (ha : p * a * p⁻¹ = cast (show n - 1 + 1 = n by omega) (par a' (1 : QCCirc 1)))
    (hb : p * b * p⁻¹ = cast (show n - 1 + 1 = n by omega) (par b' (1 : QCCirc 1)))
    (hsem : a.evalMat = b.evalMat) : a = b := by
  have hconj_sem : (p * a * p⁻¹).evalMat = (p * b * p⁻¹).evalMat := by simp [hsem]
  rw [ha, hb, evalMat_cast, evalMat_cast] at hconj_sem
  have hpar_sem : (par a' (1 : QCCirc 1)).evalMat = (par b' (1 : QCCirc 1)).evalMat :=
    ofArity_inj (show n - 1 + 1 = n by omega) hconj_sem
  rw [evalMat_par, evalMat_par, evalMat_one] at hpar_sem
  have hab' : a' = b' := eq_of_complete hIH (kron_right_one_inj hpar_sem)
  have hconj_eq : p * a * p⁻¹ = p * b * p⁻¹ := by rw [ha, hb, hab']
  calc a = p⁻¹ * (p * a * p⁻¹) * p := by group
    _ = p⁻¹ * (p * b * p⁻¹) * p := by rw [hconj_eq]
    _ = b := by group

/-- Symmetric variant leaving the top wire untouched (`par 1 a'`). -/
theorem eq_of_conj_id1_par {n : ℕ} (hn : 1 ≤ n) (hIH : CompleteAt (n - 1))
    {a b p : QCCirc n} {a' b' : QCCirc (n - 1)}
    (ha : p * a * p⁻¹ = cast (show 1 + (n - 1) = n by omega) (par (1 : QCCirc 1) a'))
    (hb : p * b * p⁻¹ = cast (show 1 + (n - 1) = n by omega) (par (1 : QCCirc 1) b'))
    (hsem : a.evalMat = b.evalMat) : a = b := by
  have hconj_sem : (p * a * p⁻¹).evalMat = (p * b * p⁻¹).evalMat := by simp [hsem]
  rw [ha, hb, evalMat_cast, evalMat_cast] at hconj_sem
  have hpar_sem : (par (1 : QCCirc 1) a').evalMat = (par (1 : QCCirc 1) b').evalMat :=
    ofArity_inj (show 1 + (n - 1) = n by omega) hconj_sem
  rw [evalMat_par, evalMat_par, evalMat_one] at hpar_sem
  have hab' : a' = b' := eq_of_complete hIH (kron_left_one_inj hpar_sem)
  have hconj_eq : p * a * p⁻¹ = p * b * p⁻¹ := by rw [ha, hb, hab']
  calc a = p⁻¹ * (p * a * p⁻¹) * p := by group
    _ = p⁻¹ * (p * b * p⁻¹) * p := by rw [hconj_eq]
    _ = b := by group

/-! ### 4. Figure 13 / Appendix D.1 2-Qubit Equations from `CompleteAt 2` -/

/-- **Figure 13 Eq (111)**: `PP ∘ PP = idN 2` (2-line corollary of `CompleteAt 2`!). -/
theorem qc_PP_invol (h2 : CompleteAt 2) : QCEqv 2 (.seq PP PP) (idN 2) := by
  apply h2 _ _ (.seq hasType_PP hasType_PP) (hasType_idN 2)
  rw [Circ.evalMat_seq, evalMat_PP, evalMat_idN]
  exact FunRepresents.eq_of_funBeq (rep_matPP.mul rep_matPP) (FunRepresents.one 4) (by decide)

/-- **Figure 13 Eq (112)**: `swap ∘ PP = PP ∘ swap` (from `CompleteAt 2`). -/
theorem qc_PP_comm_swap (h2 : CompleteAt 2) :
    QCEqv 2 (.seq .swap PP) (.seq PP .swap) := by
  apply h2 _ _ (.seq .swap hasType_PP) (.seq hasType_PP .swap)
  rw [Circ.evalMat_seq, Circ.evalMat_seq, evalMat_PP]
  exact FunRepresents.eq_of_funBeq (rep_matSwap.mul rep_matPP) (rep_matPP.mul rep_matSwap) (by decide)

/-- **Figure 13 Eq (113)**: `PP ∘ (Z ⊗ id1) = (H ⊗ id1) ∘ PP` (from `CompleteAt 2`). -/
theorem qc_PP_conj_Z_id1 (h2 : CompleteAt 2) :
    QCEqv 2 (chain 2 [.par .Z .id1, PP]) (chain 2 [PP, .par .H .id1]) := by
  apply h2 _ _ (by unfold chain; exact .seq hasType_PP (.par .Z .id1))
    (by unfold chain; exact .seq (.par .H .id1) hasType_PP)
  simp only [chain, List.foldl, Circ.evalMat_seq, evalMat_PP]
  have hz : Circ.evalMat (.par .Z .id1) 2 = QMat.kron QMat.matZ (1 : QMat 1) := by
    simpa [Circ.evalMat, QMat.matId1] using Circ.evalMat_par .Z .id1
  have hh : Circ.evalMat (.par .H .id1) 2 = QMat.kron QMat.matH (1 : QMat 1) := by
    simpa [Circ.evalMat, QMat.matId1] using Circ.evalMat_par .H .id1
  rw [hz, hh]
  exact FunRepresents.eq_of_funBeq
    (rep_matPP.mul (FunRepresents.kron rep_matZ (FunRepresents.one 2)))
    ((FunRepresents.kron rep_matH (FunRepresents.one 2)).mul rep_matPP) (by decide)

/-- **Figure 13 Eq (114)**: `PP ∘ (id1 ⊗ Z) = (id1 ⊗ H) ∘ PP` (from `CompleteAt 2`). -/
theorem qc_PP_conj_id1_Z (h2 : CompleteAt 2) :
    QCEqv 2 (chain 2 [.par .id1 .Z, PP]) (chain 2 [PP, .par .id1 .H]) := by
  apply h2 _ _ (by unfold chain; exact .seq hasType_PP (.par .id1 .Z))
    (by unfold chain; exact .seq (.par .id1 .H) hasType_PP)
  simp only [chain, List.foldl, Circ.evalMat_seq, evalMat_PP]
  have hz : Circ.evalMat (.par .id1 .Z) 2 = QMat.kron (1 : QMat 1) QMat.matZ := by
    simpa [Circ.evalMat, QMat.matId1] using Circ.evalMat_par .id1 .Z
  have hh : Circ.evalMat (.par .id1 .H) 2 = QMat.kron (1 : QMat 1) QMat.matH := by
    simpa [Circ.evalMat, QMat.matId1] using Circ.evalMat_par .id1 .H
  rw [hz, hh]
  exact FunRepresents.eq_of_funBeq
    (rep_matPP.mul (FunRepresents.kron (FunRepresents.one 2) rep_matZ))
    ((FunRepresents.kron (FunRepresents.one 2) rep_matH).mul rep_matPP) (by decide)

/-- **Figure 13 Eq (116)** (used in Lemma 8.6 `swap` case!):
`CZ ∘ (mcZX 1) ∘ (swap ∘ mcXZ 1 ∘ swap) ∘ (mcZX 1) = swap`! -/
theorem qc_swap_from_mcZX1 (h2 : CompleteAt 2) :
    QCEqv 2
      (.seq .CZ (.seq (mcZX 1) (.seq (conj .swap (mcXZ 1)) (mcZX 1))))
      .swap := by
  have hmcZX1 : HasType (mcZX 1) 2 := hasType_mcZX 1
  have hmcXZ1 : HasType (mcXZ 1) 2 := hasType_mcXZ 1
  apply h2 _ _ (.seq .CZ (.seq hmcZX1 (.seq (hasType_conj .swap hmcXZ1) hmcZX1))) .swap
  simp only [conj, Circ.evalMat_seq, evalMat_mcZX 1, evalMat_mcXZ 1]
  have hzx : FunRepresents
      (fun i j => if i == 2 && j == 3 then Dyadic2.one
        else if i == 3 && j == 2 then Dyadic2.negOne
        else if (i == 0 && j == 0) || (i == 1 && j == 1) then Dyadic2.one
        else Dyadic2.zero)
      (matMcZX 1) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [matMcZX]
  have hxz : FunRepresents
      (fun i j => if i == 2 && j == 3 then Dyadic2.negOne
        else if i == 3 && j == 2 then Dyadic2.one
        else if (i == 0 && j == 0) || (i == 1 && j == 1) then Dyadic2.one
        else Dyadic2.zero)
      (matMcXZ 1) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [matMcXZ]
  exact FunRepresents.eq_of_funBeq
    (rep_matCZ.mul (hzx.mul ((rep_matSwap.mul (hxz.mul rep_matSwap)).mul hzx)))
    rep_matSwap (by decide)

/-! ### 5. Wire-Permutation Algebra in `QCCirc n` (`sAdj`, `mDown`, `mUp`, `cLayer`, `cCtrlLay`) -/

/-- Adjacent swap `swapAdj n i` inside `QCCirc n`. -/
def sAdj (n i : ℕ) (hi : i + 2 ≤ n) : QCCirc n :=
  of (swapAdj n i) (hasType_swapAdj hi)

lemma sAdj_eq_place (n i : ℕ) (hi : i + 2 ≤ n) :
    sAdj n i hi = placeHom n i 2 hi (of .swap .swap) :=
  (placeHom_of hi .swap).symm

@[simp] lemma sAdj_mul_self (n i : ℕ) (hi : i + 2 ≤ n) :
    sAdj n i hi * sAdj n i hi = 1 :=
  Quotient.sound (qc_swapAdj_invol hi)

@[simp] lemma sAdj_inv (n i : ℕ) (hi : i + 2 ≤ n) :
    (sAdj n i hi)⁻¹ = sAdj n i hi :=
  inv_eq_of_mul_eq_one_left (sAdj_mul_self n i hi)

lemma sAdj_comm {n i j : ℕ} (hij : i + 2 ≤ j) (hj : j + 2 ≤ n) :
    sAdj n i (by omega) * sAdj n j hj = sAdj n j hj * sAdj n i (by omega) := by
  rw [sAdj_eq_place, sAdj_eq_place]
  exact placeHom_disjoint_comm hij hj _ _

lemma sAdj_braid {n i : ℕ} (hi : i + 3 ≤ n) :
    sAdj n i (by omega) * sAdj n (i + 1) (by omega) * sAdj n i (by omega) =
    sAdj n (i + 1) (by omega) * sAdj n i (by omega) * sAdj n (i + 1) (by omega) := by
  have h1 : sAdj n i (by omega) = placeHom n i 3 hi (of (.par .swap .id1) (.par .swap .id1)) := by
    have hc := placeHom_comp (n := n) (k1 := i) (m1 := 3) (k2 := 0) (m2 := 2) hi (by omega)
      (of .swap .swap)
    have h0 : placeHom n (i + 0) 2 (by omega) (of .swap .swap) = sAdj n i (by omega) := by
      rw [sAdj_eq_place]; simp
    rw [← h0, ← hc]
    congr 1
    rw [placeHom_of, of_eq_iff]
    unfold place
    exact .prop (.par_cong (.empty_left .swap) (.empty_left .id1))
  have h2 : sAdj n (i + 1) (by omega) = placeHom n i 3 hi (of (.par .id1 .swap) (.par .id1 .swap)) := by
    rw [sAdj_eq_place, ← placeHom_comp (m1 := 3) (k2 := 1) (m2 := 2) hi (by omega)]
    congr 1
    rw [placeHom_of, of_eq_iff]
    unfold place
    exact .prop (.trans (.empty_right (.par (hasType_idN 1) .swap))
      (.par_cong (.empty_left .id1) (.refl .swap)))
  rw [h1, h2, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  have hyb : QCEqv 3
      (.seq (.par .swap .id1) (.seq (.par .id1 .swap) (.par .swap .id1)))
      (.seq (.par .id1 .swap) (.seq (.par .swap .id1) (.par .id1 .swap))) := by
    simpa [swap02, chain, conj] using qc_yang_baxter_swap
  have hyb_q : of (.par .swap .id1) (.par .swap .id1) *
      (of (.par .id1 .swap) (.par .id1 .swap) * of (.par .swap .id1) (.par .swap .id1)) =
      of (.par .id1 .swap) (.par .id1 .swap) *
      (of (.par .swap .id1) (.par .swap .id1) * of (.par .id1 .swap) (.par .id1 .swap)) :=
    Quotient.sound hyb
  simpa [mul_assoc] using hyb_q

/-- Helper: evaluate `of (chain n (xs.map f))` as the reversed product in `QCCirc n`. -/
lemma of_chain_map {α : Type*} {n : ℕ} (f : α → Circ) (hf : ∀ a, HasType (f a) n)
    (xs : List α) (ht : HasType (chain n (xs.map f)) n) :
    of (chain n (xs.map f)) ht = (xs.reverse.map fun a => of (f a) (hf a)).prod := by
  have hfold : ∀ (acc : Circ) (hacc : HasType acc n) (ys : List α)
      (hfold_t : HasType ((ys.map f).foldl (fun a x => .seq x a) acc) n),
      of ((ys.map f).foldl (fun a x => .seq x a) acc) hfold_t =
      (ys.reverse.map fun a => of (f a) (hf a)).prod * of acc hacc := by
    intro acc hacc ys
    induction ys generalizing acc with
    | nil =>
      intro _; simp
    | cons y ys ih =>
      intro hfold_t
      change of ((ys.map f).foldl (fun a x => .seq x a) (.seq (f y) acc)) hfold_t = _
      rw [ih (.seq (f y) acc) (.seq (hf y) hacc) hfold_t, of_seq (hf y) hacc]
      simp [mul_assoc]
  cases xs with
  | nil => simp [chain, of_idN]
  | cons x xs =>
    cases xs with
    | nil => simp [chain]
    | cons x2 xs' =>
      change of (((x2 :: xs').map f).foldl (fun a g => .seq g a) (f x)) ht = _
      rw [hfold (f x) (hf x) (x2 :: xs') ht]
      simp [mul_assoc]

/-- `moveDown n i j` in `QCCirc n`. -/
def mDown (n i j : ℕ) (hj : j < n) : QCCirc n :=
  of (moveDown n i j) (hasType_moveDown hj)

/-- `moveUp n i j` in `QCCirc n`. -/
def mUp (n i j : ℕ) (hj : j < n) : QCCirc n :=
  of (moveUp n i j) (hasType_moveUp hj)

/-- Safe adjacent swap defaulting to `1` when out of range. -/
def sAdjOrOne (n k : ℕ) : QCCirc n :=
  if h : k + 2 ≤ n then sAdj n k h else 1

/-- Safe `swapAdj` circuit defaulting to `idN n` when out of range. -/
def swapAdjOrId (n k : ℕ) : Circ :=
  if k + 2 ≤ n then swapAdj n k else idN n

lemma hasType_swapAdjOrId (n k : ℕ) : HasType (swapAdjOrId n k) n := by
  unfold swapAdjOrId
  split_ifs with h
  · exact hasType_swapAdj h
  · exact hasType_idN n

lemma of_swapAdjOrId (n k : ℕ) :
    of (swapAdjOrId n k) (hasType_swapAdjOrId n k) = sAdjOrOne n k := by
  unfold swapAdjOrId sAdjOrOne
  split_ifs with h
  · rfl
  · exact of_idN n

lemma mDown_eq_prod (n i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    mDown n i j hj = ((List.range (j - i)).reverse.map fun d => sAdjOrOne n (i + d)).prod := by
  unfold mDown
  by_cases hle : j ≤ i
  · have hsub : j - i = 0 := by omega
    have hmv : moveDown n i j = idN n := by simp [moveDown, hle]
    simp only [hsub, List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil]
    rw [← of_idN n, of_eq_iff, hmv]
    exact .refl (hasType_idN n)
  · have hmap : (List.range (j - i)).map (fun d => swapAdj n (i + d)) =
        (List.range (j - i)).map (fun d => swapAdjOrId n (i + d)) := by
      apply List.map_congr_left
      intro d hd
      simp only [List.mem_range] at hd
      simp [swapAdjOrId, show i + d + 2 ≤ n by omega]
    have hmv : moveDown n i j = chain n ((List.range (j - i)).map (fun d => swapAdjOrId n (i + d))) := by
      simp [moveDown, hle, hmap]
    have ht' : HasType (chain n ((List.range (j - i)).map (fun d => swapAdjOrId n (i + d)))) n :=
      hmv ▸ hasType_moveDown hj
    have heq : of (moveDown n i j) (hasType_moveDown hj) =
        of (chain n ((List.range (j - i)).map (fun d => swapAdjOrId n (i + d)))) ht' := by
      rw [of_eq_iff]; rw [hmv]; exact .refl ht'
    rw [heq, of_chain_map (fun d => swapAdjOrId n (i + d)) (fun d => hasType_swapAdjOrId n (i + d))]
    simp_rw [of_swapAdjOrId]

lemma mUp_eq_prod (n i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    mUp n i j hj = ((List.range (j - i)).map fun d => sAdjOrOne n (i + d)).prod := by
  unfold mUp
  by_cases hle : j ≤ i
  · have hsub : j - i = 0 := by omega
    have hmv : moveUp n i j = idN n := by simp [moveUp, hle]
    simp only [hsub, List.range_zero, List.map_nil, List.prod_nil]
    rw [← of_idN n, of_eq_iff, hmv]
    exact .refl (hasType_idN n)
  · have hmap : (List.range (j - i)).reverse.map (fun d => swapAdj n (i + d)) =
        (List.range (j - i)).reverse.map (fun d => swapAdjOrId n (i + d)) := by
      apply List.map_congr_left
      intro d hd
      simp only [List.mem_reverse, List.mem_range] at hd
      simp [swapAdjOrId, show i + d + 2 ≤ n by omega]
    have hmv : moveUp n i j = chain n ((List.range (j - i)).reverse.map (fun d => swapAdjOrId n (i + d))) := by
      simp [moveUp, hle, hmap]
    have ht' : HasType (chain n ((List.range (j - i)).reverse.map (fun d => swapAdjOrId n (i + d)))) n :=
      hmv ▸ hasType_moveUp hj
    have heq : of (moveUp n i j) (hasType_moveUp hj) =
        of (chain n ((List.range (j - i)).reverse.map (fun d => swapAdjOrId n (i + d)))) ht' := by
      rw [of_eq_iff]; rw [hmv]; exact .refl ht'
    rw [heq, of_chain_map (fun d => swapAdjOrId n (i + d)) (fun d => hasType_swapAdjOrId n (i + d)),
        List.reverse_reverse]
    simp_rw [of_swapAdjOrId]

private lemma prod_reverse_invol_cancel {G : Type*} [Group G] (xs : List G)
    (h : ∀ g ∈ xs, g * g = 1) : xs.reverse.prod * xs.prod = 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x * x = 1 := h x (by simp)
    have hxs : ∀ g ∈ xs, g * g = 1 := fun g hg => h g (by simp [hg])
    simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    calc xs.reverse.prod * x * (x * xs.prod)
        = xs.reverse.prod * ((x * x) * xs.prod) := by group
      _ = xs.reverse.prod * xs.prod := by rw [hx, one_mul]
      _ = 1 := ih hxs

/-- **`mDown` and `mUp` are exact inverses in `QCCirc n`**! -/
@[simp] theorem mDown_mul_mUp {n i j : ℕ} (hj : j < n) :
    mDown n i j hj * mUp n i j hj = 1 := by
  by_cases hij : i ≤ j
  · rw [mDown_eq_prod n i j hij hj, mUp_eq_prod n i j hij hj]
    have hmaprev : ((List.range (j - i)).reverse.map fun d => sAdjOrOne n (i + d)) =
        ((List.range (j - i)).map fun d => sAdjOrOne n (i + d)).reverse :=
      List.map_reverse ..
    rw [hmaprev]
    refine prod_reverse_invol_cancel _ ?_
    intro g hg
    rcases List.mem_map.mp hg with ⟨d, _, rfl⟩
    unfold sAdjOrOne
    split_ifs with h
    · exact sAdj_mul_self n (i + d) h
    · exact mul_one 1
  · have h1 : mDown n i j hj = 1 := by
      unfold mDown; rw [← of_idN n, of_eq_iff]
      simp [moveDown, show j ≤ i by omega]; exact .refl (hasType_idN n)
    have h2 : mUp n i j hj = 1 := by
      unfold mUp; rw [← of_idN n, of_eq_iff]
      simp [moveUp, show j ≤ i by omega]; exact .refl (hasType_idN n)
    rw [h1, h2, mul_one]

@[simp] theorem mUp_mul_mDown {n i j : ℕ} (hj : j < n) :
    mUp n i j hj * mDown n i j hj = 1 := by
  have h := mDown_mul_mUp (n := n) (i := i) (j := j) hj
  calc mUp n i j hj * mDown n i j hj
      = (mDown n i j hj)⁻¹ * (mDown n i j hj * mUp n i j hj) * mDown n i j hj := by group
    _ = (mDown n i j hj)⁻¹ * 1 * mDown n i j hj := by rw [h]
    _ = 1 := by group

@[simp] theorem mDown_inv {n i j : ℕ} (hj : j < n) : (mDown n i j hj)⁻¹ = mUp n i j hj :=
  inv_eq_of_mul_eq_one_left (mUp_mul_mDown hj)

@[simp] theorem mUp_inv {n i j : ℕ} (hj : j < n) : (mUp n i j hj)⁻¹ = mDown n i j hj :=
  inv_eq_of_mul_eq_one_left (mDown_mul_mUp hj)

/-- `ctrlLayer` in `QCCirc`. -/
def cLayer (bs : List Bool) : QCCirc bs.length :=
  of (ctrlLayer bs) (hasType_ctrlLayer bs)

@[simp] lemma cLayer_mul_self (bs : List Bool) : cLayer bs * cLayer bs = 1 :=
  Quotient.sound (qc_ctrlLayer_invol bs)

@[simp] lemma cLayer_inv (bs : List Bool) : (cLayer bs)⁻¹ = cLayer bs :=
  inv_eq_of_mul_eq_one_left (cLayer_mul_self bs)

/-- `conjCtrl` layer `ctrlLayer bs ⊗ idN (n - bs.length)` in `QCCirc n`. -/
def cCtrlLay (n : ℕ) (bs : List Bool) (hlen : bs.length ≤ n) : QCCirc n :=
  cast (show bs.length + (n - bs.length) = n by omega)
    (par (cLayer bs) (1 : QCCirc (n - bs.length)))

@[simp] lemma cCtrlLay_mul_self {n : ℕ} (bs : List Bool) (hlen : bs.length ≤ n) :
    cCtrlLay n bs hlen * cCtrlLay n bs hlen = 1 := by
  unfold cCtrlLay
  rw [← map_mul, ← par_mul, cLayer_mul_self, mul_one, par_one_one, map_one]

@[simp] lemma cCtrlLay_inv {n : ℕ} (bs : List Bool) (hlen : bs.length ≤ n) :
    (cCtrlLay n bs hlen)⁻¹ = cCtrlLay n bs hlen :=
  inv_eq_of_mul_eq_one_left (cCtrlLay_mul_self bs hlen)

lemma of_conjCtrl {n : ℕ} {bs : List Bool} {body : Circ}
    (hlen : bs.length ≤ n) (hbody : HasType body n) :
    of (conjCtrl n bs body) (hasType_conjCtrl hlen hbody) =
    cCtrlLay n bs hlen * of body hbody * (cCtrlLay n bs hlen)⁻¹ := by
  rw [cCtrlLay_inv]
  have hnat : bs.length + (n - bs.length) = n := by omega
  have hlay_raw : HasType (.par (ctrlLayer bs) (idN (n - bs.length))) (bs.length + (n - bs.length)) :=
    HasType.par (hasType_ctrlLayer bs) (hasType_idN (n - bs.length))
  have hlay_t : HasType (.par (ctrlLayer bs) (idN (n - bs.length))) n :=
    hasType_cast hnat hlay_raw
  have hlay_eq : cCtrlLay n bs hlen = of (.par (ctrlLayer bs) (idN (n - bs.length))) hlay_t := by
    unfold cCtrlLay cLayer
    change cast hnat (of (.par (ctrlLayer bs) (idN (n - bs.length))) hlay_raw) = _
    exact cast_of hnat hlay_raw
  rw [hlay_eq]
  exact of_chain_three hlay_t hbody hlay_t (hasType_conjCtrl hlen hbody)

end QCCirc

end Circ

end RealCliffordCH

end
