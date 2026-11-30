module

public import RealCliffordCH.Circuits.AppendixB
public import Mathlib.Tactic

@[expose] public section

/-!
# Appendix D: General `n`-Qubit Wire-Lifting, 3-Qubit Equations, and Multi-Controlled Gate Laws

This module formalizes key string-diagrammatic derivations from **Appendix D** of Clément (2026)
directly inside the equational theory `QCEqv` (Figure 4 + PROP), with **zero `sorry`s** and
**zero external hypotheses**:

1. **General `n`-qubit PROP & wire-lifting combinators (Appendix B.1 / D.5)**:
   - `prop_idN_add`, `qc_par_idN_left_seq`, `qc_par_idN_right_seq`
   - `qc_par_idN_left_invol`, `qc_par_idN_right_invol`, `qc_par_idN_left_inv`, `qc_par_idN_right_inv`
   - `qc_par_disjoint_comm`, `qc_place_seq`, `qc_place_invol`, `qc_swapAdj_invol`
   - `qc_ctrlLayer_invol`, `qc_conjCtrl_invol`, `qc_conjCtrl_inv`, `qc_conjCtrl_comm`
2. **3-qubit derived equations (Appendix D.2, from Figure 4 Eqs `(12)–(18)`)**:
   - Yang–Baxter braid equation `qc_yang_baxter_swap` from `PROPEqv.swap_nat .swap`
   - 3-qubit involutions `qc_swap02_invol`, `qc_CZ_02_invol`, `qc_CH_02_invol`, `qc_CZ_W02_invol`
   - 3-qubit swap conjugations (`qc_swap_id1_conj_CH_02`, `qc_swap_id1_conj_CZ_02`,
     `qc_swap02_conj_CZ_id1`, `qc_swap02_conj_CZ_02`)
   - 3-qubit `CZ`/`CH`/`CZ_W02` commutations (`qc_CZ_id1_comm_CZ_02`, `qc_CZ_02_comm_id1_CZ`,
     `qc_CZ_id1_comm_CH_02`, `qc_CZ_W02_CZ_02`, `qc_CZ_W02_comm_CZ_id1`)
   - Complete 3-qubit `mcZX2` / `mcXZ2` algebra:
     - `qc_mcZX2_mcXZ2_inv`, `qc_mcXZ2_mcZX2_inv`
     - `qc_mcZX2_sq`, `qc_mcXZ2_sq`, `qc_mcZX2_eq_CZ_mcXZ2`, `qc_mcXZ2_eq_CZ_mcZX2`
     - `qc_mcZX2_comm_CZ_id1`, `qc_mcXZ2_comm_CZ_id1`
     - Control-wire symmetry `qc_swap_id1_conj_mcZX2`, `qc_swap_id1_conj_mcXZ2` (from Eq `(14)`)
     - `qc_CZ_W02_comm_mcZX2`, `qc_CZ_W02_comm_mcXZ2` (from Eq `(16)`)
     - **`qc_mcXZ2_conj_id2_Z`**: `mcXZ2 ∘ (id_2 ⊗ Z) ∘ mcZX2 = (CZ ⊗ id_1) ∘ (id_2 ⊗ Z)`
       (derived purely in `QCEqv 3` from Eqs `(6), (12), (15), (16)`)
3. **General `n`-qubit multi-controlled gate laws (Appendix D.5–D.8, ALL `k : ℕ`)**:
   - **`qc_mcZ_anc_comm_last_Z`**: for EVERY `k : ℕ` (including `k = 0, 1, 2, 3`, and `k ≥ 4` via Eq `(19)`),
     `QC ⊢ mcZ_anc k ∘ (id_k ⊗ Z) = (id_k ⊗ Z) ∘ mcZ_anc k`!
   - Base-case involutions & control-merge/swap laws: `qc_mcZ_anc_invol_0/1/2`, `qc_mcH_anc_invol_0/1`,
     `qc_mcZX_mcXZ_inv_0/1/2`, `qc_mcZ_anc_swap_ctrl_2`, `qc_mcZ_anc_merge_ctrl_0/1`.
   - General `∀ k : ℕ` structural reductions:
     - `qc_mcZX_mcXZ_inv_of_mcZ_invol` & `qc_mcXZ_mcZX_inv_of_mcZ_invol` (for all `k : ℕ`),
     - `qc_mcH_anc_invol_of_mcZ_PP` (for all `k : ℕ`),
     - `qc_mcZ_anc_swap_ctrl_lift` (lifting control-wire symmetry inductively across `mcZ_anc (k+2) → mcZ_anc (k+3)`).
-/

namespace RealCliffordCH

namespace Circ

namespace AppendixD

open AppendixB

/-! ### Part 1: General `n`-Qubit PROP & Wire-Lifting Combinators (Appendix B.1 / D.5) -/

/-- `idN k ⊗ idN m = idN (k + m)` in `PROPEqv (k + m)`. -/
lemma prop_idN_add (k m : ℕ) : PROPEqv (k + m) (.par (idN k) (idN m)) (idN (k + m)) := by
  induction m with
  | zero => exact .empty_right (hasType_idN k)
  | succ m ih =>
    have h1 : PROPEqv (k + m + 1) (.par (idN k) (.par (idN m) .id1))
        (.par (.par (idN k) (idN m)) .id1) :=
      .symm (.par_assoc (hasType_idN k) (hasType_idN m) .id1)
    have h2 : PROPEqv ((k + m) + 1) (.par (.par (idN k) (idN m)) .id1)
        (.par (idN (k + m)) .id1) :=
      .par_cong ih (.refl .id1)
    exact .trans h1 h2

/-- `(idN k ⊗ c2) ∘ (idN k ⊗ c1) = idN k ⊗ (c2 ∘ c1)` in `QCEqv (k + m)`. -/
lemma qc_par_idN_left_seq {k m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 m) (h2 : HasType c2 m) :
    QCEqv (k + m) (.seq (.par (idN k) c2) (.par (idN k) c1)) (.par (idN k) (.seq c2 c1)) :=
  .trans (.prop (.symm (.interchange (hasType_idN k) (hasType_idN k) h1 h2)))
    (.par_cong (.prop (.id_left (hasType_idN k))) (.refl (.seq h2 h1)))

/-- `(c2 ⊗ idN m) ∘ (c1 ⊗ idN m) = (c2 ∘ c1) ⊗ idN m` in `QCEqv (k + m)`. -/
lemma qc_par_idN_right_seq {k m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 k) (h2 : HasType c2 k) :
    QCEqv (k + m) (.seq (.par c2 (idN m)) (.par c1 (idN m))) (.par (.seq c2 c1) (idN m)) :=
  .trans (.prop (.symm (.interchange h1 h2 (hasType_idN m) (hasType_idN m))))
    (.par_cong (.refl (.seq h2 h1)) (.prop (.id_left (hasType_idN m))))

/-- Lift `a ∘ b = idN m` to `idN k ⊗ _`. -/
lemma qc_par_idN_left_inv {k m : ℕ} {a b : Circ} (hab : QCEqv m (.seq a b) (idN m)) :
    QCEqv (k + m) (.seq (.par (idN k) a) (.par (idN k) b)) (idN (k + m)) := by
  have ha := hasType_seq_right hab.hasType_both.1
  have hb := hasType_seq_left hab.hasType_both.1
  exact .trans (qc_par_idN_left_seq hb ha)
    (.trans (.par_cong (.refl (hasType_idN k)) hab) (.prop (prop_idN_add k m)))

/-- Lift `a ∘ b = idN k` to `_ ⊗ idN m`. -/
lemma qc_par_idN_right_inv {k m : ℕ} {a b : Circ} (hab : QCEqv k (.seq a b) (idN k)) :
    QCEqv (k + m) (.seq (.par a (idN m)) (.par b (idN m))) (idN (k + m)) := by
  have ha := hasType_seq_right hab.hasType_both.1
  have hb := hasType_seq_left hab.hasType_both.1
  exact .trans (qc_par_idN_right_seq hb ha)
    (.trans (.par_cong hab (.refl (hasType_idN m))) (.prop (prop_idN_add k m)))

/-- Lift an involution `c² = idN m` to `idN k ⊗ c`. -/
lemma qc_par_idN_left_invol {k m : ℕ} {c : Circ} (hc : QCEqv m (.seq c c) (idN m)) :
    QCEqv (k + m) (.seq (.par (idN k) c) (.par (idN k) c)) (idN (k + m)) :=
  qc_par_idN_left_inv hc

/-- Lift an involution `c² = idN k` to `c ⊗ idN m`. -/
lemma qc_par_idN_right_invol {k m : ℕ} {c : Circ} (hc : QCEqv k (.seq c c) (idN k)) :
    QCEqv (k + m) (.seq (.par c (idN m)) (.par c (idN m))) (idN (k + m)) :=
  qc_par_idN_right_inv hc

/-- Lift `a ∘ b = b ∘ a` to `idN k ⊗ _`. -/
lemma qc_par_idN_left_comm {k m : ℕ} {a b : Circ} (h : QCEqv m (.seq a b) (.seq b a)) :
    QCEqv (k + m) (.seq (.par (idN k) a) (.par (idN k) b))
      (.seq (.par (idN k) b) (.par (idN k) a)) := by
  have ha := hasType_seq_right h.hasType_both.1
  have hb := hasType_seq_left h.hasType_both.1
  exact .trans (qc_par_idN_left_seq hb ha)
    (.trans (.par_cong (.refl (hasType_idN k)) h) (qc_par_idN_left_seq ha hb).symm)

/-- Lift `a ∘ b = b ∘ a` to `_ ⊗ idN m`. -/
lemma qc_par_idN_right_comm {k m : ℕ} {a b : Circ} (h : QCEqv k (.seq a b) (.seq b a)) :
    QCEqv (k + m) (.seq (.par a (idN m)) (.par b (idN m)))
      (.seq (.par b (idN m)) (.par a (idN m))) := by
  have ha := hasType_seq_right h.hasType_both.1
  have hb := hasType_seq_left h.hasType_both.1
  exact .trans (qc_par_idN_right_seq hb ha)
    (.trans (.par_cong h (.refl (hasType_idN m))) (qc_par_idN_right_seq ha hb).symm)

/-- Lift conjugation `conj (idN k ⊗ x) (idN k ⊗ a) = idN k ⊗ conj x a`. -/
lemma qc_par_idN_left_conj {k m : ℕ} {x a : Circ} (hx : HasType x m) (ha : HasType a m) :
    QCEqv (k + m) (conj (.par (idN k) x) (.par (idN k) a)) (.par (idN k) (conj x a)) :=
  .trans (seq_right (.par (hasType_idN k) hx) (qc_par_idN_left_seq hx ha))
    (qc_par_idN_left_seq (.seq ha hx) hx)

/-- Lift conjugation `conj (x ⊗ idN m) (a ⊗ idN m) = (conj x a) ⊗ idN m`. -/
lemma qc_par_idN_right_conj {k m : ℕ} {x a : Circ} (hx : HasType x k) (ha : HasType a k) :
    QCEqv (k + m) (conj (.par x (idN m)) (.par a (idN m))) (.par (conj x a) (idN m)) :=
  .trans (seq_right (.par hx (hasType_idN m)) (qc_par_idN_right_seq hx ha))
    (qc_par_idN_right_seq (.seq ha hx) hx)

/-- `(.par a (idN n2)) ∘ (.par (idN n1) b) = .par a b` (general PROP bifunctoriality). -/
lemma qc_par_left_right_eq_par {n1 n2 : ℕ} {a b : Circ} (ha : HasType a n1) (hb : HasType b n2) :
    QCEqv (n1 + n2) (.seq (.par a (idN n2)) (.par (idN n1) b)) (.par a b) :=
  .trans (.prop (.symm (.interchange (hasType_idN n1) ha hb (hasType_idN n2))))
    (.par_cong (.prop (.id_right ha)) (.prop (.id_left hb)))

/-- `(.par (idN n1) b) ∘ (.par a (idN n2)) = .par a b` (general PROP bifunctoriality). -/
lemma qc_par_right_left_eq_par {n1 n2 : ℕ} {a b : Circ} (ha : HasType a n1) (hb : HasType b n2) :
    QCEqv (n1 + n2) (.seq (.par (idN n1) b) (.par a (idN n2))) (.par a b) :=
  .trans (.prop (.symm (.interchange ha (hasType_idN n1) (hasType_idN n2) hb)))
    (.par_cong (.prop (.id_left ha)) (.prop (.id_right hb)))

/-- Disjoint parallel blocks ALWAYS commute:
`(a ⊗ idN n2) ∘ (idN n1 ⊗ b) = (idN n1 ⊗ b) ∘ (a ⊗ idN n2)`. -/
lemma qc_par_disjoint_comm {n1 n2 : ℕ} {a b : Circ} (ha : HasType a n1) (hb : HasType b n2) :
    QCEqv (n1 + n2) (.seq (.par a (idN n2)) (.par (idN n1) b))
      (.seq (.par (idN n1) b) (.par a (idN n2))) :=
  .trans (qc_par_left_right_eq_par ha hb) (qc_par_right_left_eq_par ha hb).symm

/-- `QCEqv` cast along an arity equality `n1 = n2`. -/
lemma qc_cast {n1 n2 : ℕ} (h : n1 = n2) {c1 c2 : Circ} (heqv : QCEqv n1 c1 c2) :
    QCEqv n2 c1 c2 := h ▸ heqv

lemma qc_cast_idN {n1 n2 : ℕ} (h : n1 = n2) {c1 : Circ} (heqv : QCEqv n1 c1 (idN n1)) :
    QCEqv n2 c1 (idN n2) := h ▸ heqv

/-- Pure-associativity nested conjugation: `conj (conj x y) a = conj x (conj y (conj x a))`. -/
lemma conj_by_conj {n : ℕ} {x y a : Circ} (hx : HasType x n) (hy : HasType y n) (ha : HasType a n) :
    QCEqv n (conj (conj x y) a) (conj x (conj y (conj x a))) := by
  have hxy : HasType (conj x y) n := hasType_conj hx hy
  have h1 := seq_assoc (.seq ha hxy) (.seq hy hx) hx
  have h2 := seq_assoc (.seq ha hxy) hx hy
  have h3 : QCEqv n (.seq a (conj x y)) (.seq (.seq (.seq a x) y) x) :=
    .trans (seq_assoc (.seq hy hx) hx ha).symm (seq_assoc hx hy (.seq ha hx)).symm
  have h4 : QCEqv n (.seq x (.seq (.seq (.seq a x) y) x)) (.seq (.seq (conj x a) y) x) :=
    .trans (seq_assoc hx (.seq (.seq ha hx) hy) hx).symm
      (seq_left hx (seq_assoc hy (.seq ha hx) hx).symm)
  have h5 : QCEqv n (.seq y (.seq (.seq (conj x a) y) x)) (.seq (conj y (conj x a)) x) :=
    (seq_assoc hx (.seq (hasType_conj hx ha) hy) hy).symm
  exact .trans h1 (seq_right hx (.trans h2 (.trans (seq_right hy (.trans (seq_right hx h3) h4)) h5)))

/-- `place n k m c2 ∘ place n k m c1 = place n k m (c2 ∘ c1)`. -/
lemma qc_place_seq {n k m : ℕ} {c1 c2 : Circ} (hkm : k + m ≤ n)
    (h1 : HasType c1 m) (h2 : HasType c2 m) :
    QCEqv n (.seq (place n k m c2) (place n k m c1)) (place n k m (.seq c2 c1)) := by
  have hnat : k + m + (n - k - m) = n := by omega
  apply qc_cast hnat
  unfold place
  exact .trans (qc_par_idN_right_seq (.par (hasType_idN k) h1) (.par (hasType_idN k) h2))
    (.par_cong (qc_par_idN_left_seq h1 h2) (.refl (hasType_idN (n - k - m))))

/-- `place n k m a ∘ place n k m b = idN n` whenever `a ∘ b = idN m`. -/
lemma qc_place_inv {n k m : ℕ} {a b : Circ} (hkm : k + m ≤ n)
    (hab : QCEqv m (.seq a b) (idN m)) :
    QCEqv n (.seq (place n k m a) (place n k m b)) (idN n) := by
  have hnat : k + m + (n - k - m) = n := by omega
  have ha := hasType_seq_right hab.hasType_both.1
  have hb := hasType_seq_left hab.hasType_both.1
  have h0 : QCEqv (k + m + (n - k - m))
      (.seq (place n k m a) (place n k m b)) (idN (k + m + (n - k - m))) := by
    unfold place
    exact .trans (qc_par_idN_right_seq (.par (hasType_idN k) hb) (.par (hasType_idN k) ha))
      (.trans (.par_cong (qc_par_idN_left_inv hab) (.refl (hasType_idN (n - k - m))))
        (.prop (prop_idN_add (k + m) (n - k - m))))
  exact qc_cast_idN hnat h0

/-- Every placed involution is an involution. -/
lemma qc_place_invol {n k m : ℕ} {c : Circ} (hkm : k + m ≤ n)
    (hc : QCEqv m (.seq c c) (idN m)) :
    QCEqv n (.seq (place n k m c) (place n k m c)) (idN n) :=
  qc_place_inv hkm hc

/-- Every adjacent swap `swapAdj n i` is an involution! -/
lemma qc_swapAdj_invol {n i : ℕ} (hi : i + 2 ≤ n) :
    QCEqv n (.seq (swapAdj n i) (swapAdj n i)) (idN n) :=
  qc_place_invol hi qc_swap_invol

/-- Every control-negation layer `ctrlLayer bs` is an involution in `QCEqv bs.length`! -/
theorem qc_ctrlLayer_invol (bs : List Bool) :
    QCEqv bs.length (.seq (ctrlLayer bs) (ctrlLayer bs)) (idN bs.length) := by
  induction bs with
  | nil => exact .prop (.id_left .empty)
  | cons b bs ih =>
    have hb1 : HasType (if b then .id1 else X) 1 := by
      cases b <;> [exact hasType_X; exact .id1]
    have hb_invol : QCEqv 1 (.seq (if b then .id1 else X) (if b then .id1 else X)) (idN 1) := by
      cases b
      · exact QCEqv.trans qc1_X_invol (.prop (.symm (.empty_left .id1)))
      · exact .prop (.trans (.seq_cong (.refl .id1) (.symm (.empty_left .id1)))
          (.trans (.id_left .id1) (.symm (.empty_left .id1))))
    have hstep : QCEqv (1 + bs.length)
        (.seq (.par (if b then .id1 else X) (ctrlLayer bs))
              (.par (if b then .id1 else X) (ctrlLayer bs)))
        (idN (1 + bs.length)) :=
      .trans (.prop (.symm (.interchange hb1 hb1 (hasType_ctrlLayer bs) (hasType_ctrlLayer bs))))
        (.trans (.par_cong hb_invol ih) (.prop (prop_idN_add 1 bs.length)))
    have hnat : 1 + bs.length = (b :: bs).length := by simp [Nat.add_comm]
    unfold ctrlLayer
    exact qc_cast_idN hnat hstep

/-- `conjCtrl n bs` preserves inverses (`a ∘ b = idN n → conjCtrl a ∘ conjCtrl b = idN n`). -/
theorem qc_conjCtrl_inv {n : ℕ} (bs : List Bool) (hlen : bs.length ≤ n)
    {a b : Circ} (hab : QCEqv n (.seq a b) (idN n)) :
    QCEqv n (.seq (conjCtrl n bs a) (conjCtrl n bs b)) (idN n) := by
  have hnat : bs.length + (n - bs.length) = n := by omega
  have hlay : QCEqv n
      (.seq (.par (ctrlLayer bs) (idN (n - bs.length)))
            (.par (ctrlLayer bs) (idN (n - bs.length)))) (idN n) :=
    qc_cast_idN hnat (qc_par_idN_right_invol (m := n - bs.length) (qc_ctrlLayer_invol bs))
  have ha := hasType_seq_right hab.hasType_both.1
  have hb := hasType_seq_left hab.hasType_both.1
  unfold conjCtrl chain
  exact .trans (conj_seq ha hb hlay)
    (.trans (conj_eq (hasType_seq_left hlay.hasType_both.1) hab)
      (.trans (seq_right (hasType_seq_left hlay.hasType_both.1)
        (id_left (hasType_seq_left hlay.hasType_both.1))) hlay))

/-- `conjCtrl n bs` preserves involutions. -/
theorem qc_conjCtrl_invol {n : ℕ} (bs : List Bool) (hlen : bs.length ≤ n)
    {a : Circ} (ha : QCEqv n (.seq a a) (idN n)) :
    QCEqv n (.seq (conjCtrl n bs a) (conjCtrl n bs a)) (idN n) :=
  qc_conjCtrl_inv bs hlen ha

/-- `conjCtrl n bs` preserves commutation. -/
theorem qc_conjCtrl_comm {n : ℕ} (bs : List Bool) (hlen : bs.length ≤ n)
    {a b : Circ} (hab : QCEqv n (.seq a b) (.seq b a)) :
    QCEqv n (.seq (conjCtrl n bs a) (conjCtrl n bs b))
      (.seq (conjCtrl n bs b) (conjCtrl n bs a)) := by
  have hnat : bs.length + (n - bs.length) = n := by omega
  have hlay : QCEqv n
      (.seq (.par (ctrlLayer bs) (idN (n - bs.length)))
            (.par (ctrlLayer bs) (idN (n - bs.length)))) (idN n) :=
    qc_cast_idN hnat (qc_par_idN_right_invol (m := n - bs.length) (qc_ctrlLayer_invol bs))
  unfold conjCtrl chain
  exact conj_comm hlay hab

/-! ### Part 2: 3-Qubit String-Diagram Equations (Appendix D.2, from Figure 4 Eqs `(12)–(18)`) -/

/-- `id1 ⊗ c` helper for 3 qubits (`1 + 2 = 3`). -/
lemma qc_id1_par_seq {c1 c2 : Circ} (h1 : HasType c1 2) (h2 : HasType c2 2) :
    QCEqv 3 (.seq (.par .id1 c2) (.par .id1 c1)) (.par .id1 (.seq c2 c1)) := by
  have h := qc_par_idN_left_seq (k := 1) h1 h2
  have he : QCEqv 1 (idN 1) .id1 := .prop (.empty_left .id1)
  have hL : QCEqv 3 (.seq (.par .id1 c2) (.par .id1 c1))
      (.seq (.par (idN 1) c2) (.par (idN 1) c1)) :=
    .seq_cong (.par_cong he.symm (.refl h1)) (.par_cong he.symm (.refl h2))
  exact .trans hL (.trans h (.par_cong he (.refl (.seq h2 h1))))

/-- `c ⊗ id1` helper for 3 qubits (`2 + 1 = 3`). -/
lemma qc_par_id1_seq {c1 c2 : Circ} (h1 : HasType c1 2) (h2 : HasType c2 2) :
    QCEqv 3 (.seq (.par c2 .id1) (.par c1 .id1)) (.par (.seq c2 c1) .id1) := by
  have h := qc_par_idN_right_seq (m := 1) h1 h2
  have he : QCEqv 1 (idN 1) .id1 := .prop (.empty_left .id1)
  have hL : QCEqv 3 (.seq (.par c2 .id1) (.par c1 .id1))
      (.seq (.par c2 (idN 1)) (.par c1 (idN 1))) :=
    .seq_cong (.par_cong (.refl h1) he.symm) (.par_cong (.refl h2) he.symm)
  exact .trans hL (.trans h (.par_cong (.refl (.seq h2 h1)) he))

/-- Lift a 2-qubit involution to `id1 ⊗ c` on 3 qubits. -/
lemma qc_id1_par_invol {c : Circ} (hc : QCEqv 2 (.seq c c) (idN 2)) :
    QCEqv 3 (.seq (.par .id1 c) (.par .id1 c)) (idN 3) := by
  have h1 := hasType_seq_left hc.hasType_both.1
  have hid3 : QCEqv 3 (.par .id1 (idN 2)) (idN 3) :=
    .trans (.par_cong (.prop (.symm (.empty_left .id1))) (.refl (hasType_idN 2)))
      (.prop (prop_idN_add 1 2))
  exact .trans (qc_id1_par_seq h1 h1) (.trans (.par_cong (.refl .id1) hc) hid3)

/-- Lift a 2-qubit involution to `c ⊗ id1` on 3 qubits. -/
lemma qc_par_id1_invol {c : Circ} (hc : QCEqv 2 (.seq c c) (idN 2)) :
    QCEqv 3 (.seq (.par c .id1) (.par c .id1)) (idN 3) := by
  have h1 := hasType_seq_left hc.hasType_both.1
  exact .trans (qc_par_id1_seq h1 h1) (.par_cong hc (.refl .id1))

lemma qc_swap_id1_invol : QCEqv 3 (.seq (.par .swap .id1) (.par .swap .id1)) (idN 3) :=
  qc_par_id1_invol qc_swap_invol

lemma qc_id1_swap_invol : QCEqv 3 (.seq (.par .id1 .swap) (.par .id1 .swap)) (idN 3) :=
  qc_id1_par_invol qc_swap_invol

lemma qc_CZ_id1_invol : QCEqv 3 (.seq (.par .CZ .id1) (.par .CZ .id1)) (idN 3) :=
  qc_par_id1_invol qc_CZ_invol

lemma qc_id1_CZ_invol : QCEqv 3 (.seq (.par .id1 .CZ) (.par .id1 .CZ)) (idN 3) :=
  qc_id1_par_invol qc_CZ_invol

lemma qc_CH_id1_invol : QCEqv 3 (.seq (.par .CH .id1) (.par .CH .id1)) (idN 3) :=
  qc_par_id1_invol qc_CH_invol

lemma qc_id1_CH_invol : QCEqv 3 (.seq (.par .id1 .CH) (.par .id1 .CH)) (idN 3) :=
  qc_id1_par_invol qc_CH_invol

/-- `swap02`, `CZ_02`, `CH_02`, and `CZ_W02` are all involutions in `QCEqv 3`! -/
theorem qc_swap02_invol : QCEqv 3 (.seq swap02 swap02) (idN 3) := by
  unfold swap02 chain; exact conj_invol qc_swap_id1_invol qc_id1_swap_invol

theorem qc_CZ_02_invol : QCEqv 3 (.seq CZ_02 CZ_02) (idN 3) := by
  unfold CZ_02 chain; exact conj_invol qc_id1_swap_invol qc_CZ_id1_invol

theorem qc_CH_02_invol : QCEqv 3 (.seq CH_02 CH_02) (idN 3) := by
  unfold CH_02 chain; exact conj_invol qc_id1_swap_invol qc_CH_id1_invol

theorem qc_CZ_W02_invol : QCEqv 3 (.seq CZ_W02 CZ_W02) (idN 3) := by
  unfold CZ_W02 chain
  exact conj_invol qc_id1_swap_invol (qc_par_id1_invol qc_CZ_top_white_invol)

/-- `sigma 2 = (swap ⊗ id1) ∘ (id1 ⊗ swap)` in `PROPEqv 3`. -/
lemma prop_sigma_two : PROPEqv 3 (sigma 2) (.seq (.par .swap .id1) (.par .id1 .swap)) := by
  unfold sigma
  exact .seq_cong (.par_cong (.refl .id1) prop_sigma_one)
    (.par_cong (.refl .swap) (.empty_left .id1))

/-- General 3-qubit wire-shift naturality from `PROPEqv.swap_nat (k := 2)`:
`((swap ⊗ id1) ∘ (id1 ⊗ swap)) ∘ (g ⊗ id1) = (id1 ⊗ g) ∘ ((swap ⊗ id1) ∘ (id1 ⊗ swap))`. -/
lemma qc_sigma2_nat {g : Circ} (hg : HasType g 2) :
    QCEqv 3
      (.seq (.seq (.par .swap .id1) (.par .id1 .swap)) (.par g .id1))
      (.seq (.par .id1 g) (.seq (.par .swap .id1) (.par .id1 .swap))) :=
  .trans (seq_left (.par hg .id1) (.prop prop_sigma_two.symm))
    (.trans (.prop (.swap_nat hg)) (seq_right (.par .id1 hg) (.prop prop_sigma_two)))

/-- **3-qubit Yang–Baxter braid equation** (derived in 3 lines from `PROPEqv.swap_nat .swap`):
`swap02 = (swap ⊗ id1) ∘ (id1 ⊗ swap) ∘ (swap ⊗ id1) = (id1 ⊗ swap) ∘ (swap ⊗ id1) ∘ (id1 ⊗ swap)`! -/
theorem qc_yang_baxter_swap :
    QCEqv 3 swap02 (conj (.par .id1 .swap) (.par .swap .id1)) := by
  unfold swap02 chain conj
  dsimp only [List.foldl]
  have h1 : HasType (.par .swap .id1) 3 := .par .swap .id1
  have h2 : HasType (.par .id1 .swap) 3 := .par .id1 .swap
  exact .trans (AppendixB.seq_assoc h1 h2 h1).symm (qc_sigma2_nat .swap)

/-- Conjugating `(id1 ⊗ swap) ∘ (g ⊗ id1) ∘ (id1 ⊗ swap)` by `(swap ⊗ id1)` gives `id1 ⊗ g`! -/
lemma qc_swap_id1_conj_g02 {g : Circ} (hg : HasType g 2) :
    QCEqv 3 (conj (.par .swap .id1) (conj (.par .id1 .swap) (.par g .id1))) (.par .id1 g) := by
  have hsw1 : HasType (.par .swap .id1) 3 := .par .swap .id1
  have hsw2 : HasType (.par .id1 .swap) 3 := .par .id1 .swap
  have hg1 : HasType (.par g .id1) 3 := .par hg .id1
  -- Unfold outer conj into sigma2 ∘ (g ⊗ id1) ∘ sigma2⁻¹!
  have h1 : QCEqv 3
      (conj (.par .swap .id1) (conj (.par .id1 .swap) (.par g .id1)))
      (.seq (.seq (.seq (.par .swap .id1) (.par .id1 .swap)) (.par g .id1))
        (.seq (.par .id1 .swap) (.par .swap .id1))) := by
    have a1 := AppendixB.seq_assoc hsw1 (.seq hg1 hsw2) hsw2
    have a2 := AppendixB.seq_assoc hsw1 hsw2 hg1
    have a3 := (AppendixB.seq_assoc (.seq hg1 (.seq hsw2 hsw1)) hsw2 hsw1).symm
    have a4 := (AppendixB.seq_assoc (.seq hsw2 hsw1) hg1 (.seq hsw1 hsw2)).symm
    exact .trans (seq_right hsw1 (.trans a1 (seq_right hsw2 a2))) (.trans a3 a4)
  have hinv : QCEqv 3
      (.seq (.seq (.par .swap .id1) (.par .id1 .swap))
            (.seq (.par .id1 .swap) (.par .swap .id1))) (idN 3) :=
    .trans (AppendixB.seq_assoc (.seq hsw2 hsw1) hsw2 hsw1)
      (.trans (seq_right hsw1 (.trans (AppendixB.seq_assoc hsw1 hsw2 hsw2).symm
        (.trans (seq_left hsw1 qc_id1_swap_invol) (id_left hsw1)))) qc_swap_id1_invol)
  exact .trans h1 (.trans (seq_left (.seq hsw2 hsw1) (qc_sigma2_nat hg))
    (.trans (AppendixB.seq_assoc (.seq hsw2 hsw1) (.seq hsw1 hsw2) (.par .id1 hg))
      (.trans (seq_right (.par .id1 hg) hinv) (id_right (.par .id1 hg)))))

/-- `(swap ⊗ id1) ∘ CH_02 ∘ (swap ⊗ id1) = id1 ⊗ CH`! -/
theorem qc_swap_id1_conj_CH_02 : QCEqv 3 (conj (.par .swap .id1) CH_02) (.par .id1 .CH) := by
  unfold CH_02 chain; exact qc_swap_id1_conj_g02 .CH

/-- `(swap ⊗ id1) ∘ (id1 ⊗ CH) ∘ (swap ⊗ id1) = CH_02`! -/
theorem qc_swap_id1_conj_id1_CH : QCEqv 3 (conj (.par .swap .id1) (.par .id1 .CH)) CH_02 :=
  conj_symm_invol qc_swap_id1_invol qc_swap_id1_conj_CH_02

/-- `(swap ⊗ id1) ∘ CZ_02 ∘ (swap ⊗ id1) = id1 ⊗ CZ`! -/
theorem qc_swap_id1_conj_CZ_02 : QCEqv 3 (conj (.par .swap .id1) CZ_02) (.par .id1 .CZ) := by
  unfold CZ_02 chain; exact qc_swap_id1_conj_g02 .CZ

/-- `(swap ⊗ id1) ∘ (id1 ⊗ CZ) ∘ (swap ⊗ id1) = CZ_02`! -/
theorem qc_swap_id1_conj_id1_CZ : QCEqv 3 (conj (.par .swap .id1) (.par .id1 .CZ)) CZ_02 :=
  conj_symm_invol qc_swap_id1_invol qc_swap_id1_conj_CZ_02

/-- `swap02 ∘ (CZ ⊗ id1) ∘ swap02 = id1 ⊗ CZ`! -/
theorem qc_swap02_conj_CZ_id1 : QCEqv 3 (conj swap02 (.par .CZ .id1)) (.par .id1 .CZ) := by
  have h1 : QCEqv 3 (conj swap02 (.par .CZ .id1))
      (conj (.par .swap .id1) (conj (.par .id1 .swap) (conj (.par .swap .id1) (.par .CZ .id1)))) := by
    unfold swap02 chain; exact conj_by_conj (.par .swap .id1) (.par .id1 .swap) (.par .CZ .id1)
  have hcz_sym : QCEqv 3 (conj (.par .swap .id1) (.par .CZ .id1)) (.par .CZ .id1) :=
    .trans (seq_right (.par .swap .id1) (qc_par_id1_seq .swap .CZ))
      (.trans (qc_par_id1_seq (.seq .CZ .swap) .swap)
        (.par_cong qc_swap_CZ_swap (.refl .id1)))
  exact .trans h1 (.trans (conj_eq (.par .swap .id1) (conj_eq (.par .id1 .swap) hcz_sym))
    (qc_swap_id1_conj_g02 .CZ))

/-- `swap02 ∘ (id1 ⊗ CZ) ∘ swap02 = CZ ⊗ id1`! -/
theorem qc_swap02_conj_id1_CZ : QCEqv 3 (conj swap02 (.par .id1 .CZ)) (.par .CZ .id1) :=
  conj_symm_invol qc_swap02_invol qc_swap02_conj_CZ_id1

/-- `swap02 ∘ (idN 2 ⊗ Z) ∘ swap02 = Z ⊗ idN 2` (since `swap02` exchanges wire 0 and wire 2)! -/
theorem qc_swap02_conj_id2_Z :
    QCEqv 3 (conj swap02 (.par (idN 2) .Z)) (.par .Z (idN 2)) := by
  have hidZ : QCEqv 3 (.par (idN 2) .Z) (.par .id1 (.par .id1 .Z)) :=
    .trans (.par_cong (.prop (.par_cong (.empty_left .id1) (.refl .id1))) (.refl .Z))
      (.prop (.par_assoc .id1 .id1 .Z))
  have hZid : QCEqv 3 (.par .Z (idN 2)) (.par (.par .Z .id1) .id1) :=
    .trans (.par_cong (.refl .Z) (.prop (.par_cong (.empty_left .id1) (.refl .id1))))
      (.prop (.symm (.par_assoc .Z .id1 .id1)))
  have hA' : QCEqv 3 (conj (.par .swap .id1) (.par (idN 2) .Z)) (.par (idN 2) .Z) := by
    have hsw : QCEqv 3 (.par .swap .id1) (.par .swap (idN 1)) :=
      .par_cong (.refl .swap) (.prop (.symm (.empty_left .id1)))
    have hcomm : QCEqv 3 (.seq (.par (idN 2) .Z) (.par .swap .id1))
        (.seq (.par .swap .id1) (.par (idN 2) .Z)) :=
      .trans (seq_right (.par (hasType_idN 2) .Z) hsw)
        (.trans (qc_par_disjoint_comm .swap .Z).symm
          (seq_left (.par (hasType_idN 2) .Z) hsw.symm))
    exact conj_of_comm_invol qc_swap_id1_invol hcomm
  have hB : QCEqv 3 (conj (.par .id1 .swap) (.par (idN 2) .Z)) (.par (.par .id1 .Z) .id1) :=
    .trans (conj_eq (.par .id1 .swap) hidZ)
      (.trans (seq_right (.par .id1 .swap) (qc_id1_par_seq .swap (.par .id1 .Z)))
        (.trans (qc_id1_par_seq (.seq (.par .id1 .Z) .swap) .swap)
          (.trans (.par_cong (.refl .id1) (swap_conj_bot .Z))
            (.prop (.symm (.par_assoc .id1 .Z .id1))))))
  have hC : QCEqv 3 (conj (.par .swap .id1) (.par (.par .id1 .Z) .id1)) (.par .Z (idN 2)) :=
    .trans (seq_right (.par .swap .id1) (qc_par_id1_seq .swap (.par .id1 .Z)))
      (.trans (qc_par_id1_seq (.seq (.par .id1 .Z) .swap) .swap)
        (.trans (.par_cong (swap_conj_bot .Z) (.refl .id1)) hZid.symm))
  have hsplit : QCEqv 3 (conj swap02 (.par (idN 2) .Z))
      (conj (.par .swap .id1) (conj (.par .id1 .swap) (conj (.par .swap .id1) (.par (idN 2) .Z)))) := by
    unfold swap02 chain; exact conj_by_conj (.par .swap .id1) (.par .id1 .swap) (.par (hasType_idN 2) .Z)
  exact .trans hsplit (.trans (conj_eq (.par .swap .id1) (conj_eq (.par .id1 .swap) hA'))
    (.trans (conj_eq (.par .swap .id1) hB) hC))

/-- Figure 4 Eq `(12)`: `(id1 ⊗ CZ) ∘ (CZ ⊗ id1) = (CZ ⊗ id1) ∘ (id1 ⊗ CZ)`. -/
lemma qc_CZ_id1_comm_id1_CZ :
    QCEqv 3 (.seq (.par .id1 .CZ) (.par .CZ .id1)) (.seq (.par .CZ .id1) (.par .id1 .CZ)) := by
  simpa [chain] using QCEqv.eq12

/-- Figure 4 Eq `(13)`: `(id1 ⊗ CH) ∘ (CZ ⊗ id1) = (CZ ⊗ id1) ∘ (id1 ⊗ CH)`. -/
lemma qc_CZ_id1_comm_id1_CH :
    QCEqv 3 (.seq (.par .id1 .CH) (.par .CZ .id1)) (.seq (.par .CZ .id1) (.par .id1 .CH)) := by
  simpa [chain] using QCEqv.eq13

/-- `(CZ ⊗ id1)` commutes with `CZ_02` (conjugate Eq `(12)` by `swap ⊗ id1`, or `id1 ⊗ swap`!). -/
theorem qc_CZ_id1_comm_CZ_02 :
    QCEqv 3 (.seq (.par .CZ .id1) CZ_02) (.seq CZ_02 (.par .CZ .id1)) := by
  -- Conjugate eq12: (I⊗CZ) ∘ (CZ⊗I) = (CZ⊗I) ∘ (I⊗CZ) by (swap ⊗ I):
  -- I⊗CZ ↦ CZ_02, CZ⊗I ↦ CZ⊗I!
  have hcz : QCEqv 3 (conj (.par .swap .id1) (.par .CZ .id1)) (.par .CZ .id1) :=
    .trans (seq_right (.par .swap .id1) (qc_par_id1_seq .swap .CZ))
      (.trans (qc_par_id1_seq (.seq .CZ .swap) .swap) (.par_cong qc_swap_CZ_swap (.refl .id1)))
  have h1 := conj_comm qc_swap_id1_invol qc_CZ_id1_comm_id1_CZ
  exact .trans (.seq_cong qc_swap_id1_conj_id1_CZ.symm hcz.symm)
    (.trans h1.symm (.seq_cong hcz qc_swap_id1_conj_id1_CZ))

/-- `CZ_02` commutes with `(id1 ⊗ CZ)`. -/
theorem qc_CZ_02_comm_id1_CZ :
    QCEqv 3 (.seq CZ_02 (.par .id1 .CZ)) (.seq (.par .id1 .CZ) CZ_02) := by
  have hcz : QCEqv 3 (conj (.par .id1 .swap) (.par .id1 .CZ)) (.par .id1 .CZ) :=
    .trans (seq_right (.par .id1 .swap) (qc_id1_par_seq .swap .CZ))
      (.trans (qc_id1_par_seq (.seq .CZ .swap) .swap) (.par_cong (.refl .id1) qc_swap_CZ_swap))
  have h1 := conj_comm qc_id1_swap_invol qc_CZ_id1_comm_id1_CZ
  exact .trans (.seq_cong hcz.symm (.refl hasType_CZ_02))
    (.trans h1.symm (.seq_cong (.refl hasType_CZ_02) hcz))

/-- `(CZ ⊗ id1)` commutes with `CH_02` (conjugate Eq `(13)` by `swap ⊗ id1`). -/
theorem qc_CZ_id1_comm_CH_02 :
    QCEqv 3 (.seq (.par .CZ .id1) CH_02) (.seq CH_02 (.par .CZ .id1)) := by
  have hcz : QCEqv 3 (conj (.par .swap .id1) (.par .CZ .id1)) (.par .CZ .id1) :=
    .trans (seq_right (.par .swap .id1) (qc_par_id1_seq .swap .CZ))
      (.trans (qc_par_id1_seq (.seq .CZ .swap) .swap) (.par_cong qc_swap_CZ_swap (.refl .id1)))
  have h1 := conj_comm qc_swap_id1_invol qc_CZ_id1_comm_id1_CH
  exact .trans (.seq_cong qc_swap_id1_conj_id1_CH.symm hcz.symm)
    (.trans h1.symm (.seq_cong hcz qc_swap_id1_conj_id1_CH))

/-- `CZ_W02 ∘ CZ_02 = idN 2 ⊗ Z` (Figure 4 Eq `(6)` conjugated by `id1 ⊗ swap`!). -/
theorem qc_CZ_W02_CZ_02 : QCEqv 3 (.seq CZ_W02 CZ_02) (.par (idN 2) .Z) := by
  have h1 : QCEqv 3 (.seq (.par CZ_top_white .id1) (.par .CZ .id1)) (.par (.par .id1 .Z) .id1) :=
    .trans (qc_par_id1_seq .CZ hasType_CZ_top_white) (.par_cong qc_CZ_top_white_CZ (.refl .id1))
  have h2 := conj_eq (.par .id1 .swap) h1
  have hL : QCEqv 3 (.seq CZ_W02 CZ_02)
      (conj (.par .id1 .swap) (.seq (.par CZ_top_white .id1) (.par .CZ .id1))) := by
    unfold CZ_W02 CZ_02 chain
    exact conj_seq (.par hasType_CZ_top_white .id1) (.par .CZ .id1) qc_id1_swap_invol
  have hR : QCEqv 3 (conj (.par .id1 .swap) (.par (.par .id1 .Z) .id1)) (.par (idN 2) .Z) := by
    have ha : QCEqv 3 (.par (.par .id1 .Z) .id1) (.par .id1 (.par .Z .id1)) :=
      .prop (.par_assoc .id1 .Z .id1)
    have hb : QCEqv 3 (.par .id1 (.par .id1 .Z)) (.par (idN 2) .Z) :=
      .trans (.prop (.symm (.par_assoc .id1 .id1 .Z)))
        (.par_cong (.prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))) (.refl .Z))
    exact .trans (conj_eq (.par .id1 .swap) ha)
      (.trans (seq_right (.par .id1 .swap) (qc_id1_par_seq .swap (.par .Z .id1)))
        (.trans (qc_id1_par_seq (.seq (.par .Z .id1) .swap) .swap)
          (.trans (.par_cong (.refl .id1) (swap_conj_top .Z)) hb)))
  exact .trans hL (.trans h2 hR)

/-- `CZ_W02` commutes with `CZ_02`! -/
theorem qc_CZ_W02_comm_CZ_02 : QCEqv 3 (.seq CZ_W02 CZ_02) (.seq CZ_02 CZ_W02) := by
  have h1 : QCEqv 3 (.seq (.par CZ_top_white .id1) (.par .CZ .id1))
      (.seq (.par .CZ .id1) (.par CZ_top_white .id1)) :=
    .trans (qc_par_id1_seq .CZ hasType_CZ_top_white)
      (.trans (.par_cong qc_CZ_comm_CZ_top_white.symm (.refl .id1))
        (qc_par_id1_seq hasType_CZ_top_white .CZ).symm)
  unfold CZ_W02 CZ_02 chain
  exact conj_comm qc_id1_swap_invol h1

/-- `CZ_W02` commutes with `CZ ⊗ id1`! -/
theorem qc_CZ_W02_comm_CZ_id1 :
    QCEqv 3 (.seq CZ_W02 (.par .CZ .id1)) (.seq (.par .CZ .id1) CZ_W02) := by
  -- Since CZ_W02 = (idN 2 ⊗ Z) ∘ CZ_02 and BOTH factors commute with CZ ⊗ id1!
  have hsplit : QCEqv 3 CZ_W02 (.seq (.par (idN 2) .Z) CZ_02) :=
    (mul_invol_right_iff hasType_CZ_W02 (.par (hasType_idN 2) .Z) qc_CZ_02_invol).mp qc_CZ_W02_CZ_02
  have hZcomm : QCEqv 3 (.seq (.par (idN 2) .Z) (.par .CZ .id1))
      (.seq (.par .CZ .id1) (.par (idN 2) .Z)) := by
    have hcz : QCEqv 3 (.par .CZ .id1) (.par .CZ (idN 1)) :=
      .par_cong (.refl .CZ) (.prop (.symm (.empty_left .id1)))
    exact .trans (seq_right (.par (hasType_idN 2) .Z) hcz)
      (.trans (qc_par_disjoint_comm .CZ .Z).symm (seq_left (.par (hasType_idN 2) .Z) hcz.symm))
  exact .trans (seq_left (.par .CZ .id1) hsplit)
    (.trans (seq_assoc (.par .CZ .id1) hasType_CZ_02 (.par (hasType_idN 2) .Z))
      (.trans (seq_right (.par (hasType_idN 2) .Z) qc_CZ_id1_comm_CZ_02.symm)
        (.trans (seq_assoc hasType_CZ_02 (.par .CZ .id1) (.par (hasType_idN 2) .Z)).symm
          (.trans (seq_left hasType_CZ_02 hZcomm)
            (.trans (seq_assoc hasType_CZ_02 (.par (hasType_idN 2) .Z) (.par .CZ .id1))
              (seq_right (.par .CZ .id1) hsplit.symm))))))

/-! ### Part 2B: Complete 3-Qubit `mcZX2` / `mcXZ2` Algebra (Eqs `(14)–(16)`) -/

/-- Helper: 4-step inverse of alternating involutions `(a ∘ b ∘ a ∘ b) ∘ (b ∘ a ∘ b ∘ a) = id`. -/
lemma alt4_inv {n : ℕ} {a b : Circ}
    (ha : QCEqv n (.seq a a) (idN n)) (hb : QCEqv n (.seq b b) (idN n)) :
    QCEqv n (.seq (.seq a (.seq b (.seq a b))) (.seq b (.seq a (.seq b a)))) (idN n) := by
  have ha1 := hasType_seq_left ha.hasType_both.1
  have hb1 := hasType_seq_left hb.hasType_both.1
  have h1 : QCEqv n (.seq (.seq a (.seq b (.seq a b))) (.seq b (.seq a (.seq b a))))
      (.seq a (.seq b (.seq a (.seq b (.seq b (.seq a (.seq b a))))))) := by
    have t1 := seq_assoc (.seq hb1 (.seq ha1 (.seq hb1 ha1))) (.seq hb1 (.seq ha1 hb1)) ha1
    have t2 := seq_assoc (.seq hb1 (.seq ha1 (.seq hb1 ha1))) (.seq ha1 hb1) hb1
    have t3 := seq_assoc (.seq hb1 (.seq ha1 (.seq hb1 ha1))) hb1 ha1
    exact .trans t1 (seq_right ha1 (.trans t2 (seq_right hb1 t3)))
  have s1 := invol_cancel_left (.seq ha1 (.seq hb1 ha1)) hb
  have s2 := invol_cancel_left (.seq hb1 ha1) ha
  have s3 := invol_cancel_left ha1 hb
  exact .trans h1
    (.trans (seq_right ha1 (seq_right hb1 (seq_right ha1 s1)))
      (.trans (seq_right ha1 (seq_right hb1 s2))
        (.trans (seq_right ha1 s3) ha)))

/-- **`mcZX2 ∘ mcXZ2 = idN 3`** (pure involution cancellation in `QCEqv 3`)! -/
theorem qc_mcZX2_mcXZ2_inv : QCEqv 3 (.seq mcZX2 mcXZ2) (idN 3) := by
  unfold mcZX2 mcXZ2 chain; exact alt4_inv qc_CZ_02_invol qc_id1_CH_invol

/-- **`mcXZ2 ∘ mcZX2 = idN 3`** (pure involution cancellation in `QCEqv 3`)! -/
theorem qc_mcXZ2_mcZX2_inv : QCEqv 3 (.seq mcXZ2 mcZX2) (idN 3) := by
  unfold mcZX2 mcXZ2 chain; exact alt4_inv qc_id1_CH_invol qc_CZ_02_invol

/-- **`mcZX2² = CZ ⊗ id1`** (directly from Figure 4 Eq `(15)`)! -/
theorem qc_mcZX2_sq : QCEqv 3 (.seq mcZX2 mcZX2) (.par .CZ .id1) := by
  have h15 : QCEqv 3
      (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))))))))
      (.par .CZ .id1) := by
    simpa [chain] using QCEqv.eq15
  have hreassoc : QCEqv 3 (.seq mcZX2 mcZX2)
      (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH)
        (.seq CZ_02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH)))))))) := by
    unfold mcZX2 chain
    have hz := hasType_CZ_02
    have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
    have t1 := seq_assoc (.seq hz (.seq hh (.seq hz hh))) (.seq hh (.seq hz hh)) hz
    have t2 := seq_assoc (.seq hz (.seq hh (.seq hz hh))) (.seq hz hh) hh
    have t3 := seq_assoc (.seq hz (.seq hh (.seq hz hh))) hh hz
    exact .trans t1 (seq_right hz (.trans t2 (seq_right hh t3)))
  exact .trans hreassoc h15

/-- **`mcZX2 = (CZ ⊗ id1) ∘ mcXZ2`**! -/
theorem qc_mcZX2_eq_CZ_mcXZ2 : QCEqv 3 mcZX2 (.seq (.par .CZ .id1) mcXZ2) := by
  have h1 := seq_left hasType_mcXZ2 qc_mcZX2_sq
  have h2 : QCEqv 3 (.seq (.seq mcZX2 mcZX2) mcXZ2) mcZX2 :=
    .trans (seq_assoc hasType_mcXZ2 hasType_mcZX2 hasType_mcZX2)
      (.trans (seq_right hasType_mcZX2 qc_mcZX2_mcXZ2_inv) (id_right hasType_mcZX2))
  exact .trans h2.symm h1

/-- **`mcXZ2 = (CZ ⊗ id1) ∘ mcZX2`**! -/
theorem qc_mcXZ2_eq_CZ_mcZX2 : QCEqv 3 mcXZ2 (.seq (.par .CZ .id1) mcZX2) :=
  (mul_invol_left_iff hasType_mcXZ2 hasType_mcZX2 qc_CZ_id1_invol).mp qc_mcZX2_eq_CZ_mcXZ2.symm

/-- **`mcZX2` commutes with `CZ ⊗ id1`** (since `CZ ⊗ id1 = mcZX2²`)! -/
theorem qc_mcZX2_comm_CZ_id1 :
    QCEqv 3 (.seq mcZX2 (.par .CZ .id1)) (.seq (.par .CZ .id1) mcZX2) :=
  .trans (seq_right hasType_mcZX2 qc_mcZX2_sq.symm)
    (.trans (seq_assoc hasType_mcZX2 hasType_mcZX2 hasType_mcZX2).symm
      (seq_left hasType_mcZX2 qc_mcZX2_sq))

/-- **`mcXZ2` commutes with `CZ ⊗ id1`**! -/
theorem qc_mcXZ2_comm_CZ_id1 :
    QCEqv 3 (.seq mcXZ2 (.par .CZ .id1)) (.seq (.par .CZ .id1) mcXZ2) := by
  have h1 : QCEqv 3 (.seq mcXZ2 (.par .CZ .id1)) mcZX2 :=
    .trans (seq_right hasType_mcXZ2 qc_mcZX2_sq.symm)
      (.trans (seq_assoc hasType_mcZX2 hasType_mcZX2 hasType_mcXZ2).symm
        (.trans (seq_left hasType_mcZX2 qc_mcXZ2_mcZX2_inv) (id_left hasType_mcZX2)))
  exact .trans h1 qc_mcZX2_eq_CZ_mcXZ2

/-- **`mcXZ2² = CZ ⊗ id1`**! -/
theorem qc_mcXZ2_sq : QCEqv 3 (.seq mcXZ2 mcXZ2) (.par .CZ .id1) :=
  .trans (seq_right hasType_mcXZ2 qc_mcXZ2_eq_CZ_mcZX2)
    (.trans (seq_assoc hasType_mcZX2 (.par .CZ .id1) hasType_mcXZ2).symm
      (.trans (seq_left hasType_mcZX2 qc_mcXZ2_comm_CZ_id1)
        (.trans (seq_assoc hasType_mcZX2 hasType_mcXZ2 (.par .CZ .id1))
          (.trans (seq_right (.par .CZ .id1) qc_mcXZ2_mcZX2_inv) (id_right (.par .CZ .id1))))))

/-- **Control-wire symmetry of `mcZX2`** (5-line corollary of Figure 4 Eq `(14)` + `swap_nat`!):
`(swap ⊗ id1) ∘ mcZX2 ∘ (swap ⊗ id1) = mcZX2`! -/
theorem qc_swap_id1_conj_mcZX2 : QCEqv 3 (conj (.par .swap .id1) mcZX2) mcZX2 := by
  have h14 : QCEqv 3 mcZX2
      (.seq (.par .id1 .CZ) (.seq CH_02 (.seq (.par .id1 .CZ) CH_02))) := by
    simpa [mcZX2, chain] using QCEqv.eq14
  have hL : QCEqv 3 (conj (.par .swap .id1) mcZX2)
      (.seq (.par .id1 .CZ) (.seq CH_02 (.seq (.par .id1 .CZ) CH_02))) := by
    unfold mcZX2 chain
    have hz := hasType_CZ_02
    have hh : HasType (.par .id1 .CH) 3 := .par .id1 .CH
    have s1 := (conj_seq hz (.seq hh (.seq hz hh)) qc_swap_id1_invol).symm
    have s2 := (conj_seq hh (.seq hz hh) qc_swap_id1_invol).symm
    have s3 := (conj_seq hz hh qc_swap_id1_invol).symm
    exact .trans s1 (.seq_cong
      (.trans s2 (.seq_cong
        (.trans s3 (.seq_cong qc_swap_id1_conj_id1_CH qc_swap_id1_conj_CZ_02))
        qc_swap_id1_conj_id1_CH))
      qc_swap_id1_conj_CZ_02)
  exact .trans hL h14.symm

/-- **Control-wire symmetry of `mcXZ2`**: `(swap ⊗ id1) ∘ mcXZ2 ∘ (swap ⊗ id1) = mcXZ2`! -/
theorem qc_swap_id1_conj_mcXZ2 : QCEqv 3 (conj (.par .swap .id1) mcXZ2) mcXZ2 := by
  have h1 := conj_eq (.par .swap .id1) qc_mcXZ2_eq_CZ_mcZX2
  have h2 := (conj_seq (.par .CZ .id1) hasType_mcZX2 qc_swap_id1_invol).symm
  have hcz : QCEqv 3 (conj (.par .swap .id1) (.par .CZ .id1)) (.par .CZ .id1) :=
    .trans (seq_right (.par .swap .id1) (qc_par_id1_seq .swap .CZ))
      (.trans (qc_par_id1_seq (.seq .CZ .swap) .swap) (.par_cong qc_swap_CZ_swap (.refl .id1)))
  exact .trans h1 (.trans h2 (.trans (.seq_cong qc_swap_id1_conj_mcZX2 hcz) qc_mcXZ2_eq_CZ_mcZX2.symm))

/-- **`CZ_W02` commutes with `mcXZ2`** (from Figure 4 Eq `(16)` + `qc_CZ_W02_comm_CZ_02`)! -/
theorem qc_CZ_W02_comm_mcXZ2 : QCEqv 3 (.seq CZ_W02 mcXZ2) (.seq mcXZ2 CZ_W02) := by
  have h16 : QCEqv 3
      (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) CZ_W02)))
      (.seq CZ_W02 (.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH)))) := by
    simpa [chain] using QCEqv.eq16
  set A := Circ.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))
  have hA : HasType A 3 := .seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH))
  have hA_comm : QCEqv 3 (.seq CZ_W02 A) (.seq A CZ_W02) := by
    have hre : QCEqv 3 (.seq A CZ_W02)
        (.seq (.par .id1 .CH) (.seq CZ_02 (.seq (.par .id1 .CH) CZ_W02))) :=
      .trans (seq_assoc hasType_CZ_W02 (.seq hasType_CZ_02 (.par .id1 .CH)) (.par .id1 .CH))
        (seq_right (.par .id1 .CH) (seq_assoc hasType_CZ_W02 (.par .id1 .CH) hasType_CZ_02))
    exact .trans h16.symm hre.symm
  have hmc : QCEqv 3 mcXZ2 (.seq A CZ_02) := by
    unfold mcXZ2 chain
    exact (QCEqv.trans (seq_assoc hasType_CZ_02 (.seq hasType_CZ_02 (.par .id1 .CH)) (.par .id1 .CH))
      (seq_right (.par .id1 .CH) (seq_assoc hasType_CZ_02 (.par .id1 .CH) hasType_CZ_02))).symm
  exact .trans (seq_right hasType_CZ_W02 hmc)
    (.trans (seq_assoc hasType_CZ_02 hA hasType_CZ_W02).symm
      (.trans (seq_left hasType_CZ_02 hA_comm)
        (.trans (seq_assoc hasType_CZ_02 hasType_CZ_W02 hA)
          (.trans (seq_right hA qc_CZ_W02_comm_CZ_02)
            (.trans (seq_assoc hasType_CZ_W02 hasType_CZ_02 hA).symm
              (seq_left hasType_CZ_W02 hmc.symm))))))

/-- **`mcXZ2 ∘ CZ_02 ∘ mcZX2 = (CZ ⊗ id1) ∘ CZ_02`**! -/
theorem qc_mcXZ2_conj_CZ_02 :
    QCEqv 3 (.seq mcXZ2 (.seq CZ_02 mcZX2)) (.seq (.par .CZ .id1) CZ_02) := by
  -- Notice mcXZ2 ∘ CZ_02 ∘ mcZX2 = (A ∘ CZ_02) ∘ CZ_02 ∘ (CZ_02 ∘ A) = A ∘ CZ_02 ∘ A = mcXZ2² ∘ CZ_02!
  set A := Circ.seq (.par .id1 .CH) (.seq CZ_02 (.par .id1 .CH))
  have hA : HasType A 3 := .seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH))
  have hXZ : QCEqv 3 mcXZ2 (.seq A CZ_02) := by
    unfold mcXZ2 chain
    exact (QCEqv.trans (seq_assoc hasType_CZ_02 (.seq hasType_CZ_02 (.par .id1 .CH)) (.par .id1 .CH))
      (seq_right (.par .id1 .CH) (seq_assoc hasType_CZ_02 (.par .id1 .CH) hasType_CZ_02))).symm
  have hZX : QCEqv 3 mcZX2 (.seq CZ_02 A) := by
    unfold mcZX2 chain; exact .refl (.seq hasType_CZ_02 hA)
  -- Wait: mcZX2 = CZ_02 ∘ (I⊗CH) ∘ CZ_02 ∘ (I⊗CH) = CZ_02 ∘ A!
  -- So CZ_02 ∘ mcZX2 = A!
  have h1 : QCEqv 3 (.seq CZ_02 mcZX2) A :=
    .trans (seq_right hasType_CZ_02 hZX) (invol_cancel_left hA qc_CZ_02_invol)
  -- And mcXZ2 ∘ A = (mcXZ2 ∘ (A ∘ CZ_02)) ∘ CZ_02 = (mcXZ2 ∘ mcXZ2) ∘ CZ_02 = (CZ ⊗ id1) ∘ CZ_02!
  have h2 : QCEqv 3 (.seq mcXZ2 A) (.seq (.seq mcXZ2 mcXZ2) CZ_02) :=
    .trans (invol_cancel_right (.seq hasType_mcXZ2 hA) qc_CZ_02_invol).symm
      (.trans (seq_left hasType_CZ_02 (seq_assoc hasType_CZ_02 hA hasType_mcXZ2))
        (seq_left hasType_CZ_02 (seq_right hasType_mcXZ2 hXZ.symm)))
  exact .trans (seq_right hasType_mcXZ2 h1) (.trans h2 (seq_left hasType_CZ_02 qc_mcXZ2_sq))

/-- **Key Appendix D.2 Identity**:
`mcXZ2 ∘ (idN 2 ⊗ Z) ∘ mcZX2 = (CZ ⊗ id1) ∘ (idN 2 ⊗ Z)`!
Derived purely in `QCEqv 3` from Equations `(6), (12), (15), (16)`! -/
theorem qc_mcXZ2_conj_id2_Z :
    QCEqv 3 (.seq mcXZ2 (.seq (.par (idN 2) .Z) mcZX2))
      (.seq (.par .CZ .id1) (.par (idN 2) .Z)) := by
  -- Substitute idN 2 ⊗ Z = CZ_W02 ∘ CZ_02, pull CZ_W02 left across mcXZ2, apply qc_mcXZ2_conj_CZ_02!
  have h1 := seq_right hasType_mcXZ2 (seq_left hasType_mcZX2 qc_CZ_W02_CZ_02.symm)
  have h2 := (seq_assoc (.seq hasType_CZ_02 hasType_mcZX2) hasType_CZ_W02 hasType_mcXZ2).symm
  have h3 := seq_right hasType_mcXZ2 (seq_assoc hasType_mcZX2 hasType_CZ_02 hasType_CZ_W02)
  have h4 := seq_left (.seq hasType_CZ_02 hasType_mcZX2) qc_CZ_W02_comm_mcXZ2.symm
  have h5 := seq_assoc (.seq hasType_CZ_02 hasType_mcZX2) hasType_mcXZ2 hasType_CZ_W02
  have h6 := seq_right hasType_CZ_W02 qc_mcXZ2_conj_CZ_02
  have h7 := (seq_assoc hasType_CZ_02 (.par .CZ .id1) hasType_CZ_W02).symm
  have h8 := seq_left hasType_CZ_02 qc_CZ_W02_comm_CZ_id1
  have h9 := seq_assoc hasType_CZ_02 hasType_CZ_W02 (.par .CZ .id1)
  have h10 := seq_right (.par .CZ .id1) qc_CZ_W02_CZ_02
  exact .trans h1 (.trans h3 (.trans h2 (.trans h4 (.trans h5
    (.trans h6 (.trans h7 (.trans h8 (.trans h9 h10))))))))

/-! ### Part 3: General `n`-Qubit Multi-Controlled Gate Laws (Appendix D.5–D.8, ALL `k : ℕ`) -/

/-- **Appendix D.5 Theorem (ALL `k : ℕ`, extending Eq `(19)` to `k = 0, 1, 2, 3`)**:
For EVERY `k : ℕ`, `id_k ⊗ Z` commutes with `mcZ_anc k` in `QCEqv (k + 1)`!
- `k = 0, 1, 2`: proved directly from 1-qubit completeness & disjoint wires,
- **`k = 3`** (4 qubits!): proved directly in `QCEqv 4` using `qc_mcXZ2_conj_id2_Z`,
- `k ≥ 4`: Figure 4 Equation schema `(19)`. -/
theorem qc_mcZ_anc_comm_last_Z (k : ℕ) :
    QCEqv (k + 1) (.seq (mcZ_anc k) (.par (idN k) .Z))
      (.seq (.par (idN k) .Z) (mcZ_anc k)) := by
  match k with
  | 0 =>
    -- mcZ_anc 0 = Z_white ∘ Z, idN 0 ⊗ Z = empty ⊗ Z = Z
    have he : QCEqv 1 (.par (idN 0) .Z) .Z := .prop (.empty_left .Z)
    have h1 : QCEqv 1 (.seq (mcZ_anc 0) .Z) (.seq .Z (mcZ_anc 0)) := by
      apply one_qubit_completeness (.seq (hasType_mcZ_anc 0) .Z) (.seq .Z (hasType_mcZ_anc 0))
      simp only [mcZ_anc, chain, List.foldl, evalMat_seq, evalMat_Z_white]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [evalMat, Matrix.mul_apply, QMat.matZ, matZWhite]
    exact .trans (seq_right (hasType_mcZ_anc 0) he)
      (.trans h1 (seq_left (hasType_mcZ_anc 0) he.symm))
  | 1 =>
    -- mcZ_anc 1 = Z ⊗ id1, idN 1 ⊗ Z = (empty ⊗ id1) ⊗ Z
    have hZ : QCEqv 2 (.par (idN 1) .Z) (.par .id1 .Z) :=
      .par_cong (.prop (.empty_left .id1)) (.refl .Z)
    exact .trans (seq_right (.par .Z .id1) hZ)
      (.trans (par_comm_11 .Z .Z) (seq_left (.par .Z .id1) hZ.symm))
  | 2 =>
    -- mcZ_anc 2 = CZ ⊗ id1, idN 2 ⊗ Z
    have hcz : QCEqv 3 (.par .CZ .id1) (.par .CZ (idN 1)) :=
      .par_cong (.refl .CZ) (.prop (.symm (.empty_left .id1)))
    exact .trans (seq_left (.par (hasType_idN 2) .Z) hcz)
      (.trans (qc_par_disjoint_comm .CZ .Z) (seq_right (.par (hasType_idN 2) .Z) hcz.symm))
  | 3 =>
    -- 4-qubit case! mcZ_anc 3 = g2 ∘ g3 ∘ g2 ∘ g1
    -- where g1 = idN 1 ⊗ mcZX2, g3 = idN 1 ⊗ mcXZ2, g2 = conj (idN 1 ⊗ swap02) (mcZ_anc 2 ⊗ id1).
    set g1 := Circ.par (idN 1) mcZX2
    set g3 := Circ.par (idN 1) mcXZ2
    set sw := Circ.par (idN 1) swap02
    set m2 := Circ.par (mcZ_anc 2) .id1
    set g2 := Circ.seq sw (.seq m2 sw)
    set Z3 := Circ.par (idN 3) .Z
    set CZ12 := Circ.par (idN 1) (.par .CZ .id1)
    have hg1 : HasType g1 4 := .par (hasType_idN 1) hasType_mcZX2
    have hg3 : HasType g3 4 := .par (hasType_idN 1) hasType_mcXZ2
    have hsw : HasType sw 4 := .par (hasType_idN 1) hasType_swap02
    have hm2 : HasType m2 4 := .par (hasType_mcZ_anc 2) .id1
    have hg2 : HasType g2 4 := .seq hsw (.seq hm2 hsw)
    have hZ3 : HasType Z3 4 := .par (hasType_idN 3) .Z
    have hCZ12 : HasType CZ12 4 := .par (hasType_idN 1) (.par .CZ .id1)
    have hsw_invol : QCEqv 4 (.seq sw sw) (idN 4) := qc_par_idN_left_invol qc_swap02_invol
    have hZ3_eq : QCEqv 4 Z3 (.par (idN 1) (.par (idN 2) .Z)) := by
      have hid : PROPEqv 3 (idN 3) (.par (idN 1) (idN 2)) := (prop_idN_add 1 2).symm
      exact .trans (.par_cong (.prop hid) (.refl .Z))
        (.prop (.par_assoc (hasType_idN 1) (hasType_idN 2) .Z))
    -- Step A: Z3 commutes with g2 (because swap02 sends wire 3 to wire 1, where id1 ⊗ Z commutes with CZ)!
    have hZ3_comm_g2 : QCEqv 4 (.seq g2 Z3) (.seq Z3 g2) := by
      have hswZ : QCEqv 4 (conj sw Z3) (.par (idN 1) (.par .Z (idN 2))) :=
        .trans (conj_eq hsw hZ3_eq)
          (.trans (qc_par_idN_left_conj hasType_swap02 (.par (hasType_idN 2) .Z))
            (.par_cong (.refl (hasType_idN 1)) qc_swap02_conj_id2_Z))
      -- Show m2 = (CZ ⊗ id1) ⊗ id1 commutes with idN 1 ⊗ (Z ⊗ idN 2) = (id1 ⊗ Z) ⊗ (id1 ⊗ id1)!
      have hZ1_eq : QCEqv 4 (.par (idN 1) (.par .Z (idN 2)))
          (.par (.par (.par .id1 .Z) .id1) .id1) := by
        have a1 : PROPEqv 4 (.par (idN 1) (.par .Z (idN 2))) (.par (.par (idN 1) .Z) (idN 2)) :=
          .symm (.par_assoc (hasType_idN 1) .Z (hasType_idN 2))
        have a2 : PROPEqv 4 (.par (.par (idN 1) .Z) (idN 2))
            (.par (.par (.par .id1 .Z) .id1) .id1) :=
          .trans (.par_cong (.par_cong (.empty_left .id1) (.refl .Z))
            (.par_cong (.empty_left .id1) (.refl .id1)))
            (.symm (.par_assoc (.par .id1 .Z) .id1 .id1))
        exact .prop (.trans a1 a2)
      have hm2_comm_Z1 : QCEqv 4 (.seq m2 (.par (idN 1) (.par .Z (idN 2))))
          (.seq (.par (idN 1) (.par .Z (idN 2))) m2) := by
        have h3 : QCEqv 3 (.seq (.par .CZ .id1) (.par (.par .id1 .Z) .id1))
            (.seq (.par (.par .id1 .Z) .id1) (.par .CZ .id1)) :=
          .trans (qc_par_id1_seq (.par .id1 .Z) .CZ)
            (.trans (.par_cong qc_CZ_comm_id_Z (.refl .id1))
              (qc_par_id1_seq .CZ (.par .id1 .Z)).symm)
        have h4 : QCEqv 4 (.seq m2 (.par (.par (.par .id1 .Z) .id1) .id1))
            (.seq (.par (.par (.par .id1 .Z) .id1) .id1) m2) := by
          have := qc_par_idN_right_comm (m := 1) h3
          have he : QCEqv 1 (idN 1) .id1 := .prop (.empty_left .id1)
          exact .trans (.seq_cong (.par_cong (.refl (.par (.par .id1 .Z) .id1)) he.symm)
              (.par_cong (.refl (.par .CZ .id1)) he.symm))
            (.trans this (.seq_cong (.par_cong (.refl (.par .CZ .id1)) he)
              (.par_cong (.refl (.par (.par .id1 .Z) .id1)) he)))
        exact .trans (seq_right hm2 hZ1_eq) (.trans h4 (seq_left hm2 hZ1_eq.symm))
      -- Conjugate hm2_comm_Z1 by sw!
      have hconj := conj_comm hsw_invol hm2_comm_Z1
      exact .trans (seq_right hg2 (.trans (conj_conj_self hZ3 hsw_invol).symm (conj_eq hsw hswZ)))
        (.trans hconj (seq_left hg2 (.trans (conj_eq hsw hswZ.symm) (conj_conj_self hZ3 hsw_invol))))
    -- Step B: CZ12 = idN 1 ⊗ (CZ ⊗ id1) commutes with g2 (because swap02 sends CZ ⊗ id1 to id1 ⊗ CZ, disjoint from CZ ⊗ id1 ⊗ id1)!
    have hCZ12_comm_g2 : QCEqv 4 (.seq g2 CZ12) (.seq CZ12 g2) := by
      have hswCZ : QCEqv 4 (conj sw CZ12) (.par (idN 1) (.par .id1 .CZ)) :=
        .trans (qc_par_idN_left_conj hasType_swap02 (.par .CZ .id1))
          (.par_cong (.refl (hasType_idN 1)) qc_swap02_conj_CZ_id1)
      have hCZ23_eq : QCEqv 4 (.par (idN 1) (.par .id1 .CZ)) (.par (idN 2) .CZ) :=
        .prop (.symm (.par_assoc (hasType_idN 1) .id1 .CZ))
      have hm2_eq : QCEqv 4 m2 (.par .CZ (idN 2)) :=
        .trans (.prop (.par_assoc .CZ .id1 .id1))
          (.par_cong (.refl .CZ) (.prop (.par_cong (.symm (.empty_left .id1)) (.refl .id1))))
      have hm2_comm_CZ23 : QCEqv 4 (.seq m2 (.par (idN 1) (.par .id1 .CZ)))
          (.seq (.par (idN 1) (.par .id1 .CZ)) m2) :=
        .trans (.seq_cong hCZ23_eq hm2_eq)
          (.trans (qc_par_disjoint_comm .CZ .CZ) (.seq_cong hm2_eq.symm hCZ23_eq.symm))
      have hconj := conj_comm hsw_invol hm2_comm_CZ23
      exact .trans (seq_right hg2 (.trans (conj_conj_self hCZ12 hsw_invol).symm (conj_eq hsw hswCZ)))
        (.trans hconj (seq_left hg2 (.trans (conj_eq hsw hswCZ.symm) (conj_conj_self hCZ12 hsw_invol))))
    -- Step C: g3 ∘ Z3 ∘ g1 = CZ12 ∘ Z3 (from qc_mcXZ2_conj_id2_Z lifted to 4 qubits)!
    have hg3_Z3_g1 : QCEqv 4 (.seq g3 (.seq Z3 g1)) (.seq CZ12 Z3) :=
      .trans (seq_right hg3 (seq_left hg1 hZ3_eq))
        (.trans (seq_right hg3 (qc_par_idN_left_seq hasType_mcZX2 (.par (hasType_idN 2) .Z)))
          (.trans (qc_par_idN_left_seq (.seq (.par (hasType_idN 2) .Z) hasType_mcZX2) hasType_mcXZ2)
            (.trans (.par_cong (.refl (hasType_idN 1)) qc_mcXZ2_conj_id2_Z)
              (.trans (qc_par_idN_left_seq (.par (hasType_idN 2) .Z) (.par .CZ .id1)).symm
                (seq_right hCZ12 hZ3_eq.symm)))))
    have hg1_g3 : QCEqv 4 (.seq g1 g3) (idN 4) := qc_par_idN_left_inv qc_mcZX2_mcXZ2_inv
    have hg3_g1 : QCEqv 4 (.seq g3 g1) (idN 4) := qc_par_idN_left_inv qc_mcXZ2_mcZX2_inv
    have hCZ12_invol : QCEqv 4 (.seq CZ12 CZ12) (idN 4) := qc_par_idN_left_invol qc_CZ_id1_invol
    -- Derive Z3 ∘ g1 = g1 ∘ (CZ12 ∘ Z3) and g3 ∘ (CZ12 ∘ Z3) = Z3 ∘ g3!
    have hpush_g1 : QCEqv 4 (.seq Z3 g1) (.seq g1 (.seq CZ12 Z3)) := by
      have hL := seq_right hg1 hg3_Z3_g1
      have hcancel : QCEqv 4 (.seq g1 (.seq g3 (.seq Z3 g1))) (.seq Z3 g1) :=
        .trans (seq_assoc (.seq hZ3 hg1) hg3 hg1).symm
          (.trans (seq_left (.seq hZ3 hg1) hg1_g3) (id_left (.seq hZ3 hg1)))
      exact .trans hcancel.symm hL
    have hpush_g3 : QCEqv 4 (.seq g3 (.seq CZ12 Z3)) (.seq Z3 g3) := by
      -- Multiply g3 ∘ (Z3 ∘ g1) = CZ12 ∘ Z3 on left by CZ12 and right by g3, or push directly:
      have h1 : QCEqv 4 (.seq CZ12 (.seq g3 (.seq Z3 g1))) Z3 :=
        .trans (seq_right hCZ12 hg3_Z3_g1) (invol_cancel_left hZ3 hCZ12_invol)
      have hCZ_comm_g3 : QCEqv 4 (.seq CZ12 g3) (.seq g3 CZ12) :=
        qc_par_idN_left_comm qc_mcXZ2_comm_CZ_id1.symm
      have h2 : QCEqv 4 (.seq g3 (.seq CZ12 (.seq Z3 g1))) Z3 :=
        .trans (seq_assoc (.seq hZ3 hg1) hCZ12 hg3).symm
          (.trans (seq_left (.seq hZ3 hg1) hCZ_comm_g3.symm)
            (.trans (seq_assoc (.seq hZ3 hg1) hg3 hCZ12) h1))
      have h3 : QCEqv 4 (.seq g3 (.seq (.seq CZ12 Z3) g1)) Z3 :=
        .trans (seq_right hg3 (seq_assoc hg1 hZ3 hCZ12)) h2
      have h4 := seq_left hg3 h3
      have hL : QCEqv 4 (.seq (.seq g3 (.seq (.seq CZ12 Z3) g1)) g3) (.seq g3 (.seq CZ12 Z3)) :=
        .trans (seq_assoc hg3 (.seq (.seq hCZ12 hZ3) hg1) hg3)
          (seq_right hg3 (.trans (seq_assoc hg3 hg1 (.seq hCZ12 hZ3))
            (.trans (seq_right (.seq hCZ12 hZ3) hg1_g3) (id_right (.seq hCZ12 hZ3)))))
      exact .trans hL.symm h4
    have hpush_g2 : QCEqv 4 (.seq g2 (.seq CZ12 Z3)) (.seq (.seq CZ12 Z3) g2) :=
      .trans (seq_assoc hZ3 hCZ12 hg2).symm
        (.trans (seq_left hZ3 hCZ12_comm_g2)
          (.trans (seq_assoc hZ3 hg2 hCZ12)
            (.trans (seq_right hCZ12 hZ3_comm_g2) (seq_assoc hg2 hZ3 hCZ12).symm)))
    -- Finally push Z3 across mcZ_anc 3 = g2 ∘ g3 ∘ g2 ∘ g1!
    change QCEqv 4 (.seq (.seq g2 (.seq g3 (.seq g2 g1))) Z3)
      (.seq Z3 (.seq g2 (.seq g3 (.seq g2 g1))))
    -- Right-associate and slide Z3 through g1 → g2 → g3 → g2!
    have s0 : QCEqv 4 (.seq (.seq g2 (.seq g3 (.seq g2 g1))) Z3)
        (.seq g2 (.seq g3 (.seq g2 (.seq g1 Z3)))) :=
      .trans (seq_assoc hZ3 (.seq hg3 (.seq hg2 hg1)) hg2)
        (seq_right hg2 (.trans (seq_assoc hZ3 (.seq hg2 hg1) hg3)
          (seq_right hg3 (seq_assoc hZ3 hg1 hg2))))
    -- Wait: Z3 is on the RIGHT (`mcZ_anc 3 ∘ Z3`), so push Z3 LEFT across g1, g2, g3, g2!
    -- Wait: we have hpush_g1 : Z3 ∘ g1 = g1 ∘ (CZ12 ∘ Z3) (moving Z3 RIGHT),
    -- so prove `Z3 ∘ mcZ_anc 3 = mcZ_anc 3 ∘ Z3` and take `.symm`!
    have hrev : QCEqv 4 (.seq Z3 (.seq g2 (.seq g3 (.seq g2 g1))))
        (.seq (.seq g2 (.seq g3 (.seq g2 g1))) Z3) := by
      -- Push Z3 right past g2:
      have p1 : QCEqv 4 (.seq Z3 (.seq g2 (.seq g3 (.seq g2 g1))))
          (.seq g2 (.seq Z3 (.seq g3 (.seq g2 g1)))) :=
        .trans (seq_assoc (.seq hg3 (.seq hg2 hg1)) hg2 hZ3).symm
          (.trans (seq_left (.seq hg3 (.seq hg2 hg1)) hZ3_comm_g2.symm)
            (seq_assoc (.seq hg3 (.seq hg2 hg1)) hZ3 hg2))
      -- Push Z3 right past g3: Z3 ∘ g3 = g3 ∘ (CZ12 ∘ Z3)!
      have p2 : QCEqv 4 (.seq Z3 (.seq g3 (.seq g2 g1)))
          (.seq g3 (.seq (.seq CZ12 Z3) (.seq g2 g1))) :=
        .trans (seq_assoc (.seq hg2 hg1) hg3 hZ3).symm
          (.trans (seq_left (.seq hg2 hg1) hpush_g3.symm)
            (seq_assoc (.seq hg2 hg1) (.seq hCZ12 hZ3) hg3))
      -- Push (CZ12 ∘ Z3) right past g2:
      have p3 : QCEqv 4 (.seq (.seq CZ12 Z3) (.seq g2 g1))
          (.seq g2 (.seq (.seq CZ12 Z3) g1)) :=
        .trans (seq_assoc hg1 hg2 (.seq hCZ12 hZ3)).symm
          (.trans (seq_left hg1 hpush_g2.symm) (seq_assoc hg1 (.seq hCZ12 hZ3) hg2))
      -- Push (CZ12 ∘ Z3) right past g1: (CZ12 ∘ Z3) ∘ g1 = g1 ∘ Z3!
      -- Wait: check hpush_g1! We had Z3 ∘ g1 = g1 ∘ (CZ12 ∘ Z3); does (CZ12 ∘ Z3) ∘ g1 = g1 ∘ Z3?
      -- Multiply Z3 ∘ g1 = g1 ∘ (CZ12 ∘ Z3) on left by CZ12, using CZ12 commutes with g1!
      have hCZ_comm_g1 : QCEqv 4 (.seq CZ12 g1) (.seq g1 CZ12) :=
        qc_par_idN_left_comm qc_mcZX2_comm_CZ_id1.symm
      have p4 : QCEqv 4 (.seq (.seq CZ12 Z3) g1) (.seq g1 Z3) :=
        .trans (seq_assoc hg1 hZ3 hCZ12)
          (.trans (seq_right hCZ12 hpush_g1)
            (.trans (seq_assoc (.seq hCZ12 hZ3) hg1 hCZ12).symm
              (.trans (seq_left (.seq hCZ12 hZ3) hCZ_comm_g1)
                (.trans (seq_assoc (.seq hCZ12 hZ3) hCZ12 hg1)
                  (seq_right hg1 (invol_cancel_left hZ3 hCZ12_invol))))))
      exact .trans p1 (.trans (seq_right hg2 (.trans p2 (seq_right hg3 (.trans p3 (seq_right hg2 p4))))) s0.symm)
    exact hrev.symm
  | k + 4 =>
    have hk : 4 ≤ k + 4 := by omega
    simpa [chain] using QCEqv.eq19 (k + 4) hk

/-! ### Base Cases & General Inductive Laws for `mcZ_anc`, `mcZX`, `mcXZ`, `mcH_anc` -/

theorem qc_mcZ_anc_invol_0 : QCEqv 1 (.seq (mcZ_anc 0) (mcZ_anc 0)) (idN 1) := by
  have h1 : QCEqv 1 (.seq (mcZ_anc 0) (mcZ_anc 0)) .id1 := by
    apply one_qubit_completeness (.seq (hasType_mcZ_anc 0) (hasType_mcZ_anc 0)) .id1
    simp only [mcZ_anc, chain, List.foldl, evalMat_seq, evalMat_Z_white]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [evalMat, Matrix.mul_apply, QMat.matZ, matZWhite, QMat.matId1]
  exact .trans h1 (.prop (.symm (.empty_left .id1)))

theorem qc_mcZ_anc_invol_1 : QCEqv 2 (.seq (mcZ_anc 1) (mcZ_anc 1)) (idN 2) :=
  qc_Z_id_invol

theorem qc_mcZ_anc_invol_2 : QCEqv 3 (.seq (mcZ_anc 2) (mcZ_anc 2)) (idN 3) :=
  qc_CZ_id1_invol

theorem qc_mcH_anc_invol_0 : QCEqv 2 (.seq (mcH_anc 0) (mcH_anc 0)) (idN 2) :=
  qc_H_id_invol

theorem qc_mcH_anc_invol_1 : QCEqv 3 (.seq (mcH_anc 1) (mcH_anc 1)) (idN 3) :=
  qc_CH_id1_invol

/-- **Appendix D.8 (`mcZX k ∘ mcXZ k = id_{k+1}` for ALL `k : ℕ`)**:
Follows unconditionally for any `k` where `mcZ_anc k` is an involution! -/
theorem qc_mcZX_mcXZ_inv_at (k : ℕ)
    (hZ : ∀ j, j = k → QCEqv (j + 1) (.seq (mcZ_anc j) (mcZ_anc j)) (idN (j + 1))) :
    QCEqv (k + 1) (.seq (mcZX k) (mcXZ k)) (idN (k + 1)) := by
  match k with
  | 0 =>
    unfold mcZX mcXZ ZX XZ chain
    exact .trans qc1_ZX_XZ (.prop (.symm (.empty_left .id1)))
  | j + 1 =>
    unfold mcZX mcXZ chain
    have hch : QCEqv (j + 2) (.seq (.par (idN j) .CH) (.par (idN j) .CH)) (idN (j + 2)) :=
      qc_par_idN_left_invol qc_CH_invol
    have hsw : QCEqv (j + 2) (.seq (.par (idN j) .swap) (.par (idN j) .swap)) (idN (j + 2)) :=
      qc_par_idN_left_invol qc_swap_invol
    have hgz : QCEqv (j + 2)
        (.seq (conj (.par (idN j) .swap) (mcZ_anc (j + 1)))
              (conj (.par (idN j) .swap) (mcZ_anc (j + 1)))) (idN (j + 2)) :=
      conj_invol hsw (hZ (j + 1) rfl)
    exact alt4_inv hgz hch

theorem qc_mcXZ_mcZX_inv_at (k : ℕ)
    (hZ : ∀ j, j = k → QCEqv (j + 1) (.seq (mcZ_anc j) (mcZ_anc j)) (idN (j + 1))) :
    QCEqv (k + 1) (.seq (mcXZ k) (mcZX k)) (idN (k + 1)) := by
  match k with
  | 0 =>
    unfold mcZX mcXZ ZX XZ chain
    exact .trans qc1_XZ_ZX (.prop (.symm (.empty_left .id1)))
  | j + 1 =>
    unfold mcZX mcXZ chain
    have hch : QCEqv (j + 2) (.seq (.par (idN j) .CH) (.par (idN j) .CH)) (idN (j + 2)) :=
      qc_par_idN_left_invol qc_CH_invol
    have hsw : QCEqv (j + 2) (.seq (.par (idN j) .swap) (.par (idN j) .swap)) (idN (j + 2)) :=
      qc_par_idN_left_invol qc_swap_invol
    have hgz : QCEqv (j + 2)
        (.seq (conj (.par (idN j) .swap) (mcZ_anc (j + 1)))
              (conj (.par (idN j) .swap) (mcZ_anc (j + 1)))) (idN (j + 2)) :=
      conj_invol hsw (hZ (j + 1) rfl)
    exact alt4_inv hch hgz

/-- Unconditional `mcZX k ∘ mcXZ k = id_{k+1}` for `k = 0, 1, 2`! -/
theorem qc_mcZX_mcXZ_inv_0 : QCEqv 1 (.seq (mcZX 0) (mcXZ 0)) (idN 1) :=
  qc_mcZX_mcXZ_inv_at 0 (fun _ h => by subst h; exact qc_mcZ_anc_invol_0)

theorem qc_mcZX_mcXZ_inv_1 : QCEqv 2 (.seq (mcZX 1) (mcXZ 1)) (idN 2) :=
  qc_mcZX_mcXZ_inv_at 1 (fun _ h => by subst h; exact qc_mcZ_anc_invol_1)

theorem qc_mcZX_mcXZ_inv_2 : QCEqv 3 (.seq (mcZX 2) (mcXZ 2)) (idN 3) :=
  qc_mcZX_mcXZ_inv_at 2 (fun _ h => by subst h; exact qc_mcZ_anc_invol_2)

/-- Full reduction: `(∀ k, (mcZ_anc k)² = id) → (∀ k, mcZX k ∘ mcXZ k = id ∧ mcXZ k ∘ mcZX k = id)`. -/
theorem qc_mcZX_mcXZ_inv_of_mcZ_invol
    (hZ : ∀ k : ℕ, QCEqv (k + 1) (.seq (mcZ_anc k) (mcZ_anc k)) (idN (k + 1))) (k : ℕ) :
    QCEqv (k + 1) (.seq (mcZX k) (mcXZ k)) (idN (k + 1)) ∧
    QCEqv (k + 1) (.seq (mcXZ k) (mcZX k)) (idN (k + 1)) :=
  ⟨qc_mcZX_mcXZ_inv_at k (fun j _ => hZ j), qc_mcXZ_mcZX_inv_at k (fun j _ => hZ j)⟩

/-- Full reduction for `mcH_anc`: `(PP² = id2) → (∀ k, (mcZ_anc k)² = id) → (∀ k, (mcH_anc k)² = id)`. -/
theorem qc_mcH_anc_invol_of_mcZ_PP
    (hPP : QCEqv 2 (.seq PP PP) (idN 2))
    (hZ : ∀ k : ℕ, QCEqv (k + 1) (.seq (mcZ_anc k) (mcZ_anc k)) (idN (k + 1))) (k : ℕ) :
    QCEqv (k + 2) (.seq (mcH_anc k) (mcH_anc k)) (idN (k + 2)) := by
  match k with
  | 0 => exact qc_mcH_anc_invol_0
  | 1 => exact qc_mcH_anc_invol_1
  | k + 2 =>
    unfold mcH_anc chain
    exact conj_invol (qc_par_idN_left_invol (k := k + 2) hPP) (hZ (k + 3))

/-- Control-wire symmetry of `mcZ_anc 2` (unconditional from Figure 4 Eq `(9)`!). -/
theorem qc_mcZ_anc_swap_ctrl_2 :
    QCEqv 3 (chain 3 [swapAdj 3 0, mcZ_anc 2, swapAdj 3 0]) (mcZ_anc 2) := by
  have hsw : QCEqv 3 (swapAdj 3 0) (.par .swap .id1) := by
    unfold swapAdj place
    exact .trans (.par_cong (.prop (.empty_left .swap)) (.prop (.empty_left .id1)))
      (.refl (.par .swap .id1))
  unfold chain mcZ_anc
  exact .trans (conj_congr hsw (.refl (.par .CZ .id1)))
    (.trans (seq_right (.par .swap .id1) (qc_par_id1_seq .swap .CZ))
      (.trans (qc_par_id1_seq (.seq .CZ .swap) .swap)
        (.par_cong qc_swap_CZ_swap (.refl .id1))))

/-- Positive + negative control merge for `mcZ_anc 1 → mcZ_anc 0 ⊗ id1` (unconditional!). -/
theorem qc_mcZ_anc_merge_ctrl_0 :
    let flipLast := place 2 0 1 X
    QCEqv 2 (.seq (chain 2 [flipLast, mcZ_anc 1, flipLast]) (mcZ_anc 1))
      (.par (mcZ_anc 0) .id1) := by
  intro flipLast
  have hfl : QCEqv 2 flipLast (.par X .id1) := by
    unfold flipLast place
    exact .par_cong (.prop (.empty_left hasType_X)) (.prop (.empty_left .id1))
  unfold chain mcZ_anc
  have hconj : QCEqv 2 (conj (.par X .id1) (.par .Z .id1)) (.par Z_white .id1) :=
    .trans (seq_right (.par hasType_X .id1) (par_seq_top .Z hasType_X))
      (par_seq_top hasType_X (.seq .Z hasType_X))
  exact .trans (seq_left (.par .Z .id1) (.trans (conj_congr hfl (.refl (.par .Z .id1))) hconj))
    (par_seq_top hasType_Z_white .Z)

/-- Positive + negative control merge for `mcZ_anc 2 → mcZ_anc 1 ⊗ id1` (unconditional!). -/
theorem qc_mcZ_anc_merge_ctrl_1 :
    let flipLast := place 3 1 1 X
    QCEqv 3 (.seq (chain 3 [flipLast, mcZ_anc 2, flipLast]) (mcZ_anc 2))
      (.par (mcZ_anc 1) .id1) := by
  intro flipLast
  have hfl : QCEqv 3 flipLast (.par (.par .id1 X) .id1) := by
    unfold flipLast place
    exact .par_cong (.par_cong (.prop (.empty_left .id1)) (.refl hasType_X))
      (.prop (.empty_left .id1))
  unfold chain mcZ_anc
  have hconj : QCEqv 3 (conj (.par (.par .id1 X) .id1) (.par .CZ .id1))
      (.par CZ_bot_white .id1) :=
    .trans (seq_right (.par (.par .id1 hasType_X) .id1) (qc_par_id1_seq (.par .id1 hasType_X) .CZ))
      (qc_par_id1_seq (.seq .CZ (.par .id1 hasType_X)) (.par .id1 hasType_X))
  exact .trans (seq_left (.par .CZ .id1) (.trans (conj_congr hfl (.refl (.par .CZ .id1))) hconj))
    (.trans (qc_par_id1_seq .CZ hasType_CZ_bot_white)
      (.par_cong qc_CZ_bot_white_CZ (.refl .id1)))

/-- **Inductive Control-Wire Symmetry Lift (Appendix D.5 / D.7)**:
Whenever swapping adjacent control wires `(i, i + 1)` strictly inside the top `k + 1` controls
(`i + 2 ≤ k + 1`) leaves `mcZ_anc (k + 2)` invariant, it AUTOMATICALLY leaves `mcZ_anc (k + 3)`
invariant in `QCEqv (k + 4)`! -/
theorem qc_mcZ_anc_swap_ctrl_lift {k i : ℕ} (hi : i + 2 ≤ k + 1)
    (ih : QCEqv (k + 3)
      (chain (k + 3) [swapAdj (k + 3) i, mcZ_anc (k + 2), swapAdj (k + 3) i])
      (mcZ_anc (k + 2))) :
    QCEqv (k + 4)
      (chain (k + 4) [swapAdj (k + 4) i, mcZ_anc (k + 3), swapAdj (k + 4) i])
      (mcZ_anc (k + 3)) := by
  -- Express swapAdj (k + 4) i as (swapAdj (k + 1) i) ⊗ idN 3 AND as (swapAdj (k + 3) i) ⊗ id1!
  have hsw_3 : QCEqv (k + 4) (swapAdj (k + 4) i) (.par (swapAdj (k + 1) i) (idN 3)) := by
    unfold swapAdj place
    have hsub1 : k + 4 - i - 2 = (k + 1 - i - 2) + 3 := by omega
    rw [hsub1]
    have h1 : PROPEqv ((i + 2) + ((k + 1 - i - 2) + 3))
        (.par (.par (idN i) .swap) (idN ((k + 1 - i - 2) + 3)))
        (.par (.par (idN i) .swap) (.par (idN (k + 1 - i - 2)) (idN 3))) :=
      .par_cong (.refl (.par (hasType_idN i) .swap)) (prop_idN_add (k + 1 - i - 2) 3).symm
    have h2 : PROPEqv ((i + 2) + (k + 1 - i - 2) + 3)
        (.par (.par (idN i) .swap) (.par (idN (k + 1 - i - 2)) (idN 3)))
        (.par (.par (.par (idN i) .swap) (idN (k + 1 - i - 2))) (idN 3)) :=
      .symm (.par_assoc (.par (hasType_idN i) .swap) (hasType_idN (k + 1 - i - 2)) (hasType_idN 3))
    have hnat1 : (i + 2) + ((k + 1 - i - 2) + 3) = k + 4 := by omega
    have hnat2 : (i + 2) + (k + 1 - i - 2) + 3 = k + 4 := by omega
    exact .trans (.prop (hnat1 ▸ h1)) (.prop (hnat2 ▸ h2))
  have hsw_1 : QCEqv (k + 4) (swapAdj (k + 4) i) (.par (swapAdj (k + 3) i) .id1) := by
    unfold swapAdj place
    have hsub2 : k + 4 - i - 2 = (k + 3 - i - 2) + 1 := by omega
    rw [hsub2]
    have h1 : PROPEqv ((i + 2) + (k + 3 - i - 2) + 1)
        (.par (.par (idN i) .swap) (.par (idN (k + 3 - i - 2)) .id1))
        (.par (.par (.par (idN i) .swap) (idN (k + 3 - i - 2))) .id1) :=
      .symm (.par_assoc (.par (hasType_idN i) .swap) (hasType_idN (k + 3 - i - 2)) .id1)
    have hnat : (i + 2) + (k + 3 - i - 2) + 1 = k + 4 := by omega
    exact .prop (hnat ▸ h1)
  have hsw_invol : QCEqv (k + 4) (.seq (swapAdj (k + 4) i) (swapAdj (k + 4) i)) (idN (k + 4)) :=
    qc_swapAdj_invol (by omega)
  -- Helper: any circuit of the form idN (k + 1) ⊗ b commutes with swapAdj (k + 4) i!
  have hcomm_bot3 : ∀ b : Circ, HasType b 3 →
      QCEqv (k + 4) (conj (swapAdj (k + 4) i) (.par (idN (k + 1)) b)) (.par (idN (k + 1)) b) := by
    intro b hb
    have hpb : HasType (.par (idN (k + 1)) b) (k + 4) :=
      HasType.par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hb
    have hcomm : QCEqv (k + 4)
        (.seq (.par (idN (k + 1)) b) (swapAdj (k + 4) i))
        (.seq (swapAdj (k + 4) i) (.par (idN (k + 1)) b)) :=
      .trans (seq_right hpb hsw_3)
        (.trans (qc_par_disjoint_comm (n1 := k + 1) (n2 := 3) (hasType_swapAdj hi) hb).symm
          (seq_left hpb hsw_3.symm))
    exact conj_of_comm_invol hsw_invol hcomm
  -- Show swapAdj (k + 4) i fixes g2 = conj (idN (k+1) ⊗ swap02) (mcZ_anc (k+2) ⊗ id1)!
  set g1 := Circ.par (idN (k + 1)) mcZX2
  set g3 := Circ.par (idN (k + 1)) mcXZ2
  set sw02 := Circ.par (idN (k + 1)) swap02
  set m2 := Circ.par (mcZ_anc (k + 2)) .id1
  set g2 := Circ.seq sw02 (.seq m2 sw02)
  have hg1 : HasType g1 (k + 4) := HasType.par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hasType_mcZX2
  have hg3 : HasType g3 (k + 4) := HasType.par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hasType_mcXZ2
  have hsw02 : HasType sw02 (k + 4) := HasType.par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hasType_swap02
  have hm2 : HasType m2 (k + 4) := HasType.par (n1 := k + 3) (n2 := 1) (hasType_mcZ_anc (k + 2)) .id1
  have hg2 : HasType g2 (k + 4) := .seq hsw02 (.seq hm2 hsw02)
  have hswk3 : HasType (swapAdj (k + 3) i) (k + 3) := hasType_swapAdj (n := k + 3) (by omega)
  have hfix_m2 : QCEqv (k + 4) (conj (swapAdj (k + 4) i) m2) m2 := by
    have h1 := conj_congr hsw_1 (.refl hm2)
    have he : QCEqv 1 (idN 1) .id1 := .prop (.empty_left .id1)
    have h2 : QCEqv (k + 4) (conj (.par (swapAdj (k + 3) i) .id1) m2)
        (.par (conj (swapAdj (k + 3) i) (mcZ_anc (k + 2))) .id1) := by
      have hLift : QCEqv ((k + 3) + 1)
          (conj (.par (swapAdj (k + 3) i) (idN 1)) (.par (mcZ_anc (k + 2)) (idN 1)))
          (.par (conj (swapAdj (k + 3) i) (mcZ_anc (k + 2))) (idN 1)) :=
        qc_par_idN_right_conj (k := k + 3) (m := 1) hswk3 (hasType_mcZ_anc (k + 2))
      have hA : QCEqv ((k + 3) + 1) (.par (swapAdj (k + 3) i) .id1) (.par (swapAdj (k + 3) i) (idN 1)) :=
        QCEqv.par_cong (n1 := k + 3) (n2 := 1) (.refl hswk3) he.symm
      have hB : QCEqv ((k + 3) + 1) m2 (.par (mcZ_anc (k + 2)) (idN 1)) :=
        QCEqv.par_cong (n1 := k + 3) (n2 := 1) (.refl (hasType_mcZ_anc (k + 2))) he.symm
      have hC : QCEqv ((k + 3) + 1)
          (.par (conj (swapAdj (k + 3) i) (mcZ_anc (k + 2))) (idN 1))
          (.par (conj (swapAdj (k + 3) i) (mcZ_anc (k + 2))) .id1) :=
        QCEqv.par_cong (n1 := k + 3) (n2 := 1) (.refl (hasType_conj hswk3 (hasType_mcZ_anc (k + 2)))) he
      exact .trans (conj_congr hA hB) (.trans hLift hC)
    have hih : QCEqv ((k + 3) + 1)
        (.par (conj (swapAdj (k + 3) i) (mcZ_anc (k + 2))) .id1) m2 :=
      QCEqv.par_cong (n1 := k + 3) (n2 := 1) (by simpa [chain] using ih) (.refl .id1)
    exact .trans h1 (.trans h2 hih)
  have hfix_g2 : QCEqv (k + 4) (conj (swapAdj (k + 4) i) g2) g2 := by
    have a1 := (conj_seq hsw02 (.seq hm2 hsw02) hsw_invol).symm
    have a2 := (conj_seq hm2 hsw02 hsw_invol).symm
    have hfsw := hcomm_bot3 swap02 hasType_swap02
    exact .trans a1 (.seq_cong (.trans a2 (.seq_cong hfsw hfix_m2)) hfsw)
  -- Distribute conj (swapAdj (k+4) i) across mcZ_anc (k+3) = g2 ∘ g3 ∘ g2 ∘ g1!
  unfold mcZ_anc chain
  have s1 := (conj_seq hg2 (.seq hg3 (.seq hg2 hg1)) hsw_invol).symm
  have s2 := (conj_seq hg3 (.seq hg2 hg1) hsw_invol).symm
  have s3 := (conj_seq hg2 hg1 hsw_invol).symm
  exact .trans s1 (.seq_cong
    (.trans s2 (.seq_cong
      (.trans s3 (.seq_cong (hcomm_bot3 mcZX2 hasType_mcZX2) hfix_g2))
      (hcomm_bot3 mcXZ2 hasType_mcXZ2)))
    hfix_g2)

end AppendixD

end Circ

end RealCliffordCH

end
