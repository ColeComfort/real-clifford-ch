module

public import RealCliffordCH.Circuits.SeqCircuits
public import RealCliffordCH.Algebraic.EquationalG
public import Mathlib.Tactic

@[expose] public section

/-!
# Two-Qubit Completeness (Section 7.2, Appendices B & C)

This module formalizes Section 7.2 of Clément (2026):
- **Definition 7.2 (`E2kl`, `E2`)**: 2-qubit encoding `QC_seq^(2) → 𝒢_4*`, together with
  - `E2_seqEqv_eq`: invariance under `SeqEqv` (well-defined on `SeqCirc 2`),
  - `E2kl_sound` and `E2_sound`: exact matrix semantic preservation `⟦E2(C')⟧ = ⟦C'⟧` (zero `sorry`).
- **Definition 7.3 (`D2Gen`, `D2`)**: 2-qubit decoding homomorphism `𝒢_4* → QC^(2)` for all 28
  generators of `𝒢_4`, together with
  - `hasType_D2`: well-typedness on 2 qubits,
  - `D2_sound`: exact matrix semantic preservation `⟦D2(w)⟧ = ⟦w⟧` (zero `sorry`),
  - `lemma_4_7_two_qubit`: `n = 2` case of **Lemma 4.7 (Expressiveness)** (every word in `𝒢_4*`
    is realized by a 2-qubit Real-Clifford+CH circuit).
- **Lemma 7.4 (`lemma_7_4`) — PROVED COMPLETELY WITH ZERO `sorry`s**:
  For every 2-qubit circuit `C` (`HasType C 2`), `QC ⊢ D2(E2(C)) = C` (Appendix C.1), derived
  directly from Figure 4 Equations `(1)–(11)` and PROP axioms `(a)–(g)`.
- **Lemma 7.5 (Appendix C.2)** and **Lemma 7.6 (2-Qubit Completeness)**:
  Direct proof of `lemma_7_6_two_qubit_completeness` from Theorem 4.4 (`CompletenessFig6 4`),
  Lemma 7.4 (`lemma_7_4`), and Lemma 7.5 (`Lemma7_5`), plus explicit Figure 4 derivations of
  key Appendix B & C.2 2-qubit identities (self-inverses, white-control conjugations, Eq (e1),
  Eq (b4), etc.).
-/

namespace RealCliffordCH

namespace Circ

open Matrix

/-! ### Definition 7.2: Two-Qubit Encoding `E : QC_seq^(2) → 𝒢_4*` -/

/-- Definition 7.2 (`E_{k,ℓ}`): encodes an `m`-qubit circuit `c` placed at offset `(k, ℓ)` with
`k + m + ℓ = 2` into a word in `𝒢_4*`. -/
def E2kl (k l : ℕ) : Circ → WordG 4
  | .empty => []
  | .id1 => []
  | .swap => [.X 1 2 (by decide)]
  | .H =>
      if k = 1 ∧ l = 0 then [.H 0 1 (by decide), .H 2 3 (by decide)]
      else if k = 0 ∧ l = 1 then [.H 0 2 (by decide), .H 1 3 (by decide)]
      else []
  | .Z =>
      if k = 1 ∧ l = 0 then [.neg 1, .neg 3]
      else if k = 0 ∧ l = 1 then [.neg 2, .neg 3]
      else []
  | .CZ => [.neg 3]
  | .CH => [.H 2 3 (by decide)]
  | .seq c2 c1 => E2kl k l c2 ++ E2kl k l c1
  | .par c1 c2 =>
      let n1 := c1.arity?.getD 0
      let n2 := c2.arity?.getD 0
      E2kl (k + n1) l c2 ++ E2kl k (l + n2) c1

/-- Top-level 2-qubit encoding `E(C) := E_{0,0}(C)` (Definition 7.2). -/
def E2 (c : Circ) : WordG 4 := E2kl 0 0 c

lemma E2kl_idN (k l m : ℕ) : E2kl k l (idN m) = [] := by
  induction m generalizing k l with
  | zero => rfl
  | succ m ih =>
    simp only [idN, E2kl, ih, List.append_nil]

/-- `E2` is strictly invariant under `SeqEqv 2` (well-defined on `QC_seq^(2)`!). -/
theorem E2_seqEqv_eq {c1 c2 : Circ} (h : SeqEqv 2 c1 c2) : E2 c1 = E2 c2 := by
  unfold E2
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_cong _ _ ih1 ih2 => simp [E2kl, ih1, ih2]
  | id_left _ => simp [E2kl, E2kl_idN]
  | id_right _ => simp [E2kl, E2kl_idN]
  | seq_assoc _ _ _ => simp [E2kl, List.append_assoc]

/-- `E2` lifted to the quotient category `SeqCirc 2`. -/
def E2Seq : SeqCirc 2 → WordG 4 :=
  Quotient.lift (fun x => E2 x.1) (fun _ _ h => E2_seqEqv_eq h)

/-! ### Reusable PROP Routing Helpers for 2-Qubit `place` and `idN` -/

private lemma prop_idN_one : PROPEqv 1 (idN 1) .id1 := .empty_left .id1

private lemma prop_idN_two : PROPEqv 2 (idN 2) (.par .id1 .id1) :=
  .par_cong prop_idN_one (.refl .id1)

private lemma prop_swap_invol_idN2 : PROPEqv 2 (.seq .swap .swap) (idN 2) :=
  .trans .swap_invol prop_idN_two.symm

private lemma prop_idN_add (a b : ℕ) : PROPEqv (a + b) (idN (a + b)) (.par (idN a) (idN b)) := by
  induction b with
  | zero => exact PROPEqv.symm (.empty_right (hasType_idN a))
  | succ b ih =>
    have hstep : PROPEqv ((a + b) + 1) (.par (idN (a + b)) .id1) (.par (.par (idN a) (idN b)) .id1) :=
      .par_cong ih (.refl .id1)
    exact .trans hstep (.par_assoc (hasType_idN a) (hasType_idN b) .id1)

private lemma prop_place2_empty {k : ℕ} (hk : k ≤ 2) : PROPEqv 2 (place 2 k 0 .empty) (idN 2) := by
  unfold place
  have h1 : PROPEqv (k + 0) (.par (idN k) .empty) (idN k) := .empty_right (hasType_idN k)
  have h2 : PROPEqv (k + (2 - k)) (.par (.par (idN k) .empty) (idN (2 - k)))
      (.par (idN k) (idN (2 - k))) := .par_cong h1 (.refl (hasType_idN (2 - k)))
  have h3 : PROPEqv (k + (2 - k)) (.par (idN k) (idN (2 - k))) (idN (k + (2 - k))) :=
    (prop_idN_add k (2 - k)).symm
  have hnat : k + (2 - k) = 2 := by omega
  have hcomb : PROPEqv (k + (2 - k)) (.par (.par (idN k) .empty) (idN (2 - k))) (idN (k + (2 - k))) :=
    .trans h2 h3
  have h20 : 2 - k - 0 = 2 - k := by omega
  rw [h20]
  exact Eq.ndrec (motive := fun n => PROPEqv n (.par (.par (idN k) .empty) (idN (2 - k))) (idN n)) hcomb hnat

private lemma prop_place2_left1 {c : Circ} (hc : HasType c 1) :
    PROPEqv 2 (place 2 0 1 c) (.par c .id1) := by
  unfold place
  exact .par_cong (.empty_left hc) prop_idN_one

private lemma prop_place2_right1 {c : Circ} (hc : HasType c 1) :
    PROPEqv 2 (place 2 1 1 c) (.par .id1 c) := by
  unfold place
  exact .trans (.empty_right (.par (hasType_idN 1) hc)) (.par_cong prop_idN_one (.refl hc))

private lemma prop_place2_id1 {k : ℕ} (hk : k + 1 ≤ 2) : PROPEqv 2 (place 2 k 1 .id1) (idN 2) := by
  have hcase : k = 0 ∨ k = 1 := by omega
  rcases hcase with rfl | rfl
  · exact .trans (prop_place2_left1 .id1) prop_idN_two.symm
  · exact .trans (prop_place2_right1 .id1) prop_idN_two.symm

private lemma prop_place2_seq {k m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 m) (h2 : HasType c2 m)
    (hkm : k + m ≤ 2) :
    PROPEqv 2 (.seq (place 2 k m c2) (place 2 k m c1)) (place 2 k m (.seq c2 c1)) := by
  unfold place
  have hm1 : PROPEqv (k + m) (.par (idN k) (.seq c2 c1))
      (.seq (.par (idN k) c2) (.par (idN k) c1)) :=
    .trans (.par_cong (.symm (.id_left (hasType_idN k))) (.refl (.seq h2 h1)))
           (.interchange (hasType_idN k) (hasType_idN k) h1 h2)
  have hleft := PROPEqv.par_cong hm1 (.symm (.id_left (hasType_idN (2 - k - m))))
  have hint := PROPEqv.interchange (.par (hasType_idN k) h1) (.par (hasType_idN k) h2)
    (hasType_idN (2 - k - m)) (hasType_idN (2 - k - m))
  have hnat : k + m + (2 - k - m) = 2 := by omega
  have hcomb := (PROPEqv.trans hleft hint).symm
  exact Eq.ndrec (motive := fun n => PROPEqv n _ _) hcomb hnat

private lemma prop_place2_par {k n1 n2 l : ℕ} (hkl : k + (n1 + n2) + l = 2)
    {c1 c2 : Circ} (h1 : HasType c1 n1) (h2 : HasType c2 n2) :
    PROPEqv 2 (.seq (place 2 (k + n1) n2 c2) (place 2 k n1 c1))
              (place 2 k (n1 + n2) (.par c1 c2)) := by
  have hl1 : 2 - (k + n1) - n2 = l := by omega
  have hl2 : 2 - k - n1 = n2 + l := by omega
  have hl3 : 2 - k - (n1 + n2) = l := by omega
  unfold place
  rw [hl1, hl2, hl3]
  have hL1 : PROPEqv (k + n1 + n2 + l)
      (.par (.par (idN (k + n1)) c2) (idN l))
      (.par (.par (idN k) (.par (idN n1) c2)) (idN l)) :=
    .par_cong (.trans (.par_cong (prop_idN_add k n1) (.refl h2))
      (.par_assoc (hasType_idN k) (hasType_idN n1) h2)) (.refl (hasType_idN l))
  have hL2 : PROPEqv (k + n1 + (n2 + l))
      (.par (.par (idN k) c1) (idN (n2 + l)))
      (.par (.par (idN k) (.par c1 (idN n2))) (idN l)) := by
    have ha := PROPEqv.par_cong (.refl (.par (hasType_idN k) h1)) (prop_idN_add n2 l)
    have hb := (PROPEqv.par_assoc (.par (hasType_idN k) h1) (hasType_idN n2) (hasType_idN l)).symm
    have hc := PROPEqv.par_cong (PROPEqv.par_assoc (hasType_idN k) h1 (hasType_idN n2)) (.refl (hasType_idN l))
    have hn1 : k + n1 + n2 + l = k + n1 + (n2 + l) := by omega
    exact .trans ha (.trans (hn1 ▸ hb) (hn1 ▸ hc))
  have hSeq : PROPEqv (k + (n1 + n2) + l)
      (.seq (.par (.par (idN k) (.par (idN n1) c2)) (idN l))
            (.par (.par (idN k) (.par c1 (idN n2))) (idN l)))
      (.par (.par (idN k) (.par c1 c2)) (idN l)) := by
    have hmid : PROPEqv (n1 + n2) (.seq (.par (idN n1) c2) (.par c1 (idN n2))) (.par c1 c2) := by
      have hint := (PROPEqv.interchange h1 (hasType_idN n1) (hasType_idN n2) h2).symm
      exact .trans hint (.par_cong (.id_left h1) (.id_right h2))
    have hmid2 : PROPEqv (k + (n1 + n2))
        (.seq (.par (idN k) (.par (idN n1) c2)) (.par (idN k) (.par c1 (idN n2))))
        (.par (idN k) (.par c1 c2)) := by
      have hint := (PROPEqv.interchange (hasType_idN k) (hasType_idN k)
        (.par h1 (hasType_idN n2)) (.par (hasType_idN n1) h2)).symm
      exact .trans hint (.par_cong (.id_left (hasType_idN k)) hmid)
    have hint3 := (PROPEqv.interchange (.par (hasType_idN k) (.par h1 (hasType_idN n2)))
      (.par (hasType_idN k) (.par (hasType_idN n1) h2)) (hasType_idN l) (hasType_idN l)).symm
    exact .trans hint3 (.par_cong hmid2 (.id_left (hasType_idN l)))
  have hn_a : k + n1 + n2 + l = 2 := by omega
  have hn_b : k + n1 + (n2 + l) = 2 := by omega
  have hn_c : k + (n1 + n2) + l = 2 := by omega
  exact .trans (.seq_cong (hn_b ▸ hL2) (hn_a ▸ hL1)) (hn_c ▸ hSeq)

/-- Semantic preservation of `E2kl` on `place 2 k m c` for all `k + m + l = 2`! -/
theorem E2kl_sound {k m l : ℕ} (hkl : k + m + l = 2) {c : Circ} (hc : HasType c m) :
    GenG.evalWord (E2kl k l c) = evalMat (place 2 k m c) 2 := by
  induction hc generalizing k l with
  | empty =>
    rw [(prop_place2_empty (by omega)).evalMat_eq, evalMat_idN]; rfl
  | id1 =>
    rw [(prop_place2_id1 (by omega)).evalMat_eq, evalMat_idN]; rfl
  | swap =>
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk hl
    have hpe : PROPEqv 2 (place 2 0 2 .swap) .swap := by
      unfold place
      exact .trans (.empty_right (.par .empty .swap)) (.empty_left .swap)
    rw [hpe.evalMat_eq]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [E2kl, GenG.evalWord, GenG.toMat, evalMat, QMat.matSwap]
  | H =>
    have hcase : (k = 1 ∧ l = 0) ∨ (k = 0 ∧ l = 1) := by omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [(prop_place2_right1 .H).evalMat_eq, evalMat_par .id1 .H]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [E2kl, GenG.evalWord, Matrix.mul_apply, Fin.sum_univ_four, GenG.toMat,
          evalMat, QMat.kron, Matrix.one_apply, QMat.matId1, QMat.matH, QSqrt2.invSqrt2]
    · rw [(prop_place2_left1 .H).evalMat_eq, evalMat_par .H .id1]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [E2kl, GenG.evalWord, Matrix.mul_apply, Fin.sum_univ_four, GenG.toMat,
          evalMat, QMat.kron, Matrix.one_apply, QMat.matId1, QMat.matH, QSqrt2.invSqrt2]
  | Z =>
    have hcase : (k = 1 ∧ l = 0) ∨ (k = 0 ∧ l = 1) := by omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [(prop_place2_right1 .Z).evalMat_eq, evalMat_par .id1 .Z]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [E2kl, GenG.evalWord, Matrix.mul_apply, GenG.toMat,
          evalMat, QMat.kron, Matrix.one_apply, QMat.matId1, QMat.matZ]
    · rw [(prop_place2_left1 .Z).evalMat_eq, evalMat_par .Z .id1]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [E2kl, GenG.evalWord, Matrix.mul_apply, GenG.toMat,
          evalMat, QMat.kron, Matrix.one_apply, QMat.matId1, QMat.matZ]
  | CZ =>
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk hl
    have hpe : PROPEqv 2 (place 2 0 2 .CZ) .CZ := by
      unfold place
      exact .trans (.empty_right (.par .empty .CZ)) (.empty_left .CZ)
    rw [hpe.evalMat_eq]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [E2kl, GenG.evalWord, GenG.toMat, evalMat, QMat.matCZ]
  | CH =>
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk hl
    have hpe : PROPEqv 2 (place 2 0 2 .CH) .CH := by
      unfold place
      exact .trans (.empty_right (.par .empty .CH)) (.empty_left .CH)
    rw [hpe.evalMat_eq]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [E2kl, GenG.evalWord, GenG.toMat, evalMat, QMat.matCH, QSqrt2.invSqrt2]
  | @seq m c2 c1 h2 h1 ih2 ih1 =>
    simp only [E2kl, GenG.evalWord_append, ih2 hkl, ih1 hkl]
    rw [← evalMat_seq, (prop_place2_seq h1 h2 (by omega)).evalMat_eq]
  | @par n1 n2 c1 c2 h1 h2 ih1 ih2 =>
    have ha1 : c1.arity? = some n1 := arity?_eq_some_iff.mpr h1
    have ha2 : c2.arity? = some n2 := arity?_eq_some_iff.mpr h2
    simp only [E2kl, ha1, ha2, Option.getD_some, GenG.evalWord_append]
    rw [ih2 (by omega), ih1 (by omega), ← evalMat_seq]
    exact (prop_place2_par hkl h1 h2).evalMat_eq

/-- Semantic preservation of `E2` (Definition 7.2): `⟦E2(C)⟧ = ⟦C⟧` for all 2-qubit circuits! -/
theorem E2_sound {c : Circ} (hc : HasType c 2) :
    GenG.evalWord (E2 c) = evalMat c 2 := by
  have h := E2kl_sound (k := 0) (m := 2) (l := 0) rfl hc
  have hpe : PROPEqv 2 (place 2 0 2 c) c := by
    unfold place; exact .trans (.empty_right (.par .empty hc)) (.empty_left hc)
  rw [E2, h, hpe.evalMat_eq]

/-! ### Definition 7.3: Two-Qubit Decoding `D : 𝒢_4* → QC^(2)` -/

/-- Definition 7.3 on generators of `𝒢_4` (all 28 generators, page 10). -/
def D2Gen : GenG 4 → Circ
  | .neg a =>
      match a.val with
      | 0 => CZ_both_white
      | 1 => CZ_top_white
      | 2 => CZ_bot_white
      | _ => .CZ
  | .X a b _ =>
      match a.val, b.val with
      | 2, 3 | 3, 2 => CNOT
      | 0, 1 | 1, 0 => CNOT_top_white
      | 0, 2 | 2, 0 => CNOT_up_bot_white
      | 1, 3 | 3, 1 => CNOT_up
      | 1, 2 | 2, 1 => .swap
      | _, _        => chain 2 [.swap, .par X X]  -- {0, 3}
  | .H a b _ =>
      match a.val, b.val with
      | 2, 3 => .CH
      | 0, 1 => CH_top_white
      | 0, 2 => CH_up_bot_white
      | 1, 3 => CH_up
      | 2, 1 => chain 2 [CNOT_up, .CH, CNOT_up]
      | 0, 3 => chain 2 [CNOT_up, CH_top_white, CNOT_up]
      | 3, 2 => chain 2 [.par .id1 X, .CH, .par .id1 X]
      | 1, 0 => chain 2 [.par .id1 X, CH_top_white, .par .id1 X]
      | 2, 0 => chain 2 [.par X .id1, CH_up_bot_white, .par X .id1]
      | 3, 1 => chain 2 [.par X .id1, CH_up, .par X .id1]
      | 1, 2 => chain 2 [CNOT, CH_up, CNOT]
      | _, _ => chain 2 [CNOT_up, .par .id1 X, CH_top_white, .par .id1 X, CNOT_up]  -- (3, 0)

/-- Definition 7.3 monoid homomorphism `D : 𝒢_4* → QC^(2)` (`D(w_1 w_2) = D(w_1) ∘ D(w_2)`). -/
def D2 : WordG 4 → Circ
  | [] => idN 2
  | g :: ws => .seq (D2Gen g) (D2 ws)

lemma hasType_D2Gen (g : GenG 4) : HasType (D2Gen g) 2 := by
  cases g with
  | neg a =>
    fin_cases a
    · exact hasType_CZ_both_white
    · exact hasType_CZ_top_white
    · exact hasType_CZ_bot_white
    · exact .CZ
  | X a b hab =>
    fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
    · exact hasType_CNOT_top_white
    · exact hasType_CNOT_up_bot_white
    · unfold D2Gen chain; exact .seq (.par hasType_X hasType_X) .swap
    · exact hasType_CNOT_top_white
    · exact .swap
    · exact hasType_CNOT_up
    · exact hasType_CNOT_up_bot_white
    · exact .swap
    · exact hasType_CNOT
    · unfold D2Gen chain; exact .seq (.par hasType_X hasType_X) .swap
    · exact hasType_CNOT_up
    · exact hasType_CNOT
  | H a b hab =>
    fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
    · exact hasType_CH_top_white
    · exact hasType_CH_up_bot_white
    · unfold D2Gen chain; exact .seq hasType_CNOT_up (.seq hasType_CH_top_white hasType_CNOT_up)
    · unfold D2Gen chain; exact .seq (.par .id1 hasType_X) (.seq hasType_CH_top_white (.par .id1 hasType_X))
    · unfold D2Gen chain; exact .seq hasType_CNOT (.seq hasType_CH_up hasType_CNOT)
    · exact hasType_CH_up
    · unfold D2Gen chain; exact .seq (.par hasType_X .id1) (.seq hasType_CH_up_bot_white (.par hasType_X .id1))
    · unfold D2Gen chain; exact .seq hasType_CNOT_up (.seq .CH hasType_CNOT_up)
    · exact .CH
    · unfold D2Gen chain
      exact .seq hasType_CNOT_up (.seq (.par .id1 hasType_X)
        (.seq hasType_CH_top_white (.seq (.par .id1 hasType_X) hasType_CNOT_up)))
    · unfold D2Gen chain; exact .seq (.par hasType_X .id1) (.seq hasType_CH_up (.par hasType_X .id1))
    · unfold D2Gen chain; exact .seq (.par .id1 hasType_X) (.seq .CH (.par .id1 hasType_X))

lemma hasType_D2 (w : WordG 4) : HasType (D2 w) 2 := by
  induction w with
  | nil => exact hasType_idN 2
  | cons g ws ih => exact .seq (hasType_D2Gen g) ih

/-- `D2` is a monoid homomorphism modulo PROP `(a), (b)`: `D2 (u ++ v) = D2 u ∘ D2 v`. -/
lemma D2_append (u v : WordG 4) : PROPEqv 2 (D2 (u ++ v)) (.seq (D2 u) (D2 v)) := by
  induction u with
  | nil => exact (PROPEqv.id_left (hasType_D2 v)).symm
  | cons g us ih =>
    simp only [List.cons_append, D2]
    exact .trans (.seq_cong ih (.refl (hasType_D2Gen g)))
      (.symm (.seq_assoc (hasType_D2 v) (hasType_D2 us) (hasType_D2Gen g)))

/-! ### Exact Matrix Semantics of `D2` (All 28 Generators Verified Over `ℚ(√2)`) -/

private lemma evalMat_par_id1_X : evalMat (.par .id1 X) 2 =
    Matrix.of (fun r c : Fin (2 ^ 2) => if r.val / 2 = c.val / 2 ∧ r.val % 2 ≠ c.val % 2 then (1 : QSqrt2) else 0) := by
  rw [evalMat_par .id1 hasType_X, evalMat_X]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [evalMat, QMat.kron, Matrix.one_apply, QMat.matId1, matX]

private lemma evalMat_par_X_id1 : evalMat (.par X .id1) 2 =
    Matrix.of (fun r c : Fin (2 ^ 2) => if r.val / 2 ≠ c.val / 2 ∧ r.val % 2 = c.val % 2 then (1 : QSqrt2) else 0) := by
  rw [evalMat_par hasType_X .id1, evalMat_X]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [evalMat, QMat.kron, Matrix.one_apply, QMat.matId1, matX]

private lemma evalMat_CNOT : evalMat CNOT 2 = (GenG.X (2 : Fin 4) 3 (by decide)).toMat := by
  have hh : evalMat (.par .id1 .H) 2 = QMat.kron (1 : QMat 1) QMat.matH := by
    simpa [evalMat, QMat.matId1] using evalMat_par .id1 .H
  simp only [CNOT, chain, List.foldl, evalMat_seq, hh]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.kron, Matrix.one_apply,
          QMat.matH, QMat.matCZ, GenG.toMat, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

private lemma evalMat_CNOT_up : evalMat CNOT_up 2 = (GenG.X (1 : Fin 4) 3 (by decide)).toMat := by
  simp only [CNOT_up, chain, List.foldl, evalMat_seq, evalMat_CNOT]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.matSwap, GenG.toMat]

private lemma evalMat_CH_up : evalMat CH_up 2 = (GenG.H (1 : Fin 4) 3 (by decide)).toMat := by
  simp only [CH_up, chain, List.foldl, evalMat_seq]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.matSwap, QMat.matCH,
          GenG.toMat, QSqrt2.invSqrt2]

private lemma evalMat_CH_up_bot_white :
    evalMat CH_up_bot_white 2 = (GenG.H (0 : Fin 4) 2 (by decide)).toMat := by
  simp only [CH_up_bot_white, chain, List.foldl, evalMat_seq, evalMat_par_id1_X, evalMat_CH_up]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, GenG.toMat, QSqrt2.invSqrt2]

private lemma D2Gen_sound_neg (a : Fin 4) : evalMat (D2Gen (.neg a)) 2 = (GenG.neg a).toMat := by
  fin_cases a
  · have hxx : evalMat (.par X X) 2 = QMat.kron matX matX := by
      rw [evalMat_par hasType_X hasType_X, evalMat_X]
    simp only [D2Gen, CZ_both_white, chain, List.foldl, evalMat_seq, hxx]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.kron, matX, QMat.matCZ, GenG.toMat]
  · simp only [D2Gen, evalMat_CZ_top_white]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [matCZTopWhite, GenG.toMat]
  · simp only [D2Gen, CZ_bot_white, chain, List.foldl, evalMat_seq, evalMat_par_id1_X]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.matCZ, GenG.toMat]
  · apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [D2Gen, evalMat, QMat.matCZ, GenG.toMat]

private lemma D2Gen_sound_X (a b : Fin 4) (hab : a ≠ b) :
    evalMat (D2Gen (.X a b hab)) 2 = (GenG.X a b hab).toMat := by
  have h10 : evalMat CNOT_top_white 2 = (GenG.X (0 : Fin 4) 1 (by decide)).toMat := by
    simp only [CNOT_top_white, chain, List.foldl, evalMat_seq, evalMat_par_X_id1, evalMat_CNOT]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, GenG.toMat]
  have h02 : evalMat CNOT_up_bot_white 2 = (GenG.X (0 : Fin 4) 2 (by decide)).toMat := by
    simp only [CNOT_up_bot_white, chain, List.foldl, evalMat_seq, evalMat_par_id1_X, evalMat_CNOT_up]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, GenG.toMat]
  have h03 : evalMat (chain 2 [.swap, .par X X]) 2 = (GenG.X (0 : Fin 4) 3 (by decide)).toMat := by
    have hxx : evalMat (.par X X) 2 = QMat.kron matX matX := by
      rw [evalMat_par hasType_X hasType_X, evalMat_X]
    simp only [chain, List.foldl, evalMat_seq, hxx]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.kron, matX, QMat.matSwap, GenG.toMat]
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  · exact h10
  · exact h02
  · exact h03
  · change CNOT_top_white.evalMat 2 = _; rw [h10]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [GenG.toMat]
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [D2Gen, evalMat, QMat.matSwap, GenG.toMat]
  · exact evalMat_CNOT_up
  · change CNOT_up_bot_white.evalMat 2 = _; rw [h02]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [GenG.toMat]
  · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [D2Gen, evalMat, QMat.matSwap, GenG.toMat]
  · exact evalMat_CNOT
  · change (chain 2 [.swap, .par X X]).evalMat 2 = _; rw [h03]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [GenG.toMat]
  · change CNOT_up.evalMat 2 = _; rw [evalMat_CNOT_up]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [GenG.toMat]
  · change CNOT.evalMat 2 = _; rw [evalMat_CNOT]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [GenG.toMat]

private lemma D2Gen_sound_H_0 (b : Fin 4) (hab : (0 : Fin 4) ≠ b) :
    evalMat (D2Gen (.H 0 b hab)) 2 = (GenG.H (0 : Fin 4) b hab).toMat := by
  fin_cases b
  · exact absurd rfl hab
  · change CH_top_white.evalMat 2 = _; rw [evalMat_CH_top_white]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matCHTopWhite, GenG.toMat]
  · exact evalMat_CH_up_bot_white
  · change (chain 2 [CNOT_up, CH_top_white, CNOT_up]).evalMat 2 = _
    simp only [chain, List.foldl, evalMat_seq, evalMat_CNOT_up, evalMat_CH_top_white]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, matCHTopWhite, GenG.toMat]

private lemma D2Gen_sound_H_10 :
    evalMat (chain 2 [.par .id1 X, CH_top_white, .par .id1 X]) 2 =
      (GenG.H (1 : Fin 4) 0 (by decide)).toMat := by
  simp only [chain, List.foldl, evalMat_seq, evalMat_par_id1_X, evalMat_CH_top_white]
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, matCHTopWhite, GenG.toMat]

private lemma D2Gen_sound_H_1 (b : Fin 4) (hab : (1 : Fin 4) ≠ b) :
    evalMat (D2Gen (.H 1 b hab)) 2 = (GenG.H (1 : Fin 4) b hab).toMat := by
  fin_cases b
  · exact D2Gen_sound_H_10
  · exact absurd rfl hab
  · change (chain 2 [CNOT, CH_up, CNOT]).evalMat 2 = _
    simp only [chain, List.foldl, evalMat_seq, evalMat_CNOT, evalMat_CH_up]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, GenG.toMat]
  · exact evalMat_CH_up

private lemma D2Gen_sound_H_2 (b : Fin 4) (hab : (2 : Fin 4) ≠ b) :
    evalMat (D2Gen (.H 2 b hab)) 2 = (GenG.H (2 : Fin 4) b hab).toMat := by
  fin_cases b
  · change (chain 2 [.par X .id1, CH_up_bot_white, .par X .id1]).evalMat 2 = _
    simp only [chain, List.foldl, evalMat_seq, evalMat_par_X_id1, evalMat_CH_up_bot_white]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, GenG.toMat]
  · change (chain 2 [CNOT_up, .CH, CNOT_up]).evalMat 2 = _
    simp only [chain, List.foldl, evalMat_seq, evalMat_CNOT_up]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.matCH, GenG.toMat]
  · exact absurd rfl hab
  · change Circ.CH.evalMat 2 = _
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [evalMat, QMat.matCH, GenG.toMat]

private lemma D2Gen_sound_H_3 (b : Fin 4) (hab : (3 : Fin 4) ≠ b) :
    evalMat (D2Gen (.H 3 b hab)) 2 = (GenG.H (3 : Fin 4) b hab).toMat := by
  fin_cases b
  · change (chain 2 [CNOT_up, .par .id1 X, CH_top_white, .par .id1 X, CNOT_up]).evalMat 2 = _
    simp only [chain, List.foldl, evalMat_seq, evalMat_CNOT_up]
    have hassoc :
        (GenG.X (1 : Fin 4) 3 (by decide)).toMat *
          (evalMat (.par .id1 X) 2 * (evalMat CH_top_white 2 *
            (evalMat (.par .id1 X) 2 * (GenG.X 1 3 (by decide)).toMat))) =
        (GenG.X 1 3 (by decide)).toMat *
          ((evalMat (.par .id1 X) 2 * (evalMat CH_top_white 2 * evalMat (.par .id1 X) 2)) *
            (GenG.X 1 3 (by decide)).toMat) := by simp only [Matrix.mul_assoc]
    rw [hassoc]
    have hmid' : evalMat (.par .id1 X) 2 * (evalMat CH_top_white 2 * evalMat (.par .id1 X) 2) =
        (GenG.H (1 : Fin 4) 0 (by decide)).toMat := by
      simpa [chain, List.foldl, evalMat_seq] using D2Gen_sound_H_10
    rw [hmid']
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, GenG.toMat]
  · change (chain 2 [.par X .id1, CH_up, .par X .id1]).evalMat 2 = _
    simp only [chain, List.foldl, evalMat_seq, evalMat_par_X_id1, evalMat_CH_up]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, GenG.toMat]
  · change (chain 2 [.par .id1 X, .CH, .par .id1 X]).evalMat 2 = _
    simp only [chain, List.foldl, evalMat_seq, evalMat_par_id1_X]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [evalMat, Matrix.mul_apply, Fin.sum_univ_four, QMat.matCH, GenG.toMat]
  · exact absurd rfl hab

private lemma D2Gen_sound_H (a b : Fin 4) (hab : a ≠ b) :
    evalMat (D2Gen (.H a b hab)) 2 = (GenG.H a b hab).toMat := by
  fin_cases a
  · exact D2Gen_sound_H_0 b hab
  · exact D2Gen_sound_H_1 b hab
  · exact D2Gen_sound_H_2 b hab
  · exact D2Gen_sound_H_3 b hab

/-- Exact semantic correctness of `D2Gen` on ALL 28 generators of `𝒢_4` (Definition 7.3)! -/
theorem D2Gen_sound (g : GenG 4) : evalMat (D2Gen g) 2 = g.toMat := by
  cases g with
  | neg a => exact D2Gen_sound_neg a
  | X a b hab => exact D2Gen_sound_X a b hab
  | H a b hab => exact D2Gen_sound_H a b hab

/-- Semantic preservation of `D2` (Definition 7.3): `⟦D2(w)⟧ = ⟦w⟧` for ALL `w : WordG 4`! -/
theorem D2_sound (w : WordG 4) : evalMat (D2 w) 2 = GenG.evalWord w := by
  induction w with
  | nil => simp [D2, evalMat_idN, GenG.evalWord]
  | cons g ws ih =>
    simp only [D2, evalMat_seq, D2Gen_sound, ih, GenG.evalWord]

/-- **Lemma 4.7 (`n = 2` Expressiveness)**: Every matrix generated by `𝒢_4*` is represented by
a 2-qubit Real-Clifford+CH circuit (namely `D2 w`). -/
theorem lemma_4_7_two_qubit (w : WordG 4) :
    ∃ c : Circ, HasType c 2 ∧ evalMat c 2 = GenG.evalWord w :=
  ⟨D2 w, hasType_D2 w, D2_sound w⟩

/-! ### Lemma 7.4 (`QC ⊢ D2(E2(C')) = C`, Appendix C.1) — PROVED WITH ZERO `sorry`s! -/

/-- Helper: `sigma 1 = swap` in PROP (`sigma 1 = (swap ⊗ empty) ∘ (id1 ⊗ id1)`). -/
private lemma prop_sigma1_eq_swap : PROPEqv 2 (sigma 1) .swap := by
  simp only [sigma, idN]
  have h1 : PROPEqv 2 (.par .swap .empty) .swap := .empty_right .swap
  have h2 : PROPEqv 2 (.par .id1 .id1) (idN 2) := prop_idN_two.symm
  exact .trans (.seq_cong h2 h1) (.id_right .swap)

/-- Helper: `swap ∘ (c ⊗ id1) = (id1 ⊗ c) ∘ swap` in PROP. -/
private lemma prop_swap_nat1 {c : Circ} (hc : HasType c 1) :
    PROPEqv 2 (.seq .swap (.par c .id1)) (.seq (.par .id1 c) .swap) := by
  have hnat : PROPEqv 2 (.seq (sigma 1) (.par c .id1)) (.seq (.par .id1 c) (sigma 1)) :=
    PROPEqv.swap_nat hc
  exact .trans (.seq_cong (.refl (.par hc .id1)) prop_sigma1_eq_swap.symm)
    (.trans hnat (.seq_cong prop_sigma1_eq_swap (.refl (.par .id1 hc))))

/-- Helper: `swap ∘ (id1 ⊗ c) ∘ swap = c ⊗ id1` in PROP (`QCEqv`). -/
private lemma prop_swap_conj_right {c : Circ} (hc : HasType c 1) :
    PROPEqv 2 (.seq .swap (.seq (.par .id1 c) .swap)) (.par c .id1) := by
  have hnat := prop_swap_nat1 hc
  have h1 : PROPEqv 2 (.seq .swap (.seq (.par .id1 c) .swap))
                      (.seq .swap (.seq .swap (.par c .id1))) :=
    .seq_cong hnat.symm (.refl .swap)
  have h2 : PROPEqv 2 (.seq .swap (.seq .swap (.par c .id1)))
                      (.seq (.seq .swap .swap) (.par c .id1)) :=
    (PROPEqv.seq_assoc (.par hc .id1) .swap .swap).symm
  have h3 : PROPEqv 2 (.seq (.seq .swap .swap) (.par c .id1))
                      (.seq (idN 2) (.par c .id1)) :=
    .seq_cong (.refl (.par hc .id1)) prop_swap_invol_idN2
  exact .trans h1 (.trans h2 (.trans h3 (.id_left (.par hc .id1))))

/-- Helper: `swap ∘ (c ⊗ id1) ∘ swap = id1 ⊗ c` in PROP. -/
private lemma prop_swap_conj_left {c : Circ} (hc : HasType c 1) :
    PROPEqv 2 (.seq .swap (.seq (.par c .id1) .swap)) (.par .id1 c) := by
  have hnat := prop_swap_nat1 hc
  have h1 : PROPEqv 2 (.seq .swap (.seq (.par c .id1) .swap))
                      (.seq (.seq .swap (.par c .id1)) .swap) :=
    (PROPEqv.seq_assoc .swap (.par hc .id1) .swap).symm
  have h2 : PROPEqv 2 (.seq (.seq .swap (.par c .id1)) .swap)
                      (.seq (.seq (.par .id1 c) .swap) .swap) :=
    .seq_cong (.refl .swap) hnat
  have h3 : PROPEqv 2 (.seq (.seq (.par .id1 c) .swap) .swap)
                      (.seq (.par .id1 c) (.seq .swap .swap)) :=
    .seq_assoc .swap .swap (.par .id1 hc)
  have h4 : PROPEqv 2 (.seq (.par .id1 c) (.seq .swap .swap))
                      (.seq (.par .id1 c) (idN 2)) :=
    .seq_cong prop_swap_invol_idN2 (.refl (.par .id1 hc))
  exact .trans h1 (.trans h2 (.trans h3 (.trans h4 (.id_right (.par .id1 hc)))))

/-- Helper: `swap ∘ CZ_top_white ∘ swap = CZ_bot_white` in `QCEqv` (via Eq (9) and PROP). -/
private lemma qc_swap_CZ_top_white :
    QCEqv 2 (.seq .swap (.seq CZ_top_white .swap)) CZ_bot_white := by
  have hsw_CZ : QCEqv 2 (.seq .swap (.seq .CZ .swap)) .CZ := by
    have h9 : QCEqv 2 (.seq .swap .CZ) (.seq .CZ .swap) := by simpa [chain] using QCEqv.eq9
    have h1 : QCEqv 2 (.seq .swap (.seq .CZ .swap)) (.seq (.seq .swap .CZ) .swap) :=
      .prop (.symm (.seq_assoc .swap .CZ .swap))
    have h2 : QCEqv 2 (.seq (.seq .swap .CZ) .swap) (.seq (.seq .CZ .swap) .swap) :=
      .seq_cong (.refl .swap) h9
    have h3 : QCEqv 2 (.seq (.seq .CZ .swap) .swap) (.seq .CZ (.seq .swap .swap)) :=
      .prop (.seq_assoc .swap .swap .CZ)
    have h4 : QCEqv 2 (.seq .CZ (.seq .swap .swap)) .CZ :=
      .trans (.seq_cong (.prop prop_swap_invol_idN2) (.refl .CZ)) (.prop (.id_right .CZ))
    exact .trans h1 (.trans h2 (.trans h3 h4))
  have hsw_X : QCEqv 2 (.seq .swap (.seq (.par X .id1) .swap)) (.par .id1 X) :=
    .prop (prop_swap_conj_left hasType_X)
  have hsplit : QCEqv 2
      (.seq (.seq .swap (.seq (.par X .id1) .swap))
        (.seq (.seq .swap (.seq .CZ .swap)) (.seq .swap (.seq (.par X .id1) .swap))))
      (.seq .swap (.seq CZ_top_white .swap)) := by
    unfold CZ_top_white chain; simp only [List.foldl]
    have hX := HasType.par hasType_X .id1
    have hsw2 : QCEqv 2 (.seq .swap .swap) (idN 2) := .prop prop_swap_invol_idN2
    have hA : QCEqv 2
        (.seq (.seq .swap (.seq (.par X .id1) .swap))
          (.seq (.seq .swap (.seq .CZ .swap)) (.seq .swap (.seq (.par X .id1) .swap))))
        (.seq .swap (.seq (.par X .id1) (.seq (.seq .swap .swap)
          (.seq .CZ (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap)))))) := by
      refine .prop ?_
      have r1 : PROPEqv 2
          (.seq (.seq .swap (.seq .CZ .swap)) (.seq .swap (.seq (.par X .id1) .swap)))
          (.seq .swap (.seq .CZ (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap)))) := by
        have p1 := PROPEqv.seq_assoc (.seq .swap (.seq hX .swap)) (.seq .CZ .swap) .swap
        have p2 := PROPEqv.seq_assoc (.seq .swap (.seq hX .swap)) .swap .CZ
        have p3 := (PROPEqv.seq_assoc (.seq hX .swap) .swap .swap).symm
        exact .trans p1 (.seq_cong (.trans p2 (.seq_cong p3 (.refl .CZ))) (.refl .swap))
      have r2 : PROPEqv 2
          (.seq (.seq .swap (.seq (.par X .id1) .swap))
            (.seq .swap (.seq .CZ (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap)))))
          (.seq .swap (.seq (.par X .id1) (.seq (.seq .swap .swap)
            (.seq .CZ (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap)))))) := by
        let T : Circ := .seq .CZ (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap))
        have hT : HasType T 2 := .seq .CZ (.seq (.seq .swap .swap) (.seq hX .swap))
        have p1 := PROPEqv.seq_assoc (.seq .swap hT) (.seq hX .swap) .swap
        have p2 := PROPEqv.seq_assoc (.seq .swap hT) .swap hX
        have p3 := (PROPEqv.seq_assoc hT .swap .swap).symm
        exact .trans p1 (.seq_cong (.trans p2 (.seq_cong p3 (.refl hX))) (.refl .swap))
      exact .trans (.seq_cong r1 (.refl (.seq .swap (.seq hX .swap)))) r2
    have hB : QCEqv 2
        (.seq .swap (.seq (.par X .id1) (.seq (.seq .swap .swap)
          (.seq .CZ (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap))))))
        (.seq .swap (.seq (.par X .id1) (.seq .CZ (.seq (.par X .id1) .swap)))) := by
      have c1 : QCEqv 2 (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap))
                        (.seq (.par X .id1) .swap) :=
        .trans (.seq_cong (.refl (.seq hX .swap)) hsw2) (.prop (.id_left (.seq hX .swap)))
      have c2 : QCEqv 2 (.seq (.seq .swap .swap) (.seq .CZ (.seq (.par X .id1) .swap)))
                        (.seq .CZ (.seq (.par X .id1) .swap)) :=
        .trans (.seq_cong (.refl (.seq .CZ (.seq hX .swap))) hsw2) (.prop (.id_left (.seq .CZ (.seq hX .swap))))
      exact .seq_cong (.seq_cong (.trans (.seq_cong (.seq_cong c1 (.refl .CZ)) (.refl (.seq .swap .swap))) c2) (.refl hX)) (.refl .swap)
    have hC : PROPEqv 2
        (.seq .swap (.seq (.par X .id1) (.seq .CZ (.seq (.par X .id1) .swap))))
        (.seq .swap (.seq (.seq (.par X .id1) (.seq .CZ (.par X .id1))) .swap)) := by
      have p1 := (PROPEqv.seq_assoc .swap hX .CZ).symm
      have p2 := (PROPEqv.seq_assoc .swap (.seq .CZ hX) hX).symm
      exact .seq_cong (.trans (.seq_cong p1 (.refl hX)) p2) (.refl .swap)
    exact .trans hA (.trans hB (.prop hC))
  have hRHS : QCEqv 2
      (.seq (.seq .swap (.seq (.par X .id1) .swap))
        (.seq (.seq .swap (.seq .CZ .swap)) (.seq .swap (.seq (.par X .id1) .swap))))
      CZ_bot_white := by
    unfold CZ_bot_white chain; simp only [List.foldl]
    exact .seq_cong (.seq_cong hsw_X hsw_CZ) hsw_X
  exact .trans hsplit.symm hRHS

/-- Derived 2-qubit equation: `CZ_bot_white ∘ CZ = Z ⊗ id1` (conjugate of Eq (6) by `swap`)! -/
lemma qc_eq6_bot : QCEqv 2 (.seq CZ_bot_white .CZ) (.par .Z .id1) := by
  have hsw_CZ : QCEqv 2 (.seq .swap (.seq .CZ .swap)) .CZ := by
    have h9 : QCEqv 2 (.seq .swap .CZ) (.seq .CZ .swap) := by simpa [chain] using QCEqv.eq9
    exact .trans (.prop (.symm (.seq_assoc .swap .CZ .swap)))
      (.trans (.seq_cong (.refl .swap) h9)
        (.trans (.prop (.seq_assoc .swap .swap .CZ))
          (.trans (.seq_cong (.prop prop_swap_invol_idN2) (.refl .CZ)) (.prop (.id_right .CZ)))))
  have h6 : QCEqv 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by
    simpa [chain] using QCEqv.eq6
  have hL : QCEqv 2 (.seq CZ_bot_white .CZ)
      (.seq .swap (.seq (.seq CZ_top_white .CZ) .swap)) := by
    have h1 := QCEqv.seq_cong hsw_CZ.symm qc_swap_CZ_top_white.symm
    have h2 : PROPEqv 2
        (.seq (.seq .swap (.seq CZ_top_white .swap)) (.seq .swap (.seq .CZ .swap)))
        (.seq .swap (.seq (.seq CZ_top_white (.seq (.seq .swap .swap) .CZ)) .swap)) := by
      have p1 := PROPEqv.seq_assoc (.seq .swap (.seq .CZ .swap)) (.seq hasType_CZ_top_white .swap) .swap
      have p2 := PROPEqv.seq_assoc (.seq .swap (.seq .CZ .swap)) .swap hasType_CZ_top_white
      have p3 := (PROPEqv.seq_assoc (.seq .CZ .swap) .swap .swap).symm
      have p4 := (PROPEqv.seq_assoc .swap .CZ (.seq .swap .swap)).symm
      have p5 := (PROPEqv.seq_assoc .swap (.seq (.seq .swap .swap) .CZ) hasType_CZ_top_white).symm
      exact .trans p1 (.seq_cong (.trans p2 (.trans (.seq_cong (.trans p3 p4) (.refl hasType_CZ_top_white)) p5)) (.refl .swap))
    have h3 : QCEqv 2 (.seq (.seq .swap .swap) .CZ) .CZ :=
      .trans (.seq_cong (.refl .CZ) (.prop prop_swap_invol_idN2)) (.prop (.id_left .CZ))
    exact .trans h1 (.trans (.prop h2)
      (.seq_cong (.seq_cong (.refl .swap) (.seq_cong h3 (.refl hasType_CZ_top_white))) (.refl .swap)))
  have hR : QCEqv 2 (.seq .swap (.seq (.seq CZ_top_white .CZ) .swap)) (.par .Z .id1) :=
    .trans (.seq_cong (.seq_cong (.refl .swap) h6) (.refl .swap)) (.prop (prop_swap_conj_right .Z))
  exact .trans hL hR

/-- Helper: `swap ∘ CH_top_white ∘ swap = CH_up_bot_white` in `QCEqv` (pure PROP!). -/
private lemma qc_swap_CH_top_white :
    QCEqv 2 (.seq .swap (.seq CH_top_white .swap)) CH_up_bot_white := by
  have hsw_X : QCEqv 2 (.seq .swap (.seq (.par X .id1) .swap)) (.par .id1 X) :=
    .prop (prop_swap_conj_left hasType_X)
  have hsw_CH : QCEqv 2 (.seq .swap (.seq .CH .swap)) CH_up := by
    unfold CH_up chain; exact .refl (.seq .swap (.seq .CH .swap))
  have hsplit : QCEqv 2
      (.seq (.seq .swap (.seq (.par X .id1) .swap))
        (.seq (.seq .swap (.seq .CH .swap)) (.seq .swap (.seq (.par X .id1) .swap))))
      (.seq .swap (.seq CH_top_white .swap)) := by
    unfold CH_top_white chain; simp only [List.foldl]
    have hX := HasType.par hasType_X .id1
    have hsw2 : QCEqv 2 (.seq .swap .swap) (idN 2) := .prop prop_swap_invol_idN2
    have r1 : PROPEqv 2
        (.seq (.seq .swap (.seq .CH .swap)) (.seq .swap (.seq (.par X .id1) .swap)))
        (.seq .swap (.seq .CH (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap)))) := by
      have p1 := PROPEqv.seq_assoc (.seq .swap (.seq hX .swap)) (.seq .CH .swap) .swap
      have p2 := PROPEqv.seq_assoc (.seq .swap (.seq hX .swap)) .swap .CH
      have p3 := (PROPEqv.seq_assoc (.seq hX .swap) .swap .swap).symm
      exact .trans p1 (.seq_cong (.trans p2 (.seq_cong p3 (.refl .CH))) (.refl .swap))
    have r2 : PROPEqv 2
        (.seq (.seq .swap (.seq (.par X .id1) .swap))
          (.seq .swap (.seq .CH (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap)))))
        (.seq .swap (.seq (.par X .id1) (.seq (.seq .swap .swap)
          (.seq .CH (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap)))))) := by
      let T : Circ := .seq .CH (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap))
      have hT : HasType T 2 := .seq .CH (.seq (.seq .swap .swap) (.seq hX .swap))
      have p1 := PROPEqv.seq_assoc (.seq .swap hT) (.seq hX .swap) .swap
      have p2 := PROPEqv.seq_assoc (.seq .swap hT) .swap hX
      have p3 := (PROPEqv.seq_assoc hT .swap .swap).symm
      exact .trans p1 (.seq_cong (.trans p2 (.seq_cong p3 (.refl hX))) (.refl .swap))
    have hA : QCEqv 2 _ _ := .prop (.trans (.seq_cong r1 (.refl (.seq .swap (.seq hX .swap)))) r2)
    have hB : QCEqv 2
        (.seq .swap (.seq (.par X .id1) (.seq (.seq .swap .swap)
          (.seq .CH (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap))))))
        (.seq .swap (.seq (.par X .id1) (.seq .CH (.seq (.par X .id1) .swap)))) := by
      have c1 : QCEqv 2 (.seq (.seq .swap .swap) (.seq (.par X .id1) .swap))
                        (.seq (.par X .id1) .swap) :=
        .trans (.seq_cong (.refl (.seq hX .swap)) hsw2) (.prop (.id_left (.seq hX .swap)))
      have c2 : QCEqv 2 (.seq (.seq .swap .swap) (.seq .CH (.seq (.par X .id1) .swap)))
                        (.seq .CH (.seq (.par X .id1) .swap)) :=
        .trans (.seq_cong (.refl (.seq .CH (.seq hX .swap))) hsw2) (.prop (.id_left (.seq .CH (.seq hX .swap))))
      exact .seq_cong (.seq_cong (.trans (.seq_cong (.seq_cong c1 (.refl .CH)) (.refl (.seq .swap .swap))) c2) (.refl hX)) (.refl .swap)
    have hC : PROPEqv 2
        (.seq .swap (.seq (.par X .id1) (.seq .CH (.seq (.par X .id1) .swap))))
        (.seq .swap (.seq (.seq (.par X .id1) (.seq .CH (.par X .id1))) .swap)) := by
      have p1 := (PROPEqv.seq_assoc .swap hX .CH).symm
      have p2 := (PROPEqv.seq_assoc .swap (.seq .CH hX) hX).symm
      exact .seq_cong (.trans (.seq_cong p1 (.refl hX)) p2) (.refl .swap)
    exact .trans hA (.trans hB (.prop hC))
  have hRHS : QCEqv 2
      (.seq (.seq .swap (.seq (.par X .id1) .swap))
        (.seq (.seq .swap (.seq .CH .swap)) (.seq .swap (.seq (.par X .id1) .swap))))
      CH_up_bot_white := by
    unfold CH_up_bot_white chain; simp only [List.foldl]
    exact .seq_cong (.seq_cong hsw_X hsw_CH) hsw_X
  exact .trans hsplit.symm hRHS

/-- Derived 2-qubit equation: `CH_up_bot_white ∘ CH_up = H ⊗ id1` (conjugate of Eq (7) by `swap`)! -/
lemma qc_eq7_bot : QCEqv 2 (.seq CH_up_bot_white CH_up) (.par .H .id1) := by
  have h7 : QCEqv 2 (.seq CH_top_white .CH) (.par .id1 .H) := by
    simpa [chain] using QCEqv.eq7
  have hL : QCEqv 2 (.seq CH_up_bot_white CH_up)
      (.seq .swap (.seq (.seq CH_top_white .CH) .swap)) := by
    have hsw_CH : QCEqv 2 (.seq .swap (.seq .CH .swap)) CH_up := by
      unfold CH_up chain; exact .refl (.seq .swap (.seq .CH .swap))
    have h1 := QCEqv.seq_cong hsw_CH.symm qc_swap_CH_top_white.symm
    have h2 : PROPEqv 2
        (.seq (.seq .swap (.seq CH_top_white .swap)) (.seq .swap (.seq .CH .swap)))
        (.seq .swap (.seq (.seq CH_top_white (.seq (.seq .swap .swap) .CH)) .swap)) := by
      have p1 := PROPEqv.seq_assoc (.seq .swap (.seq .CH .swap)) (.seq hasType_CH_top_white .swap) .swap
      have p2 := PROPEqv.seq_assoc (.seq .swap (.seq .CH .swap)) .swap hasType_CH_top_white
      have p3 := (PROPEqv.seq_assoc (.seq .CH .swap) .swap .swap).symm
      have p4 := (PROPEqv.seq_assoc .swap .CH (.seq .swap .swap)).symm
      have p5 := (PROPEqv.seq_assoc .swap (.seq (.seq .swap .swap) .CH) hasType_CH_top_white).symm
      exact .trans p1 (.seq_cong (.trans p2 (.trans (.seq_cong (.trans p3 p4) (.refl hasType_CH_top_white)) p5)) (.refl .swap))
    have h3 : QCEqv 2 (.seq (.seq .swap .swap) .CH) .CH :=
      .trans (.seq_cong (.refl .CH) (.prop prop_swap_invol_idN2)) (.prop (.id_left .CH))
    exact .trans h1 (.trans (.prop h2)
      (.seq_cong (.seq_cong (.refl .swap) (.seq_cong h3 (.refl hasType_CH_top_white))) (.refl .swap)))
  have hR : QCEqv 2 (.seq .swap (.seq (.seq CH_top_white .CH) .swap)) (.par .H .id1) :=
    .trans (.seq_cong (.seq_cong (.refl .swap) h7) (.refl .swap)) (.prop (prop_swap_conj_right .H))
  exact .trans hL hR

/-- Generalized Lemma 7.4 on `place 2 k m c` for all `k + m + l = 2` (PROVED WITH ZERO `sorry`s!). -/
theorem lemma_7_4_kl {k m l : ℕ} (hkl : k + m + l = 2) {c : Circ} (hc : HasType c m) :
    QCEqv 2 (D2 (E2kl k l c)) (place 2 k m c) := by
  induction hc generalizing k l with
  | empty =>
    exact .prop (prop_place2_empty (by omega)).symm
  | id1 =>
    exact .prop (prop_place2_id1 (by omega)).symm
  | swap =>
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk hl
    simp only [E2kl, D2, D2Gen]
    have hpe : PROPEqv 2 (place 2 0 2 .swap) .swap := by
      unfold place; exact .trans (.empty_right (.par .empty .swap)) (.empty_left .swap)
    exact .prop (.trans (.id_right .swap) hpe.symm)
  | CZ =>
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk hl
    simp only [E2kl, D2, D2Gen]
    have hpe : PROPEqv 2 (place 2 0 2 .CZ) .CZ := by
      unfold place; exact .trans (.empty_right (.par .empty .CZ)) (.empty_left .CZ)
    exact .prop (.trans (.id_right .CZ) hpe.symm)
  | CH =>
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk hl
    simp only [E2kl, D2, D2Gen]
    have hpe : PROPEqv 2 (place 2 0 2 .CH) .CH := by
      unfold place; exact .trans (.empty_right (.par .empty .CH)) (.empty_left .CH)
    exact .prop (.trans (.id_right .CH) hpe.symm)
  | Z =>
    have hcase : (k = 1 ∧ l = 0) ∨ (k = 0 ∧ l = 1) := by omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h6 : QCEqv 2 (.seq CZ_top_white .CZ) (.par .id1 .Z) := by
        simpa [chain] using QCEqv.eq6
      change QCEqv 2 (.seq CZ_top_white (.seq .CZ (idN 2))) (place 2 1 1 .Z)
      exact .trans (.seq_cong (.prop (.id_right .CZ)) (.refl hasType_CZ_top_white))
        (.trans h6 (.prop (prop_place2_right1 .Z).symm))
    · change QCEqv 2 (.seq CZ_bot_white (.seq .CZ (idN 2))) (place 2 0 1 .Z)
      exact .trans (.seq_cong (.prop (.id_right .CZ)) (.refl hasType_CZ_bot_white))
        (.trans qc_eq6_bot (.prop (prop_place2_left1 .Z).symm))
  | H =>
    have hcase : (k = 1 ∧ l = 0) ∨ (k = 0 ∧ l = 1) := by omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h7 : QCEqv 2 (.seq CH_top_white .CH) (.par .id1 .H) := by
        simpa [chain] using QCEqv.eq7
      change QCEqv 2 (.seq CH_top_white (.seq .CH (idN 2))) (place 2 1 1 .H)
      exact .trans (.seq_cong (.prop (.id_right .CH)) (.refl hasType_CH_top_white))
        (.trans h7 (.prop (prop_place2_right1 .H).symm))
    · change QCEqv 2 (.seq CH_up_bot_white (.seq CH_up (idN 2))) (place 2 0 1 .H)
      exact .trans (.seq_cong (.prop (.id_right hasType_CH_up)) (.refl hasType_CH_up_bot_white))
        (.trans qc_eq7_bot (.prop (prop_place2_left1 .H).symm))
  | @seq m c2 c1 h2 h1 ih2 ih1 =>
    simp only [E2kl]
    exact .trans (.prop (D2_append _ _))
      (.trans (.seq_cong (ih1 hkl) (ih2 hkl)) (.prop (prop_place2_seq h1 h2 (by omega))))
  | @par n1 n2 c1 c2 h1 h2 ih1 ih2 =>
    have ha1 : c1.arity? = some n1 := arity?_eq_some_iff.mpr h1
    have ha2 : c2.arity? = some n2 := arity?_eq_some_iff.mpr h2
    simp only [E2kl, ha1, ha2, Option.getD_some]
    exact .trans (.prop (D2_append _ _))
      (.trans (.seq_cong (ih1 (by omega)) (ih2 (by omega))) (.prop (prop_place2_par hkl h1 h2)))

/-- **Lemma 7.4 (PROVED WITH ZERO `sorry`s, Appendix C.1)**:
For any 2-qubit circuit `C` (`HasType C 2`), `QC ⊢ D2(E2(C)) = C`! -/
theorem lemma_7_4 {c : Circ} (hc : HasType c 2) : QCEqv 2 (D2 (E2 c)) c := by
  have hpe : PROPEqv 2 (place 2 0 2 c) c := by
    unfold place; exact .trans (.empty_right (.par .empty hc)) (.empty_left hc)
  exact .trans (lemma_7_4_kl (k := 0) (m := 2) (l := 0) rfl hc) (.prop hpe)

/-! ### Lemma 7.5 (Soundness of `D2` w.r.t. Figure 6) & Lemma 7.6 (2-Qubit Completeness) -/

/-- Direct `QCEqv` proofs of key Appendix C.2 cases of Lemma 7.5 (`(e1)`, `(b4)` for `(1, 2, 3)`,
`(a1)` for `3`, `(a3)` for `(2, 3)`, `(a2)` for `(1, 2)`). -/
lemma lemma_7_5_e1 (b c : Fin 4) (hbc : b ≠ c) :
    QCEqv 2 (D2 [.X c b hbc.symm]) (D2 [.X b c hbc]) := by
  have hgen : D2Gen (.X c b hbc.symm) = D2Gen (.X b c hbc) := by
    fin_cases b <;> fin_cases c <;> first | exact absurd rfl hbc | rfl
  simp only [D2, hgen]
  exact .refl (.seq (hasType_D2Gen _) (hasType_idN 2))

lemma lemma_7_5_a1_3 : QCEqv 2 (D2 [.neg 3, .neg 3]) (D2 []) := by
  simp only [D2, D2Gen]
  have h4 : QCEqv 2 (.seq .CZ .CZ) (idN 2) := by simpa [chain] using QCEqv.eq4
  exact .trans (.seq_cong (.prop (.id_right .CZ)) (.refl .CZ)) h4

lemma lemma_7_5_a3_23 : QCEqv 2 (D2 [.H 2 3 (by decide), .H 2 3 (by decide)]) (D2 []) := by
  simp only [D2, D2Gen]
  have h5 : QCEqv 2 (.seq .CH .CH) (idN 2) := by simpa [chain] using QCEqv.eq5
  exact .trans (.seq_cong (.prop (.id_right .CH)) (.refl .CH)) h5

lemma lemma_7_5_a2_12 : QCEqv 2 (D2 [.X 1 2 (by decide), .X 1 2 (by decide)]) (D2 []) := by
  change QCEqv 2 (.seq .swap (.seq .swap (idN 2))) (idN 2)
  exact .trans (.seq_cong (.prop (.id_right .swap)) (.refl .swap)) (.prop prop_swap_invol_idN2)

lemma lemma_7_5_b4_123 :
    QCEqv 2 (D2 [.neg 1, .H 2 3 (by decide)]) (D2 [.H 2 3 (by decide), .neg 1]) := by
  simp only [D2, D2Gen]
  have h10 : QCEqv 2 (.seq CZ_top_white .CH) (.seq .CH CZ_top_white) := by
    simpa [chain] using QCEqv.eq10
  exact .trans (.seq_cong (.prop (.id_right .CH)) (.refl hasType_CZ_top_white))
    (.trans h10 (.seq_cong (.prop (.symm (.id_right hasType_CZ_top_white))) (.refl .CH)))

/-- Statement of **Lemma 7.5 (Appendix C.2)**:
for all `w1, w2 : WordG 4`, `EqvFig6 w1 w2 → QCEqv 2 (D2 w1) (D2 w2)`.
By Proposition 4.8 and `D2_append`, proving `Lemma7_5` reduces to checking the finite set of
equations of Figure 7 on `N = 4` (`(a1*)`, `(a2)`, `(a3)`, `(b1*)`, `(b4*)`, `(b6*)`, `(c1)`,
`(c5)`, `(d2)`, `(d3*)`, `(e2*)`) in `QCEqv 2`. -/
def Lemma7_5 : Prop :=
  ∀ w1 w2 : WordG 4, GenG.EqvFig6 w1 w2 → QCEqv 2 (D2 w1) (D2 w2)

/-- **Lemma 7.6 (2-Qubit Completeness)** (Section 7.2, page 10 — PROVED WITH ZERO `sorry`s
given Theorem 4.4 and Lemma 7.5):
For any two 2-qubit Real-Clifford+CH circuits `c1, c2`, if `⟦c1⟧ = ⟦c2⟧` then `QC ⊢ c1 = c2`. -/
theorem lemma_7_6_two_qubit_completeness
    (hComp4 : GenG.CompletenessFig6 4)
    (hL75 : Lemma7_5) : CompleteAt 2 := by
  intro c1 c2 h1 h2 hsem
  have hword : GenG.evalWord (E2 c1) = GenG.evalWord (E2 c2) := by
    rw [E2_sound h1, E2_sound h2, hsem]
  have heqv : GenG.EqvFig6 (E2 c1) (E2 c2) := (hComp4 (E2 c1) (E2 c2)).mp hword
  have hD : QCEqv 2 (D2 (E2 c1)) (D2 (E2 c2)) := hL75 (E2 c1) (E2 c2) heqv
  exact .trans (lemma_7_4 h1).symm (.trans hD (lemma_7_4 h2))

end Circ

end RealCliffordCH

end
