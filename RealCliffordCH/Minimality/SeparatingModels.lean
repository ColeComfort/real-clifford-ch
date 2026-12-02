module

public import RealCliffordCH.Circuits.EquationalTheory
public import Mathlib.Tactic

@[expose] public section

/-!
# Machine-Checked Independence Proofs via Separating PROP Models

This module formalizes exact, kernel-checked independence proofs (zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms) for all 11 separated finite axioms of the
Real-Clifford+CH equational theory (both Clément's Figure 4 presentation and the reduced
`P13'` presentation) and all 5 separated axioms of the cancellative presentation `S7 + (Canc)`.

## Architecture
1. **Parameterized Equational Theory** (`AxId`, `QCEqvSet`):
   Models arbitrary subsets `S : AxId → Prop` of axioms (all 18 finite axioms of Figure 4,
   the infinite schema `eq19 k` for `k ≥ 4`, plus the shortened replacements `ax11p` and `ax18p`),
   with optional wire-cancellation rule `(Canc)` controlled by `withCanc : Bool`.
2. **1D Additive Commutative Monoid PROP Models** (`MonoidModel1D`):
   Automatically validates all PROP laws `(a)–(g)`, wire cancellation `(Canc)`, and every
   instance of the infinite schema `(19)`. Instantiated over `ZMod 2` to prove full
   cancellative independence (`withCanc = true`) of `(6)`, `(7)`, `(15)` (with both `(18)` and
   `(18')`), `(18)`, and `(18')`.
3. **Full Cancellative Wire-Permutation PROP Model** (`WirePermModel`):
   Interprets `n`-qubit circuits in `Equiv.Perm (Fin n)` with `swap ↦ Equiv.swap 0 1` and all
   quantum gates trivial. Validates all PROP laws, `(Canc)`, and all axioms except `(8)`.
   Proves full cancellative independence (`withCanc = true`) of `(8)`.
4. **Arity-2 Truncated PROP Models** (`Trunc2Model`, `withCanc = false`):
   Collapses all circuits of arity `≥ 2`, automatically validating every axiom of arity `≥ 2`
   including all `eq19 k`. Proves independence of `(1)`, `(2)`, and `(3)`.
5. **Arity-3 Truncated PROP Models** (`Trunc3Model`, `withCanc = false`):
   Collapses all circuits of arity `≥ 3`, automatically validating `(12)–(19)` and `(18')`.
   Instantiated for:
   - `(5)` via `Multiplicative (ZMod 2) → Multiplicative (ZMod 4)`
   - `(10)` via `Unit → Equiv.Perm (Fin 4)` (`CZ = swap`, `CH = CNOT`)
   - `(7)` with `(11')` via `4 × 4` matrices over `ZMod 7` (`H = H_std`, `Z = I`, `CZ = CZ_std`,
     `CH = CH_top_white`)
   - `(11)` and `(11')` via the `16 × 16` coupled block-twist model (`Model 11a`) over `ZMod 7`
     (where `2² + 2² = 8 ≡ 1 (mod 7)` gives `1/√2 = 2 ∈ ZMod 7`).
-/

namespace RealCliffordCH.Circ.Minimality

/-! ## Section 1: General Parameterized Equational Theory -/

/-- Identifier for every axiom of Clément's Figure 4 (`ax1`–`ax19`), plus the shortened
replacements `ax11p` (`(11')`) and `ax18p` (`(18')`) used in `P13'`. -/
inductive AxId : Type where
  | ax1
  | ax2
  | ax3
  | ax4
  | ax5
  | ax6
  | ax7
  | ax8
  | ax9
  | ax10
  | ax11
  | ax12
  | ax13
  | ax14
  | ax15
  | ax16
  | ax17
  | ax18
  | ax19 (k : ℕ) (hk : 4 ≤ k)
  | ax11p
  | ax18p
  deriving DecidableEq

/-- Number of qubits (arity) of each axiom. -/
def axArity : AxId → ℕ
  | .ax1 | .ax2 | .ax3 => 1
  | .ax4 | .ax5 | .ax6 | .ax7 | .ax8 | .ax9 | .ax10 | .ax11 | .ax11p => 2
  | .ax12 | .ax13 | .ax14 | .ax15 | .ax16 | .ax17 | .ax18 | .ax18p => 3
  | .ax19 k _ => k + 1

/-- Left-hand and right-hand circuits of each axiom. -/
def axEq : AxId → Circ × Circ
  | .ax1 => (chain 1 [.H, .H], .id1)
  | .ax2 => (chain 1 [.Z, .Z], .id1)
  | .ax3 => (power 1 (chain 1 [.H, .Z]) 8, .id1)
  | .ax4 => (chain 2 [.CZ, .CZ], idN 2)
  | .ax5 => (chain 2 [.CH, .CH], idN 2)
  | .ax6 => (chain 2 [.CZ, CZ_top_white], .par .id1 .Z)
  | .ax7 => (chain 2 [.CH, CH_top_white], .par .id1 .H)
  | .ax8 => (.swap, chain 2 [.CZ, .par .H .H, .CZ, .par .H .H, .CZ, .par .H .H])
  | .ax9 => (chain 2 [.CZ, .swap], chain 2 [.swap, .CZ])
  | .ax10 => (chain 2 [.CH, CZ_top_white], chain 2 [CZ_top_white, .CH])
  | .ax11 =>
      (chain 2 [.CH, .par .H .id1, .par .Z .id1, .CH, .par .H .id1],
       chain 2 [.par .H .id1, .par .Z .id1, .CH, .par .H .id1, .CH])
  | .ax12 =>
      (chain 3 [.par .CZ .id1, .par .id1 .CZ],
       chain 3 [.par .id1 .CZ, .par .CZ .id1])
  | .ax13 =>
      (chain 3 [.par .CZ .id1, .par .id1 .CH],
       chain 3 [.par .id1 .CH, .par .CZ .id1])
  | .ax14 =>
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02],
       chain 3 [CH_02, .par .id1 .CZ, CH_02, .par .id1 .CZ])
  | .ax15 =>
      (chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02,
                .par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02],
       .par .CZ .id1)
  | .ax16 =>
      (chain 3 [CZ_W02, .par .id1 .CH, CZ_02, .par .id1 .CH],
       chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_W02])
  | .ax17 =>
      (chain 3 [CZ_W02, .par .id1 .CH, .par .CH .id1, .par .id1 .CH],
       chain 3 [.par .id1 .CH, .par .CH .id1, .par .id1 .CH, CZ_W02])
  | .ax18 =>
      (chain 3 [.par .CZ .id1, .par .id1 PP],
       chain 3 [.par .id1 PP, .par .CH .id1])
  | .ax19 k _ =>
      (chain (k + 1) [.par (idN k) .Z, mcZ_anc k],
       chain (k + 1) [mcZ_anc k, .par (idN k) .Z])
  | .ax11p =>
      (power 2 (chain 2 [.CH, .par .H .id1]) 4, .par .id1 .H)
  | .ax18p =>
      (chain 3 [.par CNOT .id1, .par .id1 .CH, .par CNOT .id1],
       chain 3 [.par .id1 .CH, CH_02])

lemma axEq_hasType (a : AxId) :
    HasType (axEq a).1 (axArity a) ∧ HasType (axEq a).2 (axArity a) := by
  cases a with
  | ax1 => exact ⟨by unfold axEq chain; exact .seq .H .H, .id1⟩
  | ax2 => exact ⟨by unfold axEq chain; exact .seq .Z .Z, .id1⟩
  | ax3 => exact ⟨hasType_power (by unfold chain; exact .seq .Z .H) 8, .id1⟩
  | ax4 => exact ⟨by unfold axEq chain; exact .seq .CZ .CZ, hasType_idN 2⟩
  | ax5 => exact ⟨by unfold axEq chain; exact .seq .CH .CH, hasType_idN 2⟩
  | ax6 => exact ⟨by unfold axEq chain; exact .seq hasType_CZ_top_white .CZ, .par .id1 .Z⟩
  | ax7 => exact ⟨by unfold axEq chain; exact .seq hasType_CH_top_white .CH, .par .id1 .H⟩
  | ax8 =>
    refine ⟨.swap, ?_⟩
    unfold axEq chain
    exact .seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) (.seq .CZ (.seq (.par .H .H) .CZ))))
  | ax9 => exact ⟨by unfold axEq chain; exact .seq .swap .CZ, by unfold axEq chain; exact .seq .CZ .swap⟩
  | ax10 =>
    exact ⟨by unfold axEq chain; exact .seq hasType_CZ_top_white .CH,
           by unfold axEq chain; exact .seq .CH hasType_CZ_top_white⟩
  | ax11 =>
    refine ⟨?_, ?_⟩ <;> unfold axEq chain
    · exact .seq (.par .H .id1) (.seq .CH (.seq (.par .Z .id1) (.seq (.par .H .id1) .CH)))
    · exact .seq .CH (.seq (.par .H .id1) (.seq .CH (.seq (.par .Z .id1) (.par .H .id1))))
  | ax12 =>
    exact ⟨by unfold axEq chain; exact .seq (.par .id1 .CZ) (.par .CZ .id1),
           by unfold axEq chain; exact .seq (.par .CZ .id1) (.par .id1 .CZ)⟩
  | ax13 =>
    exact ⟨by unfold axEq chain; exact .seq (.par .id1 .CH) (.par .CZ .id1),
           by unfold axEq chain; exact .seq (.par .CZ .id1) (.par .id1 .CH)⟩
  | ax14 =>
    exact ⟨by unfold axEq chain; exact .seq hasType_CZ_02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH))),
           by unfold axEq chain; exact .seq (.par .id1 .CZ) (.seq hasType_CH_02 (.seq (.par .id1 .CZ) hasType_CH_02))⟩
  | ax15 =>
    refine ⟨?_, .par .CZ .id1⟩
    unfold axEq chain
    exact .seq hasType_CZ_02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.seq (.par .id1 .CH)
      (.seq hasType_CZ_02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH)))))))
  | ax16 =>
    exact ⟨by unfold axEq chain; exact .seq (.par .id1 .CH) (.seq hasType_CZ_02 (.seq (.par .id1 .CH) hasType_CZ_W02)),
           by unfold axEq chain; exact .seq hasType_CZ_W02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH)))⟩
  | ax17 =>
    exact ⟨by unfold axEq chain; exact .seq (.par .id1 .CH) (.seq (.par .CH .id1) (.seq (.par .id1 .CH) hasType_CZ_W02)),
           by unfold axEq chain; exact .seq hasType_CZ_W02 (.seq (.par .id1 .CH) (.seq (.par .CH .id1) (.par .id1 .CH)))⟩
  | ax18 =>
    exact ⟨by unfold axEq chain; exact .seq (.par .id1 hasType_PP) (.par .CZ .id1),
           by unfold axEq chain; exact .seq (.par .CH .id1) (.par .id1 hasType_PP)⟩
  | ax19 k _ =>
    exact ⟨by unfold axEq chain; exact .seq (hasType_mcZ_anc k) (.par (hasType_idN k) .Z),
           by unfold axEq chain; exact .seq (.par (hasType_idN k) .Z) (hasType_mcZ_anc k)⟩
  | ax11p =>
    exact ⟨hasType_power (by unfold chain; exact .seq (.par .H .id1) .CH) 4, .par .id1 .H⟩
  | ax18p =>
    exact ⟨by unfold axEq chain; exact .seq (.par hasType_CNOT .id1) (.seq (.par .id1 .CH) (.par hasType_CNOT .id1)),
           by unfold axEq chain; exact .seq hasType_CH_02 (.par .id1 .CH)⟩

/-- Parameterized PROP equational theory generated by an axiom set `S : AxId → Prop`,
with optional wire cancellation `(Canc)` enabled when `withCanc = true`. -/
inductive QCEqvSet (S : AxId → Prop) (withCanc : Bool) : ℕ → Circ → Circ → Prop where
  | prop {n c1 c2} : PROPEqv n c1 c2 → QCEqvSet S withCanc n c1 c2
  | symm {n c1 c2} : QCEqvSet S withCanc n c1 c2 → QCEqvSet S withCanc n c2 c1
  | trans {n c1 c2 c3} :
      QCEqvSet S withCanc n c1 c2 → QCEqvSet S withCanc n c2 c3 → QCEqvSet S withCanc n c1 c3
  | seq_cong {n c1 c1' c2 c2'} :
      QCEqvSet S withCanc n c1 c1' → QCEqvSet S withCanc n c2 c2' →
      QCEqvSet S withCanc n (.seq c2 c1) (.seq c2' c1')
  | par_cong {n1 n2 c1 c1' c2 c2'} :
      QCEqvSet S withCanc n1 c1 c1' → QCEqvSet S withCanc n2 c2 c2' →
      QCEqvSet S withCanc (n1 + n2) (.par c1 c2) (.par c1' c2')
  | ax {a : AxId} : S a → QCEqvSet S withCanc (axArity a) (axEq a).1 (axEq a).2
  | canc {n c1 c2} :
      withCanc = true → HasType c1 n → HasType c2 n →
      QCEqvSet S withCanc (n + 1) (.par c1 .id1) (.par c2 .id1) →
      QCEqvSet S withCanc n c1 c2

lemma QCEqvSet.hasType_both {S : AxId → Prop} {withCanc : Bool} {n c1 c2}
    (h : QCEqvSet S withCanc n c1 c2) : HasType c1 n ∧ HasType c2 n := by
  induction h with
  | prop hp => exact hp.hasType_both
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | seq_cong _ _ ih1 ih2 => exact ⟨.seq ih2.1 ih1.1, .seq ih2.2 ih1.2⟩
  | par_cong _ _ ih1 ih2 => exact ⟨.par ih1.1 ih2.1, .par ih1.2 ih2.2⟩
  | ax _ => exact axEq_hasType _
  | canc _ h1 h2 _ => exact ⟨h1, h2⟩

lemma QCEqvSet.hasType_left {S : AxId → Prop} {withCanc : Bool} {n c1 c2}
    (h : QCEqvSet S withCanc n c1 c2) : HasType c1 n := h.hasType_both.1

lemma QCEqvSet.hasType_right {S : AxId → Prop} {withCanc : Bool} {n c1 c2}
    (h : QCEqvSet S withCanc n c1 c2) : HasType c2 n := h.hasType_both.2

/-- Monotonicity of `QCEqvSet` in both the axiom set and the cancellation flag. -/
lemma QCEqvSet.mono {S1 S2 : AxId → Prop} {b1 b2 : Bool}
    (hS : ∀ a, S1 a → S2 a) (hb : b1 = true → b2 = true) {n c1 c2}
    (h : QCEqvSet S1 b1 n c1 c2) : QCEqvSet S2 b2 n c1 c2 := by
  induction h with
  | prop hp => exact .prop hp
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
  | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
  | ax ha => exact .ax (hS _ ha)
  | canc hbt h1 h2 _ ih => exact .canc (hb hbt) h1 h2 ih

/-- All 18 finite axioms of Figure 4 plus the entire infinite schema `eq19 k` (`k ≥ 4`). -/
def AllFig4 : AxId → Prop := fun a => a ≠ .ax11p ∧ a ≠ .ax18p

/-- All axioms of Figure 4 except a single target axiom. -/
def ExceptAx (target : AxId) : AxId → Prop := fun a => AllFig4 a ∧ a ≠ target

/-- All axioms in `AxId` (Figure 4 together with `(11')` and `(18')`). -/
def AllAx : AxId → Prop := fun _ => True

/-- The reduced plain-PROP presentation `P13'` (with `eq19 k` for `k ≥ 4`). -/
def P13p : AxId → Prop
  | .ax1 | .ax2 | .ax3 | .ax5 | .ax6 | .ax7 | .ax8 | .ax10
  | .ax11p | .ax14 | .ax15 | .ax17 | .ax18p | .ax19 _ _ => True
  | _ => False

/-- The 7-axiom finite cancellative presentation `S7`. -/
def S7 : AxId → Prop
  | .ax1 | .ax6 | .ax7 | .ax8 | .ax15 | .ax17 | .ax18 => True
  | _ => False

/-- Remove a single target axiom from an arbitrary axiom set `S`. -/
def ExceptIn (S : AxId → Prop) (target : AxId) : AxId → Prop := fun a => S a ∧ a ≠ target

/-- Bridge from `QCEqv` (Figure 4) to `QCEqvSet AllFig4`. -/
lemma QCEqvSet.of_QCEqv {b : Bool} {n c1 c2} (h : QCEqv n c1 c2) :
    QCEqvSet AllFig4 b n c1 c2 := by
  induction h with
  | prop hp => exact .prop hp
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
  | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
  | eq1 => exact .ax (a := .ax1) ⟨by decide, by decide⟩
  | eq2 => exact .ax (a := .ax2) ⟨by decide, by decide⟩
  | eq3 => exact .ax (a := .ax3) ⟨by decide, by decide⟩
  | eq4 => exact .ax (a := .ax4) ⟨by decide, by decide⟩
  | eq5 => exact .ax (a := .ax5) ⟨by decide, by decide⟩
  | eq6 => exact .ax (a := .ax6) ⟨by decide, by decide⟩
  | eq7 => exact .ax (a := .ax7) ⟨by decide, by decide⟩
  | eq8 => exact .ax (a := .ax8) ⟨by decide, by decide⟩
  | eq9 => exact .ax (a := .ax9) ⟨by decide, by decide⟩
  | eq10 => exact .ax (a := .ax10) ⟨by decide, by decide⟩
  | eq11 => exact .ax (a := .ax11) ⟨by decide, by decide⟩
  | eq12 => exact .ax (a := .ax12) ⟨by decide, by decide⟩
  | eq13 => exact .ax (a := .ax13) ⟨by decide, by decide⟩
  | eq14 => exact .ax (a := .ax14) ⟨by decide, by decide⟩
  | eq15 => exact .ax (a := .ax15) ⟨by decide, by decide⟩
  | eq16 => exact .ax (a := .ax16) ⟨by decide, by decide⟩
  | eq17 => exact .ax (a := .ax17) ⟨by decide, by decide⟩
  | eq18 => exact .ax (a := .ax18) ⟨by decide, by decide⟩
  | eq19 k hk => exact .ax (a := .ax19 k hk) ⟨by simp, by simp⟩

/-! ## Section 2: 1D Additive Commutative Monoid PROP Models (`MonoidModel1D`) -/

/-- A 1-dimensional PROP model into an additive commutative monoid `M`:
both sequential and parallel composition are interpreted by `+`, `empty` and `id1` by `0`. -/
structure MonoidModel1D (M : Type*) [AddCommMonoid M] where
  h : M
  z : M
  sw : M
  cz : M
  ch : M
  sw_invol : sw + sw = 0

namespace MonoidModel1D

variable {M : Type*} [AddCommMonoid M] (m : MonoidModel1D M)

/-- Evaluate a circuit in a 1D additive commutative monoid model. -/
def eval : Circ → M
  | .empty => 0
  | .id1 => 0
  | .swap => m.sw
  | .H => m.h
  | .Z => m.z
  | .CZ => m.cz
  | .CH => m.ch
  | .seq c2 c1 => eval c2 + eval c1
  | .par c1 c2 => eval c1 + eval c2

@[simp] lemma eval_idN (k : ℕ) : m.eval (idN k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [idN, eval, ih]

/-- Every `MonoidModel1D` validates all PROP axioms `(a)–(g)`. -/
theorem eval_PROPEqv {n c1 c2} (h : PROPEqv n c1 c2) : m.eval c1 = m.eval c2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_cong _ _ ih1 ih2 => simp only [eval, ih1, ih2]
  | par_cong _ _ ih1 ih2 => simp only [eval, ih1, ih2]
  | id_left _ => simp [eval]
  | id_right _ => simp [eval]
  | seq_assoc _ _ _ => simp [eval, add_assoc]
  | empty_left _ => simp [eval]
  | empty_right _ => simp [eval]
  | par_assoc _ _ _ => simp [eval, add_assoc]
  | interchange _ _ _ _ => simp only [eval]; ac_rfl
  | swap_nat _ => simp only [eval, add_zero, zero_add]; exact add_comm _ _
  | swap_invol => simpa [eval] using m.sw_invol

/-- Every `MonoidModel1D` automatically validates every instance of the infinite schema `(19)`. -/
lemma eval_eq19 (k : ℕ) :
    m.eval (chain (k + 1) [.par (idN k) .Z, mcZ_anc k]) =
    m.eval (chain (k + 1) [mcZ_anc k, .par (idN k) .Z]) := by
  simp only [chain, List.foldl, eval, eval_idN, zero_add]
  exact add_comm _ _

/-- Soundness of `MonoidModel1D` for `QCEqvSet` WITH OR WITHOUT `(Canc)`. -/
theorem eval_QCEqvSet {S : AxId → Prop} {withCanc : Bool}
    (hS : ∀ a, S a → m.eval (axEq a).1 = m.eval (axEq a).2)
    {n c1 c2} (h : QCEqvSet S withCanc n c1 c2) : m.eval c1 = m.eval c2 := by
  induction h with
  | prop hp => exact m.eval_PROPEqv hp
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_cong _ _ ih1 ih2 => simp only [eval, ih1, ih2]
  | par_cong _ _ ih1 ih2 => simp only [eval, ih1, ih2]
  | ax ha => exact hS _ ha
  | canc _ _ _ _ ih => simpa [eval] using ih

end MonoidModel1D

/-- Helper: verify a `ZMod 2` 1D model equality by simplifying `eval` and running `decide`. -/
def mkZ2Model (h z sw cz ch : ZMod 2) : MonoidModel1D (ZMod 2) where
  h := h
  z := z
  sw := sw
  cz := cz
  ch := ch
  sw_invol := by fin_cases sw <;> decide

private lemma z2_eval_check (m : MonoidModel1D (ZMod 2)) (c1 c2 : Circ)
    (h : (m.eval c1).val = (m.eval c2).val) : m.eval c1 = m.eval c2 :=
  Fin.ext h

/-- 1D model `M_6`: `(H, Z, swap, CZ, CH) = (0, 1, 0, 0, 0)` in `ZMod 2`. -/
def model_eq6 : MonoidModel1D (ZMod 2) := mkZ2Model 0 1 0 0 0

/-- Full cancellative independence of Equation `(6)` from all other axioms in `AllAx`
(including `(11')`, `(18')`, and all `eq19 k`). -/
theorem indep_eq6_all :
    ¬ QCEqvSet (ExceptIn AllAx .ax6) true 2 (axEq .ax6).1 (axEq .ax6).2 := by
  intro h
  have hev : model_eq6.eval (axEq .ax6).1 = model_eq6.eval (axEq .ax6).2 := by
    refine model_eq6.eval_QCEqvSet (fun a ha => ?_) h
    cases a with
    | ax6 => exact absurd rfl ha.2
    | ax19 k _ => exact model_eq6.eval_eq19 k
    | _ => exact z2_eval_check _ _ _ rfl
  have hval : (model_eq6.eval (axEq .ax6).1).val = (model_eq6.eval (axEq .ax6).2).val :=
    congrArg ZMod.val hev
  exact absurd hval (by decide)

theorem indep_eq6 :
    ¬ QCEqvSet (ExceptAx .ax6) true 2 (axEq .ax6).1 (axEq .ax6).2 :=
  fun h => indep_eq6_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

theorem indep_eq6_P13p :
    ¬ QCEqvSet (ExceptIn P13p .ax6) true 2 (axEq .ax6).1 (axEq .ax6).2 :=
  fun h => indep_eq6_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

theorem indep_eq6_S7 :
    ¬ QCEqvSet (ExceptIn S7 .ax6) true 2 (axEq .ax6).1 (axEq .ax6).2 :=
  fun h => indep_eq6_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

/-- 1D model `M_7`: `(H, Z, swap, CZ, CH) = (1, 0, 0, 0, 0)` in `ZMod 2`. -/
def model_eq7 : MonoidModel1D (ZMod 2) := mkZ2Model 1 0 0 0 0

/-- Full cancellative independence of Equation `(7)` from Figure 4 `ExceptAx .ax7 + (Canc)`. -/
theorem indep_eq7 :
    ¬ QCEqvSet (ExceptAx .ax7) true 2 (axEq .ax7).1 (axEq .ax7).2 := by
  intro h
  have hev : model_eq7.eval (axEq .ax7).1 = model_eq7.eval (axEq .ax7).2 := by
    refine model_eq7.eval_QCEqvSet (fun a ha => ?_) h
    cases a with
    | ax7 => exact absurd rfl ha.2
    | ax11p => exact absurd rfl ha.1.1
    | ax18p => exact absurd rfl ha.1.2
    | ax19 k _ => exact model_eq7.eval_eq19 k
    | _ => exact z2_eval_check _ _ _ rfl
  have hval : (model_eq7.eval (axEq .ax7).1).val = (model_eq7.eval (axEq .ax7).2).val :=
    congrArg ZMod.val hev
  exact absurd hval (by decide)

theorem indep_eq7_S7 :
    ¬ QCEqvSet (ExceptIn S7 .ax7) true 2 (axEq .ax7).1 (axEq .ax7).2 :=
  fun h => indep_eq7 (h.mono (fun a ha => by cases a <;> simp_all [S7, ExceptIn, ExceptAx, AllFig4]) id)

/-- 1D model `M_15`: `(H, Z, swap, CZ, CH) = (0, 0, 1, 1, 1)` in `ZMod 2` (for `(18)`). -/
def model_eq15 : MonoidModel1D (ZMod 2) := mkZ2Model 0 0 1 1 1

/-- Full cancellative independence of Equation `(15)` from Figure 4 `ExceptAx .ax15 + (Canc)`. -/
theorem indep_eq15 :
    ¬ QCEqvSet (ExceptAx .ax15) true 3 (axEq .ax15).1 (axEq .ax15).2 := by
  intro h
  have hev : model_eq15.eval (axEq .ax15).1 = model_eq15.eval (axEq .ax15).2 := by
    refine model_eq15.eval_QCEqvSet (fun a ha => ?_) h
    cases a with
    | ax15 => exact absurd rfl ha.2
    | ax11p => exact absurd rfl ha.1.1
    | ax18p => exact absurd rfl ha.1.2
    | ax19 k _ => exact model_eq15.eval_eq19 k
    | _ => exact z2_eval_check _ _ _ rfl
  have hval : (model_eq15.eval (axEq .ax15).1).val = (model_eq15.eval (axEq .ax15).2).val :=
    congrArg ZMod.val hev
  exact absurd hval (by decide)

theorem indep_eq15_S7 :
    ¬ QCEqvSet (ExceptIn S7 .ax15) true 3 (axEq .ax15).1 (axEq .ax15).2 :=
  fun h => indep_eq15 (h.mono (fun a ha => by cases a <;> simp_all [S7, ExceptIn, ExceptAx, AllFig4]) id)

/-- 1D model `M_15'`: `(H, Z, swap, CZ, CH) = (0, 0, 1, 1, 0)` in `ZMod 2` (for `(18')` / `P13'`). -/
def model_eq15_P13p : MonoidModel1D (ZMod 2) := mkZ2Model 0 0 1 1 0

/-- Full cancellative independence of Equation `(15)` from `P13' \ {(15)} + (Canc)`. -/
theorem indep_eq15_P13p :
    ¬ QCEqvSet (ExceptIn P13p .ax15) true 3 (axEq .ax15).1 (axEq .ax15).2 := by
  intro h
  have hev : model_eq15_P13p.eval (axEq .ax15).1 = model_eq15_P13p.eval (axEq .ax15).2 := by
    refine model_eq15_P13p.eval_QCEqvSet (fun a ha => ?_) h
    cases a with
    | ax15 => exact absurd rfl ha.2
    | ax4 | ax9 | ax11 | ax12 | ax13 | ax16 | ax18 => exact absurd ha.1 (by simp [P13p])
    | ax19 k _ => exact model_eq15_P13p.eval_eq19 k
    | _ => exact z2_eval_check _ _ _ rfl
  have hval : (model_eq15_P13p.eval (axEq .ax15).1).val = (model_eq15_P13p.eval (axEq .ax15).2).val :=
    congrArg ZMod.val hev
  exact absurd hval (by decide)

/-- 1D model `M_18`: `(H, Z, swap, CZ, CH) = (0, 0, 0, 0, 1)` in `ZMod 2` (`#CH mod 2`). -/
def model_eq18 : MonoidModel1D (ZMod 2) := mkZ2Model 0 0 0 0 1

/-- Full cancellative independence of Equation `(18)` from Figure 4 `ExceptAx .ax18 + (Canc)`. -/
theorem indep_eq18 :
    ¬ QCEqvSet (ExceptAx .ax18) true 3 (axEq .ax18).1 (axEq .ax18).2 := by
  intro h
  have hev : model_eq18.eval (axEq .ax18).1 = model_eq18.eval (axEq .ax18).2 := by
    refine model_eq18.eval_QCEqvSet (fun a ha => ?_) h
    cases a with
    | ax18 => exact absurd rfl ha.2
    | ax11p => exact absurd rfl ha.1.1
    | ax18p => exact absurd rfl ha.1.2
    | ax19 k _ => exact model_eq18.eval_eq19 k
    | _ => exact z2_eval_check _ _ _ rfl
  have hval : (model_eq18.eval (axEq .ax18).1).val = (model_eq18.eval (axEq .ax18).2).val :=
    congrArg ZMod.val hev
  exact absurd hval (by decide)

theorem indep_eq18_S7 :
    ¬ QCEqvSet (ExceptIn S7 .ax18) true 3 (axEq .ax18).1 (axEq .ax18).2 :=
  fun h => indep_eq18 (h.mono (fun a ha => by cases a <;> simp_all [S7, ExceptIn, ExceptAx, AllFig4]) id)

/-- Full cancellative independence of Equation `(18')` from `P13' \ {(18')} + (Canc)`. -/
theorem indep_eq18p :
    ¬ QCEqvSet (ExceptIn P13p .ax18p) true 3 (axEq .ax18p).1 (axEq .ax18p).2 := by
  intro h
  have hev : model_eq18.eval (axEq .ax18p).1 = model_eq18.eval (axEq .ax18p).2 := by
    refine model_eq18.eval_QCEqvSet (fun a ha => ?_) h
    cases a with
    | ax18p => exact absurd rfl ha.2
    | ax4 | ax9 | ax11 | ax12 | ax13 | ax16 | ax18 => exact absurd ha.1 (by simp [P13p])
    | ax19 k _ => exact model_eq18.eval_eq19 k
    | _ => exact z2_eval_check _ _ _ rfl
  have hval : (model_eq18.eval (axEq .ax18p).1).val = (model_eq18.eval (axEq .ax18p).2).val :=
    congrArg ZMod.val hev
  exact absurd hval (by decide)

/-! ## Section 3: Full Cancellative Wire-Permutation PROP Model (`WirePermModel`) -/

namespace WirePerm

/-- Cast a wire permutation from `Fin m` to `Fin n` when `m = n`, defaulting to `1`. -/
def ofArity (m n : ℕ) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  if h : m = n then h ▸ p else 1

@[simp] lemma ofArity_self (n : ℕ) (p : Equiv.Perm (Fin n)) : ofArity n n p = p := by
  simp [ofArity]

lemma ofArity_mul {m n : ℕ} (h : m = n) (p q : Equiv.Perm (Fin m)) :
    ofArity m n (p * q) = ofArity m n p * ofArity m n q := by
  subst h; simp

lemma ofArity_one (m n : ℕ) : ofArity m n 1 = 1 := by
  unfold ofArity
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Parallel composition (disjoint union) of wire permutations on `Fin n1` and `Fin n2`. -/
def permPar {n1 n2 : ℕ} (p : Equiv.Perm (Fin n1)) (q : Equiv.Perm (Fin n2)) :
    Equiv.Perm (Fin (n1 + n2)) where
  toFun i :=
    if h : i.val < n1 then ⟨(p ⟨i.val, h⟩).val, by omega⟩
    else ⟨n1 + (q ⟨i.val - n1, by omega⟩).val, by omega⟩
  invFun i :=
    if h : i.val < n1 then ⟨(p.symm ⟨i.val, h⟩).val, by omega⟩
    else ⟨n1 + (q.symm ⟨i.val - n1, by omega⟩).val, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val < n1
    · have hp : (p ⟨i.val, h⟩).val < n1 := (p ⟨i.val, h⟩).isLt
      simp [h, hp]
    · have hq : ¬ n1 + (q ⟨i.val - n1, by omega⟩).val < n1 := by omega
      simp only [h, ↓reduceDIte, hq, Nat.add_sub_cancel_left]
      have hsub : q.symm (q ⟨i.val - n1, by omega⟩) = ⟨i.val - n1, by omega⟩ := q.symm_apply_apply _
      rw [hsub]; dsimp; omega
  right_inv i := by
    ext
    by_cases h : i.val < n1
    · have hp : (p.symm ⟨i.val, h⟩).val < n1 := (p.symm ⟨i.val, h⟩).isLt
      simp [h, hp]
    · have hq : ¬ n1 + (q.symm ⟨i.val - n1, by omega⟩).val < n1 := by omega
      simp only [h, ↓reduceDIte, hq, Nat.add_sub_cancel_left]
      have hsub : q (q.symm ⟨i.val - n1, by omega⟩) = ⟨i.val - n1, by omega⟩ := q.apply_symm_apply _
      rw [hsub]; dsimp; omega

lemma ofArity_apply_val {m n : ℕ} (h : m = n) (p : Equiv.Perm (Fin m)) (i : Fin n) :
    (ofArity m n p i).val = (p ⟨i.val, h.symm ▸ i.isLt⟩).val := by
  subst h; simp

lemma permPar_one_one (n1 n2 : ℕ) :
    permPar (1 : Equiv.Perm (Fin n1)) (1 : Equiv.Perm (Fin n2)) = 1 := by
  ext i
  simp only [permPar, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
  split_ifs with h
  · rfl
  · dsimp; omega

lemma permPar_mul {n1 n2 : ℕ} (p2 p1 : Equiv.Perm (Fin n1)) (q2 q1 : Equiv.Perm (Fin n2)) :
    permPar (p2 * p1) (q2 * q1) = permPar p2 q2 * permPar p1 q1 := by
  ext i
  simp only [Equiv.Perm.mul_apply, permPar, Equiv.coe_fn_mk]
  by_cases h : i.val < n1
  · have hp : (p1 ⟨i.val, h⟩).val < n1 := (p1 ⟨i.val, h⟩).isLt
    simp [h, hp]
  · have hq : ¬ n1 + (q1 ⟨i.val - n1, by omega⟩).val < n1 := by omega
    simp [h, hq]

lemma permPar_empty_left {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ofArity (0 + n) n (permPar (1 : Equiv.Perm (Fin 0)) p) = p := by
  ext i
  rw [ofArity_apply_val (Nat.zero_add n)]
  simp only [permPar, Equiv.coe_fn_mk]
  have h : ¬ i.val < 0 := by omega
  simp [h]

lemma permPar_empty_right {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ofArity (n + 0) n (permPar p (1 : Equiv.Perm (Fin 0))) = p := by
  ext i
  rw [ofArity_apply_val (Nat.add_zero n)]
  simp only [permPar, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte]

lemma permPar_assoc {n1 n2 n3 : ℕ}
    (p1 : Equiv.Perm (Fin n1)) (p2 : Equiv.Perm (Fin n2)) (p3 : Equiv.Perm (Fin n3)) :
    permPar (permPar p1 p2) p3 =
      ofArity (n1 + (n2 + n3)) (n1 + n2 + n3) (permPar p1 (permPar p2 p3)) := by
  ext i
  rw [ofArity_apply_val (Nat.add_assoc n1 n2 n3).symm]
  simp only [permPar, Equiv.coe_fn_mk]
  by_cases h1 : i.val < n1
  · have h12 : i.val < n1 + n2 := by omega
    simp [h1, h12]
  · by_cases h12 : i.val < n1 + n2
    · have h2 : i.val - n1 < n2 := by omega
      simp [h1, h12, h2]
    · have h2 : ¬ i.val - n1 < n2 := by omega
      have hsub : i.val - n1 - n2 = i.val - (n1 + n2) := Nat.sub_sub i.val n1 n2
      simp only [h1, h12, h2, ↓reduceDIte, hsub]
      omega

/-- Wire-cancellation property for `permPar`: `p ⊗ id1 = q ⊗ id1 → p = q`. -/
lemma permPar_canc {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (h : permPar p (1 : Equiv.Perm (Fin 1)) = permPar q 1) : p = q := by
  ext i
  have hi := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => (f ⟨i.val, by omega⟩).val) h
  simpa [permPar, i.isLt] using hi

/-- Swap permutation on 2 wires: `0 ↔ 1`. -/
def swap2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Cyclic shift permutation `σ_k` on `k + 1` wires: `k ↦ 0` and `j ↦ j + 1` for `j < k`. -/
def sigmaPerm (k : ℕ) : Equiv.Perm (Fin (k + 1)) where
  toFun i := if h : i.val < k then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩
  invFun i := if h : i.val = 0 then ⟨k, by omega⟩ else ⟨i.val - 1, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val < k
    · simp [h]
    · simp [h]; omega
  right_inv i := by
    ext
    by_cases h : i.val = 0
    · simp [h]
    · have hlt : i.val - 1 < k := by omega
      simp only [h, ↓reduceDIte, hlt]
      omega

/-- Evaluate any circuit in the wire-permutation PROP model (`H, Z, CZ, CH ↦ 1`, `swap ↦ swap2`). -/
def eval : Circ → (n : ℕ) → Equiv.Perm (Fin n)
  | .empty, _ => 1
  | .id1, _ => 1
  | .swap, n => ofArity 2 n swap2
  | .H, _ => 1
  | .Z, _ => 1
  | .CZ, _ => 1
  | .CH, _ => 1
  | .seq c2 c1, n => eval c2 n * eval c1 n
  | .par c1 c2, n =>
    match c1.arity?, c2.arity? with
    | some n1, some n2 => ofArity (n1 + n2) n (permPar (eval c1 n1) (eval c2 n2))
    | _, _ => 1

@[simp] lemma eval_seq (c2 c1 : Circ) (n : ℕ) : eval (.seq c2 c1) n = eval c2 n * eval c1 n := rfl
@[simp] lemma eval_empty (n : ℕ) : eval .empty n = 1 := rfl
@[simp] lemma eval_id1 (n : ℕ) : eval .id1 n = 1 := rfl
@[simp] lemma eval_H (n : ℕ) : eval .H n = 1 := rfl
@[simp] lemma eval_Z (n : ℕ) : eval .Z n = 1 := rfl
@[simp] lemma eval_CZ (n : ℕ) : eval .CZ n = 1 := rfl
@[simp] lemma eval_CH (n : ℕ) : eval .CH n = 1 := rfl
@[simp] lemma eval_swap : eval .swap 2 = swap2 := by simp [eval]

lemma eval_par {n1 n2 : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n1) (h2 : HasType c2 n2) :
    eval (.par c1 c2) (n1 + n2) = permPar (eval c1 n1) (eval c2 n2) := by
  simp [eval, arity?_eq_some_iff.mpr h1, arity?_eq_some_iff.mpr h2]

lemma eval_par_eq {n1 n2 n : ℕ} {c1 c2 : Circ} (h1 : HasType c1 n1) (h2 : HasType c2 n2) :
    eval (.par c1 c2) n = ofArity (n1 + n2) n (permPar (eval c1 n1) (eval c2 n2)) := by
  simp [eval, arity?_eq_some_iff.mpr h1, arity?_eq_some_iff.mpr h2]

@[simp] lemma eval_idN (k : ℕ) : eval (idN k) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [idN, eval_par (hasType_idN k) .id1, ih, eval_id1, permPar_one_one]

private lemma swap2_zero_val : (swap2 0).val = 1 := by decide
private lemma swap2_one_val : (swap2 1).val = 0 := by decide

lemma eval_sigma (k : ℕ) : eval (sigma k) (k + 1) = sigmaPerm k := by
  induction k with
  | zero =>
    ext i
    simp [sigma, sigmaPerm]
  | succ k ih =>
    have h1 : eval (.par .swap (idN k)) (k + 2) =
        ofArity (2 + k) (k + 2) (permPar swap2 (1 : Equiv.Perm (Fin k))) := by
      rw [eval_par_eq .swap (hasType_idN k), eval_idN, eval_swap]
    have h2 : eval (.par .id1 (sigma k)) (k + 2) =
        ofArity (1 + (k + 1)) (k + 2) (permPar (1 : Equiv.Perm (Fin 1)) (sigmaPerm k)) := by
      rw [eval_par_eq .id1 (hasType_sigma k), ih, eval_id1]
    rw [sigma, eval_seq, h1, h2]
    have hc1 : 2 + k = k + 2 := Nat.add_comm 2 k
    have hc2 : 1 + (k + 1) = k + 2 := by omega
    ext i
    rw [Equiv.Perm.mul_apply, ofArity_apply_val hc1]
    set y := ofArity (1 + (k + 1)) (k + 2) (permPar (1 : Equiv.Perm (Fin 1)) (sigmaPerm k)) i
    have hy : y.val = (permPar (1 : Equiv.Perm (Fin 1)) (sigmaPerm k) ⟨i.val, hc2.symm ▸ i.isLt⟩).val :=
      ofArity_apply_val hc2 _ i
    simp only [permPar, Equiv.coe_fn_mk, sigmaPerm] at hy ⊢
    by_cases hi0 : i.val = 0
    · have hlt1 : i.val < 1 := by omega
      simp only [hlt1, ↓reduceDIte] at hy
      have hy0 : y.val = 0 := by simpa [hi0] using hy
      have hy2 : y.val < 2 := by omega
      have h0 : (⟨y.val, hy2⟩ : Fin 2) = 0 := Fin.ext hy0
      simp only [hy2, ↓reduceDIte, h0, swap2_zero_val]
      simp [hi0]
    · have hlt1 : ¬ i.val < 1 := by omega
      simp only [hlt1, ↓reduceDIte] at hy
      by_cases hik : i.val - 1 < k
      · simp only [hik, ↓reduceDIte] at hy
        have hy2 : ¬ y.val < 2 := by omega
        simp only [hy2, ↓reduceDIte]
        have hlt : i.val < k + 1 := by omega
        simp only [hlt, ↓reduceDIte, Equiv.Perm.coe_one, id_eq]
        omega
      · simp only [hik, ↓reduceDIte] at hy
        have hy1 : y.val = 1 := by omega
        have hy2 : y.val < 2 := by omega
        have h1fin : (⟨y.val, hy2⟩ : Fin 2) = 1 := Fin.ext hy1
        simp only [hy2, ↓reduceDIte, h1fin, swap2_one_val]
        have hlt : ¬ i.val < k + 1 := by omega
        simp [hlt]

/-- `WirePerm.eval` validates all PROP axioms `(a)–(g)`. -/
theorem eval_PROPEqv {n c1 c2} (h : PROPEqv n c1 c2) : eval c1 n = eval c2 n := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_cong _ _ ih1 ih2 => simp only [eval_seq, ih1, ih2]
  | par_cong h1 h2 ih1 ih2 =>
    rw [eval_par h1.hasType_left h2.hasType_left, eval_par h1.hasType_right h2.hasType_right,
        ih1, ih2]
  | id_left _ => simp
  | id_right _ => simp
  | seq_assoc _ _ _ => simp [mul_assoc]
  | empty_left hc =>
    rw [eval_par_eq .empty hc, eval_empty]
    exact permPar_empty_left _
  | empty_right hc =>
    rw [eval_par_eq hc .empty, eval_empty]
    exact permPar_empty_right _
  | par_assoc h1 h2 h3 =>
    rw [eval_par (.par h1 h2) h3, eval_par h1 h2, eval_par_eq h1 (.par h2 h3), eval_par h2 h3]
    exact permPar_assoc _ _ _
  | interchange h1 h2 h3 h4 =>
    rw [eval_par (.seq h2 h1) (.seq h4 h3), eval_seq, eval_seq, eval_seq,
        eval_par h2 h4, eval_par h1 h3]
    exact permPar_mul _ _ _ _
  | @swap_nat k c hc =>
    rw [eval_seq, eval_seq, eval_sigma, eval_par hc .id1, eval_par_eq .id1 hc, eval_id1]
    have hc1 : 1 + k = k + 1 := Nat.add_comm 1 k
    ext i
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ofArity_apply_val hc1]
    simp only [permPar, Equiv.coe_fn_mk, sigmaPerm]
    by_cases hlt : i.val < k
    · have hp : (eval c k ⟨i.val, hlt⟩).val < k := (eval c k ⟨i.val, hlt⟩).isLt
      have h1 : ¬ i.val + 1 < 1 := by omega
      simp only [hlt, hp, h1, ↓reduceDIte, Nat.add_sub_cancel_right]
      omega
    · have h0 : (0 : ℕ) < 1 := by omega
      simp [hlt, h0]
  | swap_invol =>
    rw [eval_seq, eval_swap, eval_par .id1 .id1, eval_id1, permPar_one_one]
    exact Equiv.swap_mul_self 0 1

/-- `WirePerm.eval` validates `QCEqvSet` WITH `(Canc)` for every axiom except `(8)`. -/
theorem eval_QCEqvSet {S : AxId → Prop} {withCanc : Bool}
    (hS : ∀ a, S a → eval (axEq a).1 (axArity a) = eval (axEq a).2 (axArity a))
    {n c1 c2} (h : QCEqvSet S withCanc n c1 c2) : eval c1 n = eval c2 n := by
  induction h with
  | prop hp => exact eval_PROPEqv hp
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_cong _ _ ih1 ih2 => simp only [eval_seq, ih1, ih2]
  | par_cong h1 h2 ih1 ih2 =>
    rw [eval_par h1.hasType_left h2.hasType_left, eval_par h1.hasType_right h2.hasType_right,
        ih1, ih2]
  | ax ha => exact hS _ ha
  | canc _ h1 h2 _ ih =>
    rw [eval_par h1 .id1, eval_par h2 .id1] at ih
    exact permPar_canc ih

private lemma eval_X : eval X 1 = 1 := by simp [X, chain]
private lemma eval_CNOT : eval CNOT 2 = 1 := by
  simp [CNOT, chain, eval_par .id1 .H, permPar_one_one]
private lemma eval_CZ_top_white : eval CZ_top_white 2 = 1 := by
  simp [CZ_top_white, chain, eval_par hasType_X .id1, eval_X, permPar_one_one]
private lemma eval_CH_top_white : eval CH_top_white 2 = 1 := by
  simp [CH_top_white, chain, eval_par hasType_X .id1, eval_X, permPar_one_one]

private lemma eval_swap12_sq :
    eval (.par .id1 .swap) 3 * eval (.par .id1 .swap) 3 = 1 := by
  rw [eval_par .id1 .swap, ← permPar_mul]
  simp only [eval_id1, eval_swap, one_mul, Equiv.swap_mul_self, swap2, permPar_one_one]

private lemma eval_CZ_02 : eval CZ_02 3 = 1 := by
  simp only [CZ_02, chain, List.foldl, eval_seq]
  have hcz : eval (.par .CZ .id1) 3 = 1 := by
    rw [eval_par .CZ .id1]; exact permPar_one_one 2 1
  rw [hcz, one_mul]; exact eval_swap12_sq

private lemma eval_CH_02 : eval CH_02 3 = 1 := by
  simp only [CH_02, chain, List.foldl, eval_seq]
  have hch : eval (.par .CH .id1) 3 = 1 := by
    rw [eval_par .CH .id1]; exact permPar_one_one 2 1
  rw [hch, one_mul]; exact eval_swap12_sq

private lemma eval_CZ_W02 : eval CZ_W02 3 = 1 := by
  simp only [CZ_W02, chain, List.foldl, eval_seq]
  have hczw : eval (.par CZ_top_white .id1) 3 = 1 := by
    rw [eval_par hasType_CZ_top_white .id1, eval_CZ_top_white]; exact permPar_one_one 2 1
  rw [hczw, one_mul]; exact eval_swap12_sq

lemma eval_all_except_ax8 (a : AxId) (ha : a ≠ .ax8) :
    eval (axEq a).1 (axArity a) = eval (axEq a).2 (axArity a) := by
  cases a with
  | ax8 => exact absurd rfl ha
  | ax1 | ax2 | ax3 => simp [axEq, axArity, chain, power]
  | ax4 | ax5 => simp [axEq, axArity, chain]
  | ax6 => simp [axEq, axArity, chain, eval_CZ_top_white, eval_par .id1 .Z, permPar_one_one]
  | ax7 => simp [axEq, axArity, chain, eval_CH_top_white, eval_par .id1 .H, permPar_one_one]
  | ax9 => simp [axEq, axArity, chain]
  | ax10 => simp [axEq, axArity, chain, eval_CZ_top_white]
  | ax11 =>
    simp [axEq, axArity, chain, eval_par .H .id1, eval_par .Z .id1, permPar_one_one]
  | ax11p =>
    simp [axEq, axArity, chain, power, eval_par .H .id1, eval_par .id1 .H, permPar_one_one]
  | ax12 =>
    simp [axEq, axArity, chain, eval_par .CZ .id1, eval_par .id1 .CZ, permPar_one_one]
  | ax13 =>
    simp [axEq, axArity, chain, eval_par .CZ .id1, eval_par .id1 .CH, permPar_one_one]
  | ax14 =>
    simp [axEq, axArity, chain, eval_CZ_02, eval_CH_02,
          eval_par .id1 .CH, eval_par .id1 .CZ, permPar_one_one]
  | ax15 =>
    simp [axEq, axArity, chain, eval_CZ_02,
          eval_par .id1 .CH, eval_par .CZ .id1, permPar_one_one]
  | ax16 =>
    simp [axEq, axArity, chain, eval_CZ_02, eval_CZ_W02,
          eval_par .id1 .CH, permPar_one_one]
  | ax17 =>
    simp [axEq, axArity, chain, eval_CZ_W02,
          eval_par .id1 .CH, eval_par .CH .id1, permPar_one_one]
  | ax18 =>
    simp [axEq, axArity, chain, eval_par .CZ .id1, eval_par .CH .id1, permPar_one_one]
  | ax18p =>
    simp [axEq, axArity, chain, eval_CNOT, eval_CH_02,
          eval_par hasType_CNOT .id1, eval_par .id1 .CH, permPar_one_one]
  | ax19 k _ =>
    simp [axEq, axArity, chain, eval_par (hasType_idN k) .Z, permPar_one_one]

end WirePerm

/-- Full cancellative independence of Equation `(8)` from all other axioms in `AllAx`
(including `(11')`, `(18')`, and all `eq19 k`). -/
theorem indep_eq8_all :
    ¬ QCEqvSet (ExceptIn AllAx .ax8) true 2 (axEq .ax8).1 (axEq .ax8).2 := by
  intro h
  have hev := WirePerm.eval_QCEqvSet (fun a ha => WirePerm.eval_all_except_ax8 a ha.2) h
  have h0 : WirePerm.eval (axEq .ax8).1 2 0 = WirePerm.eval (axEq .ax8).2 2 0 :=
    congrArg (fun f => f 0) hev
  have hlhs : WirePerm.eval (axEq .ax8).1 2 0 = 1 := by
    simp [axEq, WirePerm.swap2]
  have hrhs : WirePerm.eval (axEq .ax8).2 2 0 = 0 := by
    simp [axEq, chain, WirePerm.eval_par .H .H, WirePerm.permPar_one_one]
  rw [hlhs, hrhs] at h0
  exact absurd h0 (by decide)

theorem indep_eq8 :
    ¬ QCEqvSet (ExceptAx .ax8) true 2 (axEq .ax8).1 (axEq .ax8).2 :=
  fun h => indep_eq8_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

theorem indep_eq8_P13p :
    ¬ QCEqvSet (ExceptIn P13p .ax8) true 2 (axEq .ax8).1 (axEq .ax8).2 :=
  fun h => indep_eq8_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

theorem indep_eq8_S7 :
    ¬ QCEqvSet (ExceptIn S7 .ax8) true 2 (axEq .ax8).1 (axEq .ax8).2 :=
  fun h => indep_eq8_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

/-! ## Section 4: Arity-2 Truncated PROP Models (`Trunc2Model`, `withCanc = false`) -/

/-- An arity-2 truncated PROP model: interprets 1-qubit circuits in a monoid `M1`
and collapses all circuits of arity `≥ 2` to a single point (automatically validating
every axiom of arity `≥ 2`, including all `eq19 k`). -/
structure Trunc2Model (M1 : Type*) [Monoid M1] where
  h : M1
  z : M1

namespace Trunc2Model

variable {M1 : Type*} [Monoid M1] (m : Trunc2Model M1)

/-- Evaluate a 1-qubit (or 0-qubit) circuit in `M1`. -/
def eval : Circ → M1
  | .empty => 1
  | .id1 => 1
  | .swap => 1
  | .H => m.h
  | .Z => m.z
  | .CZ => 1
  | .CH => 1
  | .seq c2 c1 => eval c2 * eval c1
  | .par c1 c2 => eval c1 * eval c2

lemma eval_zero {c : Circ} (hc : HasType c 0) : m.eval c = 1 := by
  generalize hn : (0 : ℕ) = n at hc
  induction hc with
  | empty => rfl
  | id1 | swap | H | Z | CZ | CH => omega
  | seq _ _ ih2 ih1 => simp [eval, ih2 hn, ih1 hn]
  | @par n1 n2 _ _ _ _ ih1 ih2 =>
    have h1 : n1 = 0 := by omega
    have h2 : n2 = 0 := by omega
    simp [eval, ih1 h1.symm, ih2 h2.symm]

@[simp] lemma eval_idN (k : ℕ) : m.eval (idN k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [idN, eval, ih]

theorem eval_PROPEqv {n c1 c2} (h : PROPEqv n c1 c2) (hn : n = 1) :
    m.eval c1 = m.eval c2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact (ih hn).symm
  | trans _ _ ih1 ih2 => exact (ih1 hn).trans (ih2 hn)
  | seq_cong _ _ ih1 ih2 => simp only [eval, ih1 hn, ih2 hn]
  | @par_cong n1 n2 c1 c1' c2 c2' h1 h2 ih1 ih2 =>
    rcases (by omega : (n1 = 0 ∧ n2 = 1) ∨ (n1 = 1 ∧ n2 = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [eval, m.eval_zero h1.hasType_left, m.eval_zero h1.hasType_right, ih2 rfl]
    · simp [eval, ih1 rfl, m.eval_zero h2.hasType_left, m.eval_zero h2.hasType_right]
  | id_left _ => simp [eval]
  | id_right _ => simp [eval]
  | seq_assoc _ _ _ => simp [eval, mul_assoc]
  | empty_left _ => simp [eval]
  | empty_right _ => simp [eval]
  | par_assoc _ _ _ => simp [eval, mul_assoc]
  | @interchange n1 n2 c1 c2 c3 c4 h1 h2 h3 h4 =>
    rcases (by omega : (n1 = 0 ∧ n2 = 1) ∨ (n1 = 1 ∧ n2 = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [eval, m.eval_zero h1, m.eval_zero h2]
    · simp [eval, m.eval_zero h3, m.eval_zero h4]
  | @swap_nat k c hc =>
    have hk : k = 0 := by omega
    subst hk
    simp [sigma, eval, m.eval_zero hc]
  | swap_invol => omega

theorem eval_QCEqvSet {S : AxId → Prop}
    (hS : ∀ a, S a → axArity a = 1 → m.eval (axEq a).1 = m.eval (axEq a).2)
    {n c1 c2} (h : QCEqvSet S false n c1 c2) (hn : n = 1) :
    m.eval c1 = m.eval c2 := by
  induction h with
  | prop hp => exact m.eval_PROPEqv hp hn
  | symm _ ih => exact (ih hn).symm
  | trans _ _ ih1 ih2 => exact (ih1 hn).trans (ih2 hn)
  | seq_cong _ _ ih1 ih2 => simp only [eval, ih1 hn, ih2 hn]
  | @par_cong n1 n2 c1 c1' c2 c2' h1 h2 ih1 ih2 =>
    rcases (by omega : (n1 = 0 ∧ n2 = 1) ∨ (n1 = 1 ∧ n2 = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [eval, m.eval_zero h1.hasType_both.1, m.eval_zero h1.hasType_both.2, ih2 rfl]
    · simp [eval, ih1 rfl, m.eval_zero h2.hasType_both.1, m.eval_zero h2.hasType_both.2]
  | ax ha => exact hS _ ha hn
  | canc hbt _ _ _ => exact absurd hbt (by decide)

end Trunc2Model

/-- `K = 2` model for `(1)`: `M_1 = Multiplicative (ZMod 4)`, `H = 1`, `Z = 0`. -/
def model_eq1 : Trunc2Model (Multiplicative (ZMod 4)) :=
  ⟨Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (0 : ZMod 4)⟩

/-- Plain-PROP independence of Equation `(1)` from all other axioms in `AllAx`
(covering both Figure 4 and `P13'`). -/
theorem indep_eq1_all :
    ¬ QCEqvSet (ExceptIn AllAx .ax1) false 1 (axEq .ax1).1 (axEq .ax1).2 := by
  intro h
  have hev : model_eq1.eval (axEq .ax1).1 = model_eq1.eval (axEq .ax1).2 := by
    refine model_eq1.eval_QCEqvSet (fun a ha har => ?_) h rfl
    cases a with
    | ax1 => exact absurd rfl ha.2
    | ax2 =>
      apply Multiplicative.toAdd.injective
      apply Fin.ext; rfl
    | ax3 =>
      apply Multiplicative.toAdd.injective
      apply Fin.ext; rfl
    | ax19 k hk => simp [axArity] at har; omega
    | _ => simp [axArity] at har
  have hval : (Multiplicative.toAdd (model_eq1.eval (axEq .ax1).1)).val =
              (Multiplicative.toAdd (model_eq1.eval (axEq .ax1).2)).val :=
    congrArg (fun x => (Multiplicative.toAdd x).val) hev
  exact absurd hval (by decide)

theorem indep_eq1 :
    ¬ QCEqvSet (ExceptAx .ax1) false 1 (axEq .ax1).1 (axEq .ax1).2 :=
  fun h => indep_eq1_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

theorem indep_eq1_P13p :
    ¬ QCEqvSet (ExceptIn P13p .ax1) false 1 (axEq .ax1).1 (axEq .ax1).2 :=
  fun h => indep_eq1_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

/-- `K = 2` model for `(2)`: `M_1 = Multiplicative (ZMod 4)`, `H = 0`, `Z = 1`. -/
def model_eq2 : Trunc2Model (Multiplicative (ZMod 4)) :=
  ⟨Multiplicative.ofAdd (0 : ZMod 4), Multiplicative.ofAdd (1 : ZMod 4)⟩

/-- Plain-PROP independence of Equation `(2)` from all other axioms in `AllAx`
(covering both Figure 4 and `P13'`). -/
theorem indep_eq2_all :
    ¬ QCEqvSet (ExceptIn AllAx .ax2) false 1 (axEq .ax2).1 (axEq .ax2).2 := by
  intro h
  have hev : model_eq2.eval (axEq .ax2).1 = model_eq2.eval (axEq .ax2).2 := by
    refine model_eq2.eval_QCEqvSet (fun a ha har => ?_) h rfl
    cases a with
    | ax2 => exact absurd rfl ha.2
    | ax1 =>
      apply Multiplicative.toAdd.injective
      apply Fin.ext; rfl
    | ax3 =>
      apply Multiplicative.toAdd.injective
      apply Fin.ext; rfl
    | ax19 k hk => simp [axArity] at har; omega
    | _ => simp [axArity] at har
  have hval : (Multiplicative.toAdd (model_eq2.eval (axEq .ax2).1)).val =
              (Multiplicative.toAdd (model_eq2.eval (axEq .ax2).2)).val :=
    congrArg (fun x => (Multiplicative.toAdd x).val) hev
  exact absurd hval (by decide)

theorem indep_eq2 :
    ¬ QCEqvSet (ExceptAx .ax2) false 1 (axEq .ax2).1 (axEq .ax2).2 :=
  fun h => indep_eq2_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

theorem indep_eq2_P13p :
    ¬ QCEqvSet (ExceptIn P13p .ax2) false 1 (axEq .ax2).1 (axEq .ax2).2 :=
  fun h => indep_eq2_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

/-- `K = 2` model for `(3)`: `M_1 = Equiv.Perm (Fin 3)`, `H = (0 1)`, `Z = (1 2)`. -/
def model_eq3 : Trunc2Model (Equiv.Perm (Fin 3)) :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2⟩

/-- Plain-PROP independence of Equation `(3)` from all other axioms in `AllAx`
(covering both Figure 4 and `P13'`). -/
theorem indep_eq3_all :
    ¬ QCEqvSet (ExceptIn AllAx .ax3) false 1 (axEq .ax3).1 (axEq .ax3).2 := by
  intro h
  have hev : model_eq3.eval (axEq .ax3).1 = model_eq3.eval (axEq .ax3).2 := by
    refine model_eq3.eval_QCEqvSet (fun a ha har => ?_) h rfl
    cases a with
    | ax3 => exact absurd rfl ha.2
    | ax1 => exact Equiv.swap_mul_self 0 1
    | ax2 => exact Equiv.swap_mul_self 1 2
    | ax19 k hk => simp [axArity] at har; omega
    | _ => simp [axArity] at har
  have h0 : model_eq3.eval (axEq .ax3).1 0 = model_eq3.eval (axEq .ax3).2 0 :=
    congrArg (fun f => f 0) hev
  exact absurd h0 (by decide)

theorem indep_eq3 :
    ¬ QCEqvSet (ExceptAx .ax3) false 1 (axEq .ax3).1 (axEq .ax3).2 :=
  fun h => indep_eq3_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

theorem indep_eq3_P13p :
    ¬ QCEqvSet (ExceptIn P13p .ax3) false 1 (axEq .ax3).1 (axEq .ax3).2 :=
  fun h => indep_eq3_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

/-! ## Section 5: Arity-3 Truncated PROP Models (`Trunc3Model`, `withCanc = false`) -/

/-- An arity-3 truncated PROP model: interprets 1-qubit circuits in `M1` and 2-qubit circuits
in `M2`, with commuting monoid homomorphisms `l, r : M1 →* M2` for `x ⊗ id1` and `id1 ⊗ x`,
and collapses all circuits of arity `≥ 3` (automatically validating `(12)–(19)` and `(18')`). -/
structure Trunc3Model (M1 M2 : Type*) [Monoid M1] [Monoid M2] where
  l : M1 →* M2
  r : M1 →* M2
  lr_comm : ∀ x y : M1, l x * r y = r y * l x
  h1 : M1
  z1 : M1
  sw : M2
  cz : M2
  ch : M2
  sw_invol : sw * sw = 1
  sw_nat : ∀ x : M1, sw * l x = r x * sw

namespace Trunc3Model

variable {M1 M2 : Type*} [Monoid M1] [Monoid M2] (m : Trunc3Model M1 M2)

/-- Evaluate a 1-qubit (or 0-qubit) circuit in `M1`. -/
def eval1 : Circ → M1
  | .empty => 1
  | .id1 => 1
  | .swap => 1
  | .H => m.h1
  | .Z => m.z1
  | .CZ => 1
  | .CH => 1
  | .seq c2 c1 => eval1 c2 * eval1 c1
  | .par c1 c2 => eval1 c1 * eval1 c2

/-- Evaluate a 2-qubit circuit in `M2`. -/
def eval2 : Circ → M2
  | .empty => 1
  | .id1 => 1
  | .swap => m.sw
  | .H => 1
  | .Z => 1
  | .CZ => m.cz
  | .CH => m.ch
  | .seq c2 c1 => eval2 c2 * eval2 c1
  | .par c1 c2 =>
    match c1.arity?, c2.arity? with
    | some 0, some 2 => eval2 c2
    | some 2, some 0 => eval2 c1
    | some 1, some 1 => m.l (m.eval1 c1) * m.r (m.eval1 c2)
    | _, _ => 1

@[simp] lemma eval1_seq (c2 c1 : Circ) : m.eval1 (.seq c2 c1) = m.eval1 c2 * m.eval1 c1 := rfl
@[simp] lemma eval1_H : m.eval1 .H = m.h1 := rfl
@[simp] lemma eval1_Z : m.eval1 .Z = m.z1 := rfl
@[simp] lemma eval1_id1 : m.eval1 .id1 = 1 := rfl
@[simp] lemma eval2_seq (c2 c1 : Circ) : m.eval2 (.seq c2 c1) = m.eval2 c2 * m.eval2 c1 := rfl
@[simp] lemma eval2_swap : m.eval2 .swap = m.sw := rfl
@[simp] lemma eval2_CZ : m.eval2 .CZ = m.cz := rfl
@[simp] lemma eval2_CH : m.eval2 .CH = m.ch := rfl

lemma eval1_zero {c : Circ} (hc : HasType c 0) : m.eval1 c = 1 := by
  generalize hn : (0 : ℕ) = n at hc
  induction hc with
  | empty => rfl
  | id1 | swap | H | Z | CZ | CH => omega
  | seq _ _ ih2 ih1 => simp [eval1, ih2 hn, ih1 hn]
  | @par n1 n2 _ _ _ _ ih1 ih2 =>
    have h1 : n1 = 0 := by omega
    have h2 : n2 = 0 := by omega
    simp [eval1, ih1 h1.symm, ih2 h2.symm]

@[simp] lemma eval1_idN (k : ℕ) : m.eval1 (idN k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [idN, eval1, ih]

lemma eval2_par_02 {c1 c2 : Circ} (h1 : HasType c1 0) (h2 : HasType c2 2) :
    m.eval2 (.par c1 c2) = m.eval2 c2 := by
  simp [eval2, arity?_eq_some_iff.mpr h1, arity?_eq_some_iff.mpr h2]

lemma eval2_par_20 {c1 c2 : Circ} (h1 : HasType c1 2) (h2 : HasType c2 0) :
    m.eval2 (.par c1 c2) = m.eval2 c1 := by
  simp [eval2, arity?_eq_some_iff.mpr h1, arity?_eq_some_iff.mpr h2]

lemma eval2_par_11 {c1 c2 : Circ} (h1 : HasType c1 1) (h2 : HasType c2 1) :
    m.eval2 (.par c1 c2) = m.l (m.eval1 c1) * m.r (m.eval1 c2) := by
  simp [eval2, arity?_eq_some_iff.mpr h1, arity?_eq_some_iff.mpr h2]

@[simp] lemma eval2_idN2 : m.eval2 (idN 2) = 1 := by
  change m.eval2 (.par (.par .empty .id1) .id1) = 1
  have h1 : HasType (.par .empty .id1) 1 := by simpa using HasType.par .empty .id1
  rw [m.eval2_par_11 h1 .id1]
  simp [eval1]

theorem eval_PROPEqv {n c1 c2} (h : PROPEqv n c1 c2) :
    (n = 1 → m.eval1 c1 = m.eval1 c2) ∧ (n = 2 → m.eval2 c1 = m.eval2 c2) := by
  induction h with
  | refl _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | symm _ ih => exact ⟨fun h1 => (ih.1 h1).symm, fun h2 => (ih.2 h2).symm⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨fun h1 => (ih1.1 h1).trans (ih2.1 h1), fun h2 => (ih1.2 h2).trans (ih2.2 h2)⟩
  | seq_cong _ _ ih1 ih2 =>
    exact ⟨fun h1 => by simp [eval1, ih1.1 h1, ih2.1 h1],
           fun h2 => by simp [eval2, ih1.2 h2, ih2.2 h2]⟩
  | @par_cong n1 n2 c1 c1' c2 c2' h1 h2 ih1 ih2 =>
    constructor
    · intro hn
      rcases (by omega : (n1 = 0 ∧ n2 = 1) ∨ (n1 = 1 ∧ n2 = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [eval1, m.eval1_zero h1.hasType_left, m.eval1_zero h1.hasType_right, ih2.1 rfl]
      · simp [eval1, ih1.1 rfl, m.eval1_zero h2.hasType_left, m.eval1_zero h2.hasType_right]
    · intro hn
      rcases (by omega : (n1 = 0 ∧ n2 = 2) ∨ (n1 = 1 ∧ n2 = 1) ∨ (n1 = 2 ∧ n2 = 0)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [m.eval2_par_02 h1.hasType_left h2.hasType_left,
            m.eval2_par_02 h1.hasType_right h2.hasType_right, ih2.2 rfl]
      · rw [m.eval2_par_11 h1.hasType_left h2.hasType_left,
            m.eval2_par_11 h1.hasType_right h2.hasType_right, ih1.1 rfl, ih2.1 rfl]
      · rw [m.eval2_par_20 h1.hasType_left h2.hasType_left,
            m.eval2_par_20 h1.hasType_right h2.hasType_right, ih1.2 rfl]
  | id_left _ =>
    exact ⟨fun h1 => by subst h1; simp [eval1], fun h2 => by subst h2; simp [eval2]⟩
  | id_right _ =>
    exact ⟨fun h1 => by subst h1; simp [eval1], fun h2 => by subst h2; simp [eval2]⟩
  | seq_assoc _ _ _ =>
    exact ⟨fun _ => by simp [eval1, mul_assoc], fun _ => by simp [eval2, mul_assoc]⟩
  | empty_left hc =>
    exact ⟨fun _ => by simp [eval1], fun h2 => by subst h2; exact m.eval2_par_02 .empty hc⟩
  | empty_right hc =>
    exact ⟨fun _ => by simp [eval1], fun h2 => by subst h2; exact m.eval2_par_20 hc .empty⟩
  | @par_assoc n1 n2 n3 c1 c2 c3 h1 h2 h3 =>
    constructor
    · intro _; simp [eval1, mul_assoc]
    · intro hn
      rcases (by omega :
          (n1 = 0 ∧ n2 = 0 ∧ n3 = 2) ∨ (n1 = 0 ∧ n2 = 2 ∧ n3 = 0) ∨
          (n1 = 2 ∧ n2 = 0 ∧ n3 = 0) ∨ (n1 = 0 ∧ n2 = 1 ∧ n3 = 1) ∨
          (n1 = 1 ∧ n2 = 0 ∧ n3 = 1) ∨ (n1 = 1 ∧ n2 = 1 ∧ n3 = 0)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [m.eval2_par_02 (.par h1 h2) h3, m.eval2_par_02 h1 (.par h2 h3), m.eval2_par_02 h2 h3]
      · rw [m.eval2_par_20 (.par h1 h2) h3, m.eval2_par_02 h1 h2,
            m.eval2_par_02 h1 (.par h2 h3), m.eval2_par_20 h2 h3]
      · rw [m.eval2_par_20 (.par h1 h2) h3, m.eval2_par_20 h1 h2,
            m.eval2_par_20 h1 (.par h2 h3)]
      · rw [m.eval2_par_11 (.par h1 h2) h3, m.eval2_par_02 h1 (.par h2 h3),
            m.eval2_par_11 h2 h3]
        simp [eval1, m.eval1_zero h1]
      · rw [m.eval2_par_11 (.par h1 h2) h3, m.eval2_par_11 h1 (.par h2 h3)]
        simp [eval1, m.eval1_zero h2]
      · rw [m.eval2_par_20 (.par h1 h2) h3, m.eval2_par_11 h1 h2,
            m.eval2_par_11 h1 (.par h2 h3)]
        simp [eval1, m.eval1_zero h3]
  | @interchange n1 n2 c1 c2 c3 c4 h1 h2 h3 h4 =>
    constructor
    · intro hn
      rcases (by omega : (n1 = 0 ∧ n2 = 1) ∨ (n1 = 1 ∧ n2 = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [eval1, m.eval1_zero h1, m.eval1_zero h2]
      · simp [eval1, m.eval1_zero h3, m.eval1_zero h4]
    · intro hn
      rcases (by omega : (n1 = 0 ∧ n2 = 2) ∨ (n1 = 1 ∧ n2 = 1) ∨ (n1 = 2 ∧ n2 = 0)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [m.eval2_par_02 (.seq h2 h1) (.seq h4 h3)]
        change m.eval2 c4 * m.eval2 c3 = m.eval2 (.par c2 c4) * m.eval2 (.par c1 c3)
        rw [m.eval2_par_02 h2 h4, m.eval2_par_02 h1 h3]
      · rw [m.eval2_par_11 (.seq h2 h1) (.seq h4 h3)]
        change m.l (m.eval1 c2 * m.eval1 c1) * m.r (m.eval1 c4 * m.eval1 c3) =
               m.eval2 (.par c2 c4) * m.eval2 (.par c1 c3)
        rw [m.eval2_par_11 h2 h4, m.eval2_par_11 h1 h3]
        simp only [map_mul, mul_assoc]
        congr 1
        rw [← mul_assoc (m.l (m.eval1 c1)), m.lr_comm, mul_assoc]
      · rw [m.eval2_par_20 (.seq h2 h1) (.seq h4 h3)]
        change m.eval2 c2 * m.eval2 c1 = m.eval2 (.par c2 c4) * m.eval2 (.par c1 c3)
        rw [m.eval2_par_20 h2 h4, m.eval2_par_20 h1 h3]
  | @swap_nat k c hc =>
    constructor
    · intro h1
      have hk : k = 0 := by omega
      subst hk
      simp [sigma, eval1, m.eval1_zero hc]
    · intro h2
      have hk : k = 1 := by omega
      subst hk
      have hsig : m.eval2 (sigma 1) = m.sw := by
        change m.eval2 (.par .swap .empty) * m.eval2 (.par .id1 .id1) = m.sw
        rw [m.eval2_par_20 .swap .empty, m.eval2_par_11 .id1 .id1]
        simp [eval1, eval2]
      change m.eval2 (sigma 1) * m.eval2 (.par c .id1) = m.eval2 (.par .id1 c) * m.eval2 (sigma 1)
      rw [hsig, m.eval2_par_11 hc .id1, m.eval2_par_11 .id1 hc]
      simp only [eval1, map_one, mul_one, one_mul]
      exact m.sw_nat (m.eval1 c)
  | swap_invol =>
    exact ⟨fun h1 => by omega, fun _ => by
      change m.sw * m.sw = m.eval2 (.par .id1 .id1)
      rw [m.eval2_par_11 .id1 .id1]
      simpa [eval1] using m.sw_invol⟩

theorem eval_QCEqvSet {S : AxId → Prop}
    (h1 : ∀ a, S a → axArity a = 1 → m.eval1 (axEq a).1 = m.eval1 (axEq a).2)
    (h2 : ∀ a, S a → axArity a = 2 → m.eval2 (axEq a).1 = m.eval2 (axEq a).2)
    {n c1 c2} (h : QCEqvSet S false n c1 c2) :
    (n = 1 → m.eval1 c1 = m.eval1 c2) ∧ (n = 2 → m.eval2 c1 = m.eval2 c2) := by
  induction h with
  | prop hp => exact m.eval_PROPEqv hp
  | symm _ ih => exact ⟨fun hn => (ih.1 hn).symm, fun hn => (ih.2 hn).symm⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨fun hn => (ih1.1 hn).trans (ih2.1 hn), fun hn => (ih1.2 hn).trans (ih2.2 hn)⟩
  | seq_cong _ _ ih1 ih2 =>
    exact ⟨fun hn => by simp [eval1, ih1.1 hn, ih2.1 hn],
           fun hn => by simp [eval2, ih1.2 hn, ih2.2 hn]⟩
  | @par_cong n1 n2 c1 c1' c2 c2' hc1 hc2 ih1 ih2 =>
    constructor
    · intro hn
      rcases (by omega : (n1 = 0 ∧ n2 = 1) ∨ (n1 = 1 ∧ n2 = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [eval1, m.eval1_zero hc1.hasType_both.1, m.eval1_zero hc1.hasType_both.2, ih2.1 rfl]
      · simp [eval1, ih1.1 rfl, m.eval1_zero hc2.hasType_both.1, m.eval1_zero hc2.hasType_both.2]
    · intro hn
      rcases (by omega : (n1 = 0 ∧ n2 = 2) ∨ (n1 = 1 ∧ n2 = 1) ∨ (n1 = 2 ∧ n2 = 0)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [m.eval2_par_02 hc1.hasType_both.1 hc2.hasType_both.1,
            m.eval2_par_02 hc1.hasType_both.2 hc2.hasType_both.2, ih2.2 rfl]
      · rw [m.eval2_par_11 hc1.hasType_both.1 hc2.hasType_both.1,
            m.eval2_par_11 hc1.hasType_both.2 hc2.hasType_both.2, ih1.1 rfl, ih2.1 rfl]
      · rw [m.eval2_par_20 hc1.hasType_both.1 hc2.hasType_both.1,
            m.eval2_par_20 hc1.hasType_both.2 hc2.hasType_both.2, ih1.2 rfl]
  | ax ha => exact ⟨fun hn => h1 _ ha hn, fun hn => h2 _ ha hn⟩
  | canc hbt _ _ _ => exact absurd hbt (by decide)

end Trunc3Model

/-! ### Model 5: `K = 3` model `ZMod 2 → ZMod 4` separating `(5)` -/

def embZ2Z4 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) where
  toFun x := Multiplicative.ofAdd (if (Multiplicative.toAdd x).val = 0 then (0 : ZMod 4) else 2)
  map_one' := rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    apply Fin.ext
    change (if ((Multiplicative.toAdd x + Multiplicative.toAdd y : ZMod 2).val = 0) then (0 : ZMod 4) else 2).val =
           ((if (Multiplicative.toAdd x).val = 0 then (0 : ZMod 4) else 2) +
            (if (Multiplicative.toAdd y).val = 0 then (0 : ZMod 4) else 2)).val
    generalize Multiplicative.toAdd x = a
    generalize Multiplicative.toAdd y = b
    fin_cases a <;> fin_cases b <;> rfl

/-- `K = 3` model for `(5)`: `M_1 = ZMod 2 → M_2 = ZMod 4`, `(H, Z, swap, CZ, CH) = (2, 0, 0, 0, 1)`. -/
def model_eq5 : Trunc3Model (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4)) where
  l := embZ2Z4
  r := embZ2Z4
  lr_comm x y := mul_comm _ _
  h1 := Multiplicative.ofAdd (1 : ZMod 2)
  z1 := Multiplicative.ofAdd (0 : ZMod 2)
  sw := Multiplicative.ofAdd (0 : ZMod 4)
  cz := Multiplicative.ofAdd (0 : ZMod 4)
  ch := Multiplicative.ofAdd (1 : ZMod 4)
  sw_invol := by apply Multiplicative.toAdd.injective; apply Fin.ext; rfl
  sw_nat x := mul_comm _ _

/-- Plain-PROP independence of Equation `(5)` from Figure 4 `ExceptAx .ax5`. -/
theorem indep_eq5 :
    ¬ QCEqvSet (ExceptAx .ax5) false 2 (axEq .ax5).1 (axEq .ax5).2 := by
  intro h
  have hev : model_eq5.eval2 (axEq .ax5).1 = model_eq5.eval2 (axEq .ax5).2 := by
    refine (model_eq5.eval_QCEqvSet (fun a ha har => ?_) (fun a ha har => ?_) h).2 rfl
    · cases a with
      | ax1 | ax2 | ax3 =>
        apply Multiplicative.toAdd.injective; apply Fin.ext; rfl
      | ax19 k hk => simp [axArity] at har; omega
      | _ => simp [axArity] at har
    · cases a with
      | ax5 => exact absurd rfl ha.2
      | ax11p => exact absurd rfl ha.1.1
      | ax4 | ax6 | ax7 | ax8 | ax9 | ax10 | ax11 =>
        apply Multiplicative.toAdd.injective; apply Fin.ext; rfl
      | ax19 k hk => simp [axArity] at har; omega
      | _ => simp [axArity] at har
  have hval : (Multiplicative.toAdd (model_eq5.eval2 (axEq .ax5).1)).val =
              (Multiplicative.toAdd (model_eq5.eval2 (axEq .ax5).2)).val :=
    congrArg (fun x => (Multiplicative.toAdd x).val) hev
  exact absurd hval (by decide)

/-! ### Model 10: `K = 3` FinSet model `Unit → Equiv.Perm (Fin 4)` separating `(10)` -/

def swapFin4 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
def cnotFin4 : Equiv.Perm (Fin 4) := Equiv.swap 2 3

/-- `K = 3` model for `(10)`: `M_1 = Unit`, `M_2 = Equiv.Perm (Fin 4)`, `CZ = swap`, `CH = CNOT`. -/
def model_eq10 : Trunc3Model Unit (Equiv.Perm (Fin 4)) where
  l := 1
  r := 1
  lr_comm _ _ := rfl
  h1 := ()
  z1 := ()
  sw := swapFin4
  cz := swapFin4
  ch := cnotFin4
  sw_invol := Equiv.swap_mul_self 1 2
  sw_nat _ := by simp

private lemma model_eq10_par11 {c1 c2 : Circ} (h1 : HasType c1 1) (h2 : HasType c2 1) :
    model_eq10.eval2 (.par c1 c2) = 1 := by
  rw [model_eq10.eval2_par_11 h1 h2]
  simp [model_eq10]

private lemma model_eq10_CZW : model_eq10.eval2 CZ_top_white = swapFin4 := by
  simp only [CZ_top_white, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CZ,
             model_eq10_par11 hasType_X .id1, one_mul, mul_one]
  rfl

private lemma model_eq10_CHW : model_eq10.eval2 CH_top_white = cnotFin4 := by
  simp only [CH_top_white, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
             model_eq10_par11 hasType_X .id1, one_mul, mul_one]
  rfl

/-- Plain-PROP independence of Equation `(10)` from all other axioms in `AllAx`
(covering both Figure 4 and `P13'`). -/
theorem indep_eq10_all :
    ¬ QCEqvSet (ExceptIn AllAx .ax10) false 2 (axEq .ax10).1 (axEq .ax10).2 := by
  intro h
  have hev : model_eq10.eval2 (axEq .ax10).1 = model_eq10.eval2 (axEq .ax10).2 := by
    refine (model_eq10.eval_QCEqvSet (fun _ _ _ => rfl) (fun a ha har => ?_) h).2 rfl
    cases a with
    | ax10 => exact absurd rfl ha.2
    | ax4 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CZ,
                 Trunc3Model.eval2_idN2]
      exact Equiv.swap_mul_self 1 2
    | ax5 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
                 Trunc3Model.eval2_idN2]
      exact Equiv.swap_mul_self 2 3
    | ax6 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CZ,
                 model_eq10_CZW, model_eq10_par11 .id1 .Z]
      exact Equiv.swap_mul_self 1 2
    | ax7 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
                 model_eq10_CHW, model_eq10_par11 .id1 .H]
      exact Equiv.swap_mul_self 2 3
    | ax8 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_swap,
                 Trunc3Model.eval2_CZ, model_eq10_par11 .H .H, one_mul]
      change swapFin4 = swapFin4 * (swapFin4 * swapFin4)
      have hsw : swapFin4 * swapFin4 = 1 := Equiv.swap_mul_self 1 2
      rw [← mul_assoc, hsw, one_mul]
    | ax9 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_swap,
                 Trunc3Model.eval2_CZ]
      rfl
    | ax11 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
                 model_eq10_par11 .H .id1, model_eq10_par11 .Z .id1, one_mul, mul_one]
    | ax11p =>
      simp only [axEq, power, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
                 model_eq10_par11 .H .id1, model_eq10_par11 .id1 .H,
                 Trunc3Model.eval2_idN2, one_mul, mul_one]
      change cnotFin4 * (cnotFin4 * (cnotFin4 * cnotFin4)) = 1
      have hcn : cnotFin4 * cnotFin4 = 1 := Equiv.swap_mul_self 2 3
      rw [← mul_assoc, hcn, one_mul]
    | ax19 k hk => simp [axArity] at har; omega
    | _ => simp [axArity] at har
  simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
             model_eq10_CZW] at hev
  have h1 : (swapFin4 * cnotFin4) 1 = (cnotFin4 * swapFin4) 1 := congrArg (fun f => f 1) hev
  exact absurd h1 (by decide)

theorem indep_eq10 :
    ¬ QCEqvSet (ExceptAx .ax10) false 2 (axEq .ax10).1 (axEq .ax10).2 :=
  fun h => indep_eq10_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

theorem indep_eq10_P13p :
    ¬ QCEqvSet (ExceptIn P13p .ax10) false 2 (axEq .ax10).1 (axEq .ax10).2 :=
  fun h => indep_eq10_all (h.mono (fun _ ha => ⟨trivial, ha.2⟩) id)

/-! ### Fast Kernel-Checked Matrix Infrastructure over `ZMod 7` (`1/√2 = 2 ∈ ZMod 7`) -/

section Z7Matrices

/-- `n × n` matrix over `ZMod 7`. -/
abbrev Z7Mat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 7)

/-- Fast addition in `ZMod 7` with zero `Eq.rec` overhead in kernel reduction. -/
def f7Add (a b : ZMod 7) : ZMod 7 := ⟨(a.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩

/-- Fast multiplication in `ZMod 7` with zero `Eq.rec` overhead in kernel reduction. -/
def f7Mul (a b : ZMod 7) : ZMod 7 := ⟨(a.val * b.val) % 7, Nat.mod_lt _ (by decide)⟩

lemma f7Add_eq (a b : ZMod 7) : f7Add a b = a + b := by
  apply Fin.ext; exact (ZMod.val_add a b).symm

lemma f7Mul_eq (a b : ZMod 7) : f7Mul a b = a * b := by
  apply Fin.ext; exact (ZMod.val_mul a b).symm

/-- Recursive finite sum in `ZMod 7` for fast kernel evaluation. -/
def sumF7 (f : ℕ → ZMod 7) : ℕ → ZMod 7
  | 0 => 0
  | n + 1 => f7Add (sumF7 f n) (f n)

lemma sumF7_eq_sum (n : ℕ) (f : ℕ → ZMod 7) :
    sumF7 f n = ∑ k : Fin n, f k.val := by
  induction n with
  | zero => simp [sumF7]
  | succ n ih =>
    rw [sumF7, f7Add_eq, ih, Fin.sum_univ_castSucc]
    rfl

/-- Fast computable matrix multiplication equal to Mathlib's `A * B`. -/
def mulFast {n : ℕ} (A B : Z7Mat n) : Z7Mat n :=
  fun i j => sumF7 (fun k => if hk : k < n then f7Mul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ j) else 0) n

lemma mulFast_eq_mul {n : ℕ} (A B : Z7Mat n) : mulFast A B = A * B := by
  ext i j
  simp only [mulFast, Matrix.mul_apply, sumF7_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [k.isLt, f7Mul_eq]

/-- Fast computable identity matrix equal to `(1 : Z7Mat n)`. -/
def matOne (n : ℕ) : Z7Mat n := fun i j => if i.val == j.val then 1 else 0

lemma matOne_eq (n : ℕ) : matOne n = 1 := by
  ext i j; simp [matOne, Matrix.one_apply, Fin.ext_iff]

/-- Recursive boolean universal quantifier over `{0, ..., n - 1}`. -/
def allNat (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allNat p n && p n

lemma allNat_eq_true {p : ℕ → Bool} {n : ℕ} (h : allNat p n = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.1 k hlt
    · exact h.2

/-- Fast kernel-reducible equality checker for `Z7Mat n`. -/
def matEqBool {n : ℕ} (A B : Z7Mat n) : Bool :=
  allNat (fun i =>
    if hi : i < n then
      allNat (fun j => if hj : j < n then (A ⟨i, hi⟩ ⟨j, hj⟩).val == (B ⟨i, hi⟩ ⟨j, hj⟩).val else true) n
    else true) n

lemma eq_of_matEqBool {n : ℕ} {A B : Z7Mat n} (h : matEqBool A B = true) : A = B := by
  ext i j
  have hi := allNat_eq_true h i.val i.isLt
  simp only [i.isLt, ↓reduceDIte] at hi
  have hj := allNat_eq_true hi j.val j.isLt
  simp only [j.isLt, ↓reduceDIte, beq_iff_eq] at hj
  exact Fin.ext hj

/-- Lightweight list tabulation avoiding deep `List.ofFn` kernel reduction. -/
def tabListAux (f : ℕ → ZMod 7) : ℕ → List (ZMod 7) → List (ZMod 7)
  | 0, acc => acc
  | n + 1, acc => tabListAux f n (f n :: acc)

def tabList (n : ℕ) (f : Fin n → ZMod 7) : List (ZMod 7) :=
  tabListAux (fun k => if hk : k < n then f ⟨k, hk⟩ else 0) n []

private lemma tabListAux_getD (f : ℕ → ZMod 7) :
    ∀ (m : ℕ) (acc : List (ZMod 7)) (k : ℕ),
      (tabListAux f m acc).getD k 0 = if k < m then f k else acc.getD (k - m) 0
  | 0, acc, k => by simp [tabListAux]
  | m + 1, acc, k => by
    rw [tabListAux, tabListAux_getD]
    by_cases hlt : k < m
    · have hlt' : k < m + 1 := by omega
      simp [hlt, hlt']
    · by_cases heq : k = m
      · subst heq; simp
      · have hlt' : ¬ k < m + 1 := by omega
        have hsub : k - m = (k - (m + 1)) + 1 := by omega
        simp [hlt, hlt', hsub]

lemma tabList_getD {n : ℕ} (f : Fin n → ZMod 7) (k : ℕ) (hk : k < n) :
    (tabList n f).getD k 0 = f ⟨k, hk⟩ := by
  unfold tabList
  rw [tabListAux_getD]
  simp [hk]

/-- Fast kernel-reducible equality checker for `List (ZMod 7)`. -/
def listEqBool : List (ZMod 7) → List (ZMod 7) → Bool
  | [], [] => true
  | a :: as, b :: bs => (a.val == b.val) && listEqBool as bs
  | _, _ => false

lemma eq_of_listEqBool : ∀ {l1 l2 : List (ZMod 7)}, listEqBool l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [listEqBool] at h
  | [], _ :: _, h => by simp [listEqBool] at h
  | a :: as, b :: bs, h => by
    simp only [listEqBool, Bool.and_eq_true, beq_iff_eq] at h
    rw [Fin.ext h.1, eq_of_listEqBool h.2]

/-- Fast memoized matrix-vector step on `List (ZMod 7)` (linear in chain length!). -/
def vecMulFast {n : ℕ} (A : Z7Mat n) (v : List (ZMod 7)) : List (ZMod 7) :=
  tabList n (fun i : Fin n =>
    sumF7 (fun k => if hk : k < n then f7Mul (A i ⟨k, hk⟩) (v.getD k 0) else 0) n)

lemma vecMulFast_eq_mulVec {n : ℕ} (A : Z7Mat n) (v : Fin n → ZMod 7) :
    vecMulFast A (tabList n v) = tabList n (A.mulVec v) := by
  unfold vecMulFast
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, sumF7_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [k.isLt, ↓reduceDIte, f7Mul_eq]
  rw [tabList_getD v k.val k.isLt]

/-- Kronecker product on `Z7Mat d` producing a `Z7Mat (d * d)`. -/
def kronZ7 {d : ℕ} (hd : 0 < d) (A B : Z7Mat d) : Z7Mat (d * d) :=
  fun i j =>
    f7Mul (A ⟨i.val / d, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / d, Nat.div_lt_of_lt_mul j.isLt⟩)
          (B ⟨i.val % d, Nat.mod_lt _ hd⟩ ⟨j.val % d, Nat.mod_lt _ hd⟩)

/-- Swap matrix on `Fin (d * d)` swapping high and low `d`-ary digits. -/
def swapZ7 {d : ℕ} (_hd : 0 < d) : Z7Mat (d * d) :=
  fun i j => if (i.val / d == j.val % d) && (i.val % d == j.val / d) then 1 else 0

/-- Bijection `Fin d × Fin d ≃ Fin (d * d)` matching `kronZ7`. -/
def splitFin {d : ℕ} (hd : 0 < d) : Fin d × Fin d ≃ Fin (d * d) where
  toFun p := ⟨p.1.val * d + p.2.val, by
    have h1 := p.1.isLt; have h2 := p.2.isLt
    have hle : (p.1.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d h1
    nlinarith⟩
  invFun i := (⟨i.val / d, Nat.div_lt_of_lt_mul i.isLt⟩, ⟨i.val % d, Nat.mod_lt _ hd⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_comm p.1.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by
    ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]

lemma kronZ7_one_one {d : ℕ} (hd : 0 < d) :
    kronZ7 hd (1 : Z7Mat d) (1 : Z7Mat d) = 1 := by
  ext i j
  simp only [kronZ7, f7Mul_eq, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (splitFin hd).symm i ≠ (splitFin hd).symm j :=
      fun h => hij ((splitFin hd).symm.injective h)
    simp only [hij, ↓reduceIte]
    by_cases h1 : (⟨i.val / d, Nat.div_lt_of_lt_mul i.isLt⟩ : Fin d) =
                  ⟨j.val / d, Nat.div_lt_of_lt_mul j.isLt⟩
    · have h2 : (⟨i.val % d, Nat.mod_lt _ hd⟩ : Fin d) ≠ ⟨j.val % d, Nat.mod_lt _ hd⟩ := by
        intro h2; exact hne (Prod.ext h1 h2)
      simp [h1, h2]
    · simp [h1]

lemma kronZ7_mul {d : ℕ} (hd : 0 < d) (A2 A1 B2 B1 : Z7Mat d) :
    kronZ7 hd (A2 * A1) (B2 * B1) = kronZ7 hd A2 B2 * kronZ7 hd A1 B1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [kronZ7, f7Mul_eq, Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  rw [← (splitFin hd).sum_comp]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp1 : ((splitFin hd p).val / d) = p.1.val := by
    dsimp [splitFin]
    rw [Nat.mul_comm p.1.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
  have hp2 : ((splitFin hd p).val % d) = p.2.val := by
    dsimp [splitFin]
    rw [Nat.mul_comm p.1.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  have hf1 : (⟨(splitFin hd p).val / d, Nat.div_lt_of_lt_mul (splitFin hd p).isLt⟩ : Fin d) = p.1 :=
    Fin.ext hp1
  have hf2 : (⟨(splitFin hd p).val % d, Nat.mod_lt _ hd⟩ : Fin d) = p.2 :=
    Fin.ext hp2
  rw [hf1, hf2]
  ring

def swapIndex {d : ℕ} (hd : 0 < d) (i : Fin (d * d)) : Fin (d * d) :=
  splitFin hd ((splitFin hd).symm i).swap

private lemma swapIndex_invol {d : ℕ} (hd : 0 < d) (i : Fin (d * d)) :
    swapIndex hd (swapIndex hd i) = i := by
  simp [swapIndex]

private lemma swapZ7_eq_perm {d : ℕ} (hd : 0 < d) (i j : Fin (d * d)) :
    swapZ7 hd i j = if i = swapIndex hd j then 1 else 0 := by
  simp only [swapZ7]
  have hiff : ((i.val / d == j.val % d) && (i.val % d == j.val / d)) = true ↔
      i = swapIndex hd j := by
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      apply (splitFin hd).symm.injective
      simp only [swapIndex, Equiv.symm_apply_apply]
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro h
      have hs := congrArg (splitFin hd).symm h
      simp only [swapIndex, Equiv.symm_apply_apply] at hs
      exact ⟨congrArg (fun p => p.1.val) hs, congrArg (fun p => p.2.val) hs⟩
  by_cases h : i = swapIndex hd j
  · rw [hiff.mpr h]; simp [h]
  · have hf : ((i.val / d == j.val % d) && (i.val % d == j.val / d)) = false := by
      cases hb : ((i.val / d == j.val % d) && (i.val % d == j.val / d))
      · rfl
      · exact absurd (hiff.mp hb) h
    simp [h, hf]

lemma swapZ7_invol {d : ℕ} (hd : 0 < d) : swapZ7 hd * swapZ7 hd = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin (d * d),
      swapZ7 hd i k * swapZ7 hd k j = if k = swapIndex hd j then (if i = j then 1 else 0) else 0 := by
    intro k
    rw [swapZ7_eq_perm hd i k, swapZ7_eq_perm hd k j]
    by_cases hk : k = swapIndex hd j
    · subst hk; simp [swapIndex_invol]
    · simp [hk]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

lemma swapZ7_nat {d : ℕ} (hd : 0 < d) (A : Z7Mat d) :
    swapZ7 hd * kronZ7 hd A 1 = kronZ7 hd 1 A * swapZ7 hd := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs : ∀ k : Fin (d * d),
      swapZ7 hd i k * kronZ7 hd A 1 k j =
      if k = swapIndex hd i then kronZ7 hd A 1 (swapIndex hd i) j else 0 := by
    intro k
    rw [swapZ7_eq_perm hd i k]
    have hiff : i = swapIndex hd k ↔ k = swapIndex hd i := by
      constructor
      · intro h; rw [h, swapIndex_invol]
      · intro h; rw [h, swapIndex_invol]
    simp only [hiff]
    split_ifs with h
    · subst h; simp
    · simp
  have hrhs : ∀ k : Fin (d * d),
      kronZ7 hd 1 A i k * swapZ7 hd k j =
      if k = swapIndex hd j then kronZ7 hd 1 A i (swapIndex hd j) else 0 := by
    intro k
    rw [swapZ7_eq_perm hd k j]
    split_ifs with h
    · subst h; simp
    · simp
  simp_rw [hlhs, hrhs]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, kronZ7, f7Mul_eq]
  have hsi1 : (swapIndex hd i).val / d = i.val % d := by
    have := congrArg (fun p => p.1.val) ((splitFin hd).symm_apply_apply ((splitFin hd).symm i).swap)
    simpa [swapIndex, splitFin] using this
  have hsi2 : (swapIndex hd i).val % d = i.val / d := by
    have := congrArg (fun p => p.2.val) ((splitFin hd).symm_apply_apply ((splitFin hd).symm i).swap)
    simpa [swapIndex, splitFin] using this
  have hsj1 : (swapIndex hd j).val / d = j.val % d := by
    have := congrArg (fun p => p.1.val) ((splitFin hd).symm_apply_apply ((splitFin hd).symm j).swap)
    simpa [swapIndex, splitFin] using this
  have hsj2 : (swapIndex hd j).val % d = j.val / d := by
    have := congrArg (fun p => p.2.val) ((splitFin hd).symm_apply_apply ((splitFin hd).symm j).swap)
    simpa [swapIndex, splitFin] using this
  have h1 : (⟨(swapIndex hd i).val / d, Nat.div_lt_of_lt_mul (swapIndex hd i).isLt⟩ : Fin d) =
            ⟨i.val % d, Nat.mod_lt _ hd⟩ := Fin.ext hsi1
  have h2 : (⟨(swapIndex hd i).val % d, Nat.mod_lt _ hd⟩ : Fin d) =
            ⟨i.val / d, Nat.div_lt_of_lt_mul i.isLt⟩ := Fin.ext hsi2
  have h3 : (⟨(swapIndex hd j).val / d, Nat.div_lt_of_lt_mul (swapIndex hd j).isLt⟩ : Fin d) =
            ⟨j.val % d, Nat.mod_lt _ hd⟩ := Fin.ext hsj1
  have h4 : (⟨(swapIndex hd j).val % d, Nat.mod_lt _ hd⟩ : Fin d) =
            ⟨j.val / d, Nat.div_lt_of_lt_mul j.isLt⟩ := Fin.ext hsj2
  rw [h1, h2, h3, h4]
  simp only [Matrix.one_apply]
  by_cases heq : (⟨i.val / d, Nat.div_lt_of_lt_mul i.isLt⟩ : Fin d) = ⟨j.val % d, Nat.mod_lt _ hd⟩
  · simp [heq]
  · simp [heq]

/-- Construct a `Trunc3Model (Z7Mat d) (Z7Mat (d * d))` for any `d > 0` and gate matrices. -/
def mkMatZ7Model {d : ℕ} (hd : 0 < d) (h1 z1 : Z7Mat d) (cz ch : Z7Mat (d * d)) :
    Trunc3Model (Z7Mat d) (Z7Mat (d * d)) where
  l :=
    { toFun := fun A => kronZ7 hd A 1
      map_one' := kronZ7_one_one hd
      map_mul' := fun A B => by simpa [mul_one] using kronZ7_mul hd A B 1 1 }
  r :=
    { toFun := fun B => kronZ7 hd 1 B
      map_one' := kronZ7_one_one hd
      map_mul' := fun A B => by simpa [mul_one] using kronZ7_mul hd 1 1 A B }
  lr_comm x y := by
    change kronZ7 hd x 1 * kronZ7 hd 1 y = kronZ7 hd 1 y * kronZ7 hd x 1
    rw [← kronZ7_mul hd, ← kronZ7_mul hd, mul_one, one_mul, one_mul, mul_one]
  h1 := h1
  z1 := z1
  sw := swapZ7 hd
  cz := cz
  ch := ch
  sw_invol := swapZ7_invol hd
  sw_nat := swapZ7_nat hd

end Z7Matrices

/-! ### Model 7 with `(11')`: `d = 2` (`4 × 4` over `ZMod 7`) separating `(7)` from `P13'` -/

namespace Model7P13p

def matH2 : Z7Mat 2 := fun i j => if i.val == 1 && j.val == 1 then 5 else 2
def matI2 : Z7Mat 2 := matOne 2
def matCZ4 : Z7Mat 4 := fun i j =>
  if i.val == j.val then (if i.val == 3 then 6 else 1) else 0
def matCHW4 : Z7Mat 4 := fun i j =>
  if i.val < 2 && j.val < 2 then (if i.val == 1 && j.val == 1 then 5 else 2)
  else if i.val == j.val then 1 else 0

/-- `K = 3` `4 × 4` model over `ZMod 7`: `H = H_std`, `Z = I`, `CZ = CZ_std`, `CH = CH_top_white`. -/
def model : Trunc3Model (Z7Mat 2) (Z7Mat 4) :=
  mkMatZ7Model (by decide : 0 < 2) matH2 matI2 matCZ4 matCHW4

private lemma eval1_H_sq : matH2 * matH2 = 1 := by
  rw [← mulFast_eq_mul, ← matOne_eq]; exact eq_of_matEqBool rfl

private lemma eval1_I_sq : matI2 * matI2 = 1 := by
  rw [← mulFast_eq_mul, ← matOne_eq]; exact eq_of_matEqBool rfl

private lemma eval1_X : model.eval1 X = 1 := by
  change matH2 * (matI2 * matH2) = 1
  rw [matI2, matOne_eq, one_mul, eval1_H_sq]

private lemma eval2_XI : model.eval2 (.par X .id1) = 1 := by
  rw [model.eval2_par_11 hasType_X .id1, eval1_X]
  simp [Trunc3Model.eval1]

private lemma eval2_CZW : model.eval2 CZ_top_white = matCZ4 := by
  simp only [CZ_top_white, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CZ,
             eval2_XI, one_mul, mul_one]
  rfl

private lemma eval2_HI : model.eval2 (.par .H .id1) = kronZ7 (by decide : 0 < 2) matH2 (matOne 2) := by
  rw [model.eval2_par_11 .H .id1]
  simp [model, mkMatZ7Model, Trunc3Model.eval1, matOne_eq, kronZ7_one_one]

private lemma eval2_IH : model.eval2 (.par .id1 .H) = kronZ7 (by decide : 0 < 2) (matOne 2) matH2 := by
  rw [model.eval2_par_11 .id1 .H]
  simp [model, mkMatZ7Model, Trunc3Model.eval1, matOne_eq, kronZ7_one_one]

private lemma eval2_HH : model.eval2 (.par .H .H) = kronZ7 (by decide : 0 < 2) matH2 matH2 := by
  rw [model.eval2_par_11 .H .H]
  change kronZ7 (by decide : 0 < 2) matH2 1 * kronZ7 (by decide : 0 < 2) 1 matH2 = _
  rw [← kronZ7_mul, mul_one, one_mul]

private lemma eval2_IZ : model.eval2 (.par .id1 .Z) = 1 := by
  rw [model.eval2_par_11 .id1 .Z]
  change kronZ7 (by decide : 0 < 2) 1 1 * kronZ7 (by decide : 0 < 2) 1 matI2 = 1
  rw [matI2, matOne_eq, kronZ7_one_one, mul_one]

private lemma check_eq4 : matCZ4 * matCZ4 = 1 := by
  rw [← mulFast_eq_mul, ← matOne_eq]; exact eq_of_matEqBool rfl

private lemma check_eq5 : matCHW4 * matCHW4 = 1 := by
  rw [← mulFast_eq_mul, ← matOne_eq]; exact eq_of_matEqBool rfl

private lemma check_eq8 :
    let step := kronZ7 (by decide : 0 < 2) matH2 matH2 * matCZ4
    swapZ7 (by decide : 0 < 2) = step * (step * step) := by
  intro step
  have h1 : step = mulFast (kronZ7 (by decide : 0 < 2) matH2 matH2) matCZ4 :=
    (mulFast_eq_mul _ _).symm
  rw [h1, ← mulFast_eq_mul, ← mulFast_eq_mul]
  exact eq_of_matEqBool rfl

private lemma check_eq9 : swapZ7 (by decide : 0 < 2) * matCZ4 = matCZ4 * swapZ7 (by decide : 0 < 2) := by
  rw [← mulFast_eq_mul, ← mulFast_eq_mul]; exact eq_of_matEqBool rfl

private lemma check_eq10 : matCZ4 * matCHW4 = matCHW4 * matCZ4 := by
  rw [← mulFast_eq_mul, ← mulFast_eq_mul]; exact eq_of_matEqBool rfl

def step11p : Z7Mat 4 := mulFast (kronZ7 (by decide : 0 < 2) matH2 (matOne 2)) matCHW4
def step11p_sq : Z7Mat 4 := mulFast step11p step11p

private lemma check_eq11p :
    let step := kronZ7 (by decide : 0 < 2) matH2 (matOne 2) * matCHW4
    step * (step * (step * (step * 1))) = kronZ7 (by decide : 0 < 2) (matOne 2) matH2 := by
  intro step
  have hstep : step = step11p := (mulFast_eq_mul _ _).symm
  have hsq : step11p * step11p = step11p_sq := (mulFast_eq_mul _ _).symm
  rw [mul_one, hstep, ← mul_assoc step11p step11p, hsq, ← mulFast_eq_mul]
  exact eq_of_matEqBool rfl

end Model7P13p

/-- Plain-PROP independence of Equation `(7)` from `P13' \ {(7)}` (which contains `(11')`
instead of `(11)`). -/
theorem indep_eq7_with_eq11p :
    ¬ QCEqvSet (ExceptIn P13p .ax7) false 2 (axEq .ax7).1 (axEq .ax7).2 := by
  intro h
  have hev : Model7P13p.model.eval2 (axEq .ax7).1 = Model7P13p.model.eval2 (axEq .ax7).2 := by
    refine (Model7P13p.model.eval_QCEqvSet (fun a ha har => ?_) (fun a ha har => ?_) h).2 rfl
    · cases a with
      | ax1 =>
        simp only [axEq, chain, List.foldl, Trunc3Model.eval1_seq, Trunc3Model.eval1_H,
                   Trunc3Model.eval1_id1]
        exact Model7P13p.eval1_H_sq
      | ax2 =>
        simp only [axEq, chain, List.foldl, Trunc3Model.eval1_seq, Trunc3Model.eval1_Z,
                   Trunc3Model.eval1_id1]
        exact Model7P13p.eval1_I_sq
      | ax3 =>
        simp only [axEq, power, chain, List.foldl, Trunc3Model.eval1_seq, Trunc3Model.eval1_H,
                   Trunc3Model.eval1_Z, Trunc3Model.eval1_id1, Trunc3Model.eval1_idN]
        have hi : Model7P13p.model.z1 = 1 := matOne_eq 2
        have hh : Model7P13p.model.h1 * Model7P13p.model.h1 = 1 := Model7P13p.eval1_H_sq
        rw [hi, one_mul, mul_one]
        simp only [← mul_assoc]
        rw [hh, one_mul, hh, one_mul, hh, one_mul, hh]
      | ax19 k hk => simp [axArity] at har; omega
      | _ => simp [axArity] at har
    · cases a with
      | ax7 => exact absurd rfl ha.2
      | ax4 | ax9 | ax11 => exact absurd ha.1 (by simp [P13p])
      | ax5 =>
        simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
                   Trunc3Model.eval2_idN2]
        exact Model7P13p.check_eq5
      | ax6 =>
        simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CZ,
                   Model7P13p.eval2_CZW, Model7P13p.eval2_IZ]
        exact Model7P13p.check_eq4
      | ax8 =>
        simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_swap,
                   Trunc3Model.eval2_CZ, Model7P13p.eval2_HH]
        have h8 := Model7P13p.check_eq8
        simp only [mul_assoc] at h8 ⊢
        exact h8
      | ax10 =>
        simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
                   Model7P13p.eval2_CZW]
        exact Model7P13p.check_eq10
      | ax11p =>
        simp only [axEq, power, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
                   Model7P13p.eval2_HI, Model7P13p.eval2_IH, Trunc3Model.eval2_idN2]
        exact Model7P13p.check_eq11p
      | ax19 k hk => simp [axArity] at har; omega
      | _ => simp [axArity] at har
  -- LHS(7) = CH_W * CH = CHW4 * CHW4 = 1; RHS(7) = I ⊗ H has entry (0, 0) = 2 ≠ 1!
  have hlhs : Model7P13p.model.eval2 (axEq .ax7).1 = matOne 4 := by
    simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH, CH_top_white,
               Model7P13p.eval2_XI, one_mul, mul_one]
    rw [matOne_eq]
    exact Model7P13p.check_eq5
  have hrhs : Model7P13p.model.eval2 (axEq .ax7).2 =
      kronZ7 (by decide : 0 < 2) (matOne 2) Model7P13p.matH2 := Model7P13p.eval2_IH
  rw [hlhs, hrhs] at hev
  have h00 : (matOne 4 0 0).val =
      (kronZ7 (by decide : 0 < 2) (matOne 2) Model7P13p.matH2 0 0).val :=
    congrArg (fun M : Z7Mat 4 => (M 0 0).val) hev
  exact absurd h00 (by decide)

/-! ### Model 11a: `d = 4` (`16 × 16` over `ZMod 7`) separating BOTH `(11)` and `(11')` -/

namespace Model11a

def matH2 : Z7Mat 2 := fun i j => if i.val == 1 && j.val == 1 then 5 else 2
def matZ2 : Z7Mat 2 := fun i j => if i.val == j.val then (if i.val == 1 then 6 else 1) else 0
def matI2 : Z7Mat 2 := matOne 2

def matH4 : Z7Mat 4 := kronZ7 (by decide : 0 < 2) matH2 matH2
def matZ4 : Z7Mat 4 := kronZ7 (by decide : 0 < 2) matZ2 matZ2
def matI4 : Z7Mat 4 := matOne 4
def matHI4 : Z7Mat 4 := kronZ7 (by decide : 0 < 2) matH2 matI2
def matIH4 : Z7Mat 4 := kronZ7 (by decide : 0 < 2) matI2 matH2

/-- `Y ⊗ Y` where `Y = [[0, 1], [6, 0]]`: anti-diagonal with entries `[1, 6, 6, 1]`. -/
def matYY4 : Z7Mat 4 := fun i j =>
  if i.val + j.val == 3 then (if i.val == 0 || i.val == 3 then 1 else 6) else 0

/-- `YY * (H ⊗ H)` explicitly evaluated as a 4×4 matrix. -/
def matYYHH4 : Z7Mat 4 := fun i j =>
  f7Mul (if i.val == 0 || i.val == 3 then 1 else 6) (matH4 ⟨3 - i.val, by omega⟩ j)

/-- `CZ_4` on 4-dimensional wire space: diagonal `(-1)^{(a0 ∧ a1) ⊕ (b0 ∧ b1)}`. -/
def cz16Diag (i : ℕ) : ZMod 7 :=
  let a0 := (i / 8) % 2
  let b0 := (i / 4) % 2
  let a1 := (i / 2) % 2
  let b1 := i % 2
  if (a0 * a1 + b0 * b1) % 2 == 1 then 6 else 1

def matCZ16 : Z7Mat 16 := fun i j => if i.val == j.val then cz16Diag i.val else 0

/-- `CZ_top_white` diagonal (wire 0 bits flipped: `a0 ↦ 1 - a0`, `b0 ↦ 1 - b0`). -/
def czw16Diag (i : ℕ) : ZMod 7 :=
  let a0 := 1 - (i / 8) % 2
  let b0 := 1 - (i / 4) % 2
  let a1 := (i / 2) % 2
  let b1 := i % 2
  if (a0 * a1 + b0 * b1) % 2 == 1 then 6 else 1

def matCZW16 : Z7Mat 16 := fun i j => if i.val == j.val then czw16Diag i.val else 0

/-- Block-diagonal 16×16 matrix built from four 4×4 blocks `B0, B1, B2, B3`. -/
def block4 (B0 B1 B2 B3 : Z7Mat 4) : Z7Mat 16 := fun i j =>
  if i.val / 4 == j.val / 4 then
    let r : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    let c : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    match i.val / 4 with
    | 0 => B0 r c
    | 1 => B1 r c
    | 2 => B2 r c
    | _ => B3 r c
  else 0

/-- Twisted `CH_16 = block4(YY, I⊗H, H⊗I, YY(H⊗H))`. -/
def matCH16 : Z7Mat 16 := block4 matYY4 matIH4 matHI4 matYYHH4

/-- `CH_top_white` in `Model 11a` (reverses the four 4×4 blocks). -/
def matCHW16 : Z7Mat 16 := block4 matYYHH4 matHI4 matIH4 matYY4

/-- `X_4 = H_4 * Z_4 * H_4` is the bit-reversal permutation `i ↦ 3 - i`. -/
def matX4 : Z7Mat 4 := fun i j => if i.val + j.val == 3 then 1 else 0

/-- `X_4 ⊗ I_4` on `Fin 16`. -/
def matXI16 : Z7Mat 16 := kronZ7 (by decide : 0 < 4) matX4 matI4

/-- `H_4 ⊗ H_4` on `Fin 16`. -/
def matHH16 : Z7Mat 16 := kronZ7 (by decide : 0 < 4) matH4 matH4

/-- `H_4 ⊗ I_4` on `Fin 16`. -/
def matHI16 : Z7Mat 16 := kronZ7 (by decide : 0 < 4) matH4 matI4

/-- `I_4 ⊗ H_4` on `Fin 16`. -/
def matIH16 : Z7Mat 16 := kronZ7 (by decide : 0 < 4) matI4 matH4

/-- `Z_4 ⊗ I_4` on `Fin 16`. -/
def matZI16 : Z7Mat 16 := kronZ7 (by decide : 0 < 4) matZ4 matI4

/-- `I_4 ⊗ Z_4` on `Fin 16`. -/
def matIZ16 : Z7Mat 16 := kronZ7 (by decide : 0 < 4) matI4 matZ4

/-- `K = 3` `16 × 16` coupled block-twist model `Model 11a` over `ZMod 7`. -/
def model : Trunc3Model (Z7Mat 4) (Z7Mat 16) :=
  mkMatZ7Model (by decide : 0 < 4) matH4 matZ4 matCZ16 matCH16

-- 1-qubit checks (4×4)
private lemma check_eq1 : matH4 * matH4 = 1 := by
  rw [← mulFast_eq_mul, ← matOne_eq]; exact eq_of_matEqBool rfl

private lemma check_eq2 : matZ4 * matZ4 = 1 := by
  rw [← mulFast_eq_mul, ← matOne_eq]; exact eq_of_matEqBool rfl

def matZH4 : Z7Mat 4 := mulFast matZ4 matH4
def matZH4_2 : Z7Mat 4 := mulFast matZH4 matZH4
def matZH4_4 : Z7Mat 4 := mulFast matZH4_2 matZH4_2

private lemma check_eq3 :
    let zh := matZ4 * matH4
    zh * (zh * (zh * (zh * (zh * (zh * (zh * (zh * 1))))))) = 1 := by
  intro zh
  have hzh : zh = matZH4 := (mulFast_eq_mul _ _).symm
  have h2 : matZH4 * matZH4 = matZH4_2 := (mulFast_eq_mul _ _).symm
  have h4 : matZH4_2 * matZH4_2 = matZH4_4 := (mulFast_eq_mul _ _).symm
  rw [hzh, mul_one]
  have hassoc : matZH4 * (matZH4 * (matZH4 * (matZH4 * (matZH4 * (matZH4 * (matZH4 * matZH4)))))) =
      (matZH4 * matZH4 * (matZH4 * matZH4)) * (matZH4 * matZH4 * (matZH4 * matZH4)) := by
    simp only [mul_assoc]
  rw [hassoc, h2, h4, ← mulFast_eq_mul, ← matOne_eq]
  exact eq_of_matEqBool rfl

private lemma eval1_X : model.eval1 X = matX4 := by
  change matH4 * (matZ4 * matH4) = matX4
  have hzh : matZ4 * matH4 = matZH4 := (mulFast_eq_mul _ _).symm
  rw [hzh, ← mulFast_eq_mul]
  exact eq_of_matEqBool rfl

private lemma eval2_XI : model.eval2 (.par X .id1) = matXI16 := by
  rw [model.eval2_par_11 hasType_X .id1, eval1_X]
  simp [model, mkMatZ7Model, Trunc3Model.eval1, matXI16, matI4, matOne_eq, kronZ7_one_one]

private lemma eval2_HI : model.eval2 (.par .H .id1) = matHI16 := by
  rw [model.eval2_par_11 .H .id1]
  simp [model, mkMatZ7Model, Trunc3Model.eval1, matHI16, matI4, matOne_eq, kronZ7_one_one]

private lemma eval2_IH : model.eval2 (.par .id1 .H) = matIH16 := by
  rw [model.eval2_par_11 .id1 .H]
  simp [model, mkMatZ7Model, Trunc3Model.eval1, matIH16, matI4, matOne_eq, kronZ7_one_one]

private lemma eval2_ZI : model.eval2 (.par .Z .id1) = matZI16 := by
  rw [model.eval2_par_11 .Z .id1]
  simp [model, mkMatZ7Model, Trunc3Model.eval1, matZI16, matI4, matOne_eq, kronZ7_one_one]

private lemma eval2_IZ : model.eval2 (.par .id1 .Z) = matIZ16 := by
  rw [model.eval2_par_11 .id1 .Z]
  simp [model, mkMatZ7Model, Trunc3Model.eval1, matIZ16, matI4, matOne_eq, kronZ7_one_one]

private lemma eval2_HH : model.eval2 (.par .H .H) = matHH16 := by
  rw [model.eval2_par_11 .H .H]
  change kronZ7 (by decide : 0 < 4) matH4 1 * kronZ7 (by decide : 0 < 4) 1 matH4 = matHH16
  rw [← kronZ7_mul, mul_one, one_mul]; rfl

-- Closed-form fast action of `matXI16` (pure permutation `i ↦ (3 - i/4)*4 + i%4`)
private lemma xi_mul_apply (A : Z7Mat 16) (i j : Fin 16) :
    (matXI16 * A) i j = A ⟨(3 - i.val / 4) * 4 + i.val % 4, by omega⟩ j := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin 16,
      matXI16 i k * A k j =
      if k = ⟨(3 - i.val / 4) * 4 + i.val % 4, by omega⟩ then A k j else 0 := by
    intro k
    simp only [matXI16, kronZ7, matX4, matI4, matOne, f7Mul_eq]
    have hiff : (i.val / 4 + k.val / 4 == 3) = true ∧ (i.val % 4 == k.val % 4) = true ↔
        k = ⟨(3 - i.val / 4) * 4 + i.val % 4, by omega⟩ := by
      simp only [beq_iff_eq, Fin.ext_iff]
      omega
    by_cases hk : k = ⟨(3 - i.val / 4) * 4 + i.val % 4, by omega⟩
    · have ⟨h1, h2⟩ := hiff.mpr hk
      rw [h1, h2]; simp [hk]
    · simp only [hk, ↓reduceIte]
      by_cases h1 : (i.val / 4 + k.val / 4 == 3) = true
      · have h2 : (i.val % 4 == k.val % 4) = false := by
          cases hb : (i.val % 4 == k.val % 4)
          · rfl
          · exact absurd (hiff.mp ⟨h1, hb⟩) hk
        simp [h1, h2]
      · simp [h1]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

private lemma mul_xi_apply (A : Z7Mat 16) (i j : Fin 16) :
    (A * matXI16) i j = A i ⟨(3 - j.val / 4) * 4 + j.val % 4, by omega⟩ := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin 16,
      A i k * matXI16 k j =
      if k = ⟨(3 - j.val / 4) * 4 + j.val % 4, by omega⟩ then A i k else 0 := by
    intro k
    simp only [matXI16, kronZ7, matX4, matI4, matOne, f7Mul_eq]
    have hiff : (k.val / 4 + j.val / 4 == 3) = true ∧ (k.val % 4 == j.val % 4) = true ↔
        k = ⟨(3 - j.val / 4) * 4 + j.val % 4, by omega⟩ := by
      simp only [beq_iff_eq, Fin.ext_iff]
      omega
    by_cases hk : k = ⟨(3 - j.val / 4) * 4 + j.val % 4, by omega⟩
    · have ⟨h1, h2⟩ := hiff.mpr hk
      rw [h1, h2]; simp [hk]
    · simp only [hk, ↓reduceIte]
      by_cases h1 : (k.val / 4 + j.val / 4 == 3) = true
      · have h2 : (k.val % 4 == j.val % 4) = false := by
          cases hb : (k.val % 4 == j.val % 4)
          · rfl
          · exact absurd (hiff.mp ⟨h1, hb⟩) hk
        simp [h1, h2]
      · simp [h1]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

private lemma eval2_CZW : model.eval2 CZ_top_white = matCZW16 := by
  simp only [CZ_top_white, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CZ, eval2_XI]
  change matXI16 * (matCZ16 * matXI16) = matCZW16
  have hconj : matXI16 * (matCZ16 * matXI16) =
      fun i j => matCZ16 ⟨(3 - i.val / 4) * 4 + i.val % 4, by omega⟩
                         ⟨(3 - j.val / 4) * 4 + j.val % 4, by omega⟩ := by
    ext i j; rw [xi_mul_apply, mul_xi_apply]
  rw [hconj]
  exact eq_of_matEqBool rfl

private lemma eval2_CHW : model.eval2 CH_top_white = matCHW16 := by
  simp only [CH_top_white, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH, eval2_XI]
  change matXI16 * (matCH16 * matXI16) = matCHW16
  have hconj : matXI16 * (matCH16 * matXI16) =
      fun i j => matCH16 ⟨(3 - i.val / 4) * 4 + i.val % 4, by omega⟩
                         ⟨(3 - j.val / 4) * 4 + j.val % 4, by omega⟩ := by
    ext i j; rw [xi_mul_apply, mul_xi_apply]
  rw [hconj]
  exact eq_of_matEqBool rfl

-- 2-qubit checks (16×16): each is at most a single `16×16` `mulFast`!
private lemma check_eq4 : matCZ16 * matCZ16 = 1 := by
  rw [← mulFast_eq_mul, ← matOne_eq]; exact eq_of_matEqBool rfl

private lemma check_eq5 : matCH16 * matCH16 = 1 := by
  rw [← mulFast_eq_mul, ← matOne_eq]; exact eq_of_matEqBool rfl

private lemma check_eq6 : matCZW16 * matCZ16 = matIZ16 := by
  rw [← mulFast_eq_mul]; exact eq_of_matEqBool rfl

private lemma check_eq7 : matCHW16 * matCH16 = matIH16 := by
  rw [← mulFast_eq_mul]; exact eq_of_matEqBool rfl

/-- Closed form of `matHH16 * matCZ16` (since `matCZ16` is diagonal). -/
def matHHCZ16 : Z7Mat 16 := fun i j => f7Mul (matHH16 i j) (cz16Diag j.val)

private lemma matHH16_mul_CZ16 : matHH16 * matCZ16 = matHHCZ16 := by
  ext i j
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin 16,
      matHH16 i k * matCZ16 k j = if k = j then matHH16 i j * cz16Diag j.val else 0 := by
    intro k
    simp only [matCZ16]
    by_cases hk : k = j
    · subst hk; simp
    · have hne : (k.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hk)
      simp [hk, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp [matHHCZ16, f7Mul_eq]

/-- Closed form of `swapZ7 4 * matCZ16 * matHH16` (inverse of `matHH16 * matCZ16` times `swap`). -/
def matSWCZHH16 : Z7Mat 16 := fun i j =>
  let si : Fin 16 := ⟨(i.val % 4) * 4 + i.val / 4, by omega⟩
  f7Mul (cz16Diag si.val) (matHH16 si j)

private lemma check_eq8_step : matHHCZ16 * matHHCZ16 = matSWCZHH16 := by
  rw [← mulFast_eq_mul]; exact eq_of_matEqBool rfl

private lemma check_eq8_rhs : matSWCZHH16 * matHHCZ16 = swapZ7 (by decide : 0 < 4) := by
  rw [← mulFast_eq_mul]; exact eq_of_matEqBool rfl

private lemma check_eq8 :
    swapZ7 (by decide : 0 < 4) =
      matHH16 * (matCZ16 * (matHH16 * (matCZ16 * (matHH16 * matCZ16)))) := by
  have h : matHH16 * (matCZ16 * (matHH16 * (matCZ16 * (matHH16 * matCZ16)))) =
      (matHH16 * matCZ16) * (matHH16 * matCZ16) * (matHH16 * matCZ16) := by
    simp only [mul_assoc]
  rw [h, matHH16_mul_CZ16, check_eq8_step, check_eq8_rhs]

private lemma check_eq9 :
    swapZ7 (by decide : 0 < 4) * matCZ16 = matCZ16 * swapZ7 (by decide : 0 < 4) := by
  rw [← mulFast_eq_mul, ← mulFast_eq_mul]; exact eq_of_matEqBool rfl

private lemma check_eq10 : matCZW16 * matCH16 = matCH16 * matCZW16 := by
  rw [← mulFast_eq_mul, ← mulFast_eq_mul]; exact eq_of_matEqBool rfl

/-- Standard basis vector `e_0 : Fin 16 → ZMod 7`. -/
def e0 : Fin 16 → ZMod 7 := fun i => if i.val == 0 then 1 else 0

-- Explicit intermediate 16-vectors for single-step O(256) kernel verification of `(11)` and `(11')`
def v0 : List (ZMod 7) := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def vL1 : List (ZMod 7) := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def vL2 : List (ZMod 7) := [0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 4]
def vL3 : List (ZMod 7) := [0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 4]
def vL4 : List (ZMod 7) := [4, 0, 0, 0, 0, 0, 6, 1, 0, 6, 0, 1, 2, 2, 2, 2]
def vL5 : List (ZMod 7) := [3, 4, 4, 2, 1, 2, 3, 6, 1, 3, 2, 6, 3, 5, 5, 0]

def vR1 : List (ZMod 7) := [4, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0]
def vR2 : List (ZMod 7) := [4, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0]
def vR3 : List (ZMod 7) := [0, 0, 0, 4, 6, 6, 0, 0, 6, 0, 6, 0, 2, 5, 5, 2]
def vR4 : List (ZMod 7) := [0, 2, 2, 3, 6, 5, 4, 1, 6, 4, 5, 1, 2, 3, 3, 3]
def vR5 : List (ZMod 7) := [3, 5, 5, 0, 1, 2, 3, 6, 1, 3, 2, 6, 3, 4, 4, 2]

def vP3 : List (ZMod 7) := [4, 0, 0, 0, 0, 0, 1, 6, 0, 1, 0, 6, 2, 2, 2, 2]
def vP4 : List (ZMod 7) := [3, 5, 5, 0, 1, 3, 2, 6, 1, 2, 3, 6, 3, 4, 4, 2]
def vP5 : List (ZMod 7) := [0, 2, 2, 3, 1, 3, 2, 6, 1, 2, 3, 6, 2, 3, 3, 3]
def vP6 : List (ZMod 7) := [2, 5, 5, 2, 6, 6, 0, 0, 6, 0, 6, 0, 0, 0, 0, 4]
def vP7 : List (ZMod 7) := [2, 2, 2, 2, 3, 0, 0, 0, 3, 0, 0, 0, 2, 2, 2, 2]
def vP8 : List (ZMod 7) := [5, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 2, 2, 2]
def vIH : List (ZMod 7) := [4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private lemma tab_e0 : tabList 16 e0 = v0 := eq_of_listEqBool rfl
private lemma step_L1 : vecMulFast matCH16 v0 = vL1 := eq_of_listEqBool rfl
private lemma step_L2 : vecMulFast matHI16 vL1 = vL2 := eq_of_listEqBool rfl
private lemma step_L3 : vecMulFast matZI16 vL2 = vL3 := eq_of_listEqBool rfl
private lemma step_L4 : vecMulFast matCH16 vL3 = vL4 := eq_of_listEqBool rfl
private lemma step_L5 : vecMulFast matHI16 vL4 = vL5 := eq_of_listEqBool rfl

private lemma step_R1 : vecMulFast matHI16 v0 = vR1 := eq_of_listEqBool rfl
private lemma step_R2 : vecMulFast matZI16 vR1 = vR2 := eq_of_listEqBool rfl
private lemma step_R3 : vecMulFast matCH16 vR2 = vR3 := eq_of_listEqBool rfl
private lemma step_R4 : vecMulFast matHI16 vR3 = vR4 := eq_of_listEqBool rfl
private lemma step_R5 : vecMulFast matCH16 vR4 = vR5 := eq_of_listEqBool rfl

private lemma step_P3 : vecMulFast matCH16 vL2 = vP3 := eq_of_listEqBool rfl
private lemma step_P4 : vecMulFast matHI16 vP3 = vP4 := eq_of_listEqBool rfl
private lemma step_P5 : vecMulFast matCH16 vP4 = vP5 := eq_of_listEqBool rfl
private lemma step_P6 : vecMulFast matHI16 vP5 = vP6 := eq_of_listEqBool rfl
private lemma step_P7 : vecMulFast matCH16 vP6 = vP7 := eq_of_listEqBool rfl
private lemma step_P8 : vecMulFast matHI16 vP7 = vP8 := eq_of_listEqBool rfl
private lemma step_IH : vecMulFast matIH16 v0 = vIH := eq_of_listEqBool rfl

private lemma check_eq11_ne :
    matHI16 * (matCH16 * (matZI16 * (matHI16 * matCH16))) ≠
    matCH16 * (matHI16 * (matCH16 * (matZI16 * matHI16))) := by
  intro h
  have hv := congrArg (fun M : Z7Mat 16 => tabList 16 (M.mulVec e0)) h
  simp only [← Matrix.mulVec_mulVec, ← vecMulFast_eq_mulVec, tab_e0,
             step_L1, step_L2, step_L3, step_L4, step_L5,
             step_R1, step_R2, step_R3, step_R4, step_R5] at hv
  have h1 : (vL5.getD 1 0).val = (vR5.getD 1 0).val := congrArg (fun l => (l.getD 1 0).val) hv
  exact absurd h1 (by decide)

private lemma check_eq11p_ne :
    let step := matHI16 * matCH16
    step * (step * (step * (step * 1))) ≠ matIH16 := by
  intro step h
  have hv := congrArg (fun M : Z7Mat 16 => tabList 16 (M.mulVec e0)) h
  simp only [mul_one, step, ← Matrix.mulVec_mulVec, ← vecMulFast_eq_mulVec, tab_e0,
             step_L1, step_L2, step_P3, step_P4, step_P5, step_P6, step_P7, step_P8, step_IH] at hv
  have h0 : (vP8.getD 0 0).val = (vIH.getD 0 0).val := congrArg (fun l => (l.getD 0 0).val) hv
  exact absurd h0 (by decide)

lemma eval_all_except_11_11p {a : AxId} (h11 : a ≠ .ax11) (h11p : a ≠ .ax11p) :
    (axArity a = 1 → model.eval1 (axEq a).1 = model.eval1 (axEq a).2) ∧
    (axArity a = 2 → model.eval2 (axEq a).1 = model.eval2 (axEq a).2) := by
  constructor
  · intro har
    cases a with
    | ax1 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval1_seq, Trunc3Model.eval1_H,
                 Trunc3Model.eval1_id1]
      exact check_eq1
    | ax2 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval1_seq, Trunc3Model.eval1_Z,
                 Trunc3Model.eval1_id1]
      exact check_eq2
    | ax3 =>
      simp only [axEq, power, chain, List.foldl, Trunc3Model.eval1_seq, Trunc3Model.eval1_H,
                 Trunc3Model.eval1_Z, Trunc3Model.eval1_id1, Trunc3Model.eval1_idN]
      exact check_eq3
    | ax19 k hk => simp [axArity] at har; omega
    | _ => simp [axArity] at har
  · intro har
    cases a with
    | ax11 => exact absurd rfl h11
    | ax11p => exact absurd rfl h11p
    | ax4 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CZ,
                 Trunc3Model.eval2_idN2]
      exact check_eq4
    | ax5 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
                 Trunc3Model.eval2_idN2]
      exact check_eq5
    | ax6 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CZ,
                 eval2_CZW, eval2_IZ]
      exact check_eq6
    | ax7 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
                 eval2_CHW, eval2_IH]
      exact check_eq7
    | ax8 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_swap,
                 Trunc3Model.eval2_CZ, eval2_HH]
      exact check_eq8
    | ax9 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_swap,
                 Trunc3Model.eval2_CZ]
      exact check_eq9
    | ax10 =>
      simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH, eval2_CZW]
      exact check_eq10
    | ax19 k hk => simp [axArity] at har; omega
    | _ => simp [axArity] at har

end Model11a

/-- Plain-PROP independence of Equation `(11)` from Figure 4 `ExceptAx .ax11`. -/
theorem indep_eq11 :
    ¬ QCEqvSet (ExceptAx .ax11) false 2 (axEq .ax11).1 (axEq .ax11).2 := by
  intro h
  have hev := (Model11a.model.eval_QCEqvSet
    (fun a ha => (Model11a.eval_all_except_11_11p ha.2 ha.1.1).1)
    (fun a ha => (Model11a.eval_all_except_11_11p ha.2 ha.1.1).2) h).2 rfl
  simp only [axEq, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
             Model11a.eval2_HI, Model11a.eval2_ZI] at hev
  exact Model11a.check_eq11_ne hev

/-- Plain-PROP independence of Equation `(11')` from `P13' \ {(11')}` (and in fact from
`AllAx \ {ax11, ax11p}`). -/
theorem indep_eq11p :
    ¬ QCEqvSet (ExceptIn P13p .ax11p) false 2 (axEq .ax11p).1 (axEq .ax11p).2 := by
  intro h
  have hev := (Model11a.model.eval_QCEqvSet
    (fun a ha => (Model11a.eval_all_except_11_11p
      (by intro h11; subst h11; exact absurd ha.1 (by simp [P13p])) ha.2).1)
    (fun a ha => (Model11a.eval_all_except_11_11p
      (by intro h11; subst h11; exact absurd ha.1 (by simp [P13p])) ha.2).2) h).2 rfl
  simp only [axEq, power, chain, List.foldl, Trunc3Model.eval2_seq, Trunc3Model.eval2_CH,
             Model11a.eval2_HI, Model11a.eval2_IH, Trunc3Model.eval2_idN2] at hev
  exact Model11a.check_eq11p_ne hev

/-! ## Section 6: Summary Master Independence Theorems -/

/-- All 5 separated axioms of the cancellative presentation `S7 + (Canc)` (`(6), (7), (8), (15), (18)`)
are strictly independent even in the presence of wire cancellation `(Canc)`. -/
theorem all_cancellative_independences_S7 :
    (¬ QCEqvSet (ExceptIn S7 .ax6) true 2 (axEq .ax6).1 (axEq .ax6).2) ∧
    (¬ QCEqvSet (ExceptIn S7 .ax7) true 2 (axEq .ax7).1 (axEq .ax7).2) ∧
    (¬ QCEqvSet (ExceptIn S7 .ax8) true 2 (axEq .ax8).1 (axEq .ax8).2) ∧
    (¬ QCEqvSet (ExceptIn S7 .ax15) true 3 (axEq .ax15).1 (axEq .ax15).2) ∧
    (¬ QCEqvSet (ExceptIn S7 .ax18) true 3 (axEq .ax18).1 (axEq .ax18).2) :=
  ⟨indep_eq6_S7, indep_eq7_S7, indep_eq8_S7, indep_eq15_S7, indep_eq18_S7⟩

/-- All 11 separated finite axioms of Clément's Figure 4 presentation
(`(1), (2), (3), (5), (6), (7), (8), (10), (11), (15), (18)`) are independent in plain PROP,
with `(6), (7), (8), (15), (18)` independent even with wire cancellation `(Canc)`. -/
theorem all_finite_independences_Fig4 :
    (¬ QCEqvSet (ExceptAx .ax1) false 1 (axEq .ax1).1 (axEq .ax1).2) ∧
    (¬ QCEqvSet (ExceptAx .ax2) false 1 (axEq .ax2).1 (axEq .ax2).2) ∧
    (¬ QCEqvSet (ExceptAx .ax3) false 1 (axEq .ax3).1 (axEq .ax3).2) ∧
    (¬ QCEqvSet (ExceptAx .ax5) false 2 (axEq .ax5).1 (axEq .ax5).2) ∧
    (¬ QCEqvSet (ExceptAx .ax6) true 2 (axEq .ax6).1 (axEq .ax6).2) ∧
    (¬ QCEqvSet (ExceptAx .ax7) true 2 (axEq .ax7).1 (axEq .ax7).2) ∧
    (¬ QCEqvSet (ExceptAx .ax8) true 2 (axEq .ax8).1 (axEq .ax8).2) ∧
    (¬ QCEqvSet (ExceptAx .ax10) false 2 (axEq .ax10).1 (axEq .ax10).2) ∧
    (¬ QCEqvSet (ExceptAx .ax11) false 2 (axEq .ax11).1 (axEq .ax11).2) ∧
    (¬ QCEqvSet (ExceptAx .ax15) true 3 (axEq .ax15).1 (axEq .ax15).2) ∧
    (¬ QCEqvSet (ExceptAx .ax18) true 3 (axEq .ax18).1 (axEq .ax18).2) :=
  ⟨indep_eq1, indep_eq2, indep_eq3, indep_eq5, indep_eq6, indep_eq7,
   indep_eq8, indep_eq10, indep_eq11, indep_eq15, indep_eq18⟩

/-- Summary of separated finite axioms directly in the reduced presentation `P13'`
(`(1), (2), (3), (6), (7), (8), (10), (11'), (15), (18')`). -/
theorem all_finite_independences_P13p :
    (¬ QCEqvSet (ExceptIn P13p .ax1) false 1 (axEq .ax1).1 (axEq .ax1).2) ∧
    (¬ QCEqvSet (ExceptIn P13p .ax2) false 1 (axEq .ax2).1 (axEq .ax2).2) ∧
    (¬ QCEqvSet (ExceptIn P13p .ax3) false 1 (axEq .ax3).1 (axEq .ax3).2) ∧
    (¬ QCEqvSet (ExceptIn P13p .ax6) true 2 (axEq .ax6).1 (axEq .ax6).2) ∧
    (¬ QCEqvSet (ExceptIn P13p .ax7) false 2 (axEq .ax7).1 (axEq .ax7).2) ∧
    (¬ QCEqvSet (ExceptIn P13p .ax8) true 2 (axEq .ax8).1 (axEq .ax8).2) ∧
    (¬ QCEqvSet (ExceptIn P13p .ax10) false 2 (axEq .ax10).1 (axEq .ax10).2) ∧
    (¬ QCEqvSet (ExceptIn P13p .ax11p) false 2 (axEq .ax11p).1 (axEq .ax11p).2) ∧
    (¬ QCEqvSet (ExceptIn P13p .ax15) true 3 (axEq .ax15).1 (axEq .ax15).2) ∧
    (¬ QCEqvSet (ExceptIn P13p .ax18p) true 3 (axEq .ax18p).1 (axEq .ax18p).2) :=
  ⟨indep_eq1_P13p, indep_eq2_P13p, indep_eq3_P13p, indep_eq6_P13p, indep_eq7_with_eq11p,
   indep_eq8_P13p, indep_eq10_P13p, indep_eq11p, indep_eq15_P13p, indep_eq18p⟩

end RealCliffordCH.Circ.Minimality
