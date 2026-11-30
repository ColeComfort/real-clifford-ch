module

public import RealCliffordCH.Circuits.EquationalTheory
public import Mathlib.Tactic

@[expose] public section

/-!
# The Category of Sequentialized Circuits `QC_seq` and Induction Hypothesis (Sections 5–6)

This module formalizes:
- **Section 6 (`QC_seq`)**:
  - `TypedCirc n := { c : Circ // HasType c n }`
  - `SeqCirc n`: quotient of `TypedCirc n` by Equations `(a)` and `(b)` (`SeqEqv`)
  - `QCCirc n`: quotient of `TypedCirc n` by all PROP axioms and Figure 4 (`QCEqv`)
  - Canonical projection `toQC : SeqCirc n → QCCirc n` (`|C|` in the paper)
  - Surjectivity of `toQC` (existence of sequentialized representatives `C'` with `|C'| = C`)
  - Exact matrix semantics descending to `SeqCirc n` and `QCCirc n`
- **Lemma 5.1 (Induction Hypothesis for Completeness)**:
  Given completeness on `n`-qubit circuits, any two `n`-qubit circuits with equal semantics
  remain provably equal in `QC` when tensored on the left or right with arbitrary identity wires
  (`id_k ⊗ C₁ ⊗ id_ℓ = id_k ⊗ C₂ ⊗ id_ℓ`, and in particular `id₁ ⊗ C₁ = id₁ ⊗ C₂` and
  `C₁ ⊗ id₁ = C₂ ⊗ id₁`).
-/

namespace RealCliffordCH

namespace Circ

/-- Well-typed `n`-qubit raw circuits. -/
abbrev TypedCirc (n : ℕ) := { c : Circ // HasType c n }

/-- `SeqEqv` embeds into `QCEqv`. -/
lemma SeqEqv.toQCEqv {n : ℕ} {c1 c2 : Circ} (h : SeqEqv n c1 c2) : QCEqv n c1 c2 :=
  .prop h.toPROPEqv

/-- `SeqEqv` preserves exact matrix semantics. -/
lemma SeqEqv.evalMat_eq {n : ℕ} {c1 c2 : Circ} (h : SeqEqv n c1 c2) :
    evalMat c1 n = evalMat c2 n :=
  h.toPROPEqv.evalMat_eq

/-- Setoid on well-typed `n`-qubit circuits given by `SeqEqv` (`QC_seq`, Section 6). -/
def seqSetoid (n : ℕ) : Setoid (TypedCirc n) where
  r x y := SeqEqv n x.1 y.1
  iseqv :=
    { refl := fun x => .refl x.2
      symm := fun h => .symm h
      trans := fun h1 h2 => .trans h1 h2 }

/-- Setoid on well-typed `n`-qubit circuits given by `QCEqv` (`QC`, Section 3). -/
def qcSetoid (n : ℕ) : Setoid (TypedCirc n) where
  r x y := QCEqv n x.1 y.1
  iseqv :=
    { refl := fun x => .refl x.2
      symm := fun h => .symm h
      trans := fun h1 h2 => .trans h1 h2 }

/-- Morphisms on `n` qubits in the category `QC_seq` of sequentialized circuits (Section 6). -/
abbrev SeqCirc (n : ℕ) := Quotient (seqSetoid n)

/-- Morphisms on `n` qubits in the PROP `QC` modulo Figure 4 equations (Sections 3 & 6). -/
abbrev QCCirc (n : ℕ) := Quotient (qcSetoid n)

/-- Canonical projection `|·| : QC_seq → QC` (Section 6). -/
def SeqCirc.toQC {n : ℕ} : SeqCirc n → QCCirc n :=
  Quotient.lift (fun x => Quotient.mk (qcSetoid n) x)
    (fun _ _ h => Quotient.sound h.toQCEqv)

/-- Every circuit `C ∈ QC` has a sequentialized representative `C' ∈ QC_seq` with `|C'| = C`. -/
theorem SeqCirc.toQC_surjective (n : ℕ) : Function.Surjective (@SeqCirc.toQC n) := by
  intro C
  refine Quotient.inductionOn C (fun x => ⟨Quotient.mk (seqSetoid n) x, rfl⟩)

/-- Exact matrix semantics `⟦·⟧` on `QC_seq`. -/
def SeqCirc.evalMat {n : ℕ} : SeqCirc n → QMat n :=
  Quotient.lift (fun x => Circ.evalMat x.1 n) (fun _ _ h => h.evalMat_eq)

/-- Exact matrix semantics `⟦·⟧` on `QC` (well-defined by Proposition 3.1). -/
def QCCirc.evalMat {n : ℕ} : QCCirc n → QMat n :=
  Quotient.lift (fun x => Circ.evalMat x.1 n) (fun _ _ h => h.sound)

/-- The canonical projection `|·| : QC_seq → QC` preserves semantics: `⟦|C'|⟧ = ⟦C'⟧`. -/
@[simp] lemma SeqCirc.evalMat_toQC {n : ℕ} (c : SeqCirc n) :
    c.toQC.evalMat = c.evalMat :=
  Quotient.inductionOn c (fun _ => rfl)

/-- Sequential composition in `QC_seq`. -/
def SeqCirc.seq {n : ℕ} : SeqCirc n → SeqCirc n → SeqCirc n :=
  Quotient.lift₂ (fun y x => Quotient.mk (seqSetoid n) ⟨.seq y.1 x.1, .seq y.2 x.2⟩)
    (fun _ _ _ _ hy hx => Quotient.sound (.seq_cong hx hy))

/-- Identity circuit in `QC_seq`. -/
def SeqCirc.id (n : ℕ) : SeqCirc n :=
  Quotient.mk (seqSetoid n) ⟨idN n, hasType_idN n⟩

lemma SeqCirc.seq_id_left {n : ℕ} (c : SeqCirc n) : SeqCirc.seq (SeqCirc.id n) c = c :=
  Quotient.inductionOn c (fun x => Quotient.sound (.id_left x.2))

lemma SeqCirc.seq_id_right {n : ℕ} (c : SeqCirc n) : SeqCirc.seq c (SeqCirc.id n) = c :=
  Quotient.inductionOn c (fun x => Quotient.sound (.id_right x.2))

lemma SeqCirc.seq_assoc {n : ℕ} (c3 c2 c1 : SeqCirc n) :
    SeqCirc.seq (SeqCirc.seq c3 c2) c1 = SeqCirc.seq c3 (SeqCirc.seq c2 c1) :=
  Quotient.inductionOn₃ c3 c2 c1 (fun z y x => Quotient.sound (.seq_assoc x.2 y.2 z.2))

/-! ### Completeness Predicate and Lemma 5.1 (Induction Hypothesis) -/

/-- Completeness of `QC` on `n`-qubit circuits. -/
def CompleteAt (n : ℕ) : Prop :=
  ∀ c1 c2 : Circ, HasType c1 n → HasType c2 n →
    evalMat c1 n = evalMat c2 n → QCEqv n c1 c2

/-- **Lemma 5.1 (Induction Hypothesis for the Proof of Completeness)** (Section 5):
If completeness holds on `n`-qubit circuits, then for any `n`-qubit circuits `C₁, C₂` with
`⟦C₁⟧ = ⟦C₂⟧`, we have `QC ⊢ (id₁ ⊗ C₁) = (id₁ ⊗ C₂)` and `QC ⊢ (C₁ ⊗ id₁) = (C₂ ⊗ id₁)`. -/
theorem lemma_5_1 {n : ℕ} (hIH : CompleteAt n) {c1 c2 : Circ}
    (h1 : HasType c1 n) (h2 : HasType c2 n) (hsem : evalMat c1 n = evalMat c2 n) :
    QCEqv (1 + n) (.par .id1 c1) (.par .id1 c2) ∧
    QCEqv (n + 1) (.par c1 .id1) (.par c2 .id1) := by
  have heq : QCEqv n c1 c2 := hIH c1 c2 h1 h2 hsem
  exact ⟨.par_cong (.refl .id1) heq, .par_cong heq (.refl .id1)⟩

/-- Generalized Lemma 5.1: tensoring on both left (`k` wires) and right (`ℓ` wires). -/
theorem lemma_5_1_pad {n k l : ℕ} (hIH : CompleteAt n) {c1 c2 : Circ}
    (h1 : HasType c1 n) (h2 : HasType c2 n) (hsem : evalMat c1 n = evalMat c2 n) :
    QCEqv (k + n + l) (.par (.par (idN k) c1) (idN l)) (.par (.par (idN k) c2) (idN l)) :=
  .par_cong (.par_cong (.refl (hasType_idN k)) (hIH c1 c2 h1 h2 hsem)) (.refl (hasType_idN l))

end Circ

end RealCliffordCH

end
