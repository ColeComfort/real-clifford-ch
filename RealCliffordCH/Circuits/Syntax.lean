module

public import Mathlib.Tactic

@[expose] public section

/-!
# Real-Clifford+CH Quantum Circuit Syntax and PROP Structure (Section 2.1, Figures 1 & 2)

This module defines:
- `Circ`: raw Real-Clifford+CH quantum circuit expressions (Definition 2.1)
- `HasType c n`: well-typedness judgment `c : n → n`
- `idN k` and `sigma k`: `k`-qubit identity and wire-shift permutation (Figure 1)
- `SeqEqv n`: equivalence modulo sequential category axioms `(a)` and `(b)` (Section 6 `QC_seq`)
- `PROEqv n`: equivalence modulo PRO axioms `(a)–(e)` (Remark 1)
- `PROPEqv n`: equivalence modulo PROP axioms `(a)–(g)` (Definition 2.2 `QC`)
- `PROPEqvGen n`: equivalence modulo `(a)–(e)`, `(g)`, and generator-only `(f1)–(f4)` (Figure 2)
- Proof of **Remark 1**: `PROPEqv n c₁ c₂ ↔ PROPEqvGen n c₁ c₂`!
-/

namespace RealCliffordCH

/-- Raw Real-Clifford+CH quantum circuit terms (Definition 2.1).
`seq c2 c1` denotes algebraic composition `c2 ∘ c1` (diagram order: `c1` then `c2`).
`par c1 c2` denotes parallel composition `c1 ⊗ c2` (`c1` on top, `c2` on bottom). -/
inductive Circ : Type where
  | empty : Circ
  | id1 : Circ
  | swap : Circ
  | H : Circ
  | Z : Circ
  | CZ : Circ
  | CH : Circ
  | seq (c2 c1 : Circ) : Circ
  | par (c1 c2 : Circ) : Circ
  deriving DecidableEq, Repr, Inhabited

namespace Circ

/-- Well-typedness relation `HasType c n` (`c : n → n`, Definition 2.1). -/
inductive HasType : Circ → ℕ → Prop where
  | empty : HasType .empty 0
  | id1 : HasType .id1 1
  | swap : HasType .swap 2
  | H : HasType .H 1
  | Z : HasType .Z 1
  | CZ : HasType .CZ 2
  | CH : HasType .CH 2
  | seq {n : ℕ} {c2 c1 : Circ} : HasType c2 n → HasType c1 n → HasType (.seq c2 c1) n
  | par {n1 n2 : ℕ} {c1 c2 : Circ} : HasType c1 n1 → HasType c2 n2 → HasType (.par c1 c2) (n1 + n2)

lemma HasType.unique {c : Circ} {m n : ℕ} (hm : HasType c m) (hn : HasType c n) : m = n := by
  induction hm generalizing n with
  | empty => cases hn; rfl
  | id1 => cases hn; rfl
  | swap => cases hn; rfl
  | H => cases hn; rfl
  | Z => cases hn; rfl
  | CZ => cases hn; rfl
  | CH => cases hn; rfl
  | seq h2 h1 ih2 _ =>
    cases hn with
    | seq h2' _ => exact ih2 h2'
  | par h1 h2 ih1 ih2 =>
    cases hn with
    | par h1' h2' => rw [ih1 h1', ih2 h2']

/-- Computable arity checker returning `some n` iff `HasType c n`. -/
def arity? : Circ → Option ℕ
  | .empty => some 0
  | .id1 => some 1
  | .swap => some 2
  | .H => some 1
  | .Z => some 1
  | .CZ => some 2
  | .CH => some 2
  | .seq c2 c1 =>
    match arity? c2, arity? c1 with
    | some n2, some n1 => if n2 = n1 then some n1 else none
    | _, _ => none
  | .par c1 c2 =>
    match arity? c1, arity? c2 with
    | some n1, some n2 => some (n1 + n2)
    | _, _ => none

lemma arity?_eq_some_iff {c : Circ} {n : ℕ} : arity? c = some n ↔ HasType c n := by
  constructor
  · induction c generalizing n with
    | empty => simp [arity?]; rintro rfl; exact .empty
    | id1 => simp [arity?]; rintro rfl; exact .id1
    | swap => simp [arity?]; rintro rfl; exact .swap
    | H => simp [arity?]; rintro rfl; exact .H
    | Z => simp [arity?]; rintro rfl; exact .Z
    | CZ => simp [arity?]; rintro rfl; exact .CZ
    | CH => simp [arity?]; rintro rfl; exact .CH
    | seq c2 c1 ih2 ih1 =>
      simp only [arity?]
      cases h2 : arity? c2 <;> cases h1 : arity? c1 <;> simp
      intro hEq hn
      subst hEq hn
      exact .seq (ih2 h2) (ih1 h1)
    | par c1 c2 ih1 ih2 =>
      simp only [arity?]
      cases h1 : arity? c1 <;> cases h2 : arity? c2 <;> simp
      intro hn
      subst hn
      exact .par (ih1 h1) (ih2 h2)
  · intro h
    induction h with
    | empty => rfl
    | id1 => rfl
    | swap => rfl
    | H => rfl
    | Z => rfl
    | CZ => rfl
    | CH => rfl
    | seq _ _ ih2 ih1 => simp [arity?, ih2, ih1]
    | par _ _ ih1 ih2 => simp [arity?, ih1, ih2]

/-- `k`-qubit identity circuit `id_k` (Figure 1): `id_0 = empty`, `id_{k+1} = id_k ⊗ id1`. -/
def idN : ℕ → Circ
  | 0 => .empty
  | k + 1 => .par (idN k) .id1

lemma hasType_idN (k : ℕ) : HasType (idN k) k := by
  induction k with
  | zero => exact .empty
  | succ k ih => exact .par ih .id1

/-- Cyclic wire-shift permutation `σ_k : (k + 1) → (k + 1)` (Figure 1):
`σ_0 = id1`, `σ_{k+1} = (swap ⊗ id_k) ∘ (id1 ⊗ σ_k)`. -/
def sigma : ℕ → Circ
  | 0 => .id1
  | k + 1 => .seq (.par .swap (idN k)) (.par .id1 (sigma k))

lemma hasType_sigma (k : ℕ) : HasType (sigma k) (k + 1) := by
  induction k with
  | zero => exact .id1
  | succ k ih =>
    have h1 : HasType (.par .swap (idN k)) (k + 2) := by
      have := HasType.par .swap (hasType_idN k)
      simpa [Nat.add_comm] using this
    have h2 : HasType (.par .id1 (sigma k)) (k + 2) := by
      have := HasType.par .id1 ih
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    exact .seq h1 h2

/-- Left-to-right diagram sequence `chain n [g₁, g₂, ..., g_m] = g_m ∘ ... ∘ g₂ ∘ g₁`. -/
def chain (n : ℕ) : List Circ → Circ
  | [] => idN n
  | [g] => g
  | g :: gs => gs.foldl (fun acc x => .seq x acc) g

lemma hasType_foldl_seq {n : ℕ} (acc : Circ) (gs : List Circ)
    (hacc : HasType acc n) (hgs : ∀ g ∈ gs, HasType g n) :
    HasType (gs.foldl (fun a x => .seq x a) acc) n := by
  induction gs generalizing acc with
  | nil => exact hacc
  | cons g gs ih =>
    apply ih
    · exact .seq (hgs g (List.mem_cons_self ..)) hacc
    · intro x hx
      exact hgs x (List.mem_cons_of_mem _ hx)

lemma hasType_chain {n : ℕ} (gs : List Circ) (hgs : ∀ g ∈ gs, HasType g n) :
    HasType (chain n gs) n := by
  cases gs with
  | nil => exact hasType_idN n
  | cons g gs =>
    cases gs with
    | nil => exact hgs g (List.mem_cons_self ..)
    | cons g2 gs' =>
      exact hasType_foldl_seq g (g2 :: gs') (hgs g (List.mem_cons_self ..))
        (fun x hx => hgs x (List.mem_cons_of_mem _ hx))

/-- `k`-fold sequential power `c^k` on `n` qubits. -/
def power (n : ℕ) (c : Circ) : ℕ → Circ
  | 0 => idN n
  | k + 1 => .seq c (power n c k)

lemma hasType_power {n : ℕ} {c : Circ} (hc : HasType c n) (k : ℕ) :
    HasType (power n c k) n := by
  induction k with
  | zero => exact hasType_idN n
  | succ k ih => exact .seq hc ih

/-- Place a gate `g` of arity `m` starting at wire `k` inside an `n`-qubit circuit (`k + m ≤ n`). -/
def place (n k m : ℕ) (g : Circ) : Circ :=
  .par (.par (idN k) g) (idN (n - k - m))

lemma hasType_place {n k m : ℕ} {g : Circ} (hg : HasType g m) (hkm : k + m ≤ n) :
    HasType (place n k m g) n := by
  unfold place
  have h := HasType.par (HasType.par (hasType_idN k) hg) (hasType_idN (n - k - m))
  have hnat : k + m + (n - k - m) = n := by omega
  simpa [hnat] using h

/-- Swap adjacent wires `i` and `i + 1` in an `n`-qubit circuit. -/
def swapAdj (n i : ℕ) : Circ := place n i 2 .swap

lemma hasType_swapAdj {n i : ℕ} (hi : i + 2 ≤ n) : HasType (swapAdj n i) n :=
  hasType_place .swap hi

/-- Move wire `j` UP to position `i` (`i ≤ j < n`) via adjacent swaps, preserving relative order
of wires `i .. j - 1` (shifted down by 1). -/
def moveUp (n i j : ℕ) : Circ :=
  if j ≤ i then idN n
  else chain n ((List.range (j - i)).reverse.map (fun d => swapAdj n (i + d)))

lemma hasType_moveUp {n i j : ℕ} (hj : j < n) : HasType (moveUp n i j) n := by
  unfold moveUp
  split_ifs with h
  · exact hasType_idN n
  · apply hasType_chain
    intro g hg
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hg
    rcases hg with ⟨d, hd, rfl⟩
    exact hasType_swapAdj (by omega)

/-- Move wire `i` DOWN to position `j` (`i ≤ j < n`) via adjacent swaps (exact inverse of `moveUp`). -/
def moveDown (n i j : ℕ) : Circ :=
  if j ≤ i then idN n
  else chain n ((List.range (j - i)).map (fun d => swapAdj n (i + d)))

lemma hasType_moveDown {n i j : ℕ} (hj : j < n) : HasType (moveDown n i j) n := by
  unfold moveDown
  split_ifs with h
  · exact hasType_idN n
  · apply hasType_chain
    intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    rcases hg with ⟨d, hd, rfl⟩
    exact hasType_swapAdj (by omega)

/-- Sequential-category equivalence `QC_seq` (Section 6): quotient of raw circuits by
Figure 1 Equations `(a)` and `(b)`. -/
inductive SeqEqv : ℕ → Circ → Circ → Prop where
  | refl {n c} : HasType c n → SeqEqv n c c
  | symm {n c1 c2} : SeqEqv n c1 c2 → SeqEqv n c2 c1
  | trans {n c1 c2 c3} : SeqEqv n c1 c2 → SeqEqv n c2 c3 → SeqEqv n c1 c3
  | seq_cong {n c1 c1' c2 c2'} :
      SeqEqv n c1 c1' → SeqEqv n c2 c2' → SeqEqv n (.seq c2 c1) (.seq c2' c1')
  | id_left {n c} : HasType c n → SeqEqv n (.seq (idN n) c) c
  | id_right {n c} : HasType c n → SeqEqv n (.seq c (idN n)) c
  | seq_assoc {n c1 c2 c3} :
      HasType c1 n → HasType c2 n → HasType c3 n →
      SeqEqv n (.seq (.seq c3 c2) c1) (.seq c3 (.seq c2 c1))

/-- PROP equivalence `QC` (Definition 2.2): quotient of raw circuits by all axioms of Figure 1
`(a)–(g)`. -/
inductive PROPEqv : ℕ → Circ → Circ → Prop where
  | refl {n c} : HasType c n → PROPEqv n c c
  | symm {n c1 c2} : PROPEqv n c1 c2 → PROPEqv n c2 c1
  | trans {n c1 c2 c3} : PROPEqv n c1 c2 → PROPEqv n c2 c3 → PROPEqv n c1 c3
  | seq_cong {n c1 c1' c2 c2'} :
      PROPEqv n c1 c1' → PROPEqv n c2 c2' → PROPEqv n (.seq c2 c1) (.seq c2' c1')
  | par_cong {n1 n2 c1 c1' c2 c2'} :
      PROPEqv n1 c1 c1' → PROPEqv n2 c2 c2' → PROPEqv (n1 + n2) (.par c1 c2) (.par c1' c2')
  -- (a) identity for sequential composition
  | id_left {n c} : HasType c n → PROPEqv n (.seq (idN n) c) c
  | id_right {n c} : HasType c n → PROPEqv n (.seq c (idN n)) c
  -- (b) associativity of sequential composition
  | seq_assoc {n c1 c2 c3} :
      HasType c1 n → HasType c2 n → HasType c3 n →
      PROPEqv n (.seq (.seq c3 c2) c1) (.seq c3 (.seq c2 c1))
  -- (c) empty circuit is identity for parallel composition
  | empty_left {n c} : HasType c n → PROPEqv n (.par .empty c) c
  | empty_right {n c} : HasType c n → PROPEqv n (.par c .empty) c
  -- (d) associativity of parallel composition
  | par_assoc {n1 n2 n3 c1 c2 c3} :
      HasType c1 n1 → HasType c2 n2 → HasType c3 n3 →
      PROPEqv (n1 + n2 + n3) (.par (.par c1 c2) c3) (.par c1 (.par c2 c3))
  -- (e) functoriality / bifunctoriality (interchange law)
  | interchange {n1 n2 c1 c2 c3 c4} :
      HasType c1 n1 → HasType c2 n1 → HasType c3 n2 → HasType c4 n2 →
      PROPEqv (n1 + n2) (.par (.seq c2 c1) (.seq c4 c3)) (.seq (.par c2 c4) (.par c1 c3))
  -- (f) naturality of swap
  | swap_nat {k c} :
      HasType c k →
      PROPEqv (k + 1) (.seq (sigma k) (.par c .id1)) (.seq (.par .id1 c) (sigma k))
  -- (g) swap is self-inverse
  | swap_invol : PROPEqv 2 (.seq .swap .swap) (.par .id1 .id1)

lemma PROPEqv.hasType_both {n c1 c2} (h : PROPEqv n c1 c2) : HasType c1 n ∧ HasType c2 n := by
  induction h with
  | refl hc => exact ⟨hc, hc⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | seq_cong _ _ ih1 ih2 => exact ⟨.seq ih2.1 ih1.1, .seq ih2.2 ih1.2⟩
  | par_cong _ _ ih1 ih2 => exact ⟨.par ih1.1 ih2.1, .par ih1.2 ih2.2⟩
  | id_left hc => exact ⟨.seq (hasType_idN _) hc, hc⟩
  | id_right hc => exact ⟨.seq hc (hasType_idN _), hc⟩
  | seq_assoc h1 h2 h3 => exact ⟨.seq (.seq h3 h2) h1, .seq h3 (.seq h2 h1)⟩
  | empty_left hc =>
    exact ⟨by simpa using HasType.par .empty hc, hc⟩
  | empty_right hc =>
    exact ⟨by simpa using HasType.par hc .empty, hc⟩
  | par_assoc h1 h2 h3 =>
    exact ⟨.par (.par h1 h2) h3, by simpa [Nat.add_assoc] using HasType.par h1 (.par h2 h3)⟩
  | interchange h1 h2 h3 h4 =>
    exact ⟨.par (.seq h2 h1) (.seq h4 h3), .seq (.par h2 h4) (.par h1 h3)⟩
  | swap_nat hc =>
    exact ⟨.seq (hasType_sigma _) (.par hc .id1),
           .seq (by simpa [Nat.add_comm] using HasType.par .id1 hc) (hasType_sigma _)⟩
  | swap_invol => exact ⟨.seq .swap .swap, .par .id1 .id1⟩

lemma PROPEqv.hasType_left {n c1 c2} (h : PROPEqv n c1 c2) : HasType c1 n := h.hasType_both.1

lemma PROPEqv.hasType_right {n c1 c2} (h : PROPEqv n c1 c2) : HasType c2 n := h.hasType_both.2

lemma SeqEqv.toPROPEqv {n c1 c2} (h : SeqEqv n c1 c2) : PROPEqv n c1 c2 := by
  induction h with
  | refl hc => exact .refl hc
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
  | id_left hc => exact .id_left hc
  | id_right hc => exact .id_right hc
  | seq_assoc h1 h2 h3 => exact .seq_assoc h1 h2 h3

/-- Alternative PROP presentation `PROPEqvGen` using Figure 2's generator-only equations
`(f1)–(f4)` plus `(f_swap)` (Yang-Baxter / braid relation for swap, which is `(f)` on `swap`)
instead of the parameterized Equation `(f)`. Note: Remark 1 states that `(f)` for arbitrary `C`
reduces to the generators of `(A)` plus `swap` (from `(f1)–(f4)` and the braid relation).
Wait: in fact, since `swap` is NOT in `(A)` but IS a generator of `QC_raw`, let's check
whether `(f)` on `swap` is needed alongside `(f1)–(f4)`:
Figure 2 has `(f1)` for `Z`, `(f2)` for `H`, `(f3)` for `CZ`, `(f4)` for `CH`.
In the presence of Equation (8) (`swap = [CZ, H⊗H, CZ, H⊗H, CZ, H⊗H]`), `(f)` for `swap`
follows from `(f2)` and `(f3)`! In pure PROP without Eq (8), `(f)` on `swap` is the Yang-Baxter
relation `σ_2 ∘ (swap ⊗ id1) = (id1 ⊗ swap) ∘ σ_2`. We include `f_swap` explicitly here so
the pure PROP equivalence holds even before adding Eq (8)! -/
inductive PROPEqvGen : ℕ → Circ → Circ → Prop where
  | refl {n c} : HasType c n → PROPEqvGen n c c
  | symm {n c1 c2} : PROPEqvGen n c1 c2 → PROPEqvGen n c2 c1
  | trans {n c1 c2 c3} : PROPEqvGen n c1 c2 → PROPEqvGen n c2 c3 → PROPEqvGen n c1 c3
  | seq_cong {n c1 c1' c2 c2'} :
      PROPEqvGen n c1 c1' → PROPEqvGen n c2 c2' → PROPEqvGen n (.seq c2 c1) (.seq c2' c1')
  | par_cong {n1 n2 c1 c1' c2 c2'} :
      PROPEqvGen n1 c1 c1' → PROPEqvGen n2 c2 c2' → PROPEqvGen (n1 + n2) (.par c1 c2) (.par c1' c2')
  | id_left {n c} : HasType c n → PROPEqvGen n (.seq (idN n) c) c
  | id_right {n c} : HasType c n → PROPEqvGen n (.seq c (idN n)) c
  | seq_assoc {n c1 c2 c3} :
      HasType c1 n → HasType c2 n → HasType c3 n →
      PROPEqvGen n (.seq (.seq c3 c2) c1) (.seq c3 (.seq c2 c1))
  | empty_left {n c} : HasType c n → PROPEqvGen n (.par .empty c) c
  | empty_right {n c} : HasType c n → PROPEqvGen n (.par c .empty) c
  | par_assoc {n1 n2 n3 c1 c2 c3} :
      HasType c1 n1 → HasType c2 n2 → HasType c3 n3 →
      PROPEqvGen (n1 + n2 + n3) (.par (.par c1 c2) c3) (.par c1 (.par c2 c3))
  | interchange {n1 n2 c1 c2 c3 c4} :
      HasType c1 n1 → HasType c2 n1 → HasType c3 n2 → HasType c4 n2 →
      PROPEqvGen (n1 + n2) (.par (.seq c2 c1) (.seq c4 c3)) (.seq (.par c2 c4) (.par c1 c3))
  | swap_invol : PROPEqvGen 2 (.seq .swap .swap) (.par .id1 .id1)
  -- Figure 2: (f1)-(f4) plus (f) on swap
  | f1 : PROPEqvGen 2 (.seq (sigma 1) (.par .Z .id1)) (.seq (.par .id1 .Z) (sigma 1))
  | f2 : PROPEqvGen 2 (.seq (sigma 1) (.par .H .id1)) (.seq (.par .id1 .H) (sigma 1))
  | f3 : PROPEqvGen 3 (.seq (sigma 2) (.par .CZ .id1)) (.seq (.par .id1 .CZ) (sigma 2))
  | f4 : PROPEqvGen 3 (.seq (sigma 2) (.par .CH .id1)) (.seq (.par .id1 .CH) (sigma 2))
  | f_swap : PROPEqvGen 3 (.seq (sigma 2) (.par .swap .id1)) (.seq (.par .id1 .swap) (sigma 2))

/-- Helper: in `PROPEqvGen`, `idN (a + b) = par (idN a) (idN b)`. -/
lemma PROPEqvGen.idN_add (a b : ℕ) : PROPEqvGen (a + b) (idN (a + b)) (.par (idN a) (idN b)) := by
  induction b with
  | zero =>
    simpa [idN] using (PROPEqvGen.empty_right (hasType_idN a)).symm
  | succ b ih =>
    change PROPEqvGen (a + b + 1) (.par (idN (a + b)) .id1) (.par (idN a) (.par (idN b) .id1))
    exact .trans (.par_cong ih (.refl .id1)) (.par_assoc (hasType_idN a) (hasType_idN b) .id1)

/-- Helper: in `PROPEqvGen`, `sigma (n1 + n2) = (sigma n1 ⊗ id_{n2}) ∘ (id_{n1} ⊗ sigma n2)`. -/
lemma PROPEqvGen.sigma_add (n1 n2 : ℕ) :
    PROPEqvGen (n1 + n2 + 1)
      (sigma (n1 + n2))
      (.seq (.par (sigma n1) (idN n2)) (.par (idN n1) (sigma n2))) := by
  induction n1 with
  | zero =>
    simp only [Nat.zero_add, sigma, idN]
    have hsig := hasType_sigma n2
    have h1 : PROPEqvGen (n2 + 1) (.par .id1 (idN n2)) (idN (n2 + 1)) := by
      have hid := idN_add 1 n2
      have h1e : PROPEqvGen 1 (idN 1) .id1 := .empty_left .id1
      have h2 := PROPEqvGen.par_cong h1e (.refl (hasType_idN n2))
      have h3 : PROPEqvGen (1 + n2) (.par .id1 (idN n2)) (idN (1 + n2)) :=
        .trans h2.symm hid.symm
      simpa [Nat.add_comm] using h3
    have h2 : PROPEqvGen (n2 + 1) (.par .empty (sigma n2)) (sigma n2) :=
      .empty_left hsig
    have h3 : PROPEqvGen (n2 + 1)
        (.seq (.par .id1 (idN n2)) (.par .empty (sigma n2)))
        (.seq (idN (n2 + 1)) (sigma n2)) :=
      .seq_cong h2 h1
    exact (.trans (PROPEqvGen.id_left hsig).symm h3.symm)
  | succ n1 ih =>
    -- sigma (n1 + 1 + n2) = (swap ⊗ id_{n1+n2}) ∘ (id1 ⊗ sigma (n1 + n2))
    have hnat : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    have hgoal_lhs : sigma (n1 + 1 + n2) =
        .seq (.par .swap (idN (n1 + n2))) (.par .id1 (sigma (n1 + n2))) := by
      rw [hnat]; rfl
    -- Step 1: rewrite sigma (n1 + n2) using ih and idN (n1 + n2) using idN_add
    have hstep1 : PROPEqvGen ((n1 + n2) + 2)
        (.seq (.par .swap (idN (n1 + n2))) (.par .id1 (sigma (n1 + n2))))
        (.seq (.par .swap (.par (idN n1) (idN n2)))
              (.par .id1 (.seq (.par (sigma n1) (idN n2)) (.par (idN n1) (sigma n2))))) := by
      have ha : PROPEqvGen (2 + (n1 + n2))
          (.par .swap (idN (n1 + n2))) (.par .swap (.par (idN n1) (idN n2))) :=
        .par_cong (.refl .swap) (idN_add n1 n2)
      have hb : PROPEqvGen (1 + (n1 + n2 + 1))
          (.par .id1 (sigma (n1 + n2)))
          (.par .id1 (.seq (.par (sigma n1) (idN n2)) (.par (idN n1) (sigma n2)))) :=
        .par_cong (.refl .id1) ih
      have ha' : PROPEqvGen (n1 + n2 + 2)
          (.par .swap (idN (n1 + n2))) (.par .swap (.par (idN n1) (idN n2))) := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ha
      have hb' : PROPEqvGen (n1 + n2 + 2)
          (.par .id1 (sigma (n1 + n2)))
          (.par .id1 (.seq (.par (sigma n1) (idN n2)) (.par (idN n1) (sigma n2)))) := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hb
      exact .seq_cong hb' ha'
    -- Step 2: use interchange on (id1 ⊗ (A ∘ B)) = (id1 ⊗ A) ∘ (id1 ⊗ B), par_assoc, and interchange on (swap ⊗ id_n1 ⊗ id_n2)
    have hA : HasType (.par (sigma n1) (idN n2)) (n1 + 1 + n2) :=
      .par (hasType_sigma n1) (hasType_idN n2)
    have hB : HasType (.par (idN n1) (sigma n2)) (n1 + (n2 + 1)) :=
      .par (hasType_idN n1) (hasType_sigma n2)
    have hB' : HasType (.par (idN n1) (sigma n2)) (n1 + 1 + n2) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hB
    have hid1_seq : PROPEqvGen 1 .id1 (.seq .id1 .id1) := by
      have h1 : PROPEqvGen 1 (.seq (idN 1) .id1) .id1 := .id_left .id1
      have h2 : PROPEqvGen 1 (idN 1) .id1 := .empty_left .id1
      exact (PROPEqvGen.trans (PROPEqvGen.seq_cong (.refl .id1) h2).symm h1).symm
    have hsplit : PROPEqvGen (1 + (n1 + 1 + n2))
        (.par .id1 (.seq (.par (sigma n1) (idN n2)) (.par (idN n1) (sigma n2))))
        (.seq (.par .id1 (.par (sigma n1) (idN n2))) (.par .id1 (.par (idN n1) (sigma n2)))) :=
      .trans (.par_cong hid1_seq (.refl (.seq hA hB'))) (.interchange .id1 .id1 hB' hA)
    have hsplit' : PROPEqvGen (n1 + n2 + 2)
        (.par .id1 (.seq (.par (sigma n1) (idN n2)) (.par (idN n1) (sigma n2))))
        (.seq (.par .id1 (.par (sigma n1) (idN n2))) (.par .id1 (.par (idN n1) (sigma n2)))) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsplit
    -- Reassociate parallel products and combine via interchange
    have hp1 : PROPEqvGen (2 + n1 + n2)
        (.par .swap (.par (idN n1) (idN n2))) (.par (.par .swap (idN n1)) (idN n2)) :=
      (PROPEqvGen.par_assoc .swap (hasType_idN n1) (hasType_idN n2)).symm
    have hp2 : PROPEqvGen (1 + (n1 + 1) + n2)
        (.par .id1 (.par (sigma n1) (idN n2))) (.par (.par .id1 (sigma n1)) (idN n2)) :=
      (PROPEqvGen.par_assoc .id1 (hasType_sigma n1) (hasType_idN n2)).symm
    have hp3 : PROPEqvGen (1 + n1 + (n2 + 1))
        (.par .id1 (.par (idN n1) (sigma n2))) (.par (.par .id1 (idN n1)) (sigma n2)) :=
      (PROPEqvGen.par_assoc .id1 (hasType_idN n1) (hasType_sigma n2)).symm
    have hid_n1 : PROPEqvGen (n1 + 1) (.par .id1 (idN n1)) (idN (n1 + 1)) := by
      have hid := idN_add 1 n1
      have h1e : PROPEqvGen 1 (idN 1) .id1 := .empty_left .id1
      have h2 := PROPEqvGen.par_cong h1e (.refl (hasType_idN n1))
      have h3 : PROPEqvGen (1 + n1) (.par .id1 (idN n1)) (idN (1 + n1)) :=
        .trans h2.symm hid.symm
      simpa [Nat.add_comm] using h3
    have hp3' : PROPEqvGen ((n1 + 1) + (n2 + 1))
        (.par .id1 (.par (idN n1) (sigma n2))) (.par (idN (n1 + 1)) (sigma n2)) := by
      have hp3a : PROPEqvGen ((n1 + 1) + (n2 + 1))
          (.par .id1 (.par (idN n1) (sigma n2))) (.par (.par .id1 (idN n1)) (sigma n2)) := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp3
      exact .trans hp3a (.par_cong hid_n1 (.refl (hasType_sigma n2)))
    -- Combine top two layers: ((swap ⊗ id_n1) ⊗ id_n2) ∘ ((id1 ⊗ sigma n1) ⊗ id_n2) = (sigma (n1+1)) ⊗ id_n2
    have hsw : HasType (.par .swap (idN n1)) (n1 + 2) := by
      simpa [Nat.add_comm] using HasType.par .swap (hasType_idN n1)
    have h1s : HasType (.par .id1 (sigma n1)) (n1 + 2) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using HasType.par .id1 (hasType_sigma n1)
    have hcomb : PROPEqvGen ((n1 + 2) + n2)
        (.seq (.par (.par .swap (idN n1)) (idN n2)) (.par (.par .id1 (sigma n1)) (idN n2)))
        (.par (sigma (n1 + 1)) (idN n2)) := by
      have hi := PROPEqvGen.interchange h1s hsw (hasType_idN n2) (hasType_idN n2)
      have hid2 : PROPEqvGen n2 (.seq (idN n2) (idN n2)) (idN n2) := .id_left (hasType_idN n2)
      exact .trans hi.symm (.par_cong (.refl (.seq hsw h1s)) hid2)
    -- Put everything together with seq_assoc
    have hsw_par : HasType (.par .swap (.par (idN n1) (idN n2))) (n1 + n2 + 2) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        HasType.par .swap (.par (hasType_idN n1) (hasType_idN n2))
    have h1A : HasType (.par .id1 (.par (sigma n1) (idN n2))) (n1 + n2 + 2) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        HasType.par .id1 hA
    have h1B : HasType (.par .id1 (.par (idN n1) (sigma n2))) (n1 + n2 + 2) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        HasType.par .id1 hB
    have hstep2 : PROPEqvGen (n1 + n2 + 2)
        (.seq (.par .swap (.par (idN n1) (idN n2)))
              (.par .id1 (.seq (.par (sigma n1) (idN n2)) (.par (idN n1) (sigma n2)))))
        (.seq (.seq (.par .swap (.par (idN n1) (idN n2))) (.par .id1 (.par (sigma n1) (idN n2))))
              (.par .id1 (.par (idN n1) (sigma n2)))) :=
      .trans (.seq_cong hsplit' (.refl hsw_par)) (PROPEqvGen.seq_assoc h1B h1A hsw_par).symm
    have hp1' : PROPEqvGen (n1 + n2 + 2)
        (.par .swap (.par (idN n1) (idN n2))) (.par (.par .swap (idN n1)) (idN n2)) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp1
    have hp2' : PROPEqvGen (n1 + n2 + 2)
        (.par .id1 (.par (sigma n1) (idN n2))) (.par (.par .id1 (sigma n1)) (idN n2)) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp2
    have hcomb' : PROPEqvGen (n1 + n2 + 2)
        (.seq (.par (.par .swap (idN n1)) (idN n2)) (.par (.par .id1 (sigma n1)) (idN n2)))
        (.par (sigma (n1 + 1)) (idN n2)) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcomb
    have hp3'' : PROPEqvGen (n1 + n2 + 2)
        (.par .id1 (.par (idN n1) (sigma n2))) (.par (idN (n1 + 1)) (sigma n2)) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp3'
    have hstep3 : PROPEqvGen (n1 + n2 + 2)
        (.seq (.seq (.par .swap (.par (idN n1) (idN n2))) (.par .id1 (.par (sigma n1) (idN n2))))
              (.par .id1 (.par (idN n1) (sigma n2))))
        (.seq (.par (sigma (n1 + 1)) (idN n2)) (.par (idN (n1 + 1)) (sigma n2))) :=
      .seq_cong hp3'' (.trans (.seq_cong hp2' hp1') hcomb')
    have hfinal := PROPEqvGen.trans hstep1 (.trans hstep2 hstep3)
    rw [hgoal_lhs]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hfinal

/-- **Remark 1 (Key Lemma)**: Equation `(f)` for arbitrary circuit `c : k → k` is derivable
from the generator-only equations `(f1)–(f4)` and `f_swap` in `PROPEqvGen`. -/
theorem PROPEqvGen.swap_nat_all {k : ℕ} {c : Circ} (hc : HasType c k) :
    PROPEqvGen (k + 1) (.seq (sigma k) (.par c .id1)) (.seq (.par .id1 c) (sigma k)) := by
  induction hc with
  | empty =>
    change PROPEqvGen 1 (.seq .id1 (.par .empty .id1)) (.seq (.par .id1 .empty) .id1)
    have hl : PROPEqvGen 1 (.par .empty .id1) .id1 := .empty_left .id1
    have hr : PROPEqvGen 1 (.par .id1 .empty) .id1 := .empty_right .id1
    exact .trans (.seq_cong hl (.refl .id1)) (.seq_cong (.refl .id1) hr.symm)
  | id1 =>
    -- sigma 1 = (swap ⊗ empty) ∘ (id1 ⊗ id1) = swap; both sides are sigma 1 ∘ (id1 ⊗ id1) = (id1 ⊗ id1) ∘ sigma 1
    have h11 : PROPEqvGen 2 (.par .id1 .id1) (idN 2) := by
      have h := (PROPEqvGen.idN_add 1 1).symm
      have he : PROPEqvGen 1 (idN 1) .id1 := .empty_left .id1
      exact .trans (.par_cong he.symm he.symm) h
    have hs1 := hasType_sigma 1
    exact .trans (.seq_cong h11 (.refl hs1))
      (.trans (.id_right hs1) (.trans (PROPEqvGen.id_left hs1).symm (.seq_cong (.refl hs1) h11.symm)))
  | swap => exact .f_swap
  | H => exact .f2
  | Z => exact .f1
  | CZ => exact .f3
  | CH => exact .f4
  | @seq n c2 c1 h2 h1 ih2 ih1 =>
    have hid1_seq : PROPEqvGen 1 .id1 (.seq .id1 .id1) := by
      have h1' : PROPEqvGen 1 (.seq (idN 1) .id1) .id1 := .id_left .id1
      have h2' : PROPEqvGen 1 (idN 1) .id1 := .empty_left .id1
      exact (PROPEqvGen.trans (PROPEqvGen.seq_cong (.refl .id1) h2').symm h1').symm
    have hL : PROPEqvGen (n + 1)
        (.par (.seq c2 c1) .id1) (.seq (.par c2 .id1) (.par c1 .id1)) :=
      .trans (.par_cong (.refl (.seq h2 h1)) hid1_seq) (.interchange h1 h2 .id1 .id1)
    have hR : PROPEqvGen (n + 1)
        (.par .id1 (.seq c2 c1)) (.seq (.par .id1 c2) (.par .id1 c1)) := by
      simpa [Nat.add_comm] using
        PROPEqvGen.trans (.par_cong hid1_seq (.refl (.seq h2 h1))) (.interchange .id1 .id1 h1 h2)
    have hsn := hasType_sigma n
    have hc1i : HasType (.par c1 .id1) (n + 1) := .par h1 .id1
    have hc2i : HasType (.par c2 .id1) (n + 1) := .par h2 .id1
    have hi1 : HasType (.par .id1 c1) (n + 1) := by simpa [Nat.add_comm] using HasType.par .id1 h1
    have hi2 : HasType (.par .id1 c2) (n + 1) := by simpa [Nat.add_comm] using HasType.par .id1 h2
    exact .trans (.seq_cong hL (.refl hsn))
      (.trans (PROPEqvGen.seq_assoc hc1i hc2i hsn).symm
      (.trans (.seq_cong (.refl hc1i) ih2)
      (.trans (PROPEqvGen.seq_assoc hc1i hsn hi2)
      (.trans (.seq_cong ih1 (.refl hi2))
      (.trans (PROPEqvGen.seq_assoc hsn hi1 hi2).symm
              (.seq_cong (.refl hsn) hR.symm))))))
  | @par n1 n2 c1 c2 h1 h2 ih1 ih2 =>
    -- Use sigma_add n1 n2 = (sigma n1 ⊗ id_n2) ∘ (id_n1 ⊗ sigma n2)
    have hsig := sigma_add n1 n2
    have hpa : PROPEqvGen (n1 + n2 + 1)
        (.par (.par c1 c2) .id1) (.par c1 (.par c2 .id1)) :=
      .par_assoc h1 h2 .id1
    have hpa' : PROPEqvGen (1 + n1 + n2)
        (.par (.par .id1 c1) c2) (.par .id1 (.par c1 c2)) :=
      .par_assoc .id1 h1 h2
    -- Slide c2 past sigma n2, then c1 past sigma n1 using interchange!
    have hs1 := hasType_sigma n1
    have hs2 := hasType_sigma n2
    have hi1 := hasType_idN n1
    have hi2 := hasType_idN n2
    have hc2i : HasType (.par c2 .id1) (n2 + 1) := .par h2 .id1
    have hic2 : HasType (.par .id1 c2) (n2 + 1) := by simpa [Nat.add_comm] using HasType.par .id1 h2
    have hc1i : HasType (.par c1 .id1) (n1 + 1) := .par h1 .id1
    have hic1 : HasType (.par .id1 c1) (n1 + 1) := by simpa [Nat.add_comm] using HasType.par .id1 h1
    -- Step A: (id_n1 ⊗ sigma n2) ∘ (c1 ⊗ (c2 ⊗ id1)) = (c1 ⊗ (id1 ⊗ c2)) ∘ (id_n1 ⊗ sigma n2)
    have hStepA : PROPEqvGen (n1 + (n2 + 1))
        (.seq (.par (idN n1) (sigma n2)) (.par c1 (.par c2 .id1)))
        (.seq (.par c1 (.par .id1 c2)) (.par (idN n1) (sigma n2))) := by
      have h1L : PROPEqvGen n1 (.seq (idN n1) c1) (.seq c1 (idN n1)) :=
        .trans (.id_left h1) (PROPEqvGen.id_right h1).symm
      exact .trans (PROPEqvGen.interchange h1 hi1 hc2i hs2).symm
        (.trans (.par_cong h1L ih2) (PROPEqvGen.interchange hi1 h1 hs2 hic2))
    -- Step B: reassociate c1 ⊗ (id1 ⊗ c2) to (c1 ⊗ id1) ⊗ c2
    have hAssocMid : PROPEqvGen (n1 + 1 + n2)
        (.par c1 (.par .id1 c2)) (.par (.par c1 .id1) c2) :=
      (PROPEqvGen.par_assoc h1 .id1 h2).symm
    -- Step C: (sigma n1 ⊗ id_n2) ∘ ((c1 ⊗ id1) ⊗ c2) = ((id1 ⊗ c1) ⊗ c2) ∘ (sigma n1 ⊗ id_n2)
    have hStepC : PROPEqvGen ((n1 + 1) + n2)
        (.seq (.par (sigma n1) (idN n2)) (.par (.par c1 .id1) c2))
        (.seq (.par (.par .id1 c1) c2) (.par (sigma n1) (idN n2))) := by
      have h2L : PROPEqvGen n2 (.seq (idN n2) c2) (.seq c2 (idN n2)) :=
        .trans (.id_left h2) (PROPEqvGen.id_right h2).symm
      exact .trans (PROPEqvGen.interchange hc1i hs1 h2 hi2).symm
        (.trans (.par_cong ih1 h2L) (PROPEqvGen.interchange hs1 hic1 hi2 h2))
    -- Coerce arity equalities and chain!
    have hStepA' : PROPEqvGen (n1 + n2 + 1)
        (.seq (.par (idN n1) (sigma n2)) (.par c1 (.par c2 .id1)))
        (.seq (.par c1 (.par .id1 c2)) (.par (idN n1) (sigma n2))) := by
      simpa [Nat.add_assoc] using hStepA
    have hAssocMid' : PROPEqvGen (n1 + n2 + 1)
        (.par c1 (.par .id1 c2)) (.par (.par c1 .id1) c2) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hAssocMid
    have hStepC' : PROPEqvGen (n1 + n2 + 1)
        (.seq (.par (sigma n1) (idN n2)) (.par (.par c1 .id1) c2))
        (.seq (.par (.par .id1 c1) c2) (.par (sigma n1) (idN n2))) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hStepC
    have hpa'' : PROPEqvGen (n1 + n2 + 1)
        (.par (.par .id1 c1) c2) (.par .id1 (.par c1 c2)) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hpa'
    have hT_s1i : HasType (.par (sigma n1) (idN n2)) (n1 + n2 + 1) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using HasType.par hs1 hi2
    have hT_is2 : HasType (.par (idN n1) (sigma n2)) (n1 + n2 + 1) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using HasType.par hi1 hs2
    have hT_c1c2i : HasType (.par c1 (.par c2 .id1)) (n1 + n2 + 1) := by
      simpa [Nat.add_assoc] using HasType.par h1 hc2i
    have hT_c1ic2 : HasType (.par c1 (.par .id1 c2)) (n1 + n2 + 1) := by
      simpa [Nat.add_assoc] using HasType.par h1 hic2
    have hT_c1i_c2 : HasType (.par (.par c1 .id1) c2) (n1 + n2 + 1) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using HasType.par hc1i h2
    have hT_ic1_c2 : HasType (.par (.par .id1 c1) c2) (n1 + n2 + 1) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using HasType.par hic1 h2
    have hT_ic1c2 : HasType (.par .id1 (.par c1 c2)) (n1 + n2 + 1) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using HasType.par .id1 (.par h1 h2)
    exact
      .trans (.seq_cong hpa hsig)
      (.trans (PROPEqvGen.seq_assoc hT_c1c2i hT_is2 hT_s1i)
      (.trans (.seq_cong hStepA' (.refl hT_s1i))
      (.trans (.seq_cong (.seq_cong (.refl hT_is2) hAssocMid') (.refl hT_s1i))
      (.trans (PROPEqvGen.seq_assoc hT_is2 hT_c1i_c2 hT_s1i).symm
      (.trans (.seq_cong (.refl hT_is2) hStepC')
      (.trans (PROPEqvGen.seq_assoc hT_is2 hT_s1i hT_ic1_c2)
      (.trans (.seq_cong hsig.symm hpa'') (.refl (.seq hT_ic1c2 (hasType_sigma (n1 + n2)))))))))))

/-- **Remark 1**: `PROPEqv` (with arbitrary-circuit Equation `(f)`) and `PROPEqvGen`
(with generator-only Figure 2 equations `(f1)–(f4)` and `f_swap`) define the exact same
congruence relation on circuits. -/
theorem propEqv_iff_propEqvGen {n : ℕ} {c1 c2 : Circ} :
    PROPEqv n c1 c2 ↔ PROPEqvGen n c1 c2 := by
  constructor
  · intro h
    induction h with
    | refl hc => exact .refl hc
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
    | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
    | id_left hc => exact .id_left hc
    | id_right hc => exact .id_right hc
    | seq_assoc h1 h2 h3 => exact .seq_assoc h1 h2 h3
    | empty_left hc => exact .empty_left hc
    | empty_right hc => exact .empty_right hc
    | par_assoc h1 h2 h3 => exact .par_assoc h1 h2 h3
    | interchange h1 h2 h3 h4 => exact .interchange h1 h2 h3 h4
    | swap_nat hc => exact PROPEqvGen.swap_nat_all hc
    | swap_invol => exact .swap_invol
  · intro h
    induction h with
    | refl hc => exact .refl hc
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
    | seq_cong _ _ ih1 ih2 => exact .seq_cong ih1 ih2
    | par_cong _ _ ih1 ih2 => exact .par_cong ih1 ih2
    | id_left hc => exact .id_left hc
    | id_right hc => exact .id_right hc
    | seq_assoc h1 h2 h3 => exact .seq_assoc h1 h2 h3
    | empty_left hc => exact .empty_left hc
    | empty_right hc => exact .empty_right hc
    | par_assoc h1 h2 h3 => exact .par_assoc h1 h2 h3
    | interchange h1 h2 h3 h4 => exact .interchange h1 h2 h3 h4
    | swap_invol => exact .swap_invol
    | f1 => exact .swap_nat .Z
    | f2 => exact .swap_nat .H
    | f3 => exact .swap_nat .CZ
    | f4 => exact .swap_nat .CH
    | f_swap => exact .swap_nat .swap

end Circ

end RealCliffordCH

end
