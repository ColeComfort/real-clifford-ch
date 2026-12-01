module

public import RealCliffordCH.Circuits.Semantics
public import Mathlib.Tactic

@[expose] public section

/-!
# Circuit Shortcuts and Multi-Controlled Gates (Section 2.2, Figure 3, Definition 2.4)

This module defines all syntactic shortcuts of Section 2.2:
- Standard 1- and 2-qubit gates (Figure 3): `X`, `CNOT`, `CH_up`, `CNOT_up`, `Z_white`,
  `CZ_top_white`, `CZ_bot_white`, `CZ_both_white`, `CH_top_white`, `CH_up_bot_white`,
  `CNOT_top_white`, `CNOT_up_bot_white`
- The `P ⊗ P` shortcut (page 3)
- 3-qubit routing helpers (`swap02`, `CZ_02`, `CH_02`, `CZ_W02`)
- Multi-controlled gates `ZX`, `XZ`, `mcZ_anc`, `mcZX`, `mcXZ`, `mcH_anc` (Definition 2.4)
- Negative controls and parameterized control strings `Λ^x`
- Well-typedness proofs for all shortcuts
- **Inductive proof of exact matrix semantics** of `mcZ_anc k` for arbitrary `k : ℕ`,
  yielding exact diagonal semantics `matMcZAnc k` for all `k` (used to prove Soundness of Eq (19)).
-/

namespace RealCliffordCH

namespace QMat

/-- Fast multiplication on the left by a diagonal matrix. -/
lemma diag_mul_apply {n : ℕ} (d : Fin (2 ^ n) → QSqrt2) (A : QMat n) (i j : Fin (2 ^ n)) :
    (Matrix.of (fun r c : Fin (2 ^ n) => if r = c then d r else 0) * A) i j = d i * A i j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Fast multiplication on the right by a diagonal matrix. -/
lemma mul_diag_apply {n : ℕ} (A : QMat n) (d : Fin (2 ^ n) → QSqrt2) (i j : Fin (2 ^ n)) :
    (A * Matrix.of (fun r c : Fin (2 ^ n) => if r = c then d r else 0)) i j = A i j * d j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- Fast multiplication on the right by a permutation matrix `P_{r,c} = δ_{r, f c}`. -/
lemma mul_perm_apply {n : ℕ} (A : QMat n) (f : Fin (2 ^ n) → Fin (2 ^ n)) (i j : Fin (2 ^ n)) :
    (A * Matrix.of (fun r c : Fin (2 ^ n) => if r = f c then (1 : QSqrt2) else 0)) i j = A i (f j) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- Fast multiplication on the left by an involutive permutation matrix `P_{r,c} = δ_{r, f c}` with `f (f x) = x`. -/
lemma perm_invol_mul_apply {n : ℕ} (f : Fin (2 ^ n) → Fin (2 ^ n)) (hf : ∀ x, f (f x) = x)
    (A : QMat n) (i j : Fin (2 ^ n)) :
    (Matrix.of (fun r c : Fin (2 ^ n) => if r = f c then (1 : QSqrt2) else 0) * A) i j = A (f i) j := by
  rw [Matrix.mul_apply]
  have hiff : ∀ m : Fin (2 ^ n), (i = f m) ↔ (m = f i) := by
    intro m; constructor
    · intro h; rw [h, hf]
    · intro h; rw [h, hf]
  simp only [Matrix.of_apply]
  simp_rw [hiff, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

end QMat

namespace Circ

/-! ### Figure 3: Standard 1- and 2-qubit shortcuts -/

/-- Pauli `X := H ∘ Z ∘ H` (symbol `⊕`). -/
def X : Circ := chain 1 [.H, .Z, .H]

/-- Controlled-NOT with top control, bottom target. -/
def CNOT : Circ := chain 2 [.par .id1 .H, .CZ, .par .id1 .H]

/-- Controlled-Hadamard with bottom control, top target. -/
def CH_up : Circ := chain 2 [.swap, .CH, .swap]

/-- Controlled-NOT with bottom control, top target. -/
def CNOT_up : Circ := chain 2 [.swap, CNOT, .swap]

/-- Negatively-controlled `Z` (`—∘— := X ∘ Z ∘ X`, semantically `-Z`). -/
def Z_white : Circ := chain 1 [X, .Z, X]

/-- `CZ` with top white control, bottom black control. -/
def CZ_top_white : Circ := chain 2 [.par X .id1, .CZ, .par X .id1]

/-- `CZ` with top black control, bottom white control. -/
def CZ_bot_white : Circ := chain 2 [.par .id1 X, .CZ, .par .id1 X]

/-- `CZ` with two white controls. -/
def CZ_both_white : Circ := chain 2 [.par X X, .CZ, .par X X]

/-- `CH` with top white control, bottom `H` target. -/
def CH_top_white : Circ := chain 2 [.par X .id1, .CH, .par X .id1]

/-- `CH_up` with bottom white control, top `H` target. -/
def CH_up_bot_white : Circ := chain 2 [.par .id1 X, CH_up, .par .id1 X]

/-- `CNOT` with top white control, bottom `⊕` target. -/
def CNOT_top_white : Circ := chain 2 [.par X .id1, CNOT, .par X .id1]

/-- `CNOT_up` with bottom white control, top `⊕` target. -/
def CNOT_up_bot_white : Circ := chain 2 [.par .id1 X, CNOT_up, .par .id1 X]

/-- The 2-qubit `P ⊗ P` shortcut (Section 2.2, page 3):
`swap ∘ (H ⊗ Z) ∘ CH ∘ (H ⊗ Z) ∘ CH ∘ (H ⊗ Z) ∘ CH`. -/
def PP : Circ := chain 2 [.CH, .par .H .Z, .CH, .par .H .Z, .CH, .par .H .Z, .swap]

/-! ### 3-qubit routing shortcuts -/

/-- Swap wires 0 and 2 on 3 qubits, leaving wire 1 fixed. -/
def swap02 : Circ := chain 3 [.par .swap .id1, .par .id1 .swap, .par .swap .id1]

/-- `CZ` acting on wires 0 and 2 of a 3-qubit register. -/
def CZ_02 : Circ := chain 3 [.par .id1 .swap, .par .CZ .id1, .par .id1 .swap]

/-- `CH` acting with control wire 0 and target wire 2 of a 3-qubit register. -/
def CH_02 : Circ := chain 3 [.par .id1 .swap, .par .CH .id1, .par .id1 .swap]

/-- `CZ_top_white` acting with white control wire 0 and black dot wire 2 of a 3-qubit register. -/
def CZ_W02 : Circ := chain 3 [.par .id1 .swap, .par CZ_top_white .id1, .par .id1 .swap]

/-! ### Definition 2.4: Multi-Controlled `Z`, `H`, `ZX`, and `XZ` Gates -/

/-- 1-qubit `ZX := Z ∘ X` (diagram left-to-right: `⊕` then `•`). -/
def ZX : Circ := chain 1 [X, .Z]

/-- 1-qubit `XZ := X ∘ Z` (diagram left-to-right: `•` then `⊕`). -/
def XZ : Circ := chain 1 [.Z, X]

/-- 3-qubit doubly-controlled `ZX` (`mcZX 2`, used in the recursive step of `mcZ_anc`). -/
def mcZX2 : Circ := chain 3 [.par .id1 .CH, CZ_02, .par .id1 .CH, CZ_02]

/-- 3-qubit doubly-controlled `XZ` (`mcXZ 2`, used in the recursive step of `mcZ_anc`). -/
def mcXZ2 : Circ := chain 3 [CZ_02, .par .id1 .CH, CZ_02, .par .id1 .CH]

/-- Multi-controlled `Z` with ancilla dashed box `□` (`mcZ_anc k` has `k` controls on wires
`0 .. k-1` and the dashed box `□` on wire `k`, acting on `k + 1` qubits, Definition 2.4).
Semantically `⟦mcZ_anc k⟧ = C^k(-I) = C^{k-1}(Z) ⊗ I`. -/
def mcZ_anc : ℕ → Circ
  | 0 => chain 1 [.Z, Z_white]
  | 1 => .par .Z .id1
  | 2 => .par .CZ .id1
  | k + 3 =>
    let g1 := .par (idN (k + 1)) mcZX2
    let g2 := chain (k + 4) [.par (idN (k + 1)) swap02, .par (mcZ_anc (k + 2)) .id1, .par (idN (k + 1)) swap02]
    let g3 := .par (idN (k + 1)) mcXZ2
    chain (k + 4) [g1, g2, g3, g2]

/-- Multi-controlled `ZX` gate (`mcZX k` has `k` controls on wires `0..k-1` and `ZX` target
on wire `k`, acting on `k + 1` qubits, Definition 2.4). -/
def mcZX : ℕ → Circ
  | 0 => ZX
  | j + 1 =>
    let g_ch := .par (idN j) .CH
    let g_z := chain (j + 2) [.par (idN j) .swap, mcZ_anc (j + 1), .par (idN j) .swap]
    chain (j + 2) [g_ch, g_z, g_ch, g_z]

/-- Multi-controlled `XZ` gate (`mcXZ k` has `k` controls on wires `0..k-1` and `XZ` target
on wire `k`, acting on `k + 1` qubits, Definition 2.4). -/
def mcXZ : ℕ → Circ
  | 0 => XZ
  | j + 1 =>
    let g_ch := .par (idN j) .CH
    let g_z := chain (j + 2) [.par (idN j) .swap, mcZ_anc (j + 1), .par (idN j) .swap]
    chain (j + 2) [g_z, g_ch, g_z, g_ch]

/-- Multi-controlled `H` gate with ancilla dashed box `□` (`mcH_anc k` has `k` controls on
wires `0..k-1`, `H` target on wire `k`, and dashed box `□` on wire `k+1`, acting on
`k + 2` qubits, Definition 2.4). -/
def mcH_anc : ℕ → Circ
  | 0 => .par .H .id1
  | 1 => .par .CH .id1
  | k + 2 =>
    chain (k + 4) [.par (idN (k + 2)) PP, mcZ_anc (k + 3), .par (idN (k + 2)) PP]

/-- Signed `(-1)^a ZX` notation from Definition 2.4 (`a = false ↦ ZX`, `a = true ↦ XZ`). -/
def mcSignedZX (k : ℕ) (a : Bool) : Circ := if a then mcXZ k else mcZX k

/-- Signed `(-1)^a XZ` notation from Definition 2.4 (`a = false ↦ XZ`, `a = true ↦ ZX`). -/
def mcSignedXZ (k : ℕ) (a : Bool) : Circ := if a then mcZX k else mcXZ k

/-- Layer of `X` gates for parameterized controls `Λ^x` (`false ↦ X` for white `|0⟩` control,
`true ↦ id1` for black `|1⟩` control). -/
def ctrlLayer : List Bool → Circ
  | [] => .empty
  | b :: bs => .par (if b then .id1 else X) (ctrlLayer bs)

/-- Conjugate an `n`-qubit circuit by `X` gates on all control positions where `x_i = false`
(implementing the `Λ^x` parameterized-control notation of Section 2.2). -/
def conjCtrl (n : ℕ) (ctrlBits : List Bool) (body : Circ) : Circ :=
  let layer := .par (ctrlLayer ctrlBits) (idN (n - ctrlBits.length))
  chain n [layer, body, layer]

/-! ### Typing lemmas for all shortcuts -/

lemma hasType_X : HasType X 1 := by
  unfold X chain; exact .seq .H (.seq .Z .H)

lemma hasType_CNOT : HasType CNOT 2 := by
  unfold CNOT chain; exact .seq (.par .id1 .H) (.seq .CZ (.par .id1 .H))

lemma hasType_CH_up : HasType CH_up 2 := by
  unfold CH_up chain; exact .seq .swap (.seq .CH .swap)

lemma hasType_CNOT_up : HasType CNOT_up 2 := by
  unfold CNOT_up chain; exact .seq .swap (.seq hasType_CNOT .swap)

lemma hasType_Z_white : HasType Z_white 1 := by
  unfold Z_white chain; exact .seq hasType_X (.seq .Z hasType_X)

lemma hasType_CZ_top_white : HasType CZ_top_white 2 := by
  unfold CZ_top_white chain; exact .seq (.par hasType_X .id1) (.seq .CZ (.par hasType_X .id1))

lemma hasType_CZ_bot_white : HasType CZ_bot_white 2 := by
  unfold CZ_bot_white chain; exact .seq (.par .id1 hasType_X) (.seq .CZ (.par .id1 hasType_X))

lemma hasType_CZ_both_white : HasType CZ_both_white 2 := by
  unfold CZ_both_white chain; exact .seq (.par hasType_X hasType_X) (.seq .CZ (.par hasType_X hasType_X))

lemma hasType_CH_top_white : HasType CH_top_white 2 := by
  unfold CH_top_white chain; exact .seq (.par hasType_X .id1) (.seq .CH (.par hasType_X .id1))

lemma hasType_CH_up_bot_white : HasType CH_up_bot_white 2 := by
  unfold CH_up_bot_white chain; exact .seq (.par .id1 hasType_X) (.seq hasType_CH_up (.par .id1 hasType_X))

lemma hasType_CNOT_top_white : HasType CNOT_top_white 2 := by
  unfold CNOT_top_white chain; exact .seq (.par hasType_X .id1) (.seq hasType_CNOT (.par hasType_X .id1))

lemma hasType_CNOT_up_bot_white : HasType CNOT_up_bot_white 2 := by
  unfold CNOT_up_bot_white chain; exact .seq (.par .id1 hasType_X) (.seq hasType_CNOT_up (.par .id1 hasType_X))

lemma hasType_PP : HasType PP 2 := by
  unfold PP chain
  exact .seq .swap (.seq (.par .H .Z) (.seq .CH (.seq (.par .H .Z) (.seq .CH (.seq (.par .H .Z) .CH)))))

lemma hasType_swap02 : HasType swap02 3 := by
  unfold swap02 chain
  exact .seq (.par .swap .id1) (.seq (.par .id1 .swap) (.par .swap .id1))

lemma hasType_CZ_02 : HasType CZ_02 3 := by
  unfold CZ_02 chain
  exact .seq (.par .id1 .swap) (.seq (.par .CZ .id1) (.par .id1 .swap))

lemma hasType_CH_02 : HasType CH_02 3 := by
  unfold CH_02 chain
  exact .seq (.par .id1 .swap) (.seq (.par .CH .id1) (.par .id1 .swap))

lemma hasType_CZ_W02 : HasType CZ_W02 3 := by
  unfold CZ_W02 chain
  exact .seq (.par .id1 .swap) (.seq (.par hasType_CZ_top_white .id1) (.par .id1 .swap))

lemma hasType_ZX : HasType ZX 1 := by
  unfold ZX chain; exact .seq .Z hasType_X

lemma hasType_XZ : HasType XZ 1 := by
  unfold XZ chain; exact .seq hasType_X .Z

lemma hasType_mcZX2 : HasType mcZX2 3 := by
  unfold mcZX2 chain
  exact .seq hasType_CZ_02 (.seq (.par .id1 .CH) (.seq hasType_CZ_02 (.par .id1 .CH)))

lemma hasType_mcXZ2 : HasType mcXZ2 3 := by
  unfold mcXZ2 chain
  exact .seq (.par .id1 .CH) (.seq hasType_CZ_02 (.seq (.par .id1 .CH) hasType_CZ_02))

lemma hasType_mcZ_anc (k : ℕ) : HasType (mcZ_anc k) (k + 1) := by
  match k with
  | 0 => unfold mcZ_anc chain; exact .seq hasType_Z_white .Z
  | 1 => exact .par .Z .id1
  | 2 => exact .par .CZ .id1
  | k + 3 =>
    have ih : HasType (mcZ_anc (k + 2)) (k + 3) := hasType_mcZ_anc (k + 2)
    unfold mcZ_anc
    have hsw : HasType (.par (idN (k + 1)) swap02) (k + 4) := by
      simpa [Nat.add_assoc] using HasType.par (hasType_idN (k + 1)) hasType_swap02
    have hm : HasType (.par (mcZ_anc (k + 2)) .id1) (k + 4) := by
      simpa [Nat.add_assoc] using HasType.par ih .id1
    have hg1 : HasType (.par (idN (k + 1)) mcZX2) (k + 4) := by
      simpa [Nat.add_assoc] using HasType.par (hasType_idN (k + 1)) hasType_mcZX2
    have hg3 : HasType (.par (idN (k + 1)) mcXZ2) (k + 4) := by
      simpa [Nat.add_assoc] using HasType.par (hasType_idN (k + 1)) hasType_mcXZ2
    have hg2 : HasType (chain (k + 4) [.par (idN (k + 1)) swap02, .par (mcZ_anc (k + 2)) .id1,
        .par (idN (k + 1)) swap02]) (k + 4) := by
      unfold chain; exact .seq hsw (.seq hm hsw)
    unfold chain
    exact .seq hg2 (.seq hg3 (.seq hg2 hg1))

lemma hasType_mcZX (k : ℕ) : HasType (mcZX k) (k + 1) := by
  match k with
  | 0 => exact hasType_ZX
  | j + 1 =>
    unfold mcZX
    have hch : HasType (.par (idN j) .CH) (j + 2) := .par (hasType_idN j) .CH
    have hsw : HasType (.par (idN j) .swap) (j + 2) := .par (hasType_idN j) .swap
    have hz : HasType (mcZ_anc (j + 1)) (j + 2) := hasType_mcZ_anc (j + 1)
    have hgz : HasType (chain (j + 2) [.par (idN j) .swap, mcZ_anc (j + 1), .par (idN j) .swap]) (j + 2) := by
      unfold chain; exact .seq hsw (.seq hz hsw)
    unfold chain
    exact .seq hgz (.seq hch (.seq hgz hch))

lemma hasType_mcXZ (k : ℕ) : HasType (mcXZ k) (k + 1) := by
  match k with
  | 0 => exact hasType_XZ
  | j + 1 =>
    unfold mcXZ
    have hch : HasType (.par (idN j) .CH) (j + 2) := .par (hasType_idN j) .CH
    have hsw : HasType (.par (idN j) .swap) (j + 2) := .par (hasType_idN j) .swap
    have hz : HasType (mcZ_anc (j + 1)) (j + 2) := hasType_mcZ_anc (j + 1)
    have hgz : HasType (chain (j + 2) [.par (idN j) .swap, mcZ_anc (j + 1), .par (idN j) .swap]) (j + 2) := by
      unfold chain; exact .seq hsw (.seq hz hsw)
    unfold chain
    exact .seq hch (.seq hgz (.seq hch hgz))

lemma hasType_mcH_anc (k : ℕ) : HasType (mcH_anc k) (k + 2) := by
  match k with
  | 0 => unfold mcH_anc; simpa using HasType.par .H .id1
  | 1 => unfold mcH_anc; simpa using HasType.par .CH .id1
  | k + 2 =>
    unfold mcH_anc
    have hpp : HasType (.par (idN (k + 2)) PP) (k + 4) := by
      simpa [Nat.add_assoc] using HasType.par (hasType_idN (k + 2)) hasType_PP
    have hz : HasType (mcZ_anc (k + 3)) (k + 4) := hasType_mcZ_anc (k + 3)
    unfold chain
    exact .seq hpp (.seq hz hpp)

lemma hasType_ctrlLayer (bs : List Bool) : HasType (ctrlLayer bs) bs.length := by
  induction bs with
  | nil => exact .empty
  | cons b bs ih =>
    unfold ctrlLayer
    have hb : HasType (if b then .id1 else X) 1 := by
      cases b
      · simpa using hasType_X
      · simpa using HasType.id1
    simpa [Nat.add_comm] using HasType.par hb ih

lemma hasType_conjCtrl {n : ℕ} {bs : List Bool} {body : Circ}
    (hlen : bs.length ≤ n) (hbody : HasType body n) :
    HasType (conjCtrl n bs body) n := by
  unfold conjCtrl chain
  have hl : HasType (.par (ctrlLayer bs) (idN (n - bs.length))) n := by
    have h := HasType.par (hasType_ctrlLayer bs) (hasType_idN (n - bs.length))
    have hnat : bs.length + (n - bs.length) = n := by omega
    simpa [hnat] using h
  exact .seq hl (.seq hbody hl)

/-! ### Fast Exact Matrix Semantics of Shortcuts and Multi-Controlled `Z` (Inductive Proof) -/

/-- Exact matrix of `X`. -/
def matX : QMat 1 := Matrix.of fun i j => if i ≠ j then 1 else 0

lemma evalMat_X : evalMat X 1 = matX := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [X, chain, evalMat, Matrix.mul_apply, Fin.sum_univ_two,
      QMat.matH, QMat.matZ, QSqrt2.invSqrt2, matX]
  all_goals (ext <;> norm_num)

/-- Exact matrix of `Z_white = -Z`. -/
def matZWhite : QMat 1 := Matrix.of fun i j =>
  if i = j then (if i.val = 0 then -1 else 1) else 0

lemma evalMat_Z_white : evalMat Z_white 1 = matZWhite := by
  simp only [Z_white, chain, List.foldl, evalMat_seq, evalMat_X]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Matrix.mul_apply, Fin.sum_univ_two, matX, QMat.matZ, matZWhite]

/-- Bit-permutation functions on `Fin (2 ^ 3)` for 3-qubit swaps (O(1) matrix multiplication!). -/
def swap01Fin (x : Fin (2 ^ 3)) : Fin (2 ^ 3) :=
  ⟨((x.val / 2) % 2) * 4 + (x.val / 4) * 2 + (x.val % 2), by omega⟩

def swap12Fin (x : Fin (2 ^ 3)) : Fin (2 ^ 3) :=
  ⟨(x.val / 4) * 4 + (x.val % 2) * 2 + ((x.val / 2) % 2), by omega⟩

def swap02Idx (x : ℕ) : ℕ := (x % 2) * 4 + ((x / 2) % 2) * 2 + (x / 4)

def swap02Fin (x : Fin (2 ^ 3)) : Fin (2 ^ 3) := ⟨swap02Idx x.val, by dsimp [swap02Idx]; omega⟩

lemma swap01Fin_invol (x : Fin (2 ^ 3)) : swap01Fin (swap01Fin x) = x := by fin_cases x <;> decide
lemma swap12Fin_invol (x : Fin (2 ^ 3)) : swap12Fin (swap12Fin x) = x := by fin_cases x <;> decide
lemma swap02Fin_invol (x : Fin (2 ^ 3)) : swap02Fin (swap02Fin x) = x := by fin_cases x <;> decide

lemma evalMat_swap_id1 :
    evalMat (.par .swap .id1) 3 =
    Matrix.of (fun r c : Fin (2 ^ 3) => if r = swap01Fin c then (1 : QSqrt2) else 0) := by
  have h := evalMat_par .swap .id1
  rw [h]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, QMat.kron, QMat.matSwap, QMat.matId1, Matrix.one_apply, swap01Fin]

lemma evalMat_id1_swap :
    evalMat (.par .id1 .swap) 3 =
    Matrix.of (fun r c : Fin (2 ^ 3) => if r = swap12Fin c then (1 : QSqrt2) else 0) := by
  have h := evalMat_par_eq .id1 .swap (show 1 + 2 = 3 by rfl)
  rw [h]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, QMat.ofArity, QMat.kron, QMat.matSwap, QMat.matId1, Matrix.one_apply, swap12Fin]

def matSwap02 : QMat 3 := Matrix.of fun i j =>
  if i.val = swap02Idx j.val then 1 else 0

lemma evalMat_swap02 : evalMat swap02 3 = matSwap02 := by
  simp only [swap02, chain, List.foldl, evalMat_seq, evalMat_swap_id1, evalMat_id1_swap]
  apply Matrix.ext; intro i j
  rw [QMat.perm_invol_mul_apply (n := 3) swap01Fin swap01Fin_invol,
      QMat.mul_perm_apply (n := 3) _ swap01Fin]
  fin_cases i <;> fin_cases j <;> decide

/-- Exact diagonal matrix of `CZ_02` on 3 qubits (flips sign of `|1, b, 1⟩`, i.e., `i ∈ {5, 7}`). -/
def cz02Diag (i : Fin (2 ^ 3)) : QSqrt2 := if i.val = 5 ∨ i.val = 7 then -1 else 1

def matCZ02 : QMat 3 := Matrix.of fun i j => if i = j then cz02Diag i else 0

lemma evalMat_CZ_02 : evalMat CZ_02 3 = matCZ02 := by
  simp only [CZ_02, chain, List.foldl, evalMat_seq, evalMat_id1_swap]
  have hcz : evalMat (.par .CZ .id1) 3 = QMat.kron QMat.matCZ (1 : QMat 1) := by
    simpa [evalMat, QMat.matId1] using evalMat_par .CZ .id1
  rw [hcz]
  apply Matrix.ext; intro i j
  rw [QMat.perm_invol_mul_apply (n := 3) swap12Fin swap12Fin_invol,
      QMat.mul_perm_apply (n := 3) _ swap12Fin]
  fin_cases i <;> fin_cases j <;>
    simp [QMat.kron, QMat.matCZ, Matrix.one_apply, swap12Fin, matCZ02, cz02Diag]

/-- Exact matrix of `id1 ⊗ CH` on 3 qubits. -/
def matId1CH : QMat 3 := Matrix.of fun i j =>
  if i.val / 4 = j.val / 4 then QMat.matCH ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩
                                          ⟨j.val % 4, Nat.mod_lt _ (by norm_num)⟩ else 0

lemma evalMat_id1_CH : evalMat (.par .id1 .CH) 3 = matId1CH := by
  rw [evalMat_par_eq .id1 .CH rfl]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, QMat.ofArity, QMat.kron, QMat.matId1, Matrix.one_apply, QMat.matCH, matId1CH]

/-- Exact matrix of `mcZX2` on 3 qubits: acts as `ZX` on bit 2 iff top 2 bits are `11` (`i ∈ {6, 7}`). -/
def matMcZX2 : QMat 3 := Matrix.of fun i j =>
  if i.val = 6 ∧ j.val = 7 then 1
  else if i.val = 7 ∧ j.val = 6 then -1
  else if i.val < 6 ∧ i = j then 1
  else 0

/-- Exact matrix of `mcXZ2` on 3 qubits: inverse of `mcZX2` (`6 ↦ |7⟩`, `7 ↦ -|6⟩`). -/
def matMcXZ2 : QMat 3 := Matrix.of fun i j =>
  if i.val = 7 ∧ j.val = 6 then 1
  else if i.val = 6 ∧ j.val = 7 then -1
  else if i.val < 6 ∧ i = j then 1
  else 0

lemma evalMat_mcZX2 : evalMat mcZX2 3 = matMcZX2 := by
  simp only [mcZX2, chain, List.foldl, evalMat_seq, evalMat_id1_CH, evalMat_CZ_02]
  -- Simplify (matCZ02 * matId1CH) * (matCZ02 * matId1CH) using O(1) diag_mul_apply!
  have hassoc : matCZ02 * (matId1CH * (matCZ02 * matId1CH)) =
      (matCZ02 * matId1CH) * (matCZ02 * matId1CH) := by simp [Matrix.mul_assoc]
  rw [hassoc]
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply]
  simp_rw [matCZ02, QMat.diag_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_eight, cz02Diag, matId1CH, QMat.matCH, matMcZX2, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

lemma evalMat_mcXZ2 : evalMat mcXZ2 3 = matMcXZ2 := by
  simp only [mcXZ2, chain, List.foldl, evalMat_seq, evalMat_id1_CH, evalMat_CZ_02]
  have hassoc : matId1CH * (matCZ02 * (matId1CH * matCZ02)) =
      (matId1CH * matCZ02) * (matId1CH * matCZ02) := by simp [Matrix.mul_assoc]
  rw [hassoc]
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply]
  simp_rw [matCZ02, QMat.mul_diag_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_eight, cz02Diag, matId1CH, QMat.matCH, matMcXZ2, QSqrt2.invSqrt2]
  all_goals (ext <;> norm_num)

/-- Exact diagonal matrix of `mcZ_anc k` on `k + 1` qubits:
multiplies `|x⟩` by `-1` iff the top `k` bits are all `1` (i.e., `x / 2 = 2^k - 1`). -/
def matMcZAnc (k : ℕ) : QMat (k + 1) := Matrix.of fun i j =>
  if i = j then (if i.val / 2 = 2 ^ k - 1 then -1 else 1) else 0

/-- Helper: inductive step for `mcZ_anc (k + 3)`. -/
lemma evalMat_mcZ_anc_step (k : ℕ) (ih : evalMat (mcZ_anc (k + 2)) (k + 3) = matMcZAnc (k + 2)) :
    evalMat (mcZ_anc (k + 3)) (k + 4) = matMcZAnc (k + 3) := by
  unfold mcZ_anc chain
  simp only [List.foldl, evalMat_seq]
  have hg1 : evalMat (.par (idN (k + 1)) mcZX2) (k + 4) = QMat.kron (1 : QMat (k + 1)) matMcZX2 := by
    rw [evalMat_par (hasType_idN (k + 1)) hasType_mcZX2, evalMat_idN, evalMat_mcZX2]
  have hg3 : evalMat (.par (idN (k + 1)) mcXZ2) (k + 4) = QMat.kron (1 : QMat (k + 1)) matMcXZ2 := by
    rw [evalMat_par (hasType_idN (k + 1)) hasType_mcXZ2, evalMat_idN, evalMat_mcXZ2]
  have hsw : evalMat (.par (idN (k + 1)) swap02) (k + 4) = QMat.kron (1 : QMat (k + 1)) matSwap02 := by
    rw [evalMat_par (hasType_idN (k + 1)) hasType_swap02, evalMat_idN, evalMat_swap02]
  have hmid : evalMat (.par (mcZ_anc (k + 2)) .id1) (k + 4) = QMat.kron (matMcZAnc (k + 2)) (1 : QMat 1) := by
    rw [evalMat_par (hasType_mcZ_anc (k + 2)) .id1, ih]
    simp [evalMat, QMat.matId1]
  rw [hg1, hg3, hsw, hmid]
  set D : QMat (k + 4) :=
    QMat.kron (1 : QMat (k + 1)) matSwap02 *
      (QMat.kron (matMcZAnc (k + 2)) (1 : QMat 1) *
       QMat.kron (1 : QMat (k + 1)) matSwap02)
  let diagD : QMat (k + 4) := Matrix.of fun i j =>
    if i = j then (if i.val / 8 = 2 ^ (k + 1) - 1 ∧ i.val % 2 = 1 then -1 else 1) else 0
  have hpow4 : 2 ^ (k + 4) = 2 ^ (k + 1) * 8 := by
    rw [show k + 4 = (k + 1) + 3 by omega, Nat.pow_add]
  have hD_eq : D = diagD := by
    have hM_diag : ∀ a b : Fin (2 ^ (k + 4)),
        QMat.kron (matMcZAnc (k + 2)) (1 : QMat 1) a b =
        if a = b then (if a.val / 8 = 2 ^ (k + 1) - 1 ∧ (a.val % 8) / 4 = 1 then -1 else 1) else 0 := by
      intro a b
      simp only [QMat.kron, Matrix.of_apply, matMcZAnc, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, mul_one]
        have ha_div : a.val / 2 ^ 1 / 2 = a.val / 4 := by
          simp only [pow_one, Nat.div_div_eq_div_mul]
        rw [ha_div]
        have hiff : a.val / 4 = 2 ^ (k + 2) - 1 ↔ a.val / 8 = 2 ^ (k + 1) - 1 ∧ a.val % 8 / 4 = 1 := by
          have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
          omega
        by_cases hc : a.val / 4 = 2 ^ (k + 2) - 1
        · simp [hc, hiff.mp hc]
        · have hc' : ¬ (a.val / 8 = 2 ^ (k + 1) - 1 ∧ a.val % 8 / 4 = 1) := fun h => hc (hiff.mpr h)
          simp [hc, hc']
      · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        simp only [hab, ↓reduceIte, Fin.ext_iff, pow_one]
        have hnot : ¬ (a.val / 2 = b.val / 2 ∧ a.val % 2 = b.val % 2) := by omega
        by_cases h1 : a.val / 2 = b.val / 2
        · have h2 : a.val % 2 ≠ b.val % 2 := fun h2 => hnot ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
    let swPerm (x : ℕ) : ℕ := (x / 8) * 8 + swap02Idx (x % 8)
    have hsw_lt : ∀ x : Fin (2 ^ (k + 4)), swPerm x.val < 2 ^ (k + 4) := by
      intro x
      dsimp only [swPerm, swap02Idx]
      have hx := x.isLt
      omega
    have hsw_invol : ∀ x : ℕ, swPerm (swPerm x) = x := by
      intro x
      have h8 : ∀ r : ℕ, r < 8 → swap02Idx r < 8 ∧ swap02Idx (swap02Idx r) = r := by
        intro r hr; interval_cases r <;> decide
      have ⟨hlt, hinv⟩ := h8 (x % 8) (Nat.mod_lt x (by norm_num))
      dsimp only [swPerm]
      have hdiv : (x / 8 * 8 + swap02Idx (x % 8)) / 8 = x / 8 := by omega
      have hmod : (x / 8 * 8 + swap02Idx (x % 8)) % 8 = swap02Idx (x % 8) := by omega
      rw [hdiv, hmod, hinv]
      omega
    have hsw_entry : ∀ a b : Fin (2 ^ (k + 4)),
        QMat.kron (1 : QMat (k + 1)) matSwap02 a b = if a.val = swPerm b.val then 1 else 0 := by
      intro a b
      simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply, matSwap02, Fin.ext_iff]
      have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
      simp only [h8]
      have hiff : (a.val / 8 = b.val / 8 ∧ a.val % 8 = swap02Idx (b.val % 8)) ↔ a.val = swPerm b.val := by
        dsimp only [swPerm, swap02Idx]; omega
      by_cases h : a.val = swPerm b.val
      · have ⟨h1, h2⟩ := hiff.mpr h
        rw [h1, h2, h]; simp
      · have hnot : ¬ (a.val / 8 = b.val / 8 ∧ a.val % 8 = swap02Idx (b.val % 8)) :=
          fun hc => h (hiff.mp hc)
        by_cases h1 : a.val / 8 = b.val / 8
        · have h2 : a.val % 8 ≠ swap02Idx (b.val % 8) := fun h2 => hnot ⟨h1, h2⟩
          simp [h, h2]
        · simp [h, h1]
    apply Matrix.ext; intro i j
    dsimp only [D, diagD]
    rw [Matrix.mul_apply]
    let m0 : Fin (2 ^ (k + 4)) := ⟨swPerm i.val, hsw_lt i⟩
    have hL : ∀ m : Fin (2 ^ (k + 4)),
        QMat.kron (1 : QMat (k + 1)) matSwap02 i m = if m = m0 then 1 else 0 := by
      intro m
      rw [hsw_entry]
      have hiff : i.val = swPerm m.val ↔ m = m0 := by
        constructor
        · intro h; ext; dsimp [m0]; rw [h, hsw_invol]
        · rintro rfl; dsimp [m0]; exact (hsw_invol i.val).symm
      by_cases hm : m = m0
      · simp [hm, hiff.mpr hm]
      · have hne : i.val ≠ swPerm m.val := fun h => hm (hiff.mp h)
        simp [hm, hne]
    simp_rw [hL, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply]
    simp_rw [hM_diag, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsw_entry]
    have hm0_eq_sw : m0.val = swPerm j.val ↔ i = j := by
      dsimp only [m0]
      constructor
      · intro h
        ext
        have := congrArg swPerm h
        simpa [hsw_invol] using this
      · rintro rfl; rfl
    have hm0_bits : (swPerm i.val / 8 = 2 ^ (k + 1) - 1 ∧ swPerm i.val % 8 / 4 = 1) ↔
                    (i.val / 8 = 2 ^ (k + 1) - 1 ∧ i.val % 2 = 1) := by
      have hlt : swap02Idx (i.val % 8) < 8 := by dsimp [swap02Idx]; omega
      have hdiv : swPerm i.val / 8 = i.val / 8 := by dsimp [swPerm]; omega
      have hmod : swPerm i.val % 8 = swap02Idx (i.val % 8) := by dsimp [swPerm]; omega
      rw [hdiv, hmod]
      dsimp only [swap02Idx]
      omega
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [hm0_eq_sw.mpr rfl, ↓reduceIte, mul_one]
      change (if swPerm i.val / 8 = 2 ^ (k + 1) - 1 ∧ swPerm i.val % 8 / 4 = 1 then (-1 : QSqrt2) else 1) =
             (if i.val / 8 = 2 ^ (k + 1) - 1 ∧ i.val % 2 = 1 then -1 else 1)
      by_cases hc : i.val / 8 = 2 ^ (k + 1) - 1 ∧ i.val % 2 = 1
      · simp only [hc, hm0_bits.mpr hc]
      · have hc' : ¬ (swPerm i.val / 8 = 2 ^ (k + 1) - 1 ∧ swPerm i.val % 8 / 4 = 1) :=
          fun h => hc (hm0_bits.mp h)
        simp only [hc, hc', ↓reduceIte]
    · have hne : m0.val ≠ swPerm j.val := fun h => hij (hm0_eq_sw.mp h)
      simp [hij, hne]
  change D * (QMat.kron (1 : QMat (k + 1)) matMcXZ2 * (D * QMat.kron (1 : QMat (k + 1)) matMcZX2)) =
    matMcZAnc (k + 3)
  rw [hD_eq]
  let phase (x : ℕ) : QSqrt2 := if x / 8 = 2 ^ (k + 1) - 1 ∧ x % 2 = 1 then -1 else 1
  have hdiagD : ∀ a b : Fin (2 ^ (k + 4)), diagD a b = if a = b then phase a.val else 0 :=
    fun _ _ => rfl
  let flip67 (x : ℕ) : ℕ :=
    if x % 8 = 6 then x + 1 else if x % 8 = 7 then x - 1 else x
  have hflip_lt : ∀ x : Fin (2 ^ (k + 4)), flip67 x.val < 2 ^ (k + 4) := by
    intro x
    have hx := x.isLt
    dsimp only [flip67]
    split_ifs <;> omega
  have hflip_invol : ∀ x : ℕ, flip67 (flip67 x) = x := by
    intro x; dsimp only [flip67]; split_ifs <;> omega
  let sgnZX (x : ℕ) : QSqrt2 := if x % 8 = 6 then -1 else 1
  let sgnXZ (x : ℕ) : QSqrt2 := if x % 8 = 7 then -1 else 1
  have hZX_entry : ∀ a b : Fin (2 ^ (k + 4)),
      QMat.kron (1 : QMat (k + 1)) matMcZX2 a b = if a.val = flip67 b.val then sgnZX b.val else 0 := by
    intro a b
    simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply, matMcZX2, Fin.ext_iff]
    have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
    simp only [h8]
    dsimp only [flip67, sgnZX]
    have hdiv_mod : ∀ u v : ℕ, (u / 8 = v / 8 ∧ u % 8 = v % 8) ↔ u = v := fun u v => by omega
    by_cases h6 : b.val % 8 = 6
    · have h67 : a.val = b.val + 1 ↔ a.val / 8 = b.val / 8 ∧ a.val % 8 = 7 := by omega
      simp only [h6, ↓reduceIte]
      by_cases hab : a.val = b.val + 1
      · have ⟨h1, h2⟩ := h67.mp hab
        rw [h1, h2, hab]; simp
      · have hnot : ¬ (a.val / 8 = b.val / 8 ∧ a.val % 8 = 7) := fun h => hab (h67.mpr h)
        by_cases h1 : a.val / 8 = b.val / 8
        · have h2 : a.val % 8 ≠ 7 := fun h2 => hnot ⟨h1, h2⟩
          simp [hab, h2]; omega
        · simp [hab, h1]
    · by_cases h7 : b.val % 8 = 7
      · have h76 : a.val = b.val - 1 ↔ a.val / 8 = b.val / 8 ∧ a.val % 8 = 6 := by omega
        simp only [h7, ↓reduceIte]
        by_cases hab : a.val = b.val - 1
        · have ⟨h1, h2⟩ := h76.mp hab
          rw [h1, h2, hab]; simp
        · have hnot : ¬ (a.val / 8 = b.val / 8 ∧ a.val % 8 = 6) := fun h => hab (h76.mpr h)
          by_cases h1 : a.val / 8 = b.val / 8
          · have h2 : a.val % 8 ≠ 6 := fun h2 => hnot ⟨h1, h2⟩
            simp [hab, h2]; omega
          · simp [hab, h1]
      · have hlt6 : b.val % 8 < 6 := by omega
        simp only [h6, h7, ↓reduceIte]
        by_cases hab : a.val = b.val
        · have ⟨h1, h2⟩ := (hdiv_mod a.val b.val).mpr hab
          have halt6 : a.val % 8 < 6 := by omega
          rw [h1, h2, hab]; simp [hlt6]
        · have hnot : ¬ (a.val / 8 = b.val / 8 ∧ a.val % 8 = b.val % 8) :=
            fun h => hab ((hdiv_mod a.val b.val).mp h)
          by_cases h1 : a.val / 8 = b.val / 8
          · have h2 : a.val % 8 ≠ b.val % 8 := fun h2 => hnot ⟨h1, h2⟩
            simp [hab, h1, h2]
          · simp [hab, h1]
  have hXZ_entry : ∀ a b : Fin (2 ^ (k + 4)),
      QMat.kron (1 : QMat (k + 1)) matMcXZ2 a b = if a.val = flip67 b.val then sgnXZ b.val else 0 := by
    intro a b
    simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply, matMcXZ2, Fin.ext_iff]
    have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
    simp only [h8]
    dsimp only [flip67, sgnXZ]
    have hdiv_mod : ∀ u v : ℕ, (u / 8 = v / 8 ∧ u % 8 = v % 8) ↔ u = v := fun u v => by omega
    by_cases h6 : b.val % 8 = 6
    · have h67 : a.val = b.val + 1 ↔ a.val / 8 = b.val / 8 ∧ a.val % 8 = 7 := by omega
      simp only [h6, ↓reduceIte]
      by_cases hab : a.val = b.val + 1
      · have ⟨h1, h2⟩ := h67.mp hab
        rw [h1, h2, hab]; simp
      · have hnot : ¬ (a.val / 8 = b.val / 8 ∧ a.val % 8 = 7) := fun h => hab (h67.mpr h)
        by_cases h1 : a.val / 8 = b.val / 8
        · have h2 : a.val % 8 ≠ 7 := fun h2 => hnot ⟨h1, h2⟩
          simp [hab, h2]; omega
        · simp [hab, h1]
    · by_cases h7 : b.val % 8 = 7
      · have h76 : a.val = b.val - 1 ↔ a.val / 8 = b.val / 8 ∧ a.val % 8 = 6 := by omega
        simp only [h7, ↓reduceIte]
        by_cases hab : a.val = b.val - 1
        · have ⟨h1, h2⟩ := h76.mp hab
          rw [h1, h2, hab]; simp
        · have hnot : ¬ (a.val / 8 = b.val / 8 ∧ a.val % 8 = 6) := fun h => hab (h76.mpr h)
          by_cases h1 : a.val / 8 = b.val / 8
          · have h2 : a.val % 8 ≠ 6 := fun h2 => hnot ⟨h1, h2⟩
            simp [hab, h2]; omega
          · simp [hab, h1]
      · have hlt6 : b.val % 8 < 6 := by omega
        simp only [h6, h7, ↓reduceIte]
        by_cases hab : a.val = b.val
        · have ⟨h1, h2⟩ := (hdiv_mod a.val b.val).mpr hab
          have halt6 : a.val % 8 < 6 := by omega
          rw [h1, h2, hab]; simp [hlt6]
        · have hnot : ¬ (a.val / 8 = b.val / 8 ∧ a.val % 8 = b.val % 8) :=
            fun h => hab ((hdiv_mod a.val b.val).mp h)
          by_cases h1 : a.val / 8 = b.val / 8
          · have h2 : a.val % 8 ≠ b.val % 8 := fun h2 => hnot ⟨h1, h2⟩
            simp [hab, h1, h2]
          · simp [hab, h1]
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply]
  simp_rw [hdiagD, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply]
  let m0 : Fin (2 ^ (k + 4)) := ⟨flip67 i.val, hflip_lt i⟩
  have hXZ_m0 : ∀ m : Fin (2 ^ (k + 4)),
      QMat.kron (1 : QMat (k + 1)) matMcXZ2 i m = if m = m0 then sgnXZ m0.val else 0 := by
    intro m
    rw [hXZ_entry]
    have hiff : i.val = flip67 m.val ↔ m = m0 := by
      constructor
      · intro h; ext; dsimp [m0]; rw [h, hflip_invol]
      · rintro rfl; dsimp [m0]; exact (hflip_invol i.val).symm
    by_cases hm : m = m0
    · subst hm; simp [hiff.mpr rfl]
    · have hne : i.val ≠ flip67 m.val := fun h => hm (hiff.mp h)
      simp [hm, hne]
  simp_rw [hXZ_m0, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply]
  simp_rw [hdiagD, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [hZX_entry]
  simp only [matMcZAnc, Matrix.of_apply]
  have hm0_j : m0.val = flip67 j.val ↔ i = j := by
    dsimp only [m0]
    constructor
    · intro h; ext; have := congrArg flip67 h; simpa [hflip_invol] using this
    · rintro rfl; rfl
  by_cases hij : i = j
  · subst hij
    simp only [hm0_j.mpr rfl, ↓reduceIte]
    have hsgn_cancel : sgnXZ m0.val * sgnZX i.val = 1 := by
      dsimp only [m0, flip67, sgnXZ, sgnZX]
      by_cases h6 : i.val % 8 = 6
      · have h7 : (i.val + 1) % 8 = 7 := by omega
        simp [h6, h7]
      · by_cases h7 : i.val % 8 = 7
        · have hne7 : (i.val - 1) % 8 ≠ 7 := by omega
          simp [h7, hne7]
        · simp [h6, h7]
    have hrearr : phase i.val * (sgnXZ m0.val * (phase m0.val * sgnZX i.val)) =
        (phase i.val * phase m0.val) * (sgnXZ m0.val * sgnZX i.val) := by ring
    rw [hrearr, hsgn_cancel, mul_one]
    have hpow : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
      rw [show k + 3 = (k + 1) + 2 by omega, Nat.pow_add]; ring
    have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    dsimp only [phase, m0, flip67]
    by_cases htop : i.val / 8 = 2 ^ (k + 1) - 1
    · by_cases h6 : i.val % 8 = 6
      · have hi_div : i.val / 2 = 2 ^ (k + 3) - 1 := by omega
        have hi_mod2 : i.val % 2 ≠ 1 := by omega
        have hf_div8 : (i.val + 1) / 8 = 2 ^ (k + 1) - 1 := by omega
        have hf_mod2 : (i.val + 1) % 2 = 1 := by omega
        simp [h6, htop, hi_div, hi_mod2, hf_div8, hf_mod2]
      · by_cases h7 : i.val % 8 = 7
        · have hi_div : i.val / 2 = 2 ^ (k + 3) - 1 := by omega
          have hi_mod2 : i.val % 2 = 1 := by omega
          have hf_div8 : (i.val - 1) / 8 = 2 ^ (k + 1) - 1 := by omega
          have hf_mod2 : (i.val - 1) % 2 ≠ 1 := by omega
          simp [h7, htop, hi_div, hi_mod2, hf_div8, hf_mod2]
        · have hi_div : i.val / 2 ≠ 2 ^ (k + 3) - 1 := by omega
          simp only [h6, h7, ↓reduceIte, htop, true_and, hi_div]
          by_cases hm2 : i.val % 2 = 1 <;> simp [hm2]
    · have hi_div : i.val / 2 ≠ 2 ^ (k + 3) - 1 := by omega
      have hdiv_same : (if i.val % 8 = 6 then i.val + 1 else if i.val % 8 = 7 then i.val - 1 else i.val) / 8 =
          i.val / 8 := by split_ifs <;> omega
      rw [hdiv_same]
      simp [htop, hi_div]
  · have hne : m0.val ≠ flip67 j.val := fun h => hij (hm0_j.mp h)
    simp [hij, hne]

/-- **Inductive Exact Semantics of `mcZ_anc k` for ALL `k : ℕ`** (Definition 2.4, Footnote 4):
`⟦mcZ_anc k⟧` is the diagonal matrix flipping the sign of `|1^k, b⟩` (`b ∈ {0, 1}`). -/
theorem evalMat_mcZ_anc (k : ℕ) : evalMat (mcZ_anc k) (k + 1) = matMcZAnc k := by
  match k with
  | 0 =>
    simp only [mcZ_anc, chain, List.foldl, evalMat_seq]
    rw [evalMat_Z_white]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalMat, Matrix.mul_apply, matZWhite, QMat.matZ, matMcZAnc]
  | 1 =>
    rw [mcZ_anc, evalMat_par .Z .id1]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalMat, QMat.kron, QMat.matZ, QMat.matId1, matMcZAnc]
  | 2 =>
    rw [mcZ_anc, evalMat_par .CZ .id1]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalMat, QMat.kron, QMat.matCZ, QMat.matId1, matMcZAnc]
  | k + 3 =>
    exact evalMat_mcZ_anc_step k (evalMat_mcZ_anc (k + 2))

/-! ### Block-Diagonal 4×4 Matrix Calculus & Exact Semantics of `PP`, `mcZX`, `mcXZ`, `mcH_anc` (ALL `k : ℕ`) -/

/-- Exact matrix of `PP = P ⊗ P` (page 3). -/
def matPP : QMat 2 :=
  let a : QSqrt2 := ⟨1 / 2, 1 / 4⟩   -- (√2 + 1) / (2√2) = 1/2 + (1/4)√2
  let b : QSqrt2 := ⟨0, 1 / 4⟩       -- 1 / (2√2) = (1/4)√2
  let c : QSqrt2 := ⟨1 / 2, -1 / 4⟩  -- (√2 - 1) / (2√2) = 1/2 - (1/4)√2
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a | 0, 1 => b | 0, 2 => b | 0, 3 => c
    | 1, 0 => b | 1, 1 => -a | 1, 2 => c | 1, 3 => -b
    | 2, 0 => b | 2, 1 => c | 2, 2 => -a | 2, 3 => -b
    | 3, 0 => c | 3, 1 => -b | 3, 2 => -b | 3, 3 => a
    | _, _ => 0

lemma FunRepresents.kron {n1 n2 : ℕ} {A B : FunMat} {M1 : QMat n1} {M2 : QMat n2}
    (hA : FunRepresents A M1) (hB : FunRepresents B M2) :
    FunRepresents (kronF (2 ^ n2) A B) (QMat.kron M1 M2) := by
  intro i j
  have hi : i.val < 2 ^ n1 * 2 ^ n2 := by rw [← Nat.pow_add]; exact i.isLt
  have hj : j.val < 2 ^ n1 * 2 ^ n2 := by rw [← Nat.pow_add]; exact j.isLt
  rw [kronF, Dyadic2.toQSqrt2_mul, QMat.kron, Matrix.of_apply]
  have hi1 : i.val / 2 ^ n2 < 2 ^ n1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hj1 : j.val / 2 ^ n2 < 2 ^ n1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  have hi2 : i.val % 2 ^ n2 < 2 ^ n2 := Nat.mod_lt _ (Nat.two_pow_pos n2)
  have hj2 : j.val % 2 ^ n2 < 2 ^ n2 := Nat.mod_lt _ (Nat.two_pow_pos n2)
  rw [hA ⟨i.val / 2 ^ n2, hi1⟩ ⟨j.val / 2 ^ n2, hj1⟩,
      hB ⟨i.val % 2 ^ n2, hi2⟩ ⟨j.val % 2 ^ n2, hj2⟩]

lemma FunRepresents.ofArity {m n : ℕ} (h : m = n) {F : FunMat} {M : QMat m}
    (hF : FunRepresents F M) : FunRepresents F (QMat.ofArity m n M) := by
  subst h; simpa [QMat.ofArity] using hF

def matHF (i j : ℕ) : Dyadic2 :=
  if i == 1 && j == 1 then Dyadic2.negInvSqrt2 else Dyadic2.invSqrt2

def matZF (i j : ℕ) : Dyadic2 :=
  if i == 0 && j == 0 then Dyadic2.one else if i == 1 && j == 1 then Dyadic2.negOne else Dyadic2.zero

def matSwapF (i j : ℕ) : Dyadic2 :=
  if (i == 0 && j == 0) || (i == 1 && j == 2) || (i == 2 && j == 1) || (i == 3 && j == 3)
  then Dyadic2.one else Dyadic2.zero

def matCZF (i j : ℕ) : Dyadic2 :=
  if i == j then (if i == 3 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero

def matCHF (i j : ℕ) : Dyadic2 :=
  match i, j with
  | 0, 0 => Dyadic2.one | 1, 1 => Dyadic2.one
  | 2, 2 => Dyadic2.invSqrt2 | 2, 3 => Dyadic2.invSqrt2
  | 3, 2 => Dyadic2.invSqrt2 | 3, 3 => Dyadic2.negInvSqrt2
  | _, _ => Dyadic2.zero

def matPPF (i j : ℕ) : Dyadic2 :=
  let a : Dyadic2 := ⟨2, 1, 2⟩
  let b : Dyadic2 := ⟨0, 1, 2⟩
  let c : Dyadic2 := ⟨2, -1, 2⟩
  match i, j with
  | 0, 0 => a | 0, 1 => b | 0, 2 => b | 0, 3 => c
  | 1, 0 => b | 1, 1 => a.neg | 1, 2 => c | 1, 3 => b.neg
  | 2, 0 => b | 2, 1 => c | 2, 2 => a.neg | 2, 3 => b.neg
  | 3, 0 => c | 3, 1 => b.neg | 3, 2 => b.neg | 3, 3 => a
  | _, _ => Dyadic2.zero

lemma rep_matH : FunRepresents matHF QMat.matH := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matHF, QMat.matH]

lemma rep_matZ : FunRepresents matZF QMat.matZ := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matZF, QMat.matZ]

lemma rep_matSwap : FunRepresents matSwapF QMat.matSwap := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matSwapF, QMat.matSwap]

lemma rep_matCZ : FunRepresents matCZF QMat.matCZ := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matCZF, QMat.matCZ]

lemma rep_matCH : FunRepresents matCHF QMat.matCH := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matCHF, QMat.matCH]

lemma rep_matPP : FunRepresents matPPF matPP := by
  intro i j
  fin_cases i <;> fin_cases j <;> (ext <;> norm_num [matPPF, matPP, Dyadic2.toQSqrt2, Dyadic2.neg])

def matPPM1F (i j : ℕ) : Dyadic2 :=
  match i, j with
  | 0, 0 => ⟨0, 1, 1⟩  | 0, 2 => ⟨1, 0, 1⟩  | 0, 3 => ⟨1, 0, 1⟩
  | 1, 1 => ⟨0, -1, 1⟩ | 1, 2 => ⟨-1, 0, 1⟩ | 1, 3 => ⟨1, 0, 1⟩
  | 2, 0 => ⟨0, 1, 1⟩  | 2, 2 => ⟨-1, 0, 1⟩ | 2, 3 => ⟨-1, 0, 1⟩
  | 3, 1 => ⟨0, -1, 1⟩ | 3, 2 => ⟨1, 0, 1⟩  | 3, 3 => ⟨-1, 0, 1⟩
  | _, _ => Dyadic2.zero

def matPPM2F (i j : ℕ) : Dyadic2 :=
  match i, j with
  | 0, 0 => ⟨2, 1, 2⟩  | 0, 1 => ⟨0, -1, 2⟩ | 0, 2 => ⟨0, 1, 2⟩  | 0, 3 => ⟨-2, 1, 2⟩
  | 1, 0 => ⟨0, -1, 2⟩ | 1, 1 => ⟨2, -1, 2⟩ | 1, 2 => ⟨2, 1, 2⟩  | 1, 3 => ⟨0, -1, 2⟩
  | 2, 0 => ⟨2, -1, 2⟩ | 2, 1 => ⟨0, 1, 2⟩  | 2, 2 => ⟨0, 1, 2⟩  | 2, 3 => ⟨2, 1, 2⟩
  | 3, 0 => ⟨0, 1, 2⟩  | 3, 1 => ⟨2, 1, 2⟩  | 3, 2 => ⟨-2, 1, 2⟩ | 3, 3 => ⟨0, -1, 2⟩
  | _, _ => Dyadic2.zero

lemma evalMat_PP : evalMat PP 2 = matPP := by
  have hhz : evalMat (.par .H .Z) 2 = QMat.kron QMat.matH QMat.matZ := by
    simpa [evalMat] using evalMat_par .H .Z
  let M1 : QMat 2 := QMat.kron QMat.matH QMat.matZ * QMat.matCH
  have hM1Rep : FunRepresents matPPM1F M1 :=
    FunRepresents.of_funBeq ((FunRepresents.kron rep_matH rep_matZ).mul rep_matCH) (by decide)
  have hM2Rep : FunRepresents matPPM2F (M1 * M1) :=
    FunRepresents.of_funBeq (hM1Rep.mul hM1Rep) (by decide)
  have hM3 : (M1 * M1) * M1 = QMat.matSwap * matPP :=
    FunRepresents.eq_of_funBeq (hM2Rep.mul hM1Rep) (rep_matSwap.mul rep_matPP) (by decide)
  simp only [PP, chain, List.foldl, evalMat_seq]
  rw [hhz]
  simp only [evalMat, QMat.ofArity_self]
  calc
    QMat.matSwap * (QMat.kron QMat.matH QMat.matZ *
      (QMat.matCH * (QMat.kron QMat.matH QMat.matZ *
        (QMat.matCH * (QMat.kron QMat.matH QMat.matZ * QMat.matCH)))))
      = QMat.matSwap * ((M1 * M1) * M1) := by simp only [M1, Matrix.mul_assoc]
    _ = QMat.matSwap * (QMat.matSwap * matPP) := by rw [hM3]
    _ = (QMat.matSwap * QMat.matSwap) * matPP := by rw [Matrix.mul_assoc]
    _ = matPP := by rw [QMat.matSwap_mul_self, Matrix.one_mul]

/-- `4 × 4` block-diagonal matrix on `m + 2` qubits indexed by the top `m` bits (`x / 4`). -/
def block4 (m : ℕ) (f : Fin (2 ^ m) → QMat 2) : QMat (m + 2) :=
  Matrix.of fun i j =>
    let pi := (QMat.splitEquiv m 2).symm i
    let pj := (QMat.splitEquiv m 2).symm j
    if pi.1 = pj.1 then f pi.1 pi.2 pj.2 else 0

lemma block4_mul {m : ℕ} (f g : Fin (2 ^ m) → QMat 2) :
    block4 m f * block4 m g = block4 m (fun q => f q * g q) := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply]
  simp only [block4, Matrix.of_apply]
  set pi := (QMat.splitEquiv m 2).symm i
  set pj := (QMat.splitEquiv m 2).symm j
  let F : Fin (2 ^ m) × Fin (2 ^ 2) → QSqrt2 := fun p =>
    (if pi.1 = p.1 then f pi.1 pi.2 p.2 else 0) *
    (if p.1 = pj.1 then g p.1 p.2 pj.2 else 0)
  have hsum : (∑ x : Fin (2 ^ (m + 2)),
      (if pi.1 = ((QMat.splitEquiv m 2).symm x).1
       then f pi.1 pi.2 ((QMat.splitEquiv m 2).symm x).2
       else 0) *
      (if ((QMat.splitEquiv m 2).symm x).1 = pj.1
       then g ((QMat.splitEquiv m 2).symm x).1 ((QMat.splitEquiv m 2).symm x).2 pj.2
       else 0)) = ∑ p : Fin (2 ^ m) × Fin (2 ^ 2), F p := by
    refine (Fintype.sum_equiv (QMat.splitEquiv m 2) F _ ?_).symm
    intro p; simp [F]
  rw [hsum, Fintype.sum_prod_type]
  by_cases hq : pi.1 = pj.1
  · simp only [hq, ↓reduceIte]
    have hinner : ∀ q : Fin (2 ^ m),
        (∑ r : Fin (2 ^ 2), F (q, r)) =
        if q = pj.1 then (f pj.1 * g pj.1) pi.2 pj.2 else 0 := by
      intro q
      by_cases hqp : q = pj.1
      · subst hqp
        simp [F, hq, Matrix.mul_apply]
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

lemma kron_one_eq_block4 {m : ℕ} (B : QMat 2) :
    QMat.kron (1 : QMat m) B = block4 m (fun _ => B) := by
  apply Matrix.ext; intro i j
  rw [QMat.kron_apply, block4, Matrix.of_apply]
  by_cases h : ((QMat.splitEquiv m 2).symm i).1 = ((QMat.splitEquiv m 2).symm j).1 <;>
    simp [Matrix.one_apply, h]

lemma matMcZAnc_succ_eq_block4 (m : ℕ) :
    matMcZAnc (m + 1) =
    block4 m (fun q => if q.val = 2 ^ m - 1 then QMat.kron QMat.matZ (1 : QMat 1) else 1) := by
  apply Matrix.ext; intro i j
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (m + 1 + 1) = 2 ^ m * 4 := by rw [Nat.add_assoc, Nat.pow_add]
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hi_lt : i.val < 2 ^ m * 4 := hpow2 ▸ i.isLt
  have hj_lt : j.val < 2 ^ m * 4 := hpow2 ▸ j.isLt
  simp only [matMcZAnc, block4, Matrix.of_apply, QMat.splitEquiv, Equiv.coe_fn_symm_mk,
    show (2 : ℕ) ^ 2 = 4 by norm_num, Fin.ext_iff]
  by_cases hq : i.val / 4 = j.val / 4
  · simp only [hq.symm, ↓reduceIte]
    by_cases htop : i.val / 4 = 2 ^ m - 1
    · simp only [htop, ↓reduceIte, QMat.kron, Matrix.of_apply, QMat.matZ, Matrix.one_apply,
        Fin.ext_iff, pow_one]
      set ra := i.val % 4
      set rb := j.val % 4
      have hi_eq : i.val = (2 ^ m - 1) * 4 + ra := by omega
      have hj_eq : j.val = (2 ^ m - 1) * 4 + rb := by omega
      have hra : ra < 4 := Nat.mod_lt _ (by norm_num)
      have hrb : rb < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases ra <;> interval_cases rb <;> simp [hi_eq, hj_eq] <;> omega
    · simp only [htop, ↓reduceIte, Matrix.one_apply, Fin.ext_iff]
      have hne : i.val / 2 ≠ 2 ^ (m + 1) - 1 := by omega
      have hiff : i.val = j.val ↔ i.val % 4 = j.val % 4 := by omega
      by_cases hij : i.val = j.val
      · simp [hij.symm, hiff.mp hij, hne]
      · simp [hij, show i.val % 4 ≠ j.val % 4 by omega]
  · have hij : i.val ≠ j.val := fun h => hq (by rw [h])
    simp [hq, hij]

/-- Exact `2^(k+1) × 2^(k+1)` matrix of `mcZX k` for ALL `k : ℕ`:
applies `ZX` (`|0⟩ ↦ -|1⟩`, `|1⟩ ↦ |0⟩`) on wire `k` iff wires `0..k-1` are all `1`. -/
def matMcZX (k : ℕ) : QMat (k + 1) := Matrix.of fun i j =>
  if i.val / 2 = 2 ^ k - 1 ∧ j.val / 2 = 2 ^ k - 1 then
    if i.val % 2 = 0 ∧ j.val % 2 = 1 then 1
    else if i.val % 2 = 1 ∧ j.val % 2 = 0 then -1
    else 0
  else if i = j then 1 else 0

/-- Exact `2^(k+1) × 2^(k+1)` matrix of `mcXZ k` for ALL `k : ℕ`:
applies `XZ` (`|0⟩ ↦ |1⟩`, `|1⟩ ↦ -|0⟩`) on wire `k` iff wires `0..k-1` are all `1`. -/
def matMcXZ (k : ℕ) : QMat (k + 1) := Matrix.of fun i j =>
  if i.val / 2 = 2 ^ k - 1 ∧ j.val / 2 = 2 ^ k - 1 then
    if i.val % 2 = 1 ∧ j.val % 2 = 0 then 1
    else if i.val % 2 = 0 ∧ j.val % 2 = 1 then -1
    else 0
  else if i = j then 1 else 0

/-- Exact `2^(k+2) × 2^(k+2)` matrix of `mcH_anc k` for ALL `k : ℕ`:
applies `H ⊗ I` on wires `(k, k+1)` iff wires `0..k-1` are all `1`. -/
def matMcHAnc (k : ℕ) : QMat (k + 2) :=
  block4 k (fun q => if q.val = 2 ^ k - 1 then QMat.kron QMat.matH (1 : QMat 1) else 1)

private def matCZX2 : QMat 2 := Matrix.of fun i j =>
  if i.val = 2 ∧ j.val = 3 then 1
  else if i.val = 3 ∧ j.val = 2 then -1
  else if i.val < 2 ∧ i = j then 1
  else 0

private def matCXZ2 : QMat 2 := Matrix.of fun i j =>
  if i.val = 3 ∧ j.val = 2 then 1
  else if i.val = 2 ∧ j.val = 3 then -1
  else if i.val < 2 ∧ i = j then 1
  else 0

private def matCZX2F (i j : ℕ) : Dyadic2 :=
  if i == 2 && j == 3 then Dyadic2.one
  else if i == 3 && j == 2 then Dyadic2.negOne
  else if i < 2 && i == j then Dyadic2.one
  else Dyadic2.zero

private def matCXZ2F (i j : ℕ) : Dyadic2 :=
  if i == 3 && j == 2 then Dyadic2.one
  else if i == 2 && j == 3 then Dyadic2.negOne
  else if i < 2 && i == j then Dyadic2.one
  else Dyadic2.zero

private lemma rep_matCZX2 : FunRepresents matCZX2F matCZX2 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matCZX2F, matCZX2]

private lemma rep_matCXZ2 : FunRepresents matCXZ2F matCXZ2 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [matCXZ2F, matCXZ2]

private def matI1ZF (i j : ℕ) : Dyadic2 :=
  if i == j then (if i == 1 || i == 3 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero

private def matD_CHF (i j : ℕ) : Dyadic2 :=
  match i, j with
  | 0, 0 => Dyadic2.one | 1, 1 => Dyadic2.negOne
  | 2, 2 => Dyadic2.invSqrt2 | 2, 3 => Dyadic2.invSqrt2
  | 3, 2 => Dyadic2.negInvSqrt2 | 3, 3 => Dyadic2.invSqrt2
  | _, _ => Dyadic2.zero

private def matCH_DF (i j : ℕ) : Dyadic2 :=
  match i, j with
  | 0, 0 => Dyadic2.one | 1, 1 => Dyadic2.negOne
  | 2, 2 => Dyadic2.invSqrt2 | 2, 3 => Dyadic2.negInvSqrt2
  | 3, 2 => Dyadic2.invSqrt2 | 3, 3 => Dyadic2.invSqrt2
  | _, _ => Dyadic2.zero

private lemma rep_D_I1Z :
    FunRepresents matI1ZF (QMat.matSwap * (QMat.kron QMat.matZ (1 : QMat 1) * QMat.matSwap)) := by
  have h1 : FunRepresents (fun i j =>
      if i == 0 && j == 0 then Dyadic2.one
      else if i == 1 && j == 2 then Dyadic2.one
      else if i == 2 && j == 1 then Dyadic2.negOne
      else if i == 3 && j == 3 then Dyadic2.negOne
      else Dyadic2.zero) (QMat.kron QMat.matZ (1 : QMat 1) * QMat.matSwap) :=
    FunRepresents.of_funBeq ((FunRepresents.kron rep_matZ (FunRepresents.one 2)).mul rep_matSwap) (by decide)
  exact FunRepresents.of_funBeq (rep_matSwap.mul h1) (by decide)

private lemma matCZX2_eq_prod :
    let D := QMat.matSwap * (QMat.kron QMat.matZ (1 : QMat 1) * QMat.matSwap)
    D * (QMat.matCH * (D * QMat.matCH)) = matCZX2 := by
  dsimp only
  set D := QMat.matSwap * (QMat.kron QMat.matZ (1 : QMat 1) * QMat.matSwap)
  have h1 : FunRepresents matD_CHF (D * QMat.matCH) :=
    FunRepresents.of_funBeq (rep_D_I1Z.mul rep_matCH) (by decide)
  have h2 : (D * QMat.matCH) * (D * QMat.matCH) = matCZX2 :=
    FunRepresents.eq_of_funBeq (h1.mul h1) rep_matCZX2 (by decide)
  simpa only [Matrix.mul_assoc] using h2

private lemma matCXZ2_eq_prod :
    let D := QMat.matSwap * (QMat.kron QMat.matZ (1 : QMat 1) * QMat.matSwap)
    QMat.matCH * (D * (QMat.matCH * D)) = matCXZ2 := by
  dsimp only
  set D := QMat.matSwap * (QMat.kron QMat.matZ (1 : QMat 1) * QMat.matSwap)
  have h1 : FunRepresents matCH_DF (QMat.matCH * D) :=
    FunRepresents.of_funBeq (rep_matCH.mul rep_D_I1Z) (by decide)
  have h2 : (QMat.matCH * D) * (QMat.matCH * D) = matCXZ2 :=
    FunRepresents.eq_of_funBeq (h1.mul h1) rep_matCXZ2 (by decide)
  simpa only [Matrix.mul_assoc] using h2

private lemma matPP_mul_self : matPP * matPP = 1 :=
  FunRepresents.eq_of_funBeq (rep_matPP.mul rep_matPP) (FunRepresents.one 4) (by decide)

private def matZI_PPF (i j : ℕ) : Dyadic2 :=
  let a : Dyadic2 := ⟨2, 1, 2⟩
  let b : Dyadic2 := ⟨0, 1, 2⟩
  let c : Dyadic2 := ⟨2, -1, 2⟩
  match i, j with
  | 0, 0 => a | 0, 1 => b | 0, 2 => b | 0, 3 => c
  | 1, 0 => b | 1, 1 => a.neg | 1, 2 => c | 1, 3 => b.neg
  | 2, 0 => b.neg | 2, 1 => c.neg | 2, 2 => a | 2, 3 => b
  | 3, 0 => c.neg | 3, 1 => b | 3, 2 => b | 3, 3 => a.neg
  | _, _ => Dyadic2.zero

private lemma matPP_conj_Z_id1 :
    matPP * (QMat.kron QMat.matZ (1 : QMat 1) * matPP) = QMat.kron QMat.matH (1 : QMat 1) := by
  have h1 : FunRepresents matZI_PPF (QMat.kron QMat.matZ (1 : QMat 1) * matPP) :=
    FunRepresents.of_funBeq ((FunRepresents.kron rep_matZ (FunRepresents.one 2)).mul rep_matPP) (by decide)
  exact FunRepresents.eq_of_funBeq (rep_matPP.mul h1)
    (FunRepresents.kron rep_matH (FunRepresents.one 2)) (by decide)

private lemma block4_eq_matMcZX (j : ℕ) :
    block4 j (fun q => if q.val = 2 ^ j - 1 then matCZX2 else 1) = matMcZX (j + 1) := by
  apply Matrix.ext; intro a b
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (j + 2) = 2 ^ j * 4 := by rw [Nat.pow_add]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have ha_lt : a.val < 2 ^ j * 4 := hpow2 ▸ a.isLt
  have hb_lt : b.val < 2 ^ j * 4 := hpow2 ▸ b.isLt
  simp only [block4, Matrix.of_apply, QMat.splitEquiv, Equiv.coe_fn_symm_mk,
    show (2 : ℕ) ^ 2 = 4 by norm_num, Fin.ext_iff]
  by_cases hq : a.val / 4 = b.val / 4
  · simp only [hq.symm, ↓reduceIte]
    by_cases htop : a.val / 4 = 2 ^ j - 1
    · simp only [htop, ↓reduceIte, matCZX2, matMcZX, Matrix.of_apply, Fin.ext_iff]
      set ra := a.val % 4
      set rb := b.val % 4
      have ha_eq : a.val = (2 ^ j - 1) * 4 + ra := by omega
      have hb_eq : b.val = (2 ^ j - 1) * 4 + rb := by omega
      have hra : ra < 4 := Nat.mod_lt _ (by norm_num)
      have hrb : rb < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases ra <;> interval_cases rb <;> simp [ha_eq, hb_eq] <;> split_ifs <;> first | rfl | omega
    · simp only [htop, ↓reduceIte, matMcZX, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
      have hna : a.val / 2 ≠ 2 ^ (j + 1) - 1 := by omega
      have hiff : a.val % 4 = b.val % 4 ↔ a.val = b.val := by omega
      by_cases hm : a.val % 4 = b.val % 4
      · simp [hm, (hiff.mp hm).symm, hna]
      · simp [hm, show a.val ≠ b.val by omega, hna]
  · simp only [hq, ↓reduceIte, matMcZX, Matrix.of_apply]
    have hab : a ≠ b := fun h => hq (by rw [h])
    have hnot : ¬ (a.val / 2 = 2 ^ (j + 1) - 1 ∧ b.val / 2 = 2 ^ (j + 1) - 1) := by omega
    simp [hab, hnot]

private lemma block4_eq_matMcXZ (j : ℕ) :
    block4 j (fun q => if q.val = 2 ^ j - 1 then matCXZ2 else 1) = matMcXZ (j + 1) := by
  apply Matrix.ext; intro a b
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (j + 2) = 2 ^ j * 4 := by rw [Nat.pow_add]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have ha_lt : a.val < 2 ^ j * 4 := hpow2 ▸ a.isLt
  have hb_lt : b.val < 2 ^ j * 4 := hpow2 ▸ b.isLt
  simp only [block4, Matrix.of_apply, QMat.splitEquiv, Equiv.coe_fn_symm_mk,
    show (2 : ℕ) ^ 2 = 4 by norm_num, Fin.ext_iff]
  by_cases hq : a.val / 4 = b.val / 4
  · simp only [hq.symm, ↓reduceIte]
    by_cases htop : a.val / 4 = 2 ^ j - 1
    · simp only [htop, ↓reduceIte, matCXZ2, matMcXZ, Matrix.of_apply, Fin.ext_iff]
      set ra := a.val % 4
      set rb := b.val % 4
      have ha_eq : a.val = (2 ^ j - 1) * 4 + ra := by omega
      have hb_eq : b.val = (2 ^ j - 1) * 4 + rb := by omega
      have hra : ra < 4 := Nat.mod_lt _ (by norm_num)
      have hrb : rb < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases ra <;> interval_cases rb <;> simp [ha_eq, hb_eq] <;> split_ifs <;> first | rfl | omega
    · simp only [htop, ↓reduceIte, matMcXZ, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
      have hna : a.val / 2 ≠ 2 ^ (j + 1) - 1 := by omega
      have hiff : a.val % 4 = b.val % 4 ↔ a.val = b.val := by omega
      by_cases hm : a.val % 4 = b.val % 4
      · simp [hm, (hiff.mp hm).symm, hna]
      · simp [hm, show a.val ≠ b.val by omega, hna]
  · simp only [hq, ↓reduceIte, matMcXZ, Matrix.of_apply]
    have hab : a ≠ b := fun h => hq (by rw [h])
    have hnot : ¬ (a.val / 2 = 2 ^ (j + 1) - 1 ∧ b.val / 2 = 2 ^ (j + 1) - 1) := by omega
    simp [hab, hnot]

/-- **Exact Semantics of `mcZX k` for ALL `k : ℕ`** (Definition 2.4). -/
theorem evalMat_mcZX (k : ℕ) : evalMat (mcZX k) (k + 1) = matMcZX k := by
  match k with
  | 0 =>
    simp only [mcZX, ZX, chain, List.foldl, evalMat_seq]
    rw [evalMat_X]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalMat, Matrix.mul_apply, QMat.matZ, matX, matMcZX]
  | j + 1 =>
    simp only [mcZX, chain, List.foldl, evalMat_seq]
    rw [evalMat_par (hasType_idN j) .CH, evalMat_par (hasType_idN j) .swap, evalMat_idN,
        evalMat_mcZ_anc (j + 1)]
    simp only [evalMat, QMat.ofArity_self]
    rw [kron_one_eq_block4 QMat.matCH, kron_one_eq_block4 QMat.matSwap, matMcZAnc_succ_eq_block4]
    simp only [block4_mul]
    have hblk : block4 j (fun q =>
        (QMat.matSwap * ((if q.val = 2 ^ j - 1 then QMat.kron QMat.matZ (1 : QMat 1) else 1) * QMat.matSwap)) *
        (QMat.matCH *
          ((QMat.matSwap * ((if q.val = 2 ^ j - 1 then QMat.kron QMat.matZ (1 : QMat 1) else 1) * QMat.matSwap)) *
            QMat.matCH))) =
        block4 j (fun q => if q.val = 2 ^ j - 1 then matCZX2 else 1) := by
      congr 1; funext q
      by_cases hq : q.val = 2 ^ j - 1
      · simp only [hq, ↓reduceIte]; exact matCZX2_eq_prod
      · simp only [hq, ↓reduceIte, Matrix.one_mul]
        rw [QMat.matSwap_mul_self, Matrix.one_mul, Matrix.one_mul, QMat.matCH_mul_self]
    rw [hblk]
    exact block4_eq_matMcZX j

/-- **Exact Semantics of `mcXZ k` for ALL `k : ℕ`** (Definition 2.4). -/
theorem evalMat_mcXZ (k : ℕ) : evalMat (mcXZ k) (k + 1) = matMcXZ k := by
  match k with
  | 0 =>
    simp only [mcXZ, XZ, chain, List.foldl, evalMat_seq]
    rw [evalMat_X]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalMat, Matrix.mul_apply, QMat.matZ, matX, matMcXZ]
  | j + 1 =>
    simp only [mcXZ, chain, List.foldl, evalMat_seq]
    rw [evalMat_par (hasType_idN j) .CH, evalMat_par (hasType_idN j) .swap, evalMat_idN,
        evalMat_mcZ_anc (j + 1)]
    simp only [evalMat, QMat.ofArity_self]
    rw [kron_one_eq_block4 QMat.matCH, kron_one_eq_block4 QMat.matSwap, matMcZAnc_succ_eq_block4]
    simp only [block4_mul]
    have hblk : block4 j (fun q =>
        QMat.matCH *
        ((QMat.matSwap * ((if q.val = 2 ^ j - 1 then QMat.kron QMat.matZ (1 : QMat 1) else 1) * QMat.matSwap)) *
          (QMat.matCH *
            (QMat.matSwap * ((if q.val = 2 ^ j - 1 then QMat.kron QMat.matZ (1 : QMat 1) else 1) * QMat.matSwap))))) =
        block4 j (fun q => if q.val = 2 ^ j - 1 then matCXZ2 else 1) := by
      congr 1; funext q
      by_cases hq : q.val = 2 ^ j - 1
      · simp only [hq, ↓reduceIte]; exact matCXZ2_eq_prod
      · simp only [hq, ↓reduceIte, Matrix.one_mul]
        rw [QMat.matSwap_mul_self, Matrix.mul_one, Matrix.one_mul, QMat.matCH_mul_self]
    rw [hblk]
    exact block4_eq_matMcXZ j

/-- **Exact Semantics of `mcH_anc k` for ALL `k : ℕ`** (Definition 2.4). -/
theorem evalMat_mcH_anc (k : ℕ) : evalMat (mcH_anc k) (k + 2) = matMcHAnc k := by
  match k with
  | 0 =>
    rw [mcH_anc, evalMat_par .H .id1]
    apply Matrix.ext; intro i j
    have hi : i.val < 4 := i.isLt
    have hj : j.val < 4 := j.isLt
    simp only [evalMat, QMat.ofArity_self, QMat.matId1, matMcHAnc, block4, Matrix.of_apply,
      QMat.splitEquiv, Equiv.coe_fn_symm_mk]
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    simp only [h4, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj,
      ↓reduceIte, pow_zero, Nat.sub_self]
  | 1 =>
    rw [mcH_anc, evalMat_par .CH .id1]
    have hOne1 : FunRepresents idF (1 : QMat 1) := FunRepresents.one 2
    have hL : FunRepresents (kronF 2 matCHF idF) (QMat.kron (evalMat .CH 2) (evalMat .id1 1)) := by
      simpa [evalMat, QMat.matId1] using FunRepresents.kron rep_matCH hOne1
    have hR : FunRepresents (fun i j =>
        if i / 4 == j / 4 then
          if i / 4 == 1 then kronF 2 matHF idF (i % 4) (j % 4)
          else idF (i % 4) (j % 4)
        else Dyadic2.zero) (matMcHAnc 1) := by
      intro i j
      have hi : i.val < 8 := i.isLt
      have hj : j.val < 8 := j.isLt
      have hi4 : i.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hj4 : j.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
      change (if i.val / 4 == j.val / 4 then
          if i.val / 4 == 1 then kronF 2 matHF idF (i.val % 4) (j.val % 4) else idF (i.val % 4) (j.val % 4)
        else Dyadic2.zero).toQSqrt2 =
        if (⟨i.val / 4, by omega⟩ : Fin 2) = ⟨j.val / 4, by omega⟩ then
          (if i.val / 4 = 1 then QMat.kron QMat.matH (1 : QMat 1) else (1 : QMat 2))
            ⟨i.val % 4, hi4⟩ ⟨j.val % 4, hj4⟩
        else 0
      by_cases hq : i.val / 4 = j.val / 4
      · simp only [hq, beq_self_eq_true, ↓reduceIte]
        by_cases h1 : j.val / 4 = 1
        · simp only [h1, beq_self_eq_true, ↓reduceIte]
          exact FunRepresents.kron rep_matH hOne1 ⟨i.val % 4, hi4⟩ ⟨j.val % 4, hj4⟩
        · simp only [h1, beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
          exact FunRepresents.one 4 ⟨i.val % 4, hi4⟩ ⟨j.val % 4, hj4⟩
      · have hfin : (⟨i.val / 4, by omega⟩ : Fin 2) ≠ ⟨j.val / 4, by omega⟩ :=
          fun h => hq (congrArg Fin.val h)
        simp only [hfin, beq_eq_false_iff_ne.mpr hq, Bool.false_eq_true, ↓reduceIte, Dyadic2.toQSqrt2_zero]
    exact FunRepresents.eq_of_funBeq hL hR (by decide)
  | k + 2 =>
    simp only [mcH_anc, chain, List.foldl, evalMat_seq]
    rw [evalMat_par (hasType_idN (k + 2)) hasType_PP, evalMat_idN, evalMat_PP,
        evalMat_mcZ_anc (k + 3)]
    rw [kron_one_eq_block4 matPP, matMcZAnc_succ_eq_block4 (k + 2)]
    simp only [block4_mul, matMcHAnc]
    congr 1; funext q
    by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      exact matPP_conj_Z_id1
    · simp only [hq, ↓reduceIte, Matrix.one_mul]
      exact matPP_mul_self

end Circ

end RealCliffordCH

end
