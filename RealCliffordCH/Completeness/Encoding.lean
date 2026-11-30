module

public import RealCliffordCH.Algebraic.GrayCode
public import RealCliffordCH.Algebraic.EquationalP
public import RealCliffordCH.Circuits.SeqCircuits
public import Mathlib.Tactic

@[expose] public section

/-!
# General `n`-Qubit Encoding `E : QC_seq → 𝒫_{2^n}*` (Section 8, Definition 8.2)

This module formalizes Definition 8.2 of Clément (2026) for arbitrary `n ≥ 3`:
- Exact binary-to-Gray conversion bijection `grayToBin n : Fin (2^n) ≃ Fin (2^n)` and
  `conjGray n M` (re-indexing a `2^n × 2^n` standard-basis matrix into the Gray-code basis
  used in Section 8).
- Helper `bitstrings m : List (List Bool)` enumerating all `{0, 1}^m` bitstrings.
- **Definition 8.2 (`Enkl n k l c`, `En n c`)**:
  Encodes any well-typed `m`-qubit circuit `c` at position `(k, ℓ)` with `k + m + ℓ = n` (`n ≥ 3`)
  into a word in `𝒫_{2^n}*`:
  - `empty`, `id1` → `ε`
  - `seq c2 c1` → `E_{k,ℓ}(c2) ++ E_{k,ℓ}(c1)`
  - `par c1 c2` → `E_{k+n1,ℓ}(c2) ++ E_{k,ℓ+n2}(c1)`
  - `Z`, `CZ`, `H`, `CH` for `ℓ ≥ 1` and `ℓ = 0` (using `G_n⁻¹(x ... y)` exactly as in Definition 8.2!)
  - `swap` for any `ℓ ≥ 0` (4-part product with `E_{k,ℓ}(CZ)` and `(-1) X` pairs, page 11!)
- **Invariance under `SeqEqv n`** (`En_seqEqv_eq`): `E` descends cleanly to `SeqCirc n` (`QC_seq`).
- **Gray-basis conjugation functoriality** (`conjGray_mul`, `conjGray_one`, `conjGray_injective`).
-/

namespace RealCliffordCH

open Matrix

/-! ### Bitstring Enumeration & Standard Binary ↔ Gray Code Bijection -/

/-- Enumerate all bitstrings of length `m` (`{0, 1}^m`). -/
def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBits m).map (false :: ·) ++ (allBits m).map (true :: ·)

lemma allBits_length {m : ℕ} {bs : List Bool} (h : bs ∈ allBits m) : bs.length = m := by
  induction m generalizing bs with
  | zero =>
    simp [allBits] at h; subst h; rfl
  | succ m ih =>
    simp only [allBits, List.mem_append, List.mem_map] at h
    rcases h with ⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩
    · simp [ih hxs]
    · simp [ih hxs]

/-- Convert a `List Bool` of length `n` into a `Fin n → Bool` function. -/
def listToFinBits (n : ℕ) (bs : List Bool) : Fin n → Bool :=
  fun i => bs.getD i.val false

/-- Evaluate a `List Bool` (MSB first) to a natural number `< 2^(bs.length)`. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + bitsToNat bs

lemma bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons]
    have hpow : 2 ^ (bs.length + 1) = 2 ^ bs.length + 2 ^ bs.length := by
      rw [Nat.pow_succ]; ring
    cases b <;> simp <;> omega

/-- Convert `Fin n → Bool` (MSB at index 0) to standard binary index in `Fin (2^n)`. -/
def binInv : (n : ℕ) → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, f =>
    let r := binInv n (Fin.tail f)
    ⟨(if f 0 then 2 ^ n else 0) + r.val, by
      have hr := r.isLt
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      cases f 0 <;> simp <;> omega⟩

/-- Check `binBits n (binInv n f) = f`. -/
lemma binBits_binInv (n : ℕ) (f : Fin n → Bool) : binBits n (binInv n f) = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [binBits, binInv, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
      have hr := (binInv n (Fin.tail f)).isLt
      cases hf0 : f 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact Nat.testBit_lt_two_pow hr
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (2 ^ n + (binInv n (Fin.tail f)).val) / 2 ^ n = 1 := by
          have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
          rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hr, Nat.add_zero]
        simp [hdiv]
    · intro j
      have hj := congrFun (ih (Fin.tail f)) j
      simp only [binBits, binInv, Fin.val_succ, Fin.tail] at hj ⊢
      have hsub : n + 1 - 1 - (j.val + 1) = n - 1 - j.val := by omega
      rw [hsub]
      have hlt : n - 1 - j.val < n := by omega
      cases hf0 : f 0
      · simpa using hj
      · simp only [↓reduceIte]
        have hpow_div : 2 ^ n = 2 ^ (n - 1 - j.val) * 2 ^ (j.val + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hj ⊢
        set m : ℕ := (binInv n (Fin.tail f)).val
        rw [hpow_div, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
        have hpow2 : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow2, Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mod]
        rw [Nat.and_comm 1, Nat.and_one_is_mod] at hj
        simp only [Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
        exact hj

lemma binInv_binBits (n : ℕ) (x : Fin (2 ^ n)) : binInv n (binBits n x) = x := by
  induction n with
  | zero =>
    ext; have := x.isLt; simp at this; omega
  | succ n ih =>
    ext
    simp only [binInv, binBits, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    have hx := x.isLt
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have hmod_lt : x.val % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have htail : Fin.tail (binBits (n + 1) x) = binBits n ⟨x.val % 2 ^ n, hmod_lt⟩ := by
      funext j
      simp only [Fin.tail, binBits, Fin.val_succ]
      have hsub : n + 1 - 1 - (j.val + 1) = n - 1 - j.val := by omega
      rw [hsub, Nat.testBit_mod_two_pow]
      have hlt : n - 1 - j.val < n := by omega
      simp [hlt]
    have hih := congrArg Fin.val (ih ⟨x.val % 2 ^ n, hmod_lt⟩)
    rw [htail, hih]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hbit : Nat.testBit x.val n = decide (2 ^ n ≤ x.val) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hle : 2 ^ n ≤ x.val
      · have hdiv : x.val / 2 ^ n = 1 := by
          have hsub : x.val = (x.val - 2 ^ n) + 2 ^ n := by omega
          rw [hsub, Nat.add_div_right _ hpos, Nat.div_eq_of_lt (by omega)]
        simp [hle, hdiv]
      · have hdiv : x.val / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
        simp [hle, hdiv]
    rw [hbit]
    by_cases hle : 2 ^ n ≤ x.val
    · have hdiv : x.val / 2 ^ n = 1 := by
        have hsub : x.val = (x.val - 2 ^ n) + 2 ^ n := by omega
        rw [hsub, Nat.add_div_right _ hpos, Nat.div_eq_of_lt (by omega)]
      have hmod : x.val % 2 ^ n = x.val - 2 ^ n := by
        have := Nat.div_add_mod x.val (2 ^ n)
        rw [hdiv, Nat.mul_one] at this
        omega
      have hadd : 2 ^ n + (x.val - 2 ^ n) = x.val := by omega
      simp [hle, hmod, hadd]
    · have hmod : x.val % 2 ^ n = x.val := Nat.mod_eq_of_lt (by omega)
      simp [hle, hmod]

/-- Standard binary bijection `Fin (2^n) ≃ (Fin n → Bool)`. -/
def binEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) where
  toFun := binBits n
  invFun := binInv n
  left_inv := binInv_binBits n
  right_inv := binBits_binInv n

/-- Bijection `grayToBin n : Fin (2^n) ≃ Fin (2^n)` mapping Gray-code index `a` to the
standard binary index of bitstring `G_n(a)`. -/
def grayToBin (n : ℕ) : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
  (grayEquiv n).trans (binEquiv n).symm

/-- Re-index a `2^n × 2^n` standard-basis matrix into the Gray-code basis of Section 8:
`(conjGray n M) a b = M (grayToBin n a) (grayToBin n b)`. -/
def conjGray (n : ℕ) (M : QMat n) : NMat (2 ^ n) :=
  Matrix.of fun a b => M (grayToBin n a) (grayToBin n b)

lemma conjGray_one (n : ℕ) : conjGray n 1 = 1 := by
  apply Matrix.ext; intro a b
  simp only [conjGray, Matrix.of_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

lemma conjGray_mul (n : ℕ) (A B : QMat n) : conjGray n (A * B) = conjGray n A * conjGray n B := by
  apply Matrix.ext; intro a b
  simp only [conjGray, Matrix.of_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (grayToBin n) (fun x => A (grayToBin n a) x * B x (grayToBin n b))).symm

lemma conjGray_injective (n : ℕ) : Function.Injective (conjGray n) := by
  intro A B h
  apply Matrix.ext; intro i j
  have hij := congrFun (congrFun h ((grayToBin n).symm i)) ((grayToBin n).symm j)
  simpa [conjGray] using hij

/-- Convenience: `grayInv` of a `List Bool` of length `n`. -/
def grayIdx (n : ℕ) (bs : List Bool) : Fin (2 ^ n) :=
  grayInv n (listToFinBits n bs)

lemma grayIdx_ne_of_diff {n : ℕ} {bs1 bs2 : List Bool} {pos : ℕ}
    (hpos : pos < n) (hdiff : bs1.getD pos false ≠ bs2.getD pos false) :
    grayIdx n bs1 ≠ grayIdx n bs2 := by
  intro heq
  have hbits := congrArg (grayBits n) heq
  simp only [grayIdx, grayBits_grayInv] at hbits
  have hval := congrFun hbits ⟨pos, hpos⟩
  exact hdiff hval

/-! ### Definition 8.2: General `n`-Qubit Encoding `E_{k,ℓ} : QC_seq → 𝒫_{2^n}*` (`n ≥ 3`) -/

namespace Circ

/-- Helper: encode a `Z` gate at position `(k, l)` inside `n = k + 1 + l` qubits (`n ≥ 3`). -/
def encodeZ (n k l : ℕ) : WordP (2 ^ n) :=
  if l ≥ 1 then
    (allBits k).flatMap fun x =>
      (allBits (l - 1)).map fun y =>
        .negNeg (grayIdx n (x ++ [true, false] ++ y))
                (grayIdx n (x ++ [true, true] ++ y))
  else
    -- l = 0, so k ≥ 1 (in fact k = n - 1 ≥ 2)
    (allBits (k - 1)).map fun x =>
      .negNeg (grayIdx n (x ++ [false, true]))
              (grayIdx n (x ++ [true, true]))

/-- Helper: encode a `CZ` gate at position `(k, l)` inside `n = k + 2 + l` qubits (`n ≥ 3`). -/
def encodeCZ (n k l : ℕ) : WordP (2 ^ n) :=
  if l ≥ 1 then
    (allBits k).flatMap fun x =>
      (allBits (l - 1)).map fun y =>
        .negNeg (grayIdx n (x ++ [true, true, false] ++ y))
                (grayIdx n (x ++ [true, true, true] ++ y))
  else
    (allBits (k - 1)).map fun x =>
      .negNeg (grayIdx n (x ++ [false, true, true]))
              (grayIdx n (x ++ [true, true, true]))

/-- Helper: encode an `H` gate at position `(k, l)` inside `n = k + 1 + l` qubits (`n ≥ 3`). -/
def encodeH (n k l : ℕ) : WordP (2 ^ n) :=
  if h1 : l ≥ 1 ∧ k + 1 + l = n then
    (allBits k).flatMap fun x =>
      if hx : x.length = k then
        (allBits (l - 1)).map fun y =>
          .HH (grayIdx n (x ++ [false, false] ++ y))
              (grayIdx n (x ++ [true, false] ++ y))
              (grayIdx n (x ++ [false, true] ++ y))
              (grayIdx n (x ++ [true, true] ++ y))
              (grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hx]))
              (grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hx]))
      else []
  else if h0 : l = 0 ∧ k ≥ 1 ∧ k + 1 = n then
    (allBits (k - 1)).flatMap fun x =>
      if hx : x.length = k - 1 then
        [.HH (grayIdx n (x ++ [false, false]))
             (grayIdx n (x ++ [false, true]))
             (grayIdx n (x ++ [true, false]))
             (grayIdx n (x ++ [true, true]))
             (grayIdx_ne_of_diff (pos := k) (by omega) (by
               simp only [List.getD_eq_getElem?_getD,
                 List.getElem?_append_right (show x.length ≤ k by omega), hx]
               have hsub : k - (k - 1) = 1 := by omega
               simp [hsub]))
             (grayIdx_ne_of_diff (pos := k) (by omega) (by
               simp only [List.getD_eq_getElem?_getD,
                 List.getElem?_append_right (show x.length ≤ k by omega), hx]
               have hsub : k - (k - 1) = 1 := by omega
               simp [hsub]))]
      else []
  else []

/-- Helper: encode a `CH` gate at position `(k, l)` inside `n = k + 2 + l` qubits (`n ≥ 3`). -/
def encodeCH (n k l : ℕ) : WordP (2 ^ n) :=
  if h1 : l ≥ 1 ∧ k + 2 + l = n then
    (allBits k).flatMap fun x =>
      if hx : x.length = k then
        (allBits (l - 1)).map fun y =>
          .HH (grayIdx n (x ++ [true, false, false] ++ y))
              (grayIdx n (x ++ [true, true, false] ++ y))
              (grayIdx n (x ++ [true, false, true] ++ y))
              (grayIdx n (x ++ [true, true, true] ++ y))
              (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hx]))
              (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hx]))
      else []
  else if h0 : l = 0 ∧ k ≥ 1 ∧ k + 2 = n then
    (allBits (k - 1)).flatMap fun x =>
      if hx : x.length = k - 1 then
        [.HH (grayIdx n (x ++ [false, true, false]))
             (grayIdx n (x ++ [false, true, true]))
             (grayIdx n (x ++ [true, true, false]))
             (grayIdx n (x ++ [true, true, true]))
             (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by
               simp only [List.getD_eq_getElem?_getD,
                 List.getElem?_append_right (show x.length ≤ k + 1 by omega), hx]
               have hsub : k + 1 - (k - 1) = 2 := by omega
               simp [hsub]))
             (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by
               simp only [List.getD_eq_getElem?_getD,
                 List.getElem?_append_right (show x.length ≤ k + 1 by omega), hx]
               have hsub : k + 1 - (k - 1) = 2 := by omega
               simp [hsub]))]
      else []
  else []

/-- Helper: encode a `swap` gate at position `(k, l)` inside `n = k + 2 + l` qubits (`n ≥ 3`),
matching Definition 8.2 (page 11): `E_{k,ℓ}(CZ)` followed by three products of `((-1)_[...] X_[...])`! -/
def encodeSwap (n k l : ℕ) : WordP (2 ^ n) :=
  if hkl : k + 2 + l = n then
    let prodA : WordP (2 ^ n) :=
      (allBits k).flatMap fun x =>
        if hx : x.length = k then
          (allBits l).map fun y =>
            .negX (grayIdx n (x ++ [true, true] ++ y))
                  (grayIdx n (x ++ [true, false] ++ y))
                  (grayIdx n (x ++ [true, true] ++ y))
                  (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hx]))
        else []
    let prodB : WordP (2 ^ n) :=
      (allBits k).flatMap fun x =>
        if hx : x.length = k then
          (allBits l).map fun y =>
            .negX (grayIdx n (x ++ [false, true] ++ y))
                  (grayIdx n (x ++ [false, true] ++ y))
                  (grayIdx n (x ++ [true, true] ++ y))
                  (grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hx]))
        else []
    encodeCZ n k l ++ prodA ++ prodB ++ prodA
  else []

/-- **Definition 8.2 (`E_{k,ℓ}` for `n ≥ 3`)**: encodes an `m`-qubit sequentialized circuit `c`
placed at offset `(k, ℓ)` with `k + m + ℓ = n` into a word in `𝒫_{2^n}*`. -/
def Enkl (n k l : ℕ) : Circ → WordP (2 ^ n)
  | .empty => []
  | .id1 => []
  | .Z => encodeZ n k l
  | .CZ => encodeCZ n k l
  | .H => encodeH n k l
  | .CH => encodeCH n k l
  | .swap => encodeSwap n k l
  | .seq c2 c1 => Enkl n k l c2 ++ Enkl n k l c1
  | .par c1 c2 =>
      let n1 := c1.arity?.getD 0
      let n2 := c2.arity?.getD 0
      Enkl n (k + n1) l c2 ++ Enkl n k (l + n2) c1

/-- Top-level `n`-qubit encoding `E(C) := E_{0,0}(C)` (Definition 8.2). -/
def En (n : ℕ) (c : Circ) : WordP (2 ^ n) := Enkl n 0 0 c

lemma Enkl_idN (n k l m : ℕ) : Enkl n k l (idN m) = [] := by
  induction m generalizing k l with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      rw [idN, Enkl, Enkl, ih]
      rfl

/-- `En n` is strictly invariant under `SeqEqv n` (hence well-defined on `QC_seq`, Section 6 & 8)! -/
theorem En_seqEqv_eq {n : ℕ} {c1 c2 : Circ} (h : SeqEqv n c1 c2) : En n c1 = En n c2 := by
  unfold En
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_cong _ _ ih1 ih2 => simp [Enkl, ih1, ih2]
  | id_left _ => simp [Enkl, Enkl_idN]
  | id_right _ => simp [Enkl, Enkl_idN]
  | seq_assoc _ _ _ => simp [Enkl, List.append_assoc]

/-- `En n` lifted cleanly to the quotient category `SeqCirc n` (`QC_seq`). -/
def EnSeq (n : ℕ) : SeqCirc n → WordP (2 ^ n) :=
  Quotient.lift (fun x => En n x.1) (fun _ _ h => En_seqEqv_eq h)

/-- Semantic preservation predicate for `En n` in the Gray-code basis:
`⟦En n c⟧ = conjGray n ⟦c⟧`. -/
def EnSoundAt (n : ℕ) : Prop :=
  ∀ c : Circ, HasType c n → GenP.evalWordP (En n c) = conjGray n (evalMat c n)

end Circ

end RealCliffordCH

end
