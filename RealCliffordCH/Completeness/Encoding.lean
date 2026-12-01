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

/-! ### Unconditional Proof of `EnSoundAt n` for ALL `n ≥ 3` -/

private lemma allBits_nodup (m : ℕ) : (allBits m).Nodup := by
  induction m with
  | zero => simp [allBits]
  | succ m ih =>
    simp only [allBits, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
            ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases hab

private lemma mem_allBits_iff {m : ℕ} {bs : List Bool} :
    bs ∈ allBits m ↔ bs.length = m := by
  constructor
  · exact allBits_length
  · intro hlen
    induction m generalizing bs with
    | zero =>
      cases bs with
      | nil => simp [allBits]
      | cons _ _ => simp at hlen
    | succ m ih =>
      cases bs with
      | nil => simp at hlen
      | cons b tl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [allBits, List.mem_append, List.mem_map]
        cases b
        · left; exact ⟨tl, ih hlen, rfl⟩
        · right; exact ⟨tl, ih hlen, rfl⟩

private def allPairs (k m : ℕ) : List (List Bool × List Bool) :=
  (allBits k).flatMap fun x => (allBits m).map fun y => (x, y)

private lemma mem_allPairs_iff {k m : ℕ} {p : List Bool × List Bool} :
    p ∈ allPairs k m ↔ p.1.length = k ∧ p.2.length = m := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, mem_allBits_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨hx, hy⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, rfl⟩

private lemma allPairs_nodup (k m : ℕ) : (allPairs k m).Nodup := by
  unfold allPairs
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => (allBits_nodup m).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (allBits_nodup k).pairwise_of_forall_ne ?_
  intro x1 _ x2 _ hne p hp1 hp2
  simp only [List.mem_map] at hp1 hp2
  rcases hp1 with ⟨y1, _, rfl⟩
  rcases hp2 with ⟨y2, _, heq⟩
  exact hne (Prod.mk.inj heq).1.symm

private lemma flatMap_allBits_map {k m : ℕ} {α : Type*} (f : List Bool → List Bool → α) :
    ((allBits k).flatMap fun x => (allBits m).map fun y => f x y) =
    (allPairs k m).map fun p => f p.1 p.2 := by
  simp only [allPairs, List.map_flatMap, List.map_map, Function.comp_def]

private lemma flatMap_allBits_ite_map {k m : ℕ} {α : Type*}
    (f : (x : List Bool) → x.length = k → List Bool → α)
    (g : List Bool × List Bool → α)
    (hfg : ∀ x (hx : x.length = k) y, y.length = m → f x hx y = g (x, y)) :
    ((allBits k).flatMap fun x => if hx : x.length = k then (allBits m).map fun y => f x hx y else []) =
    (allPairs k m).map g := by
  have hstep : ∀ x ∈ allBits k,
      (if hx : x.length = k then (allBits m).map fun y => f x hx y else []) =
      ((allBits m).map fun y => (x, y)).map g := by
    intro x hx
    have hxl : x.length = k := allBits_length hx
    simp only [hxl, ↓reduceDIte, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro y hy
    exact hfg x hxl y (allBits_length hy)
  rw [allPairs, List.map_flatMap]
  exact List.flatMap_congr hstep

private lemma flatMap_allBits_ite_single {k : ℕ} {α : Type*}
    (f : (x : List Bool) → x.length = k → α)
    (g : List Bool → α)
    (hfg : ∀ x (hx : x.length = k), f x hx = g x) :
    ((allBits k).flatMap fun x => if hx : x.length = k then [f x hx] else []) =
    (allBits k).map g := by
  have hmap : (allBits k).map g = (allBits k).flatMap fun x => [g x] := by
    induction (allBits k) with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [hmap]
  apply List.flatMap_congr
  intro x hx
  have hxl : x.length = k := allBits_length hx
  simp [hxl, hfg x hxl]

private lemma getD_append_left {α : Type*} {l1 l2 : List α} {i : ℕ} {d : α}
    (h : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private lemma getD_append_right {α : Type*} {l1 l2 : List α} {i : ℕ} {d : α}
    (h : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private lemma grayBits_grayIdx (n : ℕ) (bs : List Bool) (i : Fin n) :
    grayBits n (grayIdx n bs) i = bs.getD i.val false := by
  simp [grayIdx, grayBits_grayInv, listToFinBits]

private lemma grayBits_grayIdx_mk (n : ℕ) (bs : List Bool) (i : ℕ) (hi : i < n) :
    grayBits n (grayIdx n bs) ⟨i, hi⟩ = bs.getD i false :=
  grayBits_grayIdx n bs ⟨i, hi⟩

private lemma grayIdx_eq_iff {n : ℕ} {bs : List Bool} {a : Fin (2 ^ n)} :
    a = grayIdx n bs ↔ ∀ i : Fin n, grayBits n a i = bs.getD i.val false := by
  constructor
  · rintro rfl i; exact grayBits_grayIdx n bs i
  · intro h
    apply (grayEquiv n).injective
    funext i
    change grayBits n a i = grayBits n (grayIdx n bs) i
    rw [grayBits_grayIdx_mk, h i]

private lemma grayIdx_eq_iff_nat {n : ℕ} {bs : List Bool} {a : Fin (2 ^ n)} :
    a = grayIdx n bs ↔ ∀ i : ℕ, (hi : i < n) → grayBits n a ⟨i, hi⟩ = bs.getD i false := by
  rw [grayIdx_eq_iff]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

private def sliceList (n : ℕ) (f : Fin n → Bool) (lo len : ℕ) : List Bool :=
  (List.range len).map fun d => if h : lo + d < n then f ⟨lo + d, h⟩ else false

private lemma sliceList_length (n : ℕ) (f : Fin n → Bool) (lo len : ℕ) :
    (sliceList n f lo len).length = len := by
  simp [sliceList]

private lemma sliceList_getD {n lo len d : ℕ} (f : Fin n → Bool)
    (hd : d < len) (hbound : lo + d < n) :
    (sliceList n f lo len).getD d false = f ⟨lo + d, hbound⟩ := by
  simp [sliceList, List.getD_eq_getElem?_getD, hd, hbound]

private lemma sliceList0_getD {n len d : ℕ} (f : Fin n → Bool)
    (hd : d < len) (hbound : d < n) :
    (sliceList n f 0 len).getD d false = f ⟨d, hbound⟩ := by
  simpa using sliceList_getD (lo := 0) f hd (by omega)

private lemma eq_sliceList_of_getD {n lo len : ℕ} {f : Fin n → Bool} {xs : List Bool}
    (hlen : xs.length = len) (hbound : lo + len ≤ n)
    (hget : ∀ d : ℕ, (hd : d < len) → f ⟨lo + d, by omega⟩ = xs.getD d false) :
    xs = sliceList n f lo len := by
  apply List.ext_getElem
  · rw [hlen, sliceList_length]
  · intro d hd1 hd2
    have hd : d < len := hlen ▸ hd1
    have h1 : xs[d] = xs.getD d false := by simp [List.getD_eq_getElem?_getD, hd1]
    have h2 : (sliceList n f lo len)[d] = (sliceList n f lo len).getD d false := by
      simp [List.getD_eq_getElem?_getD, hd2]
    rw [h1, h2, sliceList_getD f hd (by omega), hget d hd]

private lemma eq_sliceList0_of_getD {n len : ℕ} {f : Fin n → Bool} {xs : List Bool}
    (hlen : xs.length = len) (hbound : len ≤ n)
    (hget : ∀ d : ℕ, (hd : d < len) → f ⟨d, by omega⟩ = xs.getD d false) :
    xs = sliceList n f 0 len :=
  eq_sliceList_of_getD (lo := 0) hlen (by omega) (fun d hd => by simpa using hget d hd)

/-! #### `binBits` / `QMat.kron` / `place` Exact Entry Formula -/

private lemma binBits_splitEquiv_left {n1 n2 : ℕ} (x : Fin (2 ^ (n1 + n2))) (i : Fin n1) :
    binBits (n1 + n2) x ⟨i.val, by omega⟩ = binBits n1 ((QMat.splitEquiv n1 n2).symm x).1 i := by
  simp only [binBits, QMat.splitEquiv, Equiv.coe_fn_symm_mk]
  have hsub : n1 + n2 - 1 - i.val = (n1 - 1 - i.val) + n2 := by omega
  generalize x.val = v
  rw [hsub, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.pow_add, Nat.mul_comm (2 ^ (n1 - 1 - i.val)) (2 ^ n2), ← Nat.div_div_eq_div_mul]

private lemma binBits_splitEquiv_right {n1 n2 : ℕ} (x : Fin (2 ^ (n1 + n2))) (j : Fin n2) :
    binBits (n1 + n2) x ⟨n1 + j.val, by omega⟩ = binBits n2 ((QMat.splitEquiv n1 n2).symm x).2 j := by
  simp only [binBits, QMat.splitEquiv, Equiv.coe_fn_symm_mk]
  have hsub : n1 + n2 - 1 - (n1 + j.val) = n2 - 1 - j.val := by omega
  have hlt : n2 - 1 - j.val < n2 := by omega
  rw [hsub, Nat.testBit_mod_two_pow]
  simp [hlt]

private lemma splitEquiv_fst_eq_iff {n1 n2 : ℕ} (u v : Fin (2 ^ (n1 + n2))) :
    ((QMat.splitEquiv n1 n2).symm u).1 = ((QMat.splitEquiv n1 n2).symm v).1 ↔
    ∀ i : Fin n1, binBits (n1 + n2) u ⟨i.val, by omega⟩ = binBits (n1 + n2) v ⟨i.val, by omega⟩ := by
  constructor
  · intro h i
    rw [binBits_splitEquiv_left, binBits_splitEquiv_left, h]
  · intro h
    apply (binEquiv n1).injective
    funext i
    change binBits n1 _ i = binBits n1 _ i
    rw [← binBits_splitEquiv_left, ← binBits_splitEquiv_left]
    exact h i

private lemma splitEquiv_snd_eq_iff {n1 n2 : ℕ} (u v : Fin (2 ^ (n1 + n2))) :
    ((QMat.splitEquiv n1 n2).symm u).2 = ((QMat.splitEquiv n1 n2).symm v).2 ↔
    ∀ j : Fin n2, binBits (n1 + n2) u ⟨n1 + j.val, by omega⟩ = binBits (n1 + n2) v ⟨n1 + j.val, by omega⟩ := by
  constructor
  · intro h j
    rw [binBits_splitEquiv_right, binBits_splitEquiv_right, h]
  · intro h
    apply (binEquiv n2).injective
    funext j
    change binBits n2 _ j = binBits n2 _ j
    rw [← binBits_splitEquiv_right, ← binBits_splitEquiv_right]
    exact h j

/-- Extract the `m`-qubit standard binary index on wires `[k, k + m)` from `f : Fin n → Bool`. -/
def extractSlice (n k m : ℕ) (hkm : k + m ≤ n) (f : Fin n → Bool) : Fin (2 ^ m) :=
  binInv m fun q : Fin m => f ⟨k + q.val, by omega⟩

private lemma binBits_extractSlice {n k m : ℕ} (hkm : k + m ≤ n) (f : Fin n → Bool) (q : Fin m) :
    binBits m (extractSlice n k m hkm f) q = f ⟨k + q.val, by omega⟩ := by
  simp [extractSlice, binBits_binInv]

private lemma binBits_cast {m n : ℕ} (h : m = n) (u : Fin (2 ^ n)) (i : Fin m) :
    binBits m ⟨u.val, h.symm ▸ u.isLt⟩ i = binBits n u ⟨i.val, h ▸ i.isLt⟩ := by
  subst h; rfl

theorem evalMat_place_apply {n k m l : ℕ} (hkl : k + m + l = n) {c : Circ} (hc : HasType c m)
    (u v : Fin (2 ^ n)) :
    evalMat (place n k m c) n u v =
      if ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + m) → binBits n u p = binBits n v p then
        evalMat c m (extractSlice n k m (by omega) (binBits n u))
                    (extractSlice n k m (by omega) (binBits n v))
      else 0 := by
  have hl : n - k - m = l := by omega
  unfold place
  rw [hl]
  have hp1 : HasType (.par (idN k) c) (k + m) := .par (hasType_idN k) hc
  have hp2 : HasType (.par (.par (idN k) c) (idN l)) (k + m + l) := .par hp1 (hasType_idN l)
  have heval : evalMat (.par (.par (idN k) c) (idN l)) n =
      QMat.ofArity (k + m + l) n (QMat.kron (QMat.kron (1 : QMat k) (evalMat c m)) (1 : QMat l)) := by
    have h1 : evalMat (.par (idN k) c) (k + m) = QMat.kron (1 : QMat k) (evalMat c m) := by
      rw [evalMat_par (hasType_idN k) hc, evalMat_idN]
    have h2 : evalMat (.par (.par (idN k) c) (idN l)) (k + m + l) =
        QMat.kron (QMat.kron (1 : QMat k) (evalMat c m)) (1 : QMat l) := by
      rw [evalMat_par hp1 (hasType_idN l), h1, evalMat_idN]
    subst hkl
    simpa [QMat.ofArity_self] using h2
  rw [heval, QMat.ofArity_apply hkl, QMat.kron_apply, QMat.kron_apply]
  set u' : Fin (2 ^ (k + m + l)) := ⟨u.val, hkl.symm ▸ u.isLt⟩
  set v' : Fin (2 ^ (k + m + l)) := ⟨v.val, hkl.symm ▸ v.isLt⟩
  set u12 := ((QMat.splitEquiv (k + m) l).symm u').1
  set v12 := ((QMat.splitEquiv (k + m) l).symm v').1
  set u3 := ((QMat.splitEquiv (k + m) l).symm u').2
  set v3 := ((QMat.splitEquiv (k + m) l).symm v').2
  set u1 := ((QMat.splitEquiv k m).symm u12).1
  set v1 := ((QMat.splitEquiv k m).symm v12).1
  set u2 := ((QMat.splitEquiv k m).symm u12).2
  set v2 := ((QMat.splitEquiv k m).symm v12).2
  have hu2_eq : u2 = extractSlice n k m (by omega) (binBits n u) := by
    apply (binEquiv m).injective
    funext q
    change binBits m u2 q = binBits m (extractSlice n k m (by omega) (binBits n u)) q
    rw [binBits_extractSlice, ← binBits_splitEquiv_right u12 q,
      ← binBits_splitEquiv_left u' ⟨k + q.val, by omega⟩, binBits_cast hkl u]
  have hv2_eq : v2 = extractSlice n k m (by omega) (binBits n v) := by
    apply (binEquiv m).injective
    funext q
    change binBits m v2 q = binBits m (extractSlice n k m (by omega) (binBits n v)) q
    rw [binBits_extractSlice, ← binBits_splitEquiv_right v12 q,
      ← binBits_splitEquiv_left v' ⟨k + q.val, by omega⟩, binBits_cast hkl v]
  have h1_iff : u1 = v1 ↔ ∀ p : Fin n, p.val < k → binBits n u p = binBits n v p := by
    rw [splitEquiv_fst_eq_iff]
    constructor
    · intro h p hp
      have h0 := h ⟨p.val, hp⟩
      rw [← binBits_splitEquiv_left u' ⟨p.val, by omega⟩,
          ← binBits_splitEquiv_left v' ⟨p.val, by omega⟩,
          binBits_cast hkl u, binBits_cast hkl v] at h0
      exact h0
    · intro h i
      rw [← binBits_splitEquiv_left u' ⟨i.val, by omega⟩,
          ← binBits_splitEquiv_left v' ⟨i.val, by omega⟩,
          binBits_cast hkl u, binBits_cast hkl v]
      exact h ⟨i.val, by omega⟩ i.isLt
  have h3_iff : u3 = v3 ↔ ∀ p : Fin n, k + m ≤ p.val → binBits n u p = binBits n v p := by
    rw [splitEquiv_snd_eq_iff]
    constructor
    · intro h p hp
      have h0 := h ⟨p.val - (k + m), by omega⟩
      have heq : k + m + (p.val - (k + m)) = p.val := by omega
      have hfin : (⟨k + m + (p.val - (k + m)), by omega⟩ : Fin (k + m + l)) = ⟨p.val, by omega⟩ :=
        Fin.ext heq
      rw [hfin, binBits_cast hkl u, binBits_cast hkl v] at h0
      exact h0
    · intro h j
      rw [binBits_cast hkl u, binBits_cast hkl v]
      exact h ⟨k + m + j.val, by omega⟩ (by dsimp only; omega)
  have hcond_iff : (u1 = v1 ∧ u3 = v3) ↔
      (∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + m) → binBits n u p = binBits n v p) := by
    rw [h1_iff, h3_iff]
    constructor
    · rintro ⟨h1, h3⟩ p hp
      by_cases hlt : p.val < k
      · exact h1 p hlt
      · exact h3 p (by omega)
    · intro h
      exact ⟨fun p hp => h p (by omega), fun p hp => h p (by omega)⟩
  simp only [Matrix.one_apply]
  by_cases hcond : ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + m) → binBits n u p = binBits n v p
  · obtain ⟨h1, h3⟩ := hcond_iff.mpr hcond
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    simp [h1, h3, hu2_eq, hv2_eq]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hnot : ¬(u1 = v1 ∧ u3 = v3) := fun h => hcond (hcond_iff.mp h)
    by_cases h1 : u1 = v1
    · have h3 : u3 ≠ v3 := fun h3 => hnot ⟨h1, h3⟩
      simp [h1, h3]
    · simp [h1]

theorem conjGray_evalMat_place {n k m l : ℕ} (hkl : k + m + l = n) {c : Circ} (hc : HasType c m)
    (a b : Fin (2 ^ n)) :
    conjGray n (evalMat (place n k m c) n) a b =
      if ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + m) → grayBits n a p = grayBits n b p then
        evalMat c m (extractSlice n k m (by omega) (grayBits n a))
                    (extractSlice n k m (by omega) (grayBits n b))
      else 0 := by
  have hba : binBits n (grayToBin n a) = grayBits n a := by
    simp [grayToBin, binEquiv, grayEquiv, binBits_binInv]
  have hbb : binBits n (grayToBin n b) = grayBits n b := by
    simp [grayToBin, binEquiv, grayEquiv, binBits_binInv]
  simpa [conjGray, hba, hbb] using evalMat_place_apply hkl hc (grayToBin n a) (grayToBin n b)

/-! #### General `n`-Qubit PROP Lemmas for `place` -/

private lemma prop_idN_add (a b : ℕ) : PROPEqv (a + b) (idN (a + b)) (.par (idN a) (idN b)) := by
  induction b with
  | zero => exact PROPEqv.symm (.empty_right (hasType_idN a))
  | succ b ih =>
    have hstep : PROPEqv ((a + b) + 1) (.par (idN (a + b)) .id1) (.par (.par (idN a) (idN b)) .id1) :=
      .par_cong ih (.refl .id1)
    exact .trans hstep (.par_assoc (hasType_idN a) (hasType_idN b) .id1)

private lemma prop_place_empty {n k : ℕ} (hk : k ≤ n) :
    PROPEqv n (place n k 0 .empty) (idN n) := by
  unfold place
  have h0 : n - k - 0 = n - k := by omega
  rw [h0]
  have h1 : PROPEqv (k + 0) (.par (idN k) .empty) (idN k) := .empty_right (hasType_idN k)
  have h2 : PROPEqv (k + (n - k)) (.par (.par (idN k) .empty) (idN (n - k)))
      (.par (idN k) (idN (n - k))) := .par_cong h1 (.refl (hasType_idN (n - k)))
  have h3 : PROPEqv (k + (n - k)) (.par (idN k) (idN (n - k))) (idN (k + (n - k))) :=
    (prop_idN_add k (n - k)).symm
  have hnat : k + (n - k) = n := by omega
  have hcomb := PROPEqv.trans h2 h3
  exact Eq.ndrec (motive := fun m => PROPEqv m (.par (.par (idN k) .empty) (idN (n - k))) (idN m)) hcomb hnat

private lemma prop_place_id1 {n k : ℕ} (hk : k + 1 ≤ n) :
    PROPEqv n (place n k 1 .id1) (idN n) := by
  unfold place
  have h1 : PROPEqv (k + 1) (.par (idN k) .id1) (idN (k + 1)) := .refl (.par (hasType_idN k) .id1)
  have h2 : PROPEqv ((k + 1) + (n - k - 1)) (.par (.par (idN k) .id1) (idN (n - k - 1)))
      (idN ((k + 1) + (n - k - 1))) :=
    (prop_idN_add (k + 1) (n - k - 1)).symm
  have hnat : (k + 1) + (n - k - 1) = n := by omega
  exact Eq.ndrec (motive := fun m => PROPEqv m (.par (.par (idN k) .id1) (idN (n - k - 1))) (idN m)) h2 hnat

private lemma prop_place_seq {n k m : ℕ} {c1 c2 : Circ} (h1 : HasType c1 m) (h2 : HasType c2 m)
    (hkm : k + m ≤ n) :
    PROPEqv n (.seq (place n k m c2) (place n k m c1)) (place n k m (.seq c2 c1)) := by
  unfold place
  have hm1 : PROPEqv (k + m) (.par (idN k) (.seq c2 c1))
      (.seq (.par (idN k) c2) (.par (idN k) c1)) :=
    .trans (.par_cong (.symm (.id_left (hasType_idN k))) (.refl (.seq h2 h1)))
           (.interchange (hasType_idN k) (hasType_idN k) h1 h2)
  have hleft := PROPEqv.par_cong hm1 (.symm (.id_left (hasType_idN (n - k - m))))
  have hint := PROPEqv.interchange (.par (hasType_idN k) h1) (.par (hasType_idN k) h2)
    (hasType_idN (n - k - m)) (hasType_idN (n - k - m))
  have hnat : k + m + (n - k - m) = n := by omega
  have hcomb := (PROPEqv.trans hleft hint).symm
  exact Eq.ndrec (motive := fun r => PROPEqv r _ _) hcomb hnat

private lemma prop_place_par {n k n1 n2 l : ℕ} (hkl : k + (n1 + n2) + l = n)
    {c1 c2 : Circ} (h1 : HasType c1 n1) (h2 : HasType c2 n2) :
    PROPEqv n (.seq (place n (k + n1) n2 c2) (place n k n1 c1))
              (place n k (n1 + n2) (.par c1 c2)) := by
  have hl1 : n - (k + n1) - n2 = l := by omega
  have hl2 : n - k - n1 = n2 + l := by omega
  have hl3 : n - k - (n1 + n2) = l := by omega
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
  have hn_a : k + n1 + n2 + l = n := by omega
  have hn_b : k + n1 + (n2 + l) = n := by omega
  exact .trans (.seq_cong (hn_b ▸ hL2) (hn_a ▸ hL1)) (hkl ▸ hSeq)

private lemma prop_place_full {n : ℕ} {c : Circ} (hc : HasType c n) :
    PROPEqv n (place n 0 n c) c := by
  unfold place
  have hsub : n - 0 - n = 0 := by omega
  rw [hsub]
  have h1 : PROPEqv (0 + n) (.par (.par .empty c) .empty) (.par .empty c) :=
    .empty_right (.par .empty hc)
  have h1' : PROPEqv n (.par (.par .empty c) .empty) (.par .empty c) := by
    simpa [Nat.zero_add] using h1
  exact .trans h1' (.empty_left hc)

/-! #### Unified Disjoint-Block Product Lemma for `GenP.evalWordP` -/

private def genPMat {N : ℕ} (g : GenP N) : NMat N := GenP.evalWordP [g]

private lemma evalWordP_cons {N : ℕ} (g : GenP N) (ws : WordP N) :
    GenP.evalWordP (g :: ws) = genPMat g * GenP.evalWordP ws := by
  simpa [genPMat] using GenP.evalWordP_append [g] ws

private lemma matNeg_mul_apply {N : ℕ} (p : Fin N) (M : NMat N) (i j : Fin N) :
    ((GenG.neg p).toMat * M) i j = if i = p then -(M i j) else M i j := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin N, (GenG.neg p).toMat i k * M k j =
      if k = i then (if i = p then -1 else 1) * M i j else 0 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [GenG.toMat]
    · simp [GenG.toMat, hki, Ne.symm hki]
  simp_rw [hterm]
  simp

private lemma matH_mul_apply {N : ℕ} (p q : Fin N) (hpq : p ≠ q) (M : NMat N) (i j : Fin N) :
    ((GenG.H p q hpq).toMat * M) i j =
      if i = p then QSqrt2.invSqrt2 * (M p j + M q j)
      else if i = q then QSqrt2.invSqrt2 * (M p j - M q j)
      else M i j := by
  rw [Matrix.mul_apply]
  by_cases hip : i = p
  · subst hip
    have hterm : ∀ k : Fin N, (GenG.H i q hpq).toMat i k * M k j =
        (if k = i then QSqrt2.invSqrt2 * M i j else 0) +
        (if k = q then QSqrt2.invSqrt2 * M q j else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [GenG.toMat, hpq]
      · by_cases hkq : k = q
        · subst hkq; simp [GenG.toMat, hpq, hpq.symm]
        · simp [GenG.toMat, hpq, hki, hkq, Ne.symm hki]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_add]
  · by_cases hiq : i = q
    · subst hiq
      have hterm : ∀ k : Fin N, (GenG.H p i hpq).toMat i k * M k j =
          (if k = p then QSqrt2.invSqrt2 * M p j else 0) +
          (if k = i then -(QSqrt2.invSqrt2 * M i j) else 0) := by
        intro k
        by_cases hkp : k = p
        · subst hkp; simp [GenG.toMat, hpq, hpq.symm]
        · by_cases hki : k = i
          · subst hki; simp [GenG.toMat, hpq.symm]
          · simp [GenG.toMat, hpq.symm, hkp, hki, Ne.symm hki]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hip, ↓reduceIte]
      ring
    · have hterm : ∀ k : Fin N, (GenG.H p q hpq).toMat i k * M k j = if k = i then M i j else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [GenG.toMat, hip, hiq]
        · simp [GenG.toMat, hip, hiq, hki, Ne.symm hki]
      simp_rw [hterm]
      simp [hip, hiq]

private lemma matH_apply_of_ne {N : ℕ} {r s : Fin N} (hrs : r ≠ s) {a b : Fin N}
    (har : a ≠ r) (has : a ≠ s) :
    (GenG.H r s hrs).toMat a b = if a = b then 1 else 0 := by
  simp [GenG.toMat, har, has]

private lemma genPMat_negNeg_apply {N : ℕ} (p q : Fin N) (hpq : p ≠ q) (a b : Fin N) :
    genPMat (.negNeg p q) a b =
      if a = b then (if a = p ∨ a = q then (-1 : QSqrt2) else 1) else 0 := by
  simp only [genPMat, GenP.evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil,
    GenP.toWordG, List.append_nil, GenG.evalWord, Matrix.mul_one]
  rw [matNeg_mul_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hap : a = p
    · subst hap; simp [GenG.toMat, hpq]
    · by_cases haq : a = q
      · subst haq; simp [GenG.toMat, hap]
      · simp [GenG.toMat, hap, haq]
  · simp [GenG.toMat, hab]

private lemma genPMat_negX_apply {N : ℕ} (c p q : Fin N) (hpq : p ≠ q) (a b : Fin N) :
    genPMat (.negX c p q hpq) a b =
      (if a = c then (-1 : QSqrt2) else 1) * (GenG.X p q hpq).toMat a b := by
  simp only [genPMat, GenP.evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil,
    GenP.toWordG, List.append_nil, GenG.evalWord, Matrix.mul_one]
  rw [matNeg_mul_apply]
  split_ifs <;> ring

private lemma genPMat_HH_apply {N : ℕ} (p q r s : Fin N)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (a b : Fin N) :
    genPMat (.HH p q r s hpq hrs) a b =
      if a = p ∨ a = q then (GenG.H p q hpq).toMat a b
      else if a = r ∨ a = s then (GenG.H r s hrs).toMat a b
      else (1 : NMat N) a b := by
  simp only [genPMat, GenP.evalWordP, GenP.evalWord, GenP.embed_cons, GenP.embed_nil,
    GenP.toWordG, List.append_nil, GenG.evalWord, Matrix.mul_one]
  rw [matH_mul_apply]
  by_cases hap : a = p
  · subst hap
    simp only [true_or, ↓reduceIte]
    rw [matH_apply_of_ne hrs hpr hps, matH_apply_of_ne hrs hqr hqs]
    by_cases hbp : a = b
    · subst hbp; simp [GenG.toMat, hpq, hpq.symm]
    · by_cases hbq : q = b
      · subst hbq; simp [GenG.toMat, hpq, hpq.symm]
      · simp [GenG.toMat, hbp, hbq, Ne.symm hbp, Ne.symm hbq]
  · by_cases haq : a = q
    · subst haq
      simp only [or_true, ↓reduceIte, hap]
      rw [matH_apply_of_ne hrs hpr hps, matH_apply_of_ne hrs hqr hqs]
      by_cases hbp : p = b
      · subst hbp; simp [GenG.toMat, hpq, hpq.symm]
      · by_cases hbq : a = b
        · subst hbq; simp [GenG.toMat, hpq, hpq.symm]
        · simp [GenG.toMat, hbp, hbq, Ne.symm hbp, Ne.symm hbq]
    · by_cases har : a = r
      · subst har; simp [hap, haq]
      · by_cases has : a = s
        · subst has; simp [hap, haq, har]
        · simp [hap, haq, har, has, matH_apply_of_ne hrs har has, Matrix.one_apply]

private theorem evalWordP_disjoint_blocks {N : ℕ} {α : Type*} (L : List α) (f : α → GenP N)
    (supp : α → Fin N → Prop)
    (hnd : L.Nodup)
    (hloc : ∀ t ∈ L, ∀ a b : Fin N, ¬(supp t a ∧ supp t b) → genPMat (f t) a b = (1 : NMat N) a b)
    (hdisj : ∀ t1 ∈ L, ∀ t2 ∈ L, t1 ≠ t2 → ∀ a : Fin N, ¬(supp t1 a ∧ supp t2 a)) :
    ∀ a b : Fin N,
      (∀ t ∈ L, supp t a → GenP.evalWordP (L.map f) a b = genPMat (f t) a b) ∧
      ((∀ t ∈ L, ¬ supp t a) → GenP.evalWordP (L.map f) a b = (1 : NMat N) a b) := by
  induction L with
  | nil =>
    intro a b
    exact ⟨(fun _ ht => by cases ht), fun _ => rfl⟩
  | cons t0 ts ih =>
    rw [List.nodup_cons] at hnd
    have hloc_ts : ∀ t ∈ ts, ∀ a b, ¬(supp t a ∧ supp t b) → genPMat (f t) a b = (1 : NMat N) a b :=
      fun t ht => hloc t (List.mem_cons_of_mem _ ht)
    have hdisj_ts : ∀ t1 ∈ ts, ∀ t2 ∈ ts, t1 ≠ t2 → ∀ a, ¬(supp t1 a ∧ supp t2 a) :=
      fun t1 h1 t2 h2 => hdisj t1 (List.mem_cons_of_mem _ h1) t2 (List.mem_cons_of_mem _ h2)
    have hih := ih hnd.2 hloc_ts hdisj_ts
    intro a b
    rw [List.map_cons, evalWordP_cons, Matrix.mul_apply]
    by_cases ha0 : supp t0 a
    · have hsum : ∑ z : Fin N, genPMat (f t0) a z * GenP.evalWordP (ts.map f) z b =
          genPMat (f t0) a b := by
        have hterm : ∀ z : Fin N,
            genPMat (f t0) a z * GenP.evalWordP (ts.map f) z b =
            if z = b then genPMat (f t0) a b else 0 := by
          intro z
          by_cases hz0 : supp t0 z
          · have hnot_ts : ∀ t ∈ ts, ¬ supp t z := fun t ht htz =>
              hdisj t0 (List.mem_cons_self ..) t (List.mem_cons_of_mem _ ht)
                (fun heq => hnd.1 (heq ▸ ht)) z ⟨hz0, htz⟩
            rw [(hih z b).2 hnot_ts]
            by_cases hzb : z = b
            · subst hzb; simp
            · simp [hzb]
          · have haz : a ≠ z := fun heq => hz0 (heq ▸ ha0)
            have h0 : genPMat (f t0) a z = 0 := by
              rw [hloc t0 (List.mem_cons_self ..) a z (fun h => hz0 h.2)]
              simp [haz]
            by_cases hzb : z = b
            · subst hzb; simp [h0]
            · simp [h0, hzb]
        simp_rw [hterm]
        simp
      rw [hsum]
      refine ⟨fun t ht hta => ?_, fun hall => absurd ha0 (hall t0 (List.mem_cons_self ..))⟩
      rcases List.mem_cons.mp ht with rfl | hts
      · rfl
      · exact absurd ⟨ha0, hta⟩ (hdisj t0 (List.mem_cons_self ..) t (List.mem_cons_of_mem _ hts)
          (fun heq => hnd.1 (heq ▸ hts)) a)
    · have hsum : ∑ z : Fin N, genPMat (f t0) a z * GenP.evalWordP (ts.map f) z b =
          GenP.evalWordP (ts.map f) a b := by
        have hterm : ∀ z : Fin N,
            genPMat (f t0) a z * GenP.evalWordP (ts.map f) z b =
            if z = a then GenP.evalWordP (ts.map f) a b else 0 := by
          intro z
          rw [hloc t0 (List.mem_cons_self ..) a z (fun h => ha0 h.1)]
          by_cases hza : z = a
          · subst hza; simp
          · simp [Ne.symm hza, hza]
        simp_rw [hterm]
        simp
      rw [hsum]
      refine ⟨fun t ht hta => ?_, fun hall => (hih a b).2 (fun t ht => hall t (List.mem_cons_of_mem _ ht))⟩
      rcases List.mem_cons.mp ht with rfl | hts
      · exact absurd hta ha0
      · exact (hih a b).1 t hts hta

private lemma mat_mul_monomial {N : ℕ} (M B : NMat N) (i j t : Fin N) (c : QSqrt2)
    (hM : ∀ z : Fin N, M i z = if z = t then c else 0) :
    (M * B) i j = c * B t j := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z : Fin N, M i z * B z j = if z = t then c * B t j else 0 := by
    intro z
    rw [hM z]
    split_ifs with hz
    · subst hz; rfl
    · simp
  simp_rw [hterm]
  simp

/-! #### Soundness of the 5 Elementary Gate Encodings (`Z`, `CZ`, `H`, `CH`, `swap`) -/

private lemma evalMat_Z_apply (u v : Fin (2 ^ 1)) :
    evalMat .Z 1 u v = if u = v then (if binBits 1 u 0 then (-1 : QSqrt2) else 1) else 0 := by
  fin_cases u <;> fin_cases v <;> simp [evalMat, QMat.matZ, binBits]

private lemma evalMat_CZ_apply (u v : Fin (2 ^ 2)) :
    evalMat .CZ 2 u v = if u = v then (if binBits 2 u 0 && binBits 2 u 1 then (-1 : QSqrt2) else 1) else 0 := by
  fin_cases u <;> fin_cases v <;> simp [evalMat, QMat.matCZ, binBits, Nat.testBit]

private lemma encodeZ_sound {n k l : ℕ} (hn : 3 ≤ n) (hkl : k + 1 + l = n) :
    GenP.evalWordP (encodeZ n k l) = conjGray n (evalMat (place n k 1 .Z) n) := by
  apply Matrix.ext; intro a b
  rw [conjGray_evalMat_place hkl .Z a b]
  have hrhs : (if ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 1) → grayBits n a p = grayBits n b p then
        evalMat .Z 1 (extractSlice n k 1 (by omega) (grayBits n a))
                     (extractSlice n k 1 (by omega) (grayBits n b))
      else 0) =
      if a = b then (if grayBits n a ⟨k, by omega⟩ then (-1 : QSqrt2) else 1) else 0 := by
    rw [evalMat_Z_apply, binBits_extractSlice]
    simp only [Fin.val_zero, Nat.add_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      by_cases hall : ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 1) → grayBits n a p = grayBits n b p
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        by_cases heq : extractSlice n k 1 (by omega) (grayBits n a) =
                       extractSlice n k 1 (by omega) (grayBits n b)
        · exfalso; apply hab; apply (grayEquiv n).injective; funext p
          change grayBits n a p = grayBits n b p
          by_cases hpk : p.val = k
          · have h0 := congrFun (congrArg (binBits 1) heq) 0
            rw [binBits_extractSlice, binBits_extractSlice] at h0
            have hpeq : p = ⟨k, by omega⟩ := Fin.ext hpk
            simpa [hpeq] using h0
          · exact hall p (by omega)
        · simp only [heq, ↓reduceIte]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
  rw [hrhs]
  unfold encodeZ
  by_cases hl1 : l ≥ 1
  · simp only [hl1, ↓reduceIte]
    rw [flatMap_allBits_map]
    let f : List Bool × List Bool → GenP (2 ^ n) := fun p =>
      .negNeg (grayIdx n (p.1 ++ [true, false] ++ p.2)) (grayIdx n (p.1 ++ [true, true] ++ p.2))
    let supp : List Bool × List Bool → Fin (2 ^ n) → Prop := fun p x =>
      (∀ i : ℕ, (hi : i < k) → grayBits n x ⟨i, by omega⟩ = p.1.getD i false) ∧
      grayBits n x ⟨k, by omega⟩ = true ∧
      (∀ j : ℕ, (hj : j < l - 1) → grayBits n x ⟨k + 2 + j, by omega⟩ = p.2.getD j false)
    have hloc : ∀ p ∈ allPairs k (l - 1), ∀ u v : Fin (2 ^ n),
        ¬(supp p u ∧ supp p v) → genPMat (f p) u v = (1 : NMat (2 ^ n)) u v := by
      intro p hp u v hnot
      obtain ⟨hp1, hp2⟩ := mem_allPairs_iff.mp hp
      have hne : grayIdx n (p.1 ++ [true, false] ++ p.2) ≠ grayIdx n (p.1 ++ [true, true] ++ p.2) :=
        grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_negNeg_apply _ _ hne]
      by_cases huv : u = v
      · subst huv
        have hnu : ¬ supp p u := fun h => hnot ⟨h, h⟩
        have h1 : u ≠ grayIdx n (p.1 ++ [true, false] ++ p.2) := by
          intro hu; apply hnu; rw [grayIdx_eq_iff_nat] at hu
          refine ⟨fun i hi => by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
            by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
            fun j hj => by rw [hu, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
        have h2 : u ≠ grayIdx n (p.1 ++ [true, true] ++ p.2) := by
          intro hu; apply hnu; rw [grayIdx_eq_iff_nat] at hu
          refine ⟨fun i hi => by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
            by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
            fun j hj => by rw [hu, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
        simp only [h1, h2, or_self, ↓reduceIte, Matrix.one_apply]
      · simp [huv]
    have hdisj : ∀ p1 ∈ allPairs k (l - 1), ∀ p2 ∈ allPairs k (l - 1), p1 ≠ p2 →
        ∀ u : Fin (2 ^ n), ¬(supp p1 u ∧ supp p2 u) := by
      intro p1 h1 p2 h2 hne u ⟨hs1, hs2⟩
      obtain ⟨h1a, h1b⟩ := mem_allPairs_iff.mp h1
      obtain ⟨h2a, h2b⟩ := mem_allPairs_iff.mp h2
      apply hne; apply Prod.ext
      · rw [eq_sliceList0_of_getD h1a (by omega) hs1.1, eq_sliceList0_of_getD h2a (by omega) hs2.1]
      · rw [eq_sliceList_of_getD h1b (by omega) hs1.2.2, eq_sliceList_of_getD h2b (by omega) hs2.2.2]
    have hblk := evalWordP_disjoint_blocks (allPairs k (l - 1)) f supp (allPairs_nodup k (l - 1)) hloc hdisj a b
    by_cases hbit : grayBits n a ⟨k, by omega⟩ = true
    · set p0 : List Bool × List Bool :=
        (sliceList n (grayBits n a) 0 k, sliceList n (grayBits n a) (k + 2) (l - 1))
      have hp0_mem : p0 ∈ allPairs k (l - 1) := by
        rw [mem_allPairs_iff]; exact ⟨sliceList_length .., sliceList_length ..⟩
      have hp0_supp : supp p0 a := by
        refine ⟨fun i hi => by simpa [p0] using (sliceList0_getD (grayBits n a) hi (by omega)).symm,
          hbit,
          fun j hj => by simpa [p0] using (sliceList_getD (grayBits n a) hj (by omega)).symm⟩
      rw [hblk.1 p0 hp0_mem hp0_supp]
      have hp1 : p0.1.length = k := sliceList_length ..
      have hne : grayIdx n (p0.1 ++ [true, false] ++ p0.2) ≠ grayIdx n (p0.1 ++ [true, true] ++ p0.2) :=
        grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_negNeg_apply _ _ hne]
      have ha_in : a = grayIdx n (p0.1 ++ [true, false] ++ p0.2) ∨ a = grayIdx n (p0.1 ++ [true, true] ++ p0.2) := by
        cases hbk1 : grayBits n a ⟨k + 1, by omega⟩
        · left; rw [grayIdx_eq_iff]; intro i
          by_cases hi1 : i.val < k
          · rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega), hp0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k
            · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi2
              rw [hi', hbit, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
            · by_cases hi3 : i.val = k + 1
              · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext hi3
                rw [hi', hbk1, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
              · have hj : i.val - (k + 2) < l - 1 := by omega
                have hi' : i = ⟨k + 2 + (i.val - (k + 2)), by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1]; simp only [List.length_cons, List.length_nil]
                have htmp := hp0_supp.2.2 (i.val - (k + 2)) hj; rw [← hi'] at htmp; exact htmp
        · right; rw [grayIdx_eq_iff]; intro i
          by_cases hi1 : i.val < k
          · rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega), hp0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k
            · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi2
              rw [hi', hbit, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
            · by_cases hi3 : i.val = k + 1
              · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext hi3
                rw [hi', hbk1, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
              · have hj : i.val - (k + 2) < l - 1 := by omega
                have hi' : i = ⟨k + 2 + (i.val - (k + 2)), by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1]; simp only [List.length_cons, List.length_nil]
                have htmp := hp0_supp.2.2 (i.val - (k + 2)) hj; rw [← hi'] at htmp; exact htmp
      simp only [hbit, ha_in, ↓reduceIte]
    · have hnot : ∀ p ∈ allPairs k (l - 1), ¬ supp p a := fun _ _ hs => hbit hs.2.1
      rw [hblk.2 hnot]
      simp [Matrix.one_apply, hbit]
  · simp only [hl1, ↓reduceIte]
    -- l = 0, so k = n - 1 ≥ 2
    have hl0 : l = 0 := by omega
    have hk2 : 2 ≤ k := by omega
    let f : List Bool → GenP (2 ^ n) := fun x =>
      .negNeg (grayIdx n (x ++ [false, true])) (grayIdx n (x ++ [true, true]))
    let supp : List Bool → Fin (2 ^ n) → Prop := fun x u =>
      (∀ i : ℕ, (hi : i < k - 1) → grayBits n u ⟨i, by omega⟩ = x.getD i false) ∧
      grayBits n u ⟨k, by omega⟩ = true
    have hloc : ∀ x ∈ allBits (k - 1), ∀ u v : Fin (2 ^ n),
        ¬(supp x u ∧ supp x v) → genPMat (f x) u v = (1 : NMat (2 ^ n)) u v := by
      intro x hx u v hnot
      have hxl : x.length = k - 1 := allBits_length hx
      have hne : grayIdx n (x ++ [false, true]) ≠ grayIdx n (x ++ [true, true]) :=
        grayIdx_ne_of_diff (pos := k - 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hxl])
      rw [genPMat_negNeg_apply _ _ hne]
      by_cases huv : u = v
      · subst huv
        have hnu : ¬ supp x u := fun h => hnot ⟨h, h⟩
        have h1 : u ≠ grayIdx n (x ++ [false, true]) := by
          intro hu; apply hnu; rw [grayIdx_eq_iff_nat] at hu
          refine ⟨fun i hi => by rw [hu, getD_append_left (by omega)],
            by rw [hu, getD_append_right (by omega), hxl]; have hs : k - (k - 1) = 1 := (by omega); simp [hs]⟩
        have h2 : u ≠ grayIdx n (x ++ [true, true]) := by
          intro hu; apply hnu; rw [grayIdx_eq_iff_nat] at hu
          refine ⟨fun i hi => by rw [hu, getD_append_left (by omega)],
            by rw [hu, getD_append_right (by omega), hxl]; have hs : k - (k - 1) = 1 := (by omega); simp [hs]⟩
        simp only [h1, h2, or_self, ↓reduceIte, Matrix.one_apply]
      · simp [huv]
    have hdisj : ∀ x1 ∈ allBits (k - 1), ∀ x2 ∈ allBits (k - 1), x1 ≠ x2 →
        ∀ u : Fin (2 ^ n), ¬(supp x1 u ∧ supp x2 u) := by
      intro x1 h1 x2 h2 hne u ⟨hs1, hs2⟩
      apply hne
      rw [eq_sliceList0_of_getD (allBits_length h1) (by omega) hs1.1,
          eq_sliceList0_of_getD (allBits_length h2) (by omega) hs2.1]
    have hblk := evalWordP_disjoint_blocks (allBits (k - 1)) f supp (allBits_nodup (k - 1)) hloc hdisj a b
    by_cases hbit : grayBits n a ⟨k, by omega⟩ = true
    · set x0 := sliceList n (grayBits n a) 0 (k - 1)
      have hx0_mem : x0 ∈ allBits (k - 1) := mem_allBits_iff.mpr (sliceList_length ..)
      have hx0_supp : supp x0 a :=
        ⟨fun i hi => by simpa [x0] using (sliceList0_getD (grayBits n a) hi (by omega)).symm, hbit⟩
      rw [hblk.1 x0 hx0_mem hx0_supp]
      have hxl : x0.length = k - 1 := sliceList_length ..
      have hne : grayIdx n (x0 ++ [false, true]) ≠ grayIdx n (x0 ++ [true, true]) :=
        grayIdx_ne_of_diff (pos := k - 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hxl])
      rw [genPMat_negNeg_apply _ _ hne]
      have ha_in : a = grayIdx n (x0 ++ [false, true]) ∨ a = grayIdx n (x0 ++ [true, true]) := by
        cases hbm : grayBits n a ⟨k - 1, by omega⟩
        · left; rw [grayIdx_eq_iff]; intro i
          by_cases hi1 : i.val < k - 1
          · rw [getD_append_left (by omega), hx0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k - 1
            · have hi' : i = ⟨k - 1, by omega⟩ := Fin.ext hi2
              rw [hi', hbm, getD_append_right (by dsimp only; omega)]; simp [hxl]
            · have hi' : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hi', hbit, getD_append_right (by dsimp only; omega), hxl]
              have hs : k - (k - 1) = 1 := (by omega); simp [hs]
        · right; rw [grayIdx_eq_iff]; intro i
          by_cases hi1 : i.val < k - 1
          · rw [getD_append_left (by omega), hx0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k - 1
            · have hi' : i = ⟨k - 1, by omega⟩ := Fin.ext hi2
              rw [hi', hbm, getD_append_right (by dsimp only; omega)]; simp [hxl]
            · have hi' : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hi', hbit, getD_append_right (by dsimp only; omega), hxl]
              have hs : k - (k - 1) = 1 := (by omega); simp [hs]
      simp only [hbit, ha_in, ↓reduceIte]
    · have hnot : ∀ x ∈ allBits (k - 1), ¬ supp x a := fun _ _ hs => hbit hs.2
      rw [hblk.2 hnot]
      simp [Matrix.one_apply, hbit]

private lemma encodeCZ_sound {n k l : ℕ} (hn : 3 ≤ n) (hkl : k + 2 + l = n) :
    GenP.evalWordP (encodeCZ n k l) = conjGray n (evalMat (place n k 2 .CZ) n) := by
  apply Matrix.ext; intro a b
  rw [conjGray_evalMat_place hkl .CZ a b]
  have hrhs : (if ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 2) → grayBits n a p = grayBits n b p then
        evalMat .CZ 2 (extractSlice n k 2 (by omega) (grayBits n a))
                      (extractSlice n k 2 (by omega) (grayBits n b))
      else 0) =
      if a = b then (if grayBits n a ⟨k, by omega⟩ && grayBits n a ⟨k + 1, by omega⟩ then (-1 : QSqrt2) else 1) else 0 := by
    rw [evalMat_CZ_apply, binBits_extractSlice, binBits_extractSlice]
    simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      by_cases hall : ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 2) → grayBits n a p = grayBits n b p
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        by_cases heq : extractSlice n k 2 (by omega) (grayBits n a) =
                       extractSlice n k 2 (by omega) (grayBits n b)
        · exfalso; apply hab; apply (grayEquiv n).injective; funext p
          change grayBits n a p = grayBits n b p
          by_cases hp : k ≤ p.val ∧ p.val < k + 2
          · have hq := congrFun (congrArg (binBits 2) heq) ⟨p.val - k, by omega⟩
            rw [binBits_extractSlice, binBits_extractSlice] at hq
            have hpeq : (⟨k + (p.val - k), by omega⟩ : Fin n) = p := Fin.ext (by dsimp only; omega)
            simpa [hpeq] using hq
          · exact hall p hp
        · simp only [heq, ↓reduceIte]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
  rw [hrhs]
  unfold encodeCZ
  by_cases hl1 : l ≥ 1
  · simp only [hl1, ↓reduceIte]
    rw [flatMap_allBits_map]
    let f : List Bool × List Bool → GenP (2 ^ n) := fun p =>
      .negNeg (grayIdx n (p.1 ++ [true, true, false] ++ p.2)) (grayIdx n (p.1 ++ [true, true, true] ++ p.2))
    let supp : List Bool × List Bool → Fin (2 ^ n) → Prop := fun p x =>
      (∀ i : ℕ, (hi : i < k) → grayBits n x ⟨i, by omega⟩ = p.1.getD i false) ∧
      grayBits n x ⟨k, by omega⟩ = true ∧ grayBits n x ⟨k + 1, by omega⟩ = true ∧
      (∀ j : ℕ, (hj : j < l - 1) → grayBits n x ⟨k + 3 + j, by omega⟩ = p.2.getD j false)
    have hloc : ∀ p ∈ allPairs k (l - 1), ∀ u v : Fin (2 ^ n),
        ¬(supp p u ∧ supp p v) → genPMat (f p) u v = (1 : NMat (2 ^ n)) u v := by
      intro p hp u v hnot
      obtain ⟨hp1, hp2⟩ := mem_allPairs_iff.mp hp
      have hne : grayIdx n (p.1 ++ [true, true, false] ++ p.2) ≠ grayIdx n (p.1 ++ [true, true, true] ++ p.2) :=
        grayIdx_ne_of_diff (pos := k + 2) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_negNeg_apply _ _ hne]
      by_cases huv : u = v
      · subst huv
        have hnu : ¬ supp p u := fun h => hnot ⟨h, h⟩
        have h1 : u ≠ grayIdx n (p.1 ++ [true, true, false] ++ p.2) := by
          intro hu; apply hnu; rw [grayIdx_eq_iff_nat] at hu
          refine ⟨fun i hi => by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
            by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
            by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
            fun j hj => by rw [hu, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
        have h2 : u ≠ grayIdx n (p.1 ++ [true, true, true] ++ p.2) := by
          intro hu; apply hnu; rw [grayIdx_eq_iff_nat] at hu
          refine ⟨fun i hi => by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
            by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
            by rw [hu, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
            fun j hj => by rw [hu, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
        simp only [h1, h2, or_self, ↓reduceIte, Matrix.one_apply]
      · simp [huv]
    have hdisj : ∀ p1 ∈ allPairs k (l - 1), ∀ p2 ∈ allPairs k (l - 1), p1 ≠ p2 →
        ∀ u : Fin (2 ^ n), ¬(supp p1 u ∧ supp p2 u) := by
      intro p1 h1 p2 h2 hne u ⟨hs1, hs2⟩
      obtain ⟨h1a, h1b⟩ := mem_allPairs_iff.mp h1
      obtain ⟨h2a, h2b⟩ := mem_allPairs_iff.mp h2
      apply hne; apply Prod.ext
      · rw [eq_sliceList0_of_getD h1a (by omega) hs1.1, eq_sliceList0_of_getD h2a (by omega) hs2.1]
      · rw [eq_sliceList_of_getD h1b (by omega) hs1.2.2.2, eq_sliceList_of_getD h2b (by omega) hs2.2.2.2]
    have hblk := evalWordP_disjoint_blocks (allPairs k (l - 1)) f supp (allPairs_nodup k (l - 1)) hloc hdisj a b
    by_cases hbits : grayBits n a ⟨k, by omega⟩ = true ∧ grayBits n a ⟨k + 1, by omega⟩ = true
    · set p0 : List Bool × List Bool :=
        (sliceList n (grayBits n a) 0 k, sliceList n (grayBits n a) (k + 3) (l - 1))
      have hp0_mem : p0 ∈ allPairs k (l - 1) := by
        rw [mem_allPairs_iff]; exact ⟨sliceList_length .., sliceList_length ..⟩
      have hp0_supp : supp p0 a := by
        refine ⟨fun i hi => by simpa [p0] using (sliceList0_getD (grayBits n a) hi (by omega)).symm,
          hbits.1, hbits.2,
          fun j hj => by simpa [p0] using (sliceList_getD (grayBits n a) hj (by omega)).symm⟩
      rw [hblk.1 p0 hp0_mem hp0_supp]
      have hp1 : p0.1.length = k := sliceList_length ..
      have hne : grayIdx n (p0.1 ++ [true, true, false] ++ p0.2) ≠ grayIdx n (p0.1 ++ [true, true, true] ++ p0.2) :=
        grayIdx_ne_of_diff (pos := k + 2) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_negNeg_apply _ _ hne]
      have ha_in : a = grayIdx n (p0.1 ++ [true, true, false] ++ p0.2) ∨
                   a = grayIdx n (p0.1 ++ [true, true, true] ++ p0.2) := by
        cases hbk2 : grayBits n a ⟨k + 2, by omega⟩
        · left; rw [grayIdx_eq_iff]; intro i
          by_cases hi1 : i.val < k
          · rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega), hp0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k
            · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi2
              rw [hi', hbits.1, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
            · by_cases hi3 : i.val = k + 1
              · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext hi3
                rw [hi', hbits.2, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
              · by_cases hi4 : i.val = k + 2
                · have hi' : i = ⟨k + 2, by omega⟩ := Fin.ext hi4
                  rw [hi', hbk2, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
                · have hj : i.val - (k + 3) < l - 1 := by omega
                  have hi' : i = ⟨k + 3 + (i.val - (k + 3)), by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1]; simp only [List.length_cons, List.length_nil]
                  have htmp := hp0_supp.2.2.2 (i.val - (k + 3)) hj; rw [← hi'] at htmp; exact htmp
        · right; rw [grayIdx_eq_iff]; intro i
          by_cases hi1 : i.val < k
          · rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega), hp0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k
            · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi2
              rw [hi', hbits.1, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
            · by_cases hi3 : i.val = k + 1
              · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext hi3
                rw [hi', hbits.2, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
              · by_cases hi4 : i.val = k + 2
                · have hi' : i = ⟨k + 2, by omega⟩ := Fin.ext hi4
                  rw [hi', hbk2, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
                · have hj : i.val - (k + 3) < l - 1 := by omega
                  have hi' : i = ⟨k + 3 + (i.val - (k + 3)), by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1]; simp only [List.length_cons, List.length_nil]
                  have htmp := hp0_supp.2.2.2 (i.val - (k + 3)) hj; rw [← hi'] at htmp; exact htmp
      simp only [hbits.1, hbits.2, ha_in, Bool.and_self, ↓reduceIte]
    · have hnot : ∀ p ∈ allPairs k (l - 1), ¬ supp p a := fun _ _ hs => hbits ⟨hs.2.1, hs.2.2.1⟩
      rw [hblk.2 hnot]
      have hbf : (grayBits n a ⟨k, by omega⟩ && grayBits n a ⟨k + 1, by omega⟩) = false := by
        cases h1 : grayBits n a ⟨k, by omega⟩ <;> cases h2 : grayBits n a ⟨k + 1, by omega⟩ <;> simp_all
      simp [Matrix.one_apply, hbf]
  · simp only [hl1, ↓reduceIte]
    -- l = 0, so k = n - 2 ≥ 1
    have hl0 : l = 0 := by omega
    have hk1 : 1 ≤ k := by omega
    let f : List Bool → GenP (2 ^ n) := fun x =>
      .negNeg (grayIdx n (x ++ [false, true, true])) (grayIdx n (x ++ [true, true, true]))
    let supp : List Bool → Fin (2 ^ n) → Prop := fun x u =>
      (∀ i : ℕ, (hi : i < k - 1) → grayBits n u ⟨i, by omega⟩ = x.getD i false) ∧
      grayBits n u ⟨k, by omega⟩ = true ∧ grayBits n u ⟨k + 1, by omega⟩ = true
    have hloc : ∀ x ∈ allBits (k - 1), ∀ u v : Fin (2 ^ n),
        ¬(supp x u ∧ supp x v) → genPMat (f x) u v = (1 : NMat (2 ^ n)) u v := by
      intro x hx u v hnot
      have hxl : x.length = k - 1 := allBits_length hx
      have hne : grayIdx n (x ++ [false, true, true]) ≠ grayIdx n (x ++ [true, true, true]) :=
        grayIdx_ne_of_diff (pos := k - 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hxl])
      rw [genPMat_negNeg_apply _ _ hne]
      by_cases huv : u = v
      · subst huv
        have hnu : ¬ supp x u := fun h => hnot ⟨h, h⟩
        have h1 : u ≠ grayIdx n (x ++ [false, true, true]) := by
          intro hu; apply hnu; rw [grayIdx_eq_iff_nat] at hu
          refine ⟨fun i hi => by rw [hu, getD_append_left (by omega)],
            by rw [hu, getD_append_right (by omega), hxl]; have hs : k - (k - 1) = 1 := (by omega); simp [hs],
            by rw [hu, getD_append_right (by omega), hxl]; have hs : k + 1 - (k - 1) = 2 := (by omega); simp [hs]⟩
        have h2 : u ≠ grayIdx n (x ++ [true, true, true]) := by
          intro hu; apply hnu; rw [grayIdx_eq_iff_nat] at hu
          refine ⟨fun i hi => by rw [hu, getD_append_left (by omega)],
            by rw [hu, getD_append_right (by omega), hxl]; have hs : k - (k - 1) = 1 := (by omega); simp [hs],
            by rw [hu, getD_append_right (by omega), hxl]; have hs : k + 1 - (k - 1) = 2 := (by omega); simp [hs]⟩
        simp only [h1, h2, or_self, ↓reduceIte, Matrix.one_apply]
      · simp [huv]
    have hdisj : ∀ x1 ∈ allBits (k - 1), ∀ x2 ∈ allBits (k - 1), x1 ≠ x2 →
        ∀ u : Fin (2 ^ n), ¬(supp x1 u ∧ supp x2 u) := by
      intro x1 h1 x2 h2 hne u ⟨hs1, hs2⟩
      apply hne
      rw [eq_sliceList0_of_getD (allBits_length h1) (by omega) hs1.1,
          eq_sliceList0_of_getD (allBits_length h2) (by omega) hs2.1]
    have hblk := evalWordP_disjoint_blocks (allBits (k - 1)) f supp (allBits_nodup (k - 1)) hloc hdisj a b
    by_cases hbits : grayBits n a ⟨k, by omega⟩ = true ∧ grayBits n a ⟨k + 1, by omega⟩ = true
    · set x0 := sliceList n (grayBits n a) 0 (k - 1)
      have hx0_mem : x0 ∈ allBits (k - 1) := mem_allBits_iff.mpr (sliceList_length ..)
      have hx0_supp : supp x0 a :=
        ⟨fun i hi => by simpa [x0] using (sliceList0_getD (grayBits n a) hi (by omega)).symm, hbits.1, hbits.2⟩
      rw [hblk.1 x0 hx0_mem hx0_supp]
      have hxl : x0.length = k - 1 := sliceList_length ..
      have hne : grayIdx n (x0 ++ [false, true, true]) ≠ grayIdx n (x0 ++ [true, true, true]) :=
        grayIdx_ne_of_diff (pos := k - 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hxl])
      rw [genPMat_negNeg_apply _ _ hne]
      have ha_in : a = grayIdx n (x0 ++ [false, true, true]) ∨ a = grayIdx n (x0 ++ [true, true, true]) := by
        cases hbm : grayBits n a ⟨k - 1, by omega⟩
        · left; rw [grayIdx_eq_iff]; intro i
          by_cases hi1 : i.val < k - 1
          · rw [getD_append_left (by omega), hx0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k - 1
            · have hi' : i = ⟨k - 1, by omega⟩ := Fin.ext hi2
              rw [hi', hbm, getD_append_right (by dsimp only; omega)]; simp [hxl]
            · by_cases hi3 : i.val = k
              · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi3
                rw [hi', hbits.1, getD_append_right (by dsimp only; omega), hxl]
                have hs : k - (k - 1) = 1 := (by omega); simp [hs]
              · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hi', hbits.2, getD_append_right (by dsimp only; omega), hxl]
                have hs : k + 1 - (k - 1) = 2 := (by omega); simp [hs]
        · right; rw [grayIdx_eq_iff]; intro i
          by_cases hi1 : i.val < k - 1
          · rw [getD_append_left (by omega), hx0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k - 1
            · have hi' : i = ⟨k - 1, by omega⟩ := Fin.ext hi2
              rw [hi', hbm, getD_append_right (by dsimp only; omega)]; simp [hxl]
            · by_cases hi3 : i.val = k
              · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi3
                rw [hi', hbits.1, getD_append_right (by dsimp only; omega), hxl]
                have hs : k - (k - 1) = 1 := (by omega); simp [hs]
              · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hi', hbits.2, getD_append_right (by dsimp only; omega), hxl]
                have hs : k + 1 - (k - 1) = 2 := (by omega); simp [hs]
      simp only [hbits.1, hbits.2, ha_in, Bool.and_self, ↓reduceIte]
    · have hnot : ∀ x ∈ allBits (k - 1), ¬ supp x a := fun _ _ hs => hbits ⟨hs.2.1, hs.2.2⟩
      rw [hblk.2 hnot]
      have hbf : (grayBits n a ⟨k, by omega⟩ && grayBits n a ⟨k + 1, by omega⟩) = false := by
        cases h1 : grayBits n a ⟨k, by omega⟩ <;> cases h2 : grayBits n a ⟨k + 1, by omega⟩ <;> simp_all
      simp [Matrix.one_apply, hbf]

private lemma evalMat_H_apply (u v : Fin (2 ^ 1)) :
    evalMat .H 1 u v = if binBits 1 u 0 && binBits 1 v 0 then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2 := by
  fin_cases u <;> fin_cases v <;> simp [evalMat, QMat.matH, binBits]

private lemma evalMat_CH_apply (u v : Fin (2 ^ 2)) :
    evalMat .CH 2 u v =
      if binBits 2 u 0 = false then (1 : QMat 2) u v
      else if binBits 2 v 0 = true then
        (if binBits 2 u 1 && binBits 2 v 1 then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2)
      else 0 := by
  fin_cases u <;> fin_cases v <;> simp [evalMat, QMat.matCH, binBits, Nat.testBit]

private lemma evalMat_swap_apply (u v : Fin (2 ^ 2)) :
    evalMat .swap 2 u v =
      if binBits 2 u 0 = binBits 2 v 1 ∧ binBits 2 u 1 = binBits 2 v 0 then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> simp [evalMat, QMat.matSwap, binBits, Nat.testBit]

private lemma matH_eq_ite_false {N : ℕ} {p q b : Fin N} (hpq : p ≠ q) {P : Prop} [Decidable P]
    (hm : P ↔ b = p ∨ b = q) :
    (GenG.H p q hpq).toMat p b = if P then QSqrt2.invSqrt2 else 0 := by
  by_cases hbp : b = p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hm.mpr (Or.inl hbp)))]; subst hbp; simp [GenG.toMat]
  · by_cases hbq : b = q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hm.mpr (Or.inr hbq)))]; subst hbq; simp [GenG.toMat, hpq]
    · have hnp : ¬P := fun hP => (hm.mp hP).elim hbp hbq
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnp)]
      simp [GenG.toMat, hpq, hbp, hbq, Ne.symm hbp]

private lemma matH_eq_ite_true {N : ℕ} {p q b : Fin N} (hpq : p ≠ q) {P : Prop} [Decidable P]
    {bit_b : Bool} (hm : P ↔ b = p ∨ b = q) (h0 : b = p → bit_b = false) (h1 : b = q → bit_b = true) :
    (GenG.H p q hpq).toMat q b =
      if P then (if bit_b = true then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2) else 0 := by
  by_cases hbp : b = p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hm.mpr (Or.inl hbp))), h0 hbp]
    subst hbp; simp [GenG.toMat, hpq]
  · by_cases hbq : b = q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hm.mpr (Or.inr hbq))), h1 hbq]
      subst hbq; simp [GenG.toMat, hpq.symm]
    · have hnp : ¬P := fun hP => (hm.mp hP).elim hbp hbq
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnp)]
      simp [GenG.toMat, hpq.symm, hbp, hbq, Ne.symm hbq]

private lemma encodeH_sound {n k l : ℕ} (hn : 3 ≤ n) (hkl : k + 1 + l = n) :
    GenP.evalWordP (encodeH n k l) = conjGray n (evalMat (place n k 1 .H) n) := by
  apply Matrix.ext; intro a b
  rw [conjGray_evalMat_place hkl .H a b, evalMat_H_apply, binBits_extractSlice, binBits_extractSlice]
  simp only [Fin.val_zero, Nat.add_zero]
  have hRHS : (if ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 1) → grayBits n a p = grayBits n b p then
        if grayBits n a ⟨k, by omega⟩ && grayBits n b ⟨k, by omega⟩ then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2
      else 0) =
      if ∀ p : Fin n, p.val ≠ k → grayBits n a p = grayBits n b p then
        if grayBits n a ⟨k, by omega⟩ && grayBits n b ⟨k, by omega⟩ then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2
      else 0 := by
    have hiff : (∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 1) → grayBits n a p = grayBits n b p) ↔
                (∀ p : Fin n, p.val ≠ k → grayBits n a p = grayBits n b p) := by
      constructor <;> intro h p hp <;> exact h p (by omega)
    by_cases h1 : ∀ p : Fin n, p.val ≠ k → grayBits n a p = grayBits n b p
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h1)), ite_eq_left_of_eq_true _ _ (eq_true h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 (hiff.mp h))),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]
  rw [hRHS]
  unfold encodeH
  by_cases hl1 : l ≥ 1
  · have hcond1 : l ≥ 1 ∧ k + 1 + l = n := ⟨hl1, hkl⟩
    simp only [hcond1, and_self, ↓reduceDIte]
    let g : List Bool × List Bool → GenP (2 ^ n) := fun p =>
      if hp : p.1.length = k then
        .HH (grayIdx n (p.1 ++ [false, false] ++ p.2))
            (grayIdx n (p.1 ++ [true,  false] ++ p.2))
            (grayIdx n (p.1 ++ [false, true]  ++ p.2))
            (grayIdx n (p.1 ++ [true,  true]  ++ p.2))
            (grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp]))
            (grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp]))
      else .negNeg ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩
    rw [flatMap_allBits_ite_map _ g (fun x hx y _ => by simp [g, hx])]
    let supp : List Bool × List Bool → Fin (2 ^ n) → Prop := fun p u =>
      (∀ i : ℕ, (hi : i < k) → grayBits n u ⟨i, by omega⟩ = p.1.getD i false) ∧
      (∀ j : ℕ, (hj : j < l - 1) → grayBits n u ⟨k + 2 + j, by omega⟩ = p.2.getD j false)
    have hmem_4 : ∀ p : List Bool × List Bool, p.1.length = k → p.2.length = l - 1 →
        ∀ (b1 b2 : Bool), supp p (grayIdx n (p.1 ++ [b1, b2] ++ p.2)) := by
      intro p hp1 hp2 b1 b2
      refine ⟨fun i hi => by
        rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
        fun j hj => by
          rw [grayBits_grayIdx_mk, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
    have hloc : ∀ p ∈ allPairs k (l - 1), ∀ u v : Fin (2 ^ n),
        ¬(supp p u ∧ supp p v) → genPMat (g p) u v = (1 : NMat (2 ^ n)) u v := by
      intro p hp u v hnot
      obtain ⟨hp1, hp2⟩ := mem_allPairs_iff.mp hp
      simp only [g, hp1, ↓reduceDIte]
      set q00 := grayIdx n (p.1 ++ [false, false] ++ p.2)
      set q10 := grayIdx n (p.1 ++ [true, false] ++ p.2)
      set q01 := grayIdx n (p.1 ++ [false, true] ++ p.2)
      set q11 := grayIdx n (p.1 ++ [true, true] ++ p.2)
      have h00_10 : q00 ≠ q10 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h00_01 : q00 ≠ q01 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h00_11 : q00 ≠ q11 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h10_01 : q10 ≠ q01 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h10_11 : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h01_11 : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_HH_apply q00 q10 q01 q11 h00_10 h00_01 h00_11 h10_01 h10_11 h01_11 u v]
      have hs00 : supp p q00 := hmem_4 p hp1 hp2 false false
      have hs10 : supp p q10 := hmem_4 p hp1 hp2 true false
      have hs01 : supp p q01 := hmem_4 p hp1 hp2 false true
      have hs11 : supp p q11 := hmem_4 p hp1 hp2 true true
      by_cases hu : supp p u
      · have hnv : ¬ supp p v := fun hv => hnot ⟨hu, hv⟩
        have hv00 : v ≠ q00 := fun h => hnv (h ▸ hs00)
        have hv10 : v ≠ q10 := fun h => hnv (h ▸ hs10)
        have hv01 : v ≠ q01 := fun h => hnv (h ▸ hs01)
        have hv11 : v ≠ q11 := fun h => hnv (h ▸ hs11)
        have huv : u ≠ v := fun h => hnv (h ▸ hu)
        simp only [GenG.toMat, Matrix.one_apply, huv, ↓reduceIte]
        split_ifs <;> simp [hv00, hv10, hv01, hv11, huv]
      · have hu00 : u ≠ q00 := fun h => hu (h ▸ hs00)
        have hu10 : u ≠ q10 := fun h => hu (h ▸ hs10)
        have hu01 : u ≠ q01 := fun h => hu (h ▸ hs01)
        have hu11 : u ≠ q11 := fun h => hu (h ▸ hs11)
        simp [hu00, hu10, hu01, hu11]
    have hdisj : ∀ p1 ∈ allPairs k (l - 1), ∀ p2 ∈ allPairs k (l - 1), p1 ≠ p2 →
        ∀ u : Fin (2 ^ n), ¬(supp p1 u ∧ supp p2 u) := by
      intro p1 h1 p2 h2 hne u ⟨hs1, hs2⟩
      obtain ⟨h1a, h1b⟩ := mem_allPairs_iff.mp h1
      obtain ⟨h2a, h2b⟩ := mem_allPairs_iff.mp h2
      apply hne; apply Prod.ext
      · rw [eq_sliceList0_of_getD h1a (by omega) hs1.1, eq_sliceList0_of_getD h2a (by omega) hs2.1]
      · rw [eq_sliceList_of_getD h1b (by omega) hs1.2, eq_sliceList_of_getD h2b (by omega) hs2.2]
    have hblk := evalWordP_disjoint_blocks (allPairs k (l - 1)) g supp (allPairs_nodup k (l - 1)) hloc hdisj a b
    set p0 : List Bool × List Bool :=
      (sliceList n (grayBits n a) 0 k, sliceList n (grayBits n a) (k + 2) (l - 1))
    have hp0_mem : p0 ∈ allPairs k (l - 1) := by
      rw [mem_allPairs_iff]; exact ⟨sliceList_length .., sliceList_length ..⟩
    have hp0_supp : supp p0 a :=
      ⟨fun i hi => by simpa [p0] using (sliceList0_getD (grayBits n a) hi (by omega)).symm,
       fun j hj => by simpa [p0] using (sliceList_getD (grayBits n a) hj (by omega)).symm⟩
    rw [hblk.1 p0 hp0_mem hp0_supp]
    have hp1 : p0.1.length = k := sliceList_length ..
    simp only [g, hp1, ↓reduceDIte]
    set q00 := grayIdx n (p0.1 ++ [false, false] ++ p0.2)
    set q10 := grayIdx n (p0.1 ++ [true, false] ++ p0.2)
    set q01 := grayIdx n (p0.1 ++ [false, true] ++ p0.2)
    set q11 := grayIdx n (p0.1 ++ [true, true] ++ p0.2)
    have h00_10 : q00 ≠ q10 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
    have h00_01 : q00 ≠ q01 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
    have h00_11 : q00 ≠ q11 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
    have h10_01 : q10 ≠ q01 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
    have h10_11 : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
    have h01_11 : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
    rw [genPMat_HH_apply q00 q10 q01 q11 h00_10 h00_01 h00_11 h10_01 h10_11 h01_11 a b]
    have hq_iff : ∀ (u : Fin (2 ^ n)) (b1 b2 : Bool),
        u = grayIdx n (p0.1 ++ [b1, b2] ++ p0.2) ↔
        (∀ p : Fin n, p.val ≠ k → p.val ≠ k + 1 → grayBits n u p = grayBits n a p) ∧
        grayBits n u ⟨k, by omega⟩ = b1 ∧ grayBits n u ⟨k + 1, by omega⟩ = b2 := by
      intro u b1 b2
      rw [grayIdx_eq_iff]
      constructor
      · intro hu
        refine ⟨fun p hp1' hp2' => ?_, ?_, ?_⟩
        · by_cases hlt : p.val < k
          · rw [hu p, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega), ← hp0_supp.1 p.val hlt]
          · have hj : p.val - (k + 2) < l - 1 := by omega
            have hpeq : p = ⟨k + 2 + (p.val - (k + 2)), by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hu p, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1]; simp only [List.length_cons, List.length_nil]
            have htmp := (hp0_supp.2 (p.val - (k + 2)) hj).symm; rw [← hpeq] at htmp; exact htmp
        · rw [hu ⟨k, by omega⟩, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
        · rw [hu ⟨k + 1, by omega⟩, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
      · rintro ⟨hout, hk1, hk2⟩ i
        by_cases hi1 : i.val < k
        · rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega),
            hout i (by omega) (by omega), hp0_supp.1 i.val hi1]
        · by_cases hi2 : i.val = k
          · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi2
            rw [hi', hk1, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
          · by_cases hi3 : i.val = k + 1
            · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext hi3
              rw [hi', hk2, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
            · have hj : i.val - (k + 2) < l - 1 := by omega
              have hi' : i = ⟨k + 2 + (i.val - (k + 2)), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1, hout i (by omega) (by omega)]; simp only [List.length_cons, List.length_nil]
              have htmp := hp0_supp.2 (i.val - (k + 2)) hj; rw [← hi'] at htmp; exact htmp
    have ha_char : ∀ (b1 b2 : Bool), grayBits n a ⟨k, by omega⟩ = b1 → grayBits n a ⟨k + 1, by omega⟩ = b2 →
        a = grayIdx n (p0.1 ++ [b1, b2] ++ p0.2) :=
      fun b1 b2 h1 h2 => (hq_iff a b1 b2).mpr ⟨fun _ _ _ => rfl, h1, h2⟩
    have hmatch : ∀ (b2 : Bool), grayBits n a ⟨k + 1, by omega⟩ = b2 →
        ((∀ p : Fin n, p.val ≠ k → grayBits n a p = grayBits n b p) ↔
        (b = grayIdx n (p0.1 ++ [false, b2] ++ p0.2) ∨ b = grayIdx n (p0.1 ++ [true, b2] ++ p0.2))) := by
      intro b2 hb2
      rw [hq_iff b false b2, hq_iff b true b2]
      constructor
      · intro hall
        have hba : ∀ p : Fin n, p.val ≠ k → p.val ≠ k + 1 → grayBits n b p = grayBits n a p :=
          fun p h1 _ => (hall p h1).symm
        have hbk1 : grayBits n b ⟨k + 1, by omega⟩ = b2 := by
          rw [← hall ⟨k + 1, by omega⟩ (by dsimp only; omega), hb2]
        cases grayBits n b ⟨k, by omega⟩
        · left; exact ⟨hba, rfl, hbk1⟩
        · right; exact ⟨hba, rfl, hbk1⟩
      · rintro (⟨hout, _, hbk1⟩ | ⟨hout, _, hbk1⟩) p hp
        · by_cases hp1' : p.val = k + 1
          · have hpeq : p = ⟨k + 1, by omega⟩ := Fin.ext hp1'
            rw [hpeq, hb2, hbk1]
          · exact (hout p hp hp1').symm
        · by_cases hp1' : p.val = k + 1
          · have hpeq : p = ⟨k + 1, by omega⟩ := Fin.ext hp1'
            rw [hpeq, hb2, hbk1]
          · exact (hout p hp hp1').symm
    cases hak : grayBits n a ⟨k, by omega⟩ <;> cases hak1 : grayBits n a ⟨k + 1, by omega⟩
    · have ha0 : a = q00 := ha_char false false hak hak1
      have hm := hmatch false hak1; rw [ha0] at hm
      simp only [ha0, true_or, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
      exact matH_eq_ite_false h00_10 hm
    · have ha0 : a = q01 := ha_char false true hak hak1
      have hm := hmatch true hak1; rw [ha0] at hm
      simp only [ha0, h00_01.symm, h10_01.symm, or_self, ↓reduceIte, true_or, Bool.false_and, Bool.false_eq_true]
      exact matH_eq_ite_false h01_11 hm
    · have ha0 : a = q10 := ha_char true false hak hak1
      have hm := hmatch false hak1; rw [ha0] at hm
      simp only [ha0, or_true, ↓reduceIte, Bool.true_and]
      exact matH_eq_ite_true h00_10 hm
        (fun h => ((hq_iff b false false).mp h).2.1)
        (fun h => ((hq_iff b true false).mp h).2.1)
    · have ha0 : a = q11 := ha_char true true hak hak1
      have hm := hmatch true hak1; rw [ha0] at hm
      simp only [ha0, h00_11.symm, h10_11.symm, or_self, ↓reduceIte, or_true, Bool.true_and]
      exact matH_eq_ite_true h01_11 hm
        (fun h => ((hq_iff b false true).mp h).2.1)
        (fun h => ((hq_iff b true true).mp h).2.1)
  · -- l = 0, so k = n - 1 ≥ 2
    have hl0 : l = 0 := by omega
    have hk1 : k ≥ 1 := by omega
    have hk1n : k + 1 = n := by omega
    have hnot1 : ¬(l ≥ 1 ∧ k + 1 + l = n) := fun h => hl1 h.1
    have hcond0 : l = 0 ∧ k ≥ 1 ∧ k + 1 = n := ⟨hl0, hk1, hk1n⟩
    simp only [hnot1, ↓reduceDIte]
    simp only [hcond0, and_self, ↓reduceDIte]
    let g : List Bool → GenP (2 ^ n) := fun x =>
      if hx : x.length = k - 1 then
        .HH (grayIdx n (x ++ [false, false]))
            (grayIdx n (x ++ [false, true]))
            (grayIdx n (x ++ [true,  false]))
            (grayIdx n (x ++ [true,  true]))
            (grayIdx_ne_of_diff (pos := k) (by omega) (by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show x.length ≤ k by omega), hx]
              have hsub : k - (k - 1) = 1 := (by omega); simp [hsub]))
            (grayIdx_ne_of_diff (pos := k) (by omega) (by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show x.length ≤ k by omega), hx]
              have hsub : k - (k - 1) = 1 := (by omega); simp [hsub]))
      else .negNeg ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩
    rw [flatMap_allBits_ite_single _ g (fun x hx => by simp [g, hx])]
    let supp : List Bool → Fin (2 ^ n) → Prop := fun x u =>
      ∀ i : ℕ, (hi : i < k - 1) → grayBits n u ⟨i, by omega⟩ = x.getD i false
    have hmem_4 : ∀ x : List Bool, x.length = k - 1 → ∀ b1 b2 : Bool, supp x (grayIdx n (x ++ [b1, b2])) :=
      fun x hx b1 b2 i hi => by rw [grayBits_grayIdx_mk, getD_append_left (by omega)]
    have hloc : ∀ x ∈ allBits (k - 1), ∀ u v : Fin (2 ^ n),
        ¬(supp x u ∧ supp x v) → genPMat (g x) u v = (1 : NMat (2 ^ n)) u v := by
      intro x hx u v hnot
      have hxl : x.length = k - 1 := allBits_length hx
      simp only [g, hxl, ↓reduceDIte]
      set q00 := grayIdx n (x ++ [false, false])
      set q01 := grayIdx n (x ++ [false, true])
      set q10 := grayIdx n (x ++ [true, false])
      set q11 := grayIdx n (x ++ [true, true])
      have hsub1 : k - (k - 1) = 1 := by omega
      have h00_01 : q00 ≠ q01 := grayIdx_ne_of_diff (pos := k) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl, hsub1]; simp)
      have h00_10 : q00 ≠ q10 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h00_11 : q00 ≠ q11 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h01_10 : q01 ≠ q10 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h01_11 : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h10_11 : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl, hsub1]; simp)
      rw [genPMat_HH_apply q00 q01 q10 q11 h00_01 h00_10 h00_11 h01_10 h01_11 h10_11 u v]
      have hs00 := hmem_4 x hxl false false
      have hs01 := hmem_4 x hxl false true
      have hs10 := hmem_4 x hxl true false
      have hs11 := hmem_4 x hxl true true
      by_cases hu : supp x u
      · have hnv : ¬ supp x v := fun hv => hnot ⟨hu, hv⟩
        have hv00 : v ≠ q00 := fun h => hnv (h ▸ hs00)
        have hv01 : v ≠ q01 := fun h => hnv (h ▸ hs01)
        have hv10 : v ≠ q10 := fun h => hnv (h ▸ hs10)
        have hv11 : v ≠ q11 := fun h => hnv (h ▸ hs11)
        have huv : u ≠ v := fun h => hnv (h ▸ hu)
        simp only [GenG.toMat, Matrix.one_apply, huv, ↓reduceIte]
        split_ifs <;> simp [hv00, hv01, hv10, hv11, huv]
      · have hu00 : u ≠ q00 := fun h => hu (h ▸ hs00)
        have hu01 : u ≠ q01 := fun h => hu (h ▸ hs01)
        have hu10 : u ≠ q10 := fun h => hu (h ▸ hs10)
        have hu11 : u ≠ q11 := fun h => hu (h ▸ hs11)
        simp [hu00, hu01, hu10, hu11]
    have hdisj : ∀ x1 ∈ allBits (k - 1), ∀ x2 ∈ allBits (k - 1), x1 ≠ x2 →
        ∀ u : Fin (2 ^ n), ¬(supp x1 u ∧ supp x2 u) := by
      intro x1 h1 x2 h2 hne u ⟨hs1, hs2⟩
      apply hne
      rw [eq_sliceList0_of_getD (allBits_length h1) (by omega) hs1,
          eq_sliceList0_of_getD (allBits_length h2) (by omega) hs2]
    have hblk := evalWordP_disjoint_blocks (allBits (k - 1)) g supp (allBits_nodup (k - 1)) hloc hdisj a b
    set x0 := sliceList n (grayBits n a) 0 (k - 1)
    have hx0_mem : x0 ∈ allBits (k - 1) := mem_allBits_iff.mpr (sliceList_length ..)
    have hx0_supp : supp x0 a :=
      fun i hi => by simpa [x0] using (sliceList0_getD (grayBits n a) hi (by omega)).symm
    rw [hblk.1 x0 hx0_mem hx0_supp]
    have hxl : x0.length = k - 1 := sliceList_length ..
    simp only [g, hxl, ↓reduceDIte]
    set q00 := grayIdx n (x0 ++ [false, false])
    set q01 := grayIdx n (x0 ++ [false, true])
    set q10 := grayIdx n (x0 ++ [true, false])
    set q11 := grayIdx n (x0 ++ [true, true])
    have hsub1 : k - (k - 1) = 1 := by omega
    have h00_01 : q00 ≠ q01 := grayIdx_ne_of_diff (pos := k) (by omega)
      (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl, hsub1]; simp)
    have h00_10 : q00 ≠ q10 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
      (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
    have h00_11 : q00 ≠ q11 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
      (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
    have h01_10 : q01 ≠ q10 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
      (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
    have h01_11 : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
      (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
    have h10_11 : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k) (by omega)
      (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl, hsub1]; simp)
    rw [genPMat_HH_apply q00 q01 q10 q11 h00_01 h00_10 h00_11 h01_10 h01_11 h10_11 a b]
    have hq_iff : ∀ (u : Fin (2 ^ n)) (b1 b2 : Bool),
        u = grayIdx n (x0 ++ [b1, b2]) ↔
        (∀ p : Fin n, p.val < k - 1 → grayBits n u p = grayBits n a p) ∧
        grayBits n u ⟨k - 1, by omega⟩ = b1 ∧ grayBits n u ⟨k, by omega⟩ = b2 := by
      intro u b1 b2
      rw [grayIdx_eq_iff]
      constructor
      · intro hu
        refine ⟨fun p hp => by rw [hu p, getD_append_left (by omega), ← hx0_supp p.val hp],
          by rw [hu ⟨k - 1, by omega⟩, getD_append_right (by dsimp only; omega), hxl]; simp,
          by rw [hu ⟨k, by omega⟩, getD_append_right (by dsimp only; omega), hxl, hsub1]; simp⟩
      · rintro ⟨hout, hm1, hk2⟩ i
        by_cases hi1 : i.val < k - 1
        · rw [getD_append_left (by omega), hout i hi1, hx0_supp i.val hi1]
        · by_cases hi2 : i.val = k - 1
          · have hi' : i = ⟨k - 1, by omega⟩ := Fin.ext hi2
            rw [hi', hm1, getD_append_right (by dsimp only; omega), hxl]; simp
          · have hi' : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hi', hk2, getD_append_right (by dsimp only; omega), hxl, hsub1]; simp
    have ha_char : ∀ (b1 b2 : Bool), grayBits n a ⟨k - 1, by omega⟩ = b1 → grayBits n a ⟨k, by omega⟩ = b2 →
        a = grayIdx n (x0 ++ [b1, b2]) :=
      fun b1 b2 h1 h2 => (hq_iff a b1 b2).mpr ⟨fun _ _ => rfl, h1, h2⟩
    have hmatch : ∀ (b1 : Bool), grayBits n a ⟨k - 1, by omega⟩ = b1 →
        ((∀ p : Fin n, p.val ≠ k → grayBits n a p = grayBits n b p) ↔
        (b = grayIdx n (x0 ++ [b1, false]) ∨ b = grayIdx n (x0 ++ [b1, true]))) := by
      intro b1 hb1
      rw [hq_iff b b1 false, hq_iff b b1 true]
      constructor
      · intro hall
        have hba : ∀ p : Fin n, p.val < k - 1 → grayBits n b p = grayBits n a p :=
          fun p hp => (hall p (by omega)).symm
        have hbm : grayBits n b ⟨k - 1, by omega⟩ = b1 := by
          rw [← hall ⟨k - 1, by omega⟩ (by dsimp only; omega), hb1]
        cases grayBits n b ⟨k, by omega⟩
        · left; exact ⟨hba, hbm, rfl⟩
        · right; exact ⟨hba, hbm, rfl⟩
      · rintro (⟨hout, hbm, _⟩ | ⟨hout, hbm, _⟩) p hp
        · by_cases hlt : p.val < k - 1
          · exact (hout p hlt).symm
          · have hpeq : p = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hpeq, hb1, hbm]
        · by_cases hlt : p.val < k - 1
          · exact (hout p hlt).symm
          · have hpeq : p = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hpeq, hb1, hbm]
    cases ham : grayBits n a ⟨k - 1, by omega⟩ <;> cases hak : grayBits n a ⟨k, by omega⟩
    · have ha0 : a = q00 := ha_char false false ham hak
      have hm := hmatch false ham; rw [ha0] at hm
      simp only [ha0, true_or, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
      exact matH_eq_ite_false h00_01 hm
    · have ha0 : a = q01 := ha_char false true ham hak
      have hm := hmatch false ham; rw [ha0] at hm
      simp only [ha0, or_true, ↓reduceIte, Bool.true_and]
      exact matH_eq_ite_true h00_01 hm
        (fun h => ((hq_iff b false false).mp h).2.2)
        (fun h => ((hq_iff b false true).mp h).2.2)
    · have ha0 : a = q10 := ha_char true false ham hak
      have hm := hmatch true ham; rw [ha0] at hm
      simp only [ha0, h00_10.symm, h01_10.symm, or_self, ↓reduceIte, true_or, Bool.false_and, Bool.false_eq_true]
      exact matH_eq_ite_false h10_11 hm
    · have ha0 : a = q11 := ha_char true true ham hak
      have hm := hmatch true ham; rw [ha0] at hm
      simp only [ha0, h00_11.symm, h01_11.symm, or_self, ↓reduceIte, or_true, Bool.true_and]
      exact matH_eq_ite_true h10_11 hm
        (fun h => ((hq_iff b true false).mp h).2.2)
        (fun h => ((hq_iff b true true).mp h).2.2)

private lemma encodeCH_sound {n k l : ℕ} (hn : 3 ≤ n) (hkl : k + 2 + l = n) :
    GenP.evalWordP (encodeCH n k l) = conjGray n (evalMat (place n k 2 .CH) n) := by
  apply Matrix.ext; intro a b
  rw [conjGray_evalMat_place hkl .CH a b, evalMat_CH_apply,
    binBits_extractSlice, binBits_extractSlice, binBits_extractSlice, binBits_extractSlice]
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
  have hRHS : (if ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 2) → grayBits n a p = grayBits n b p then
        if grayBits n a ⟨k, by omega⟩ = false then
          (1 : QMat 2) (extractSlice n k 2 (by omega) (grayBits n a))
                       (extractSlice n k 2 (by omega) (grayBits n b))
        else if grayBits n b ⟨k, by omega⟩ = true then
          if grayBits n a ⟨k + 1, by omega⟩ && grayBits n b ⟨k + 1, by omega⟩ then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2
        else 0
      else 0) =
      if grayBits n a ⟨k, by omega⟩ = false then (1 : NMat (2 ^ n)) a b
      else if ∀ p : Fin n, p.val ≠ k + 1 → grayBits n a p = grayBits n b p then
        if grayBits n a ⟨k + 1, by omega⟩ && grayBits n b ⟨k + 1, by omega⟩ then -QSqrt2.invSqrt2 else QSqrt2.invSqrt2
      else 0 := by
    by_cases hak : grayBits n a ⟨k, by omega⟩ = false
    · simp only [hak, ↓reduceIte, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        split_ifs with hall heq
        · exfalso; apply hab; apply (grayEquiv n).injective; funext p
          change grayBits n a p = grayBits n b p
          by_cases hp : k ≤ p.val ∧ p.val < k + 2
          · have hq := congrFun (congrArg (binBits 2) heq) ⟨p.val - k, by omega⟩
            rw [binBits_extractSlice, binBits_extractSlice] at hq
            have hpeq : (⟨k + (p.val - k), by omega⟩ : Fin n) = p := Fin.ext (by dsimp only; omega)
            simpa [hpeq] using hq
          · exact hall p hp
        · rfl
        · rfl
    · have hak_t : grayBits n a ⟨k, by omega⟩ = true := by cases h : grayBits n a ⟨k, by omega⟩ <;> simp_all
      rw [hak_t]; simp only [Bool.true_eq_false, ↓reduceIte]
      have hiff : ((∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 2) → grayBits n a p = grayBits n b p) ∧
                    grayBits n b ⟨k, by omega⟩ = true) ↔
                  (∀ p : Fin n, p.val ≠ k + 1 → grayBits n a p = grayBits n b p) := by
        constructor
        · rintro ⟨h1, h2⟩ p hp
          by_cases hpk : p.val = k
          · have hpeq : p = ⟨k, by omega⟩ := Fin.ext hpk; rw [hpeq, hak_t, h2]
          · exact h1 p (by omega)
        · intro hall
          exact ⟨fun p hp => hall p (by omega), by rw [← hall ⟨k, by omega⟩ (by dsimp only; omega), hak_t]⟩
      by_cases hall : ∀ p : Fin n, p.val ≠ k + 1 → grayBits n a p = grayBits n b p
      · obtain ⟨h1, h2⟩ := hiff.mpr hall
        rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true h1)]
        simp only [h2, ↓reduceIte]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
        by_cases h1 : ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 2) → grayBits n a p = grayBits n b p
        · have h2 : grayBits n b ⟨k, by omega⟩ ≠ true := fun h2 => hall (hiff.mp ⟨h1, h2⟩)
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  rw [hRHS]
  unfold encodeCH
  by_cases hl1 : l ≥ 1
  · have hcond1 : l ≥ 1 ∧ k + 2 + l = n := ⟨hl1, hkl⟩
    simp only [hcond1, and_self, ↓reduceDIte]
    let g : List Bool × List Bool → GenP (2 ^ n) := fun p =>
      if hp : p.1.length = k then
        .HH (grayIdx n (p.1 ++ [true, false, false] ++ p.2))
            (grayIdx n (p.1 ++ [true, true,  false] ++ p.2))
            (grayIdx n (p.1 ++ [true, false, true]  ++ p.2))
            (grayIdx n (p.1 ++ [true, true,  true]  ++ p.2))
            (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp]))
            (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp]))
      else .negNeg ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩
    rw [flatMap_allBits_ite_map _ g (fun x hx y _ => by simp [g, hx])]
    let supp : List Bool × List Bool → Fin (2 ^ n) → Prop := fun p u =>
      (∀ i : ℕ, (hi : i < k) → grayBits n u ⟨i, by omega⟩ = p.1.getD i false) ∧
      grayBits n u ⟨k, by omega⟩ = true ∧
      (∀ j : ℕ, (hj : j < l - 1) → grayBits n u ⟨k + 3 + j, by omega⟩ = p.2.getD j false)
    have hmem_4 : ∀ p : List Bool × List Bool, p.1.length = k → p.2.length = l - 1 →
        ∀ (b1 b2 : Bool), supp p (grayIdx n (p.1 ++ [true, b1, b2] ++ p.2)) := by
      intro p hp1 hp2 b1 b2
      refine ⟨fun i hi => by
        rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
        by rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
        fun j hj => by
          rw [grayBits_grayIdx_mk, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
    have hloc : ∀ p ∈ allPairs k (l - 1), ∀ u v : Fin (2 ^ n),
        ¬(supp p u ∧ supp p v) → genPMat (g p) u v = (1 : NMat (2 ^ n)) u v := by
      intro p hp u v hnot
      obtain ⟨hp1, hp2⟩ := mem_allPairs_iff.mp hp
      simp only [g, hp1, ↓reduceDIte]
      set q00 := grayIdx n (p.1 ++ [true, false, false] ++ p.2)
      set q10 := grayIdx n (p.1 ++ [true, true, false] ++ p.2)
      set q01 := grayIdx n (p.1 ++ [true, false, true] ++ p.2)
      set q11 := grayIdx n (p.1 ++ [true, true, true] ++ p.2)
      have h00_10 : q00 ≠ q10 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h00_01 : q00 ≠ q01 := grayIdx_ne_of_diff (pos := k + 2) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h00_11 : q00 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h10_01 : q10 ≠ q01 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h10_11 : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k + 2) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h01_11 : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_HH_apply q00 q10 q01 q11 h00_10 h00_01 h00_11 h10_01 h10_11 h01_11 u v]
      have hs00 := hmem_4 p hp1 hp2 false false
      have hs10 := hmem_4 p hp1 hp2 true false
      have hs01 := hmem_4 p hp1 hp2 false true
      have hs11 := hmem_4 p hp1 hp2 true true
      by_cases hu : supp p u
      · have hnv : ¬ supp p v := fun hv => hnot ⟨hu, hv⟩
        have hv00 : v ≠ q00 := fun h => hnv (h ▸ hs00)
        have hv10 : v ≠ q10 := fun h => hnv (h ▸ hs10)
        have hv01 : v ≠ q01 := fun h => hnv (h ▸ hs01)
        have hv11 : v ≠ q11 := fun h => hnv (h ▸ hs11)
        have huv : u ≠ v := fun h => hnv (h ▸ hu)
        simp only [GenG.toMat, Matrix.one_apply, huv, ↓reduceIte]
        split_ifs <;> simp [hv00, hv10, hv01, hv11, huv]
      · have hu00 : u ≠ q00 := fun h => hu (h ▸ hs00)
        have hu10 : u ≠ q10 := fun h => hu (h ▸ hs10)
        have hu01 : u ≠ q01 := fun h => hu (h ▸ hs01)
        have hu11 : u ≠ q11 := fun h => hu (h ▸ hs11)
        simp [hu00, hu10, hu01, hu11]
    have hdisj : ∀ p1 ∈ allPairs k (l - 1), ∀ p2 ∈ allPairs k (l - 1), p1 ≠ p2 →
        ∀ u : Fin (2 ^ n), ¬(supp p1 u ∧ supp p2 u) := by
      intro p1 h1 p2 h2 hne u ⟨hs1, hs2⟩
      obtain ⟨h1a, h1b⟩ := mem_allPairs_iff.mp h1
      obtain ⟨h2a, h2b⟩ := mem_allPairs_iff.mp h2
      apply hne; apply Prod.ext
      · rw [eq_sliceList0_of_getD h1a (by omega) hs1.1, eq_sliceList0_of_getD h2a (by omega) hs2.1]
      · rw [eq_sliceList_of_getD h1b (by omega) hs1.2.2, eq_sliceList_of_getD h2b (by omega) hs2.2.2]
    have hblk := evalWordP_disjoint_blocks (allPairs k (l - 1)) g supp (allPairs_nodup k (l - 1)) hloc hdisj a b
    by_cases hak : grayBits n a ⟨k, by omega⟩ = false
    · have hnot : ∀ p ∈ allPairs k (l - 1), ¬ supp p a := fun _ _ hs => Bool.false_ne_true (hak.symm.trans hs.2.1)
      rw [hblk.2 hnot]; simp [hak]
    · have hak_t : grayBits n a ⟨k, by omega⟩ = true := by cases h : grayBits n a ⟨k, by omega⟩ <;> simp_all
      rw [hak_t]; simp only [Bool.true_eq_false, ↓reduceIte]
      set p0 : List Bool × List Bool :=
        (sliceList n (grayBits n a) 0 k, sliceList n (grayBits n a) (k + 3) (l - 1))
      have hp0_mem : p0 ∈ allPairs k (l - 1) := by
        rw [mem_allPairs_iff]; exact ⟨sliceList_length .., sliceList_length ..⟩
      have hp0_supp : supp p0 a :=
        ⟨fun i hi => by simpa [p0] using (sliceList0_getD (grayBits n a) hi (by omega)).symm,
         hak_t,
         fun j hj => by simpa [p0] using (sliceList_getD (grayBits n a) hj (by omega)).symm⟩
      rw [hblk.1 p0 hp0_mem hp0_supp]
      have hp1 : p0.1.length = k := sliceList_length ..
      simp only [g, hp1, ↓reduceDIte]
      set q00 := grayIdx n (p0.1 ++ [true, false, false] ++ p0.2)
      set q10 := grayIdx n (p0.1 ++ [true, true, false] ++ p0.2)
      set q01 := grayIdx n (p0.1 ++ [true, false, true] ++ p0.2)
      set q11 := grayIdx n (p0.1 ++ [true, true, true] ++ p0.2)
      have h00_10 : q00 ≠ q10 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h00_01 : q00 ≠ q01 := grayIdx_ne_of_diff (pos := k + 2) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h00_11 : q00 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h10_01 : q10 ≠ q01 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h10_11 : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k + 2) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      have h01_11 : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_HH_apply q00 q10 q01 q11 h00_10 h00_01 h00_11 h10_01 h10_11 h01_11 a b]
      have hq_iff : ∀ (u : Fin (2 ^ n)) (b1 b2 : Bool),
          u = grayIdx n (p0.1 ++ [true, b1, b2] ++ p0.2) ↔
          (∀ p : Fin n, p.val ≠ k + 1 → p.val ≠ k + 2 → grayBits n u p = grayBits n a p) ∧
          grayBits n u ⟨k + 1, by omega⟩ = b1 ∧ grayBits n u ⟨k + 2, by omega⟩ = b2 := by
        intro u b1 b2
        rw [grayIdx_eq_iff]
        constructor
        · intro hu
          refine ⟨fun p hp1' hp2' => ?_, ?_, ?_⟩
          · by_cases hlt : p.val < k
            · rw [hu p, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega), ← hp0_supp.1 p.val hlt]
            · by_cases hpk : p.val = k
              · have hpeq : p = ⟨k, by omega⟩ := Fin.ext hpk
                rw [hpeq, hak_t, hu ⟨k, by omega⟩, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega),
                    getD_append_right (by omega)]; simp [hp1]
              · have hj : p.val - (k + 3) < l - 1 := by omega
                have hpeq : p = ⟨k + 3 + (p.val - (k + 3)), by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hu p, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1]; simp only [List.length_cons, List.length_nil]
                have htmp := (hp0_supp.2.2 (p.val - (k + 3)) hj).symm; rw [← hpeq] at htmp; exact htmp
          · rw [hu ⟨k + 1, by omega⟩, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
          · rw [hu ⟨k + 2, by omega⟩, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
        · rintro ⟨hout, hk1, hk2⟩ i
          by_cases hi1 : i.val < k
          · rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega),
              hout i (by omega) (by omega), hp0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k
            · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi2
              rw [hi', hout ⟨k, by omega⟩ (by omega) (by omega), hak_t,
                getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1]
            · by_cases hi3 : i.val = k + 1
              · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext hi3
                rw [hi', hk1, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
              · by_cases hi4 : i.val = k + 2
                · have hi' : i = ⟨k + 2, by omega⟩ := Fin.ext hi4
                  rw [hi', hk2, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
                · have hj : i.val - (k + 3) < l - 1 := by omega
                  have hi' : i = ⟨k + 3 + (i.val - (k + 3)), by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1, hout i (by omega) (by omega)]; simp only [List.length_cons, List.length_nil]
                  have htmp := hp0_supp.2.2 (i.val - (k + 3)) hj; rw [← hi'] at htmp; exact htmp
      have ha_char : ∀ (b1 b2 : Bool), grayBits n a ⟨k + 1, by omega⟩ = b1 → grayBits n a ⟨k + 2, by omega⟩ = b2 →
          a = grayIdx n (p0.1 ++ [true, b1, b2] ++ p0.2) :=
        fun b1 b2 h1 h2 => (hq_iff a b1 b2).mpr ⟨fun _ _ _ => rfl, h1, h2⟩
      have hmatch : ∀ (b2 : Bool), grayBits n a ⟨k + 2, by omega⟩ = b2 →
          ((∀ p : Fin n, p.val ≠ k + 1 → grayBits n a p = grayBits n b p) ↔
          (b = grayIdx n (p0.1 ++ [true, false, b2] ++ p0.2) ∨ b = grayIdx n (p0.1 ++ [true, true, b2] ++ p0.2))) := by
        intro b2 hb2
        rw [hq_iff b false b2, hq_iff b true b2]
        constructor
        · intro hall
          have hba : ∀ p : Fin n, p.val ≠ k + 1 → p.val ≠ k + 2 → grayBits n b p = grayBits n a p :=
            fun p h1 _ => (hall p h1).symm
          have hbk2 : grayBits n b ⟨k + 2, by omega⟩ = b2 := by
            rw [← hall ⟨k + 2, by omega⟩ (by dsimp only; omega), hb2]
          cases grayBits n b ⟨k + 1, by omega⟩
          · left; exact ⟨hba, rfl, hbk2⟩
          · right; exact ⟨hba, rfl, hbk2⟩
        · rintro (⟨hout, _, hbk2⟩ | ⟨hout, _, hbk2⟩) p hp
          · by_cases hp2' : p.val = k + 2
            · have hpeq : p = ⟨k + 2, by omega⟩ := Fin.ext hp2'; rw [hpeq, hb2, hbk2]
            · exact (hout p hp hp2').symm
          · by_cases hp2' : p.val = k + 2
            · have hpeq : p = ⟨k + 2, by omega⟩ := Fin.ext hp2'; rw [hpeq, hb2, hbk2]
            · exact (hout p hp hp2').symm
      cases hak1 : grayBits n a ⟨k + 1, by omega⟩ <;> cases hak2 : grayBits n a ⟨k + 2, by omega⟩
      · have ha0 : a = q00 := ha_char false false hak1 hak2
        have hm := hmatch false hak2; rw [ha0] at hm
        simp only [ha0, true_or, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
        exact matH_eq_ite_false h00_10 hm
      · have ha0 : a = q01 := ha_char false true hak1 hak2
        have hm := hmatch true hak2; rw [ha0] at hm
        simp only [ha0, h00_01.symm, h10_01.symm, or_self, ↓reduceIte, true_or, Bool.false_and, Bool.false_eq_true]
        exact matH_eq_ite_false h01_11 hm
      · have ha0 : a = q10 := ha_char true false hak1 hak2
        have hm := hmatch false hak2; rw [ha0] at hm
        simp only [ha0, or_true, ↓reduceIte, Bool.true_and]
        exact matH_eq_ite_true h00_10 hm
          (fun h => ((hq_iff b false false).mp h).2.1)
          (fun h => ((hq_iff b true false).mp h).2.1)
      · have ha0 : a = q11 := ha_char true true hak1 hak2
        have hm := hmatch true hak2; rw [ha0] at hm
        simp only [ha0, h00_11.symm, h10_11.symm, or_self, ↓reduceIte, or_true, Bool.true_and]
        exact matH_eq_ite_true h01_11 hm
          (fun h => ((hq_iff b false true).mp h).2.1)
          (fun h => ((hq_iff b true true).mp h).2.1)
  · -- l = 0, so k = n - 2 ≥ 1
    have hl0 : l = 0 := by omega
    have hk1 : k ≥ 1 := by omega
    have hk2n : k + 2 = n := by omega
    have hnot1 : ¬(l ≥ 1 ∧ k + 2 + l = n) := fun h => hl1 h.1
    have hcond0 : l = 0 ∧ k ≥ 1 ∧ k + 2 = n := ⟨hl0, hk1, hk2n⟩
    simp only [hnot1, ↓reduceDIte]
    simp only [hcond0, and_self, ↓reduceDIte]
    have hsub1 : k - (k - 1) = 1 := by omega
    have hsub2 : k + 1 - (k - 1) = 2 := by omega
    let g : List Bool → GenP (2 ^ n) := fun x =>
      if hx : x.length = k - 1 then
        .HH (grayIdx n (x ++ [false, true, false]))
            (grayIdx n (x ++ [false, true, true]))
            (grayIdx n (x ++ [true,  true, false]))
            (grayIdx n (x ++ [true,  true, true]))
            (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show x.length ≤ k + 1 by omega), hx, hsub2]; simp))
            (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show x.length ≤ k + 1 by omega), hx, hsub2]; simp))
      else .negNeg ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩
    rw [flatMap_allBits_ite_single _ g (fun x hx => by simp [g, hx])]
    let supp : List Bool → Fin (2 ^ n) → Prop := fun x u =>
      (∀ i : ℕ, (hi : i < k - 1) → grayBits n u ⟨i, by omega⟩ = x.getD i false) ∧
      grayBits n u ⟨k, by omega⟩ = true
    have hmem_4 : ∀ x : List Bool, x.length = k - 1 → ∀ b1 b2 : Bool, supp x (grayIdx n (x ++ [b1, true, b2])) :=
      fun x hx b1 b2 => ⟨fun i hi => by rw [grayBits_grayIdx_mk, getD_append_left (by omega)],
        by rw [grayBits_grayIdx_mk, getD_append_right (by omega), hx, hsub1]; simp⟩
    have hloc : ∀ x ∈ allBits (k - 1), ∀ u v : Fin (2 ^ n),
        ¬(supp x u ∧ supp x v) → genPMat (g x) u v = (1 : NMat (2 ^ n)) u v := by
      intro x hx u v hnot
      have hxl : x.length = k - 1 := allBits_length hx
      simp only [g, hxl, ↓reduceDIte]
      set q00 := grayIdx n (x ++ [false, true, false])
      set q01 := grayIdx n (x ++ [false, true, true])
      set q10 := grayIdx n (x ++ [true, true, false])
      set q11 := grayIdx n (x ++ [true, true, true])
      have h00_01 : q00 ≠ q01 := grayIdx_ne_of_diff (pos := k + 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl, hsub2]; simp)
      have h00_10 : q00 ≠ q10 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h00_11 : q00 ≠ q11 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h01_10 : q01 ≠ q10 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h01_11 : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h10_11 : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl, hsub2]; simp)
      rw [genPMat_HH_apply q00 q01 q10 q11 h00_01 h00_10 h00_11 h01_10 h01_11 h10_11 u v]
      have hs00 := hmem_4 x hxl false false
      have hs01 := hmem_4 x hxl false true
      have hs10 := hmem_4 x hxl true false
      have hs11 := hmem_4 x hxl true true
      by_cases hu : supp x u
      · have hnv : ¬ supp x v := fun hv => hnot ⟨hu, hv⟩
        have hv00 : v ≠ q00 := fun h => hnv (h ▸ hs00)
        have hv01 : v ≠ q01 := fun h => hnv (h ▸ hs01)
        have hv10 : v ≠ q10 := fun h => hnv (h ▸ hs10)
        have hv11 : v ≠ q11 := fun h => hnv (h ▸ hs11)
        have huv : u ≠ v := fun h => hnv (h ▸ hu)
        simp only [GenG.toMat, Matrix.one_apply, huv, ↓reduceIte]
        split_ifs <;> simp [hv00, hv01, hv10, hv11, huv]
      · have hu00 : u ≠ q00 := fun h => hu (h ▸ hs00)
        have hu01 : u ≠ q01 := fun h => hu (h ▸ hs01)
        have hu10 : u ≠ q10 := fun h => hu (h ▸ hs10)
        have hu11 : u ≠ q11 := fun h => hu (h ▸ hs11)
        simp [hu00, hu01, hu10, hu11]
    have hdisj : ∀ x1 ∈ allBits (k - 1), ∀ x2 ∈ allBits (k - 1), x1 ≠ x2 →
        ∀ u : Fin (2 ^ n), ¬(supp x1 u ∧ supp x2 u) := by
      intro x1 h1 x2 h2 hne u ⟨hs1, hs2⟩
      apply hne
      rw [eq_sliceList0_of_getD (allBits_length h1) (by omega) hs1.1,
          eq_sliceList0_of_getD (allBits_length h2) (by omega) hs2.1]
    have hblk := evalWordP_disjoint_blocks (allBits (k - 1)) g supp (allBits_nodup (k - 1)) hloc hdisj a b
    by_cases hak : grayBits n a ⟨k, by omega⟩ = false
    · have hnot : ∀ x ∈ allBits (k - 1), ¬ supp x a := fun _ _ hs => Bool.false_ne_true (hak.symm.trans hs.2)
      rw [hblk.2 hnot]; simp [hak]
    · have hak_t : grayBits n a ⟨k, by omega⟩ = true := by cases h : grayBits n a ⟨k, by omega⟩ <;> simp_all
      rw [hak_t]; simp only [Bool.true_eq_false, ↓reduceIte]
      set x0 := sliceList n (grayBits n a) 0 (k - 1)
      have hx0_mem : x0 ∈ allBits (k - 1) := mem_allBits_iff.mpr (sliceList_length ..)
      have hx0_supp : supp x0 a :=
        ⟨fun i hi => by simpa [x0] using (sliceList0_getD (grayBits n a) hi (by omega)).symm, hak_t⟩
      rw [hblk.1 x0 hx0_mem hx0_supp]
      have hxl : x0.length = k - 1 := sliceList_length ..
      simp only [g, hxl, ↓reduceDIte]
      set q00 := grayIdx n (x0 ++ [false, true, false])
      set q01 := grayIdx n (x0 ++ [false, true, true])
      set q10 := grayIdx n (x0 ++ [true, true, false])
      set q11 := grayIdx n (x0 ++ [true, true, true])
      have h00_01 : q00 ≠ q01 := grayIdx_ne_of_diff (pos := k + 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl, hsub2]; simp)
      have h00_10 : q00 ≠ q10 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h00_11 : q00 ≠ q11 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h01_10 : q01 ≠ q10 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h01_11 : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k - 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl]; simp)
      have h10_11 : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega)
        (by rw [getD_append_right (by omega), getD_append_right (by omega), hxl, hsub2]; simp)
      rw [genPMat_HH_apply q00 q01 q10 q11 h00_01 h00_10 h00_11 h01_10 h01_11 h10_11 a b]
      have hq_iff : ∀ (u : Fin (2 ^ n)) (b1 b2 : Bool),
          u = grayIdx n (x0 ++ [b1, true, b2]) ↔
          (∀ p : Fin n, p.val < k - 1 → grayBits n u p = grayBits n a p) ∧
          grayBits n u ⟨k - 1, by omega⟩ = b1 ∧ grayBits n u ⟨k, by omega⟩ = true ∧
          grayBits n u ⟨k + 1, by omega⟩ = b2 := by
        intro u b1 b2
        rw [grayIdx_eq_iff]
        constructor
        · intro hu
          refine ⟨fun p hp => by rw [hu p, getD_append_left (by omega), ← hx0_supp.1 p.val hp],
            by rw [hu ⟨k - 1, by omega⟩, getD_append_right (by dsimp only; omega), hxl]; simp,
            by rw [hu ⟨k, by omega⟩, getD_append_right (by dsimp only; omega), hxl, hsub1]; simp,
            by rw [hu ⟨k + 1, by omega⟩, getD_append_right (by dsimp only; omega), hxl, hsub2]; simp⟩
        · rintro ⟨hout, hm1, hkt, hk2⟩ i
          by_cases hi1 : i.val < k - 1
          · rw [getD_append_left (by omega), hout i hi1, hx0_supp.1 i.val hi1]
          · by_cases hi2 : i.val = k - 1
            · have hi' : i = ⟨k - 1, by omega⟩ := Fin.ext hi2
              rw [hi', hm1, getD_append_right (by dsimp only; omega), hxl]; simp
            · by_cases hi3 : i.val = k
              · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi3
                rw [hi', hkt, getD_append_right (by dsimp only; omega), hxl, hsub1]; simp
              · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hi', hk2, getD_append_right (by dsimp only; omega), hxl, hsub2]; simp
      have ha_char : ∀ (b1 b2 : Bool), grayBits n a ⟨k - 1, by omega⟩ = b1 → grayBits n a ⟨k + 1, by omega⟩ = b2 →
          a = grayIdx n (x0 ++ [b1, true, b2]) :=
        fun b1 b2 h1 h2 => (hq_iff a b1 b2).mpr ⟨fun _ _ => rfl, h1, hak_t, h2⟩
      have hmatch : ∀ (b1 : Bool), grayBits n a ⟨k - 1, by omega⟩ = b1 →
          ((∀ p : Fin n, p.val ≠ k + 1 → grayBits n a p = grayBits n b p) ↔
          (b = grayIdx n (x0 ++ [b1, true, false]) ∨ b = grayIdx n (x0 ++ [b1, true, true]))) := by
        intro b1 hb1
        rw [hq_iff b b1 false, hq_iff b b1 true]
        constructor
        · intro hall
          have hba : ∀ p : Fin n, p.val < k - 1 → grayBits n b p = grayBits n a p :=
            fun p hp => (hall p (by omega)).symm
          have hbm : grayBits n b ⟨k - 1, by omega⟩ = b1 := by
            rw [← hall ⟨k - 1, by omega⟩ (by dsimp only; omega), hb1]
          have hbk : grayBits n b ⟨k, by omega⟩ = true := by
            rw [← hall ⟨k, by omega⟩ (by dsimp only; omega), hak_t]
          cases grayBits n b ⟨k + 1, by omega⟩
          · left; exact ⟨hba, hbm, hbk, rfl⟩
          · right; exact ⟨hba, hbm, hbk, rfl⟩
        · rintro (⟨hout, hbm, hbk, _⟩ | ⟨hout, hbm, hbk, _⟩) p hp
          · by_cases hlt : p.val < k - 1
            · exact (hout p hlt).symm
            · by_cases hpm : p.val = k - 1
              · have hpeq : p = ⟨k - 1, by omega⟩ := Fin.ext hpm; rw [hpeq, hb1, hbm]
              · have hpeq : p = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega); rw [hpeq, hak_t, hbk]
          · by_cases hlt : p.val < k - 1
            · exact (hout p hlt).symm
            · by_cases hpm : p.val = k - 1
              · have hpeq : p = ⟨k - 1, by omega⟩ := Fin.ext hpm; rw [hpeq, hb1, hbm]
              · have hpeq : p = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega); rw [hpeq, hak_t, hbk]
      cases ham : grayBits n a ⟨k - 1, by omega⟩ <;> cases hak1 : grayBits n a ⟨k + 1, by omega⟩
      · have ha0 : a = q00 := ha_char false false ham hak1
        have hm := hmatch false ham; rw [ha0] at hm
        simp only [ha0, true_or, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
        exact matH_eq_ite_false h00_01 hm
      · have ha0 : a = q01 := ha_char false true ham hak1
        have hm := hmatch false ham; rw [ha0] at hm
        simp only [ha0, or_true, ↓reduceIte, Bool.true_and]
        exact matH_eq_ite_true h00_01 hm
          (fun h => ((hq_iff b false false).mp h).2.2.2)
          (fun h => ((hq_iff b false true).mp h).2.2.2)
      · have ha0 : a = q10 := ha_char true false ham hak1
        have hm := hmatch true ham; rw [ha0] at hm
        simp only [ha0, h00_10.symm, h01_10.symm, or_self, ↓reduceIte, true_or, Bool.false_and, Bool.false_eq_true]
        exact matH_eq_ite_false h10_11 hm
      · have ha0 : a = q11 := ha_char true true ham hak1
        have hm := hmatch true ham; rw [ha0] at hm
        simp only [ha0, h00_11.symm, h01_11.symm, or_self, ↓reduceIte, or_true, Bool.true_and]
        exact matH_eq_ite_true h10_11 hm
          (fun h => ((hq_iff b true false).mp h).2.2.2)
          (fun h => ((hq_iff b true true).mp h).2.2.2)

private def flipGrayBit (n : ℕ) (pos : Fin n) (a : Fin (2 ^ n)) : Fin (2 ^ n) :=
  grayInv n fun i => if i = pos then !grayBits n a i else grayBits n a i

private lemma grayBits_flipGrayBit (n : ℕ) (pos : Fin n) (a : Fin (2 ^ n)) (i : Fin n) :
    grayBits n (flipGrayBit n pos a) i = if i = pos then !grayBits n a i else grayBits n a i := by
  simp [flipGrayBit, grayBits_grayInv]

private lemma encodeSwap_sound {n k l : ℕ} (hn : 3 ≤ n) (hkl : k + 2 + l = n) :
    GenP.evalWordP (encodeSwap n k l) = conjGray n (evalMat (place n k 2 .swap) n) := by
  unfold encodeSwap
  simp only [hkl, ↓reduceDIte]
  set prodA : WordP (2 ^ n) :=
    (allBits k).flatMap fun x =>
      if hx : x.length = k then
        (allBits l).map fun y =>
          .negX (grayIdx n (x ++ [true, true] ++ y))
                (grayIdx n (x ++ [true, false] ++ y))
                (grayIdx n (x ++ [true, true] ++ y))
                (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hx]))
      else []
  set prodB : WordP (2 ^ n) :=
    (allBits k).flatMap fun x =>
      if hx : x.length = k then
        (allBits l).map fun y =>
          .negX (grayIdx n (x ++ [false, true] ++ y))
                (grayIdx n (x ++ [false, true] ++ y))
                (grayIdx n (x ++ [true, true] ++ y))
                (grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hx]))
      else []
  have hA : ∀ u v : Fin (2 ^ n),
      GenP.evalWordP prodA u v =
        if v = (if grayBits n u ⟨k, by omega⟩ then flipGrayBit n ⟨k + 1, by omega⟩ u else u) then
          (if grayBits n u ⟨k, by omega⟩ && grayBits n u ⟨k + 1, by omega⟩ then (-1 : QSqrt2) else 1)
        else 0 := by
    intro u v
    let gA : List Bool × List Bool → GenP (2 ^ n) := fun p =>
      if hp : p.1.length = k then
        .negX (grayIdx n (p.1 ++ [true, true] ++ p.2))
              (grayIdx n (p.1 ++ [true, false] ++ p.2))
              (grayIdx n (p.1 ++ [true, true] ++ p.2))
              (grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp]))
      else .negNeg ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩
    have hEqA : prodA = (allPairs k l).map gA :=
      flatMap_allBits_ite_map _ gA (fun x hx y _ => by simp [gA, hx])
    rw [hEqA]
    let suppA : List Bool × List Bool → Fin (2 ^ n) → Prop := fun p w =>
      (∀ i : ℕ, (hi : i < k) → grayBits n w ⟨i, by omega⟩ = p.1.getD i false) ∧
      grayBits n w ⟨k, by omega⟩ = true ∧
      (∀ j : ℕ, (hj : j < l) → grayBits n w ⟨k + 2 + j, by omega⟩ = p.2.getD j false)
    have hlocA : ∀ p ∈ allPairs k l, ∀ x y : Fin (2 ^ n),
        ¬(suppA p x ∧ suppA p y) → genPMat (gA p) x y = (1 : NMat (2 ^ n)) x y := by
      intro p hp x y hnot
      obtain ⟨hp1, hp2⟩ := mem_allPairs_iff.mp hp
      simp only [gA, hp1, ↓reduceDIte]
      set q10 := grayIdx n (p.1 ++ [true, false] ++ p.2)
      set q11 := grayIdx n (p.1 ++ [true, true] ++ p.2)
      have hne : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_negX_apply q11 q10 q11 hne x y]
      have hs10 : suppA p q10 := ⟨fun i hi => by rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
        by rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
        fun j hj => by rw [grayBits_grayIdx_mk, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
      have hs11 : suppA p q11 := ⟨fun i hi => by rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
        by rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
        fun j hj => by rw [grayBits_grayIdx_mk, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
      by_cases hx : suppA p x
      · have hny : ¬ suppA p y := fun hy => hnot ⟨hx, hy⟩
        have hy10 : y ≠ q10 := fun h => hny (h ▸ hs10)
        have hy11 : y ≠ q11 := fun h => hny (h ▸ hs11)
        have hxy : x ≠ y := fun h => hny (h ▸ hx)
        simp [GenG.toMat, hy10, hy11, hxy]
      · have hx10 : x ≠ q10 := fun h => hx (h ▸ hs10)
        have hx11 : x ≠ q11 := fun h => hx (h ▸ hs11)
        simp [GenG.toMat, Matrix.one_apply, hx10, hx11]
    have hdisjA : ∀ p1 ∈ allPairs k l, ∀ p2 ∈ allPairs k l, p1 ≠ p2 →
        ∀ x : Fin (2 ^ n), ¬(suppA p1 x ∧ suppA p2 x) := by
      intro p1 h1 p2 h2 hne x ⟨hs1, hs2⟩
      obtain ⟨h1a, h1b⟩ := mem_allPairs_iff.mp h1
      obtain ⟨h2a, h2b⟩ := mem_allPairs_iff.mp h2
      apply hne; apply Prod.ext
      · rw [eq_sliceList0_of_getD h1a (by omega) hs1.1, eq_sliceList0_of_getD h2a (by omega) hs2.1]
      · rw [eq_sliceList_of_getD h1b (by omega) hs1.2.2, eq_sliceList_of_getD h2b (by omega) hs2.2.2]
    have hblk := evalWordP_disjoint_blocks (allPairs k l) gA suppA (allPairs_nodup k l) hlocA hdisjA u v
    by_cases huk : grayBits n u ⟨k, by omega⟩ = true
    · set p0 : List Bool × List Bool :=
        (sliceList n (grayBits n u) 0 k, sliceList n (grayBits n u) (k + 2) l)
      have hp0_mem : p0 ∈ allPairs k l := by rw [mem_allPairs_iff]; exact ⟨sliceList_length .., sliceList_length ..⟩
      have hp0_supp : suppA p0 u :=
        ⟨fun i hi => by simpa [p0] using (sliceList0_getD (grayBits n u) hi (by omega)).symm,
         huk,
         fun j hj => by simpa [p0] using (sliceList_getD (grayBits n u) hj (by omega)).symm⟩
      rw [hblk.1 p0 hp0_mem hp0_supp]
      have hp1 : p0.1.length = k := sliceList_length ..
      simp only [gA, hp1, ↓reduceDIte]
      set q10 := grayIdx n (p0.1 ++ [true, false] ++ p0.2)
      set q11 := grayIdx n (p0.1 ++ [true, true] ++ p0.2)
      have hne : q10 ≠ q11 := grayIdx_ne_of_diff (pos := k + 1) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_negX_apply q11 q10 q11 hne u v]
      have hq : ∀ b1 : Bool,
          (if grayBits n u ⟨k + 1, by omega⟩ = b1 then u else flipGrayBit n ⟨k + 1, by omega⟩ u) =
          grayIdx n (p0.1 ++ [true, b1] ++ p0.2) := by
        intro b1; rw [grayIdx_eq_iff]; intro i
        by_cases hi1 : i.val < k
        · have hne' : i ≠ ⟨k + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          split_ifs
          · rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega), hp0_supp.1 i.val hi1]
          · rw [grayBits_flipGrayBit]; simp only [hne', ↓reduceIte]; rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega),
                getD_append_left (by omega), hp0_supp.1 i.val hi1]
        · by_cases hi2 : i.val = k
          · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi2
            have hne' : i ≠ ⟨k + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            split_ifs
            · rw [hi', huk, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
            · rw [grayBits_flipGrayBit]; simp only [hne', ↓reduceIte]; rw [hi', huk, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega),
                  getD_append_right (by dsimp only; omega)]; simp [hp1]
          · by_cases hi3 : i.val = k + 1
            · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext hi3
              rw [hi', getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]
              simp only [hp1, Nat.add_sub_cancel_left, List.getD_cons_succ, List.getD_cons_zero]
              split_ifs with h
              · exact h
              · rw [grayBits_flipGrayBit]; simp only [↓reduceIte]
                cases h1 : grayBits n u ⟨k + 1, by omega⟩ <;> cases b1 <;> simp_all
            · have hj : i.val - (k + 2) < l := by omega
              have hi' : i = ⟨k + 2 + (i.val - (k + 2)), by omega⟩ := Fin.ext (by dsimp only; omega)
              have hne' : i ≠ ⟨k + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              rw [getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1]; simp only [List.length_cons, List.length_nil]
              split_ifs
              · have htmp := hp0_supp.2.2 (i.val - (k + 2)) hj; rw [← hi'] at htmp; exact htmp
              · rw [grayBits_flipGrayBit]; simp only [hne', ↓reduceIte]; have htmp := hp0_supp.2.2 (i.val - (k + 2)) hj; rw [← hi'] at htmp; exact htmp
      cases huk1 : grayBits n u ⟨k + 1, by omega⟩
      · have hu10 : u = q10 := by have h := hq false; simp only [huk1, ↓reduceIte] at h; exact h
        have hfl11 : flipGrayBit n ⟨k + 1, by omega⟩ u = q11 := by
          have h := hq true; simp only [huk1, Bool.false_eq_true, ↓reduceIte] at h; exact h
        rw [huk, hfl11, hu10]
        simp only [↓reduceIte, Bool.true_and, Bool.false_eq_true, GenG.toMat, hne, one_mul]
        by_cases hv : v = q11
        · subst hv; simp [hne.symm]
        · simp [hv, hne]
      · have hu11 : u = q11 := by have h := hq true; simp only [huk1, ↓reduceIte] at h; exact h
        have hfl10 : flipGrayBit n ⟨k + 1, by omega⟩ u = q10 := by
          have h := hq false; simp only [huk1, Bool.true_eq_false, ↓reduceIte] at h; exact h
        rw [huk, hfl10, hu11]
        simp only [↓reduceIte, Bool.true_and, GenG.toMat]
        by_cases hv : v = q10
        · subst hv; simp [hne]
        · simp [hv, hne.symm]
    · have huk_f : grayBits n u ⟨k, by omega⟩ = false := by cases h : grayBits n u ⟨k, by omega⟩ <;> simp_all
      have hnot : ∀ p ∈ allPairs k l, ¬ suppA p u := fun _ _ hs => huk hs.2.1
      rw [hblk.2 hnot]
      simp [Matrix.one_apply, huk_f, eq_comm]
  have hB : ∀ u v : Fin (2 ^ n),
      GenP.evalWordP prodB u v =
        if v = (if grayBits n u ⟨k + 1, by omega⟩ then flipGrayBit n ⟨k, by omega⟩ u else u) then
          (if !grayBits n u ⟨k, by omega⟩ && grayBits n u ⟨k + 1, by omega⟩ then (-1 : QSqrt2) else 1)
        else 0 := by
    intro u v
    let gB : List Bool × List Bool → GenP (2 ^ n) := fun p =>
      if hp : p.1.length = k then
        .negX (grayIdx n (p.1 ++ [false, true] ++ p.2))
              (grayIdx n (p.1 ++ [false, true] ++ p.2))
              (grayIdx n (p.1 ++ [true, true] ++ p.2))
              (grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp]))
      else .negNeg ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩
    have hEqB : prodB = (allPairs k l).map gB :=
      flatMap_allBits_ite_map _ gB (fun x hx y _ => by simp [gB, hx])
    rw [hEqB]
    let suppB : List Bool × List Bool → Fin (2 ^ n) → Prop := fun p w =>
      (∀ i : ℕ, (hi : i < k) → grayBits n w ⟨i, by omega⟩ = p.1.getD i false) ∧
      grayBits n w ⟨k + 1, by omega⟩ = true ∧
      (∀ j : ℕ, (hj : j < l) → grayBits n w ⟨k + 2 + j, by omega⟩ = p.2.getD j false)
    have hlocB : ∀ p ∈ allPairs k l, ∀ x y : Fin (2 ^ n),
        ¬(suppB p x ∧ suppB p y) → genPMat (gB p) x y = (1 : NMat (2 ^ n)) x y := by
      intro p hp x y hnot
      obtain ⟨hp1, hp2⟩ := mem_allPairs_iff.mp hp
      simp only [gB, hp1, ↓reduceDIte]
      set q01 := grayIdx n (p.1 ++ [false, true] ++ p.2)
      set q11 := grayIdx n (p.1 ++ [true, true] ++ p.2)
      have hne : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_negX_apply q01 q01 q11 hne x y]
      have hs01 : suppB p q01 := ⟨fun i hi => by rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
        by rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
        fun j hj => by rw [grayBits_grayIdx_mk, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
      have hs11 : suppB p q11 := ⟨fun i hi => by rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega)],
        by rw [grayBits_grayIdx_mk, getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by omega)]; simp [hp1],
        fun j hj => by rw [grayBits_grayIdx_mk, getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega)]; simp [hp1]⟩
      by_cases hx : suppB p x
      · have hny : ¬ suppB p y := fun hy => hnot ⟨hx, hy⟩
        have hy01 : y ≠ q01 := fun h => hny (h ▸ hs01)
        have hy11 : y ≠ q11 := fun h => hny (h ▸ hs11)
        have hxy : x ≠ y := fun h => hny (h ▸ hx)
        simp [GenG.toMat, hy01, hy11, hxy]
      · have hx01 : x ≠ q01 := fun h => hx (h ▸ hs01)
        have hx11 : x ≠ q11 := fun h => hx (h ▸ hs11)
        simp [GenG.toMat, Matrix.one_apply, hx01, hx11]
    have hdisjB : ∀ p1 ∈ allPairs k l, ∀ p2 ∈ allPairs k l, p1 ≠ p2 →
        ∀ x : Fin (2 ^ n), ¬(suppB p1 x ∧ suppB p2 x) := by
      intro p1 h1 p2 h2 hne x ⟨hs1, hs2⟩
      obtain ⟨h1a, h1b⟩ := mem_allPairs_iff.mp h1
      obtain ⟨h2a, h2b⟩ := mem_allPairs_iff.mp h2
      apply hne; apply Prod.ext
      · rw [eq_sliceList0_of_getD h1a (by omega) hs1.1, eq_sliceList0_of_getD h2a (by omega) hs2.1]
      · rw [eq_sliceList_of_getD h1b (by omega) hs1.2.2, eq_sliceList_of_getD h2b (by omega) hs2.2.2]
    have hblk := evalWordP_disjoint_blocks (allPairs k l) gB suppB (allPairs_nodup k l) hlocB hdisjB u v
    by_cases huk1 : grayBits n u ⟨k + 1, by omega⟩ = true
    · set p0 : List Bool × List Bool :=
        (sliceList n (grayBits n u) 0 k, sliceList n (grayBits n u) (k + 2) l)
      have hp0_mem : p0 ∈ allPairs k l := by rw [mem_allPairs_iff]; exact ⟨sliceList_length .., sliceList_length ..⟩
      have hp0_supp : suppB p0 u :=
        ⟨fun i hi => by simpa [p0] using (sliceList0_getD (grayBits n u) hi (by omega)).symm,
         huk1,
         fun j hj => by simpa [p0] using (sliceList_getD (grayBits n u) hj (by omega)).symm⟩
      rw [hblk.1 p0 hp0_mem hp0_supp]
      have hp1 : p0.1.length = k := sliceList_length ..
      simp only [gB, hp1, ↓reduceDIte]
      set q01 := grayIdx n (p0.1 ++ [false, true] ++ p0.2)
      set q11 := grayIdx n (p0.1 ++ [true, true] ++ p0.2)
      have hne : q01 ≠ q11 := grayIdx_ne_of_diff (pos := k) (by omega) (by simp [List.getD_eq_getElem?_getD, hp1])
      rw [genPMat_negX_apply q01 q01 q11 hne u v]
      have hq : ∀ b0 : Bool,
          (if grayBits n u ⟨k, by omega⟩ = b0 then u else flipGrayBit n ⟨k, by omega⟩ u) =
          grayIdx n (p0.1 ++ [b0, true] ++ p0.2) := by
        intro b0; rw [grayIdx_eq_iff]; intro i
        by_cases hi1 : i.val < k
        · have hne' : i ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          split_ifs
          · rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_left (by omega), hp0_supp.1 i.val hi1]
          · rw [grayBits_flipGrayBit]; simp only [hne', ↓reduceIte]; rw [getD_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega),
                getD_append_left (by omega), hp0_supp.1 i.val hi1]
        · by_cases hi2 : i.val = k
          · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi2
            rw [hi', getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]
            simp only [hp1, Nat.sub_self, List.getD_cons_zero]
            split_ifs with h
            · exact h
            · rw [grayBits_flipGrayBit]; simp only [↓reduceIte]
              cases h1 : grayBits n u ⟨k, by omega⟩ <;> cases b0 <;> simp_all
          · by_cases hi3 : i.val = k + 1
            · have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext hi3
              have hne' : i ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              split_ifs
              · rw [hi', huk1, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), getD_append_right (by dsimp only; omega)]; simp [hp1]
              · rw [grayBits_flipGrayBit]; simp only [hne', ↓reduceIte]; rw [hi', huk1, getD_append_left (by dsimp only; simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega),
                    getD_append_right (by dsimp only; omega)]; simp [hp1]
            · have hj : i.val - (k + 2) < l := by omega
              have hi' : i = ⟨k + 2 + (i.val - (k + 2)), by omega⟩ := Fin.ext (by dsimp only; omega)
              have hne' : i ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              rw [getD_append_right (by simp only [List.length_append, List.length_cons, List.length_nil, hp1]; omega), List.length_append, hp1]; simp only [List.length_cons, List.length_nil]
              split_ifs
              · have htmp := hp0_supp.2.2 (i.val - (k + 2)) hj; rw [← hi'] at htmp; exact htmp
              · rw [grayBits_flipGrayBit]; simp only [hne', ↓reduceIte]; have htmp := hp0_supp.2.2 (i.val - (k + 2)) hj; rw [← hi'] at htmp; exact htmp
      cases huk : grayBits n u ⟨k, by omega⟩
      · have hu01 : u = q01 := by have h := hq false; simp only [huk, ↓reduceIte] at h; exact h
        have hfl11 : flipGrayBit n ⟨k, by omega⟩ u = q11 := by
          have h := hq true; simp only [huk, Bool.false_eq_true, ↓reduceIte] at h; exact h
        rw [huk1, hfl11, hu01]
        simp only [↓reduceIte, Bool.not_false, Bool.true_and, GenG.toMat]
        by_cases hv : v = q11
        · subst hv; simp [hne.symm]
        · simp [hv, hne]
      · have hu11 : u = q11 := by have h := hq true; simp only [huk, ↓reduceIte] at h; exact h
        have hfl01 : flipGrayBit n ⟨k, by omega⟩ u = q01 := by
          have h := hq false; simp only [huk, Bool.true_eq_false, ↓reduceIte] at h; exact h
        rw [huk1, hfl01, hu11]
        simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true, GenG.toMat, hne.symm, one_mul]
        by_cases hv : v = q01
        · subst hv; simp [hne]
        · simp [hv, hne.symm]
    · have huk1_f : grayBits n u ⟨k + 1, by omega⟩ = false := by cases h : grayBits n u ⟨k + 1, by omega⟩ <;> simp_all
      have hnot : ∀ p ∈ allPairs k l, ¬ suppB p u := fun _ _ hs => huk1 hs.2.1
      rw [hblk.2 hnot]
      simp [Matrix.one_apply, huk1_f, eq_comm]
  have hCZ : ∀ u v : Fin (2 ^ n),
      GenP.evalWordP (encodeCZ n k l) u v =
        if v = u then (if grayBits n u ⟨k, by omega⟩ && grayBits n u ⟨k + 1, by omega⟩ then (-1 : QSqrt2) else 1) else 0 := by
    intro u v
    rw [encodeCZ_sound hn hkl, conjGray_evalMat_place hkl .CZ u v, evalMat_CZ_apply,
      binBits_extractSlice, binBits_extractSlice]
    simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [Ne.symm huv, ↓reduceIte]
      by_cases hall : ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 2) → grayBits n u p = grayBits n v p
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        by_cases heq : extractSlice n k 2 (by omega) (grayBits n u) =
                       extractSlice n k 2 (by omega) (grayBits n v)
        · exfalso; apply huv; apply (grayEquiv n).injective; funext p
          change grayBits n u p = grayBits n v p
          by_cases hp : k ≤ p.val ∧ p.val < k + 2
          · have hq := congrFun (congrArg (binBits 2) heq) ⟨p.val - k, by omega⟩
            rw [binBits_extractSlice, binBits_extractSlice] at hq
            have hpeq : (⟨k + (p.val - k), by omega⟩ : Fin n) = p := Fin.ext (by dsimp only; omega)
            simpa [hpeq] using hq
          · exact hall p hp
        · simp only [heq, ↓reduceIte]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
  -- Multiply the 4 monomial matrices: encodeCZ * prodA * prodB * prodA = conjGray (place swap)!
  apply Matrix.ext; intro a b
  rw [GenP.evalWordP_append, GenP.evalWordP_append, GenP.evalWordP_append,
      Matrix.mul_assoc, Matrix.mul_assoc, conjGray_evalMat_place hkl .swap a b,
      evalMat_swap_apply, binBits_extractSlice, binBits_extractSlice,
      binBits_extractSlice, binBits_extractSlice]
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
  rw [mat_mul_monomial _ _ a b a _ (hCZ a)]
  set t1 := if grayBits n a ⟨k, by omega⟩ then flipGrayBit n ⟨k + 1, by omega⟩ a else a
  rw [mat_mul_monomial _ _ a b t1 _ (hA a)]
  set t2 := if grayBits n t1 ⟨k + 1, by omega⟩ then flipGrayBit n ⟨k, by omega⟩ t1 else t1
  rw [mat_mul_monomial _ _ t1 b t2 _ (hB t1)]
  rw [hA t2 b]
  have hne_kk1 : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  -- Compute the swapped target `sw_a` whose bits at k and k+1 are exchanged:
  set sw_a : Fin (2 ^ n) := grayInv n fun i =>
    if i = ⟨k, by omega⟩ then grayBits n a ⟨k + 1, by omega⟩
    else if i = ⟨k + 1, by omega⟩ then grayBits n a ⟨k, by omega⟩
    else grayBits n a i
  have hsw_iff : (b = sw_a) ↔
      (∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 2) → grayBits n a p = grayBits n b p) ∧
      grayBits n a ⟨k, by omega⟩ = grayBits n b ⟨k + 1, by omega⟩ ∧
      grayBits n a ⟨k + 1, by omega⟩ = grayBits n b ⟨k, by omega⟩ := by
    constructor
    · rintro rfl
      refine ⟨fun p hp => ?_, ?_, ?_⟩
      · have h1 : p ≠ ⟨k, by omega⟩ := fun h => hp (by subst h; dsimp only; omega)
        have h2 : p ≠ ⟨k + 1, by omega⟩ := fun h => hp (by subst h; dsimp only; omega)
        simp [sw_a, grayBits_grayInv, h1, h2]
      · simp [sw_a, grayBits_grayInv, hne_kk1.symm]
      · simp [sw_a, grayBits_grayInv]
    · rintro ⟨hout, h01, h10⟩
      apply (grayEquiv n).injective; funext p
      change grayBits n b p = grayBits n sw_a p
      simp only [sw_a, grayBits_grayInv]
      by_cases hp1 : p = ⟨k, by omega⟩
      · subst hp1; simp [h10]
      · by_cases hp2 : p = ⟨k + 1, by omega⟩
        · subst hp2; simp [hp1, h01]
        · have hp : ¬(k ≤ p.val ∧ p.val < k + 2) := by
            intro h; rcases (by omega : p.val = k ∨ p.val = k + 1) with he | he
            · exact hp1 (Fin.ext he)
            · exact hp2 (Fin.ext he)
          simp [hp1, hp2, (hout p hp).symm]
  have hrhs_eq : (if ∀ p : Fin n, ¬(k ≤ p.val ∧ p.val < k + 2) → grayBits n a p = grayBits n b p then
        if grayBits n a ⟨k, by omega⟩ = grayBits n b ⟨k + 1, by omega⟩ ∧
           grayBits n a ⟨k + 1, by omega⟩ = grayBits n b ⟨k, by omega⟩ then (1 : QSqrt2) else 0
      else 0) = if b = sw_a then 1 else 0 := by
    by_cases hbsw : b = sw_a
    · obtain ⟨h1, h2, h3⟩ := hsw_iff.mp hbsw
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      simp [hbsw, h2, h3]
    · simp only [hbsw, ↓reduceIte]
      split_ifs with h1 h2
      · exact absurd (hsw_iff.mpr ⟨h1, h2.1, h2.2⟩) hbsw
      · rfl
      · rfl
  rw [hrhs_eq]
  cases hak : grayBits n a ⟨k, by omega⟩ <;> cases hak1 : grayBits n a ⟨k + 1, by omega⟩
  · -- (false, false): t1 = a, t2 = a, t3 = a = sw_a, sign = 1
    have ht1 : t1 = a := by simp [t1, hak]
    have ht2 : t2 = a := by simp [t2, ht1, hak1]
    have hsw : a = sw_a := by
      apply (grayEquiv n).injective; funext p
      change grayBits n a p = grayBits n sw_a p
      simp only [sw_a, grayBits_grayInv]
      split_ifs with h1 h2
      · subst h1; simp [hak, hak1]
      · subst h2; simp [hak, hak1]
      · rfl
    rw [ht1, ht2, hak, hak1, hsw]
    simp
  · -- (false, true): t1 = a, t2 = flip k a (11), t3 = flip (k+1) (flip k a) = sw_a (10), sign = 1*1*(-1)*(-1) = 1
    have ht1 : t1 = a := by simp [t1, hak]
    have ht2 : t2 = flipGrayBit n ⟨k, by omega⟩ a := by simp [t2, ht1, hak1]
    have ht2_k : grayBits n t2 ⟨k, by omega⟩ = true := by rw [ht2, grayBits_flipGrayBit]; simp [hak]
    have ht2_k1 : grayBits n t2 ⟨k + 1, by omega⟩ = true := by
      rw [ht2, grayBits_flipGrayBit]; simp [hne_kk1.symm, hak1]
    have hsw : flipGrayBit n ⟨k + 1, by omega⟩ t2 = sw_a := by
      apply (grayEquiv n).injective; funext p
      change grayBits n (flipGrayBit n ⟨k + 1, by omega⟩ t2) p = grayBits n sw_a p
      rw [grayBits_flipGrayBit, ht2, grayBits_flipGrayBit]
      simp only [sw_a, grayBits_grayInv]
      by_cases h1 : p = ⟨k, by omega⟩
      · subst h1; simp [hne_kk1, hak, hak1]
      · by_cases h2 : p = ⟨k + 1, by omega⟩
        · subst h2; simp [hne_kk1.symm, hak, hak1]
        · simp [h1, h2]
    simp only [ht1, hak, hak1, ht2_k, ht2_k1, hsw, Bool.false_and, Bool.true_and, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> ring
  · -- (true, false): t1 = flip (k+1) a (11), t2 = flip k t1 (01) = sw_a, t3 = t2, sign = 1*1*1*1 = 1
    have ht1 : t1 = flipGrayBit n ⟨k + 1, by omega⟩ a := by simp [t1, hak]
    have ht1_k : grayBits n t1 ⟨k, by omega⟩ = true := by
      rw [ht1, grayBits_flipGrayBit]; simp [hne_kk1, hak]
    have ht1_k1 : grayBits n t1 ⟨k + 1, by omega⟩ = true := by
      rw [ht1, grayBits_flipGrayBit]; simp [hak1]
    have ht2 : t2 = flipGrayBit n ⟨k, by omega⟩ t1 := by simp [t2, ht1_k1]
    have ht2_k : grayBits n t2 ⟨k, by omega⟩ = false := by
      rw [ht2, grayBits_flipGrayBit]; simp [ht1_k]
    have hsw : t2 = sw_a := by
      apply (grayEquiv n).injective; funext p
      change grayBits n t2 p = grayBits n sw_a p
      rw [ht2, grayBits_flipGrayBit, ht1, grayBits_flipGrayBit]
      simp only [sw_a, grayBits_grayInv]
      by_cases h1 : p = ⟨k, by omega⟩
      · subst h1; simp [hne_kk1, hak, hak1]
      · by_cases h2 : p = ⟨k + 1, by omega⟩
        · subst h2; simp [hne_kk1.symm, hak, hak1]
        · simp [h1, h2]
    simp only [ht1_k, ht1_k1, ht2_k, Bool.true_and, Bool.false_and,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hsw]
    split_ifs <;> ring
  · -- (true, true): t1 = flip (k+1) a (10), t2 = t1 (10), t3 = flip (k+1) t1 = a = sw_a, sign = (-1)*(-1)*1*1 = 1
    have ht1 : t1 = flipGrayBit n ⟨k + 1, by omega⟩ a := by simp [t1, hak]
    have ht1_k : grayBits n t1 ⟨k, by omega⟩ = true := by
      rw [ht1, grayBits_flipGrayBit]; simp [hne_kk1, hak]
    have ht1_k1 : grayBits n t1 ⟨k + 1, by omega⟩ = false := by
      rw [ht1, grayBits_flipGrayBit]; simp [hak1]
    have ht2 : t2 = t1 := by simp [t2, ht1_k1]
    have hsw : flipGrayBit n ⟨k + 1, by omega⟩ t1 = sw_a := by
      apply (grayEquiv n).injective; funext p
      change grayBits n (flipGrayBit n ⟨k + 1, by omega⟩ t1) p = grayBits n sw_a p
      rw [grayBits_flipGrayBit, ht1, grayBits_flipGrayBit]
      simp only [sw_a, grayBits_grayInv]
      by_cases h1 : p = ⟨k, by omega⟩
      · subst h1; simp [hne_kk1, hak, hak1]
      · by_cases h2 : p = ⟨k + 1, by omega⟩
        · subst h2; simp [hne_kk1.symm, hak, hak1]
        · simp [h1, h2]
    simp only [ht2, ht1_k, ht1_k1, hsw, Bool.true_and, Bool.false_and,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> ring

/-- **Generalized Semantic Preservation of `Enkl` (Definition 8.2, PROVED UNCONDITIONALLY FOR ALL `n ≥ 3`!)**:
For any `m`-qubit circuit `c` placed at `(k, l)` with `k + m + l = n` (`3 ≤ n`),
`⟦E_{k,l}(c)⟧ = conjGray n ⟦id_k ⊗ c ⊗ id_l⟧`. -/
theorem Enkl_sound {n k m l : ℕ} (hn : 3 ≤ n) (hkl : k + m + l = n) {c : Circ} (hc : HasType c m) :
    GenP.evalWordP (Enkl n k l c) = conjGray n (evalMat (place n k m c) n) := by
  induction hc generalizing k l with
  | empty =>
    rw [(prop_place_empty (by omega)).evalMat_eq, evalMat_idN, conjGray_one]; rfl
  | id1 =>
    rw [(prop_place_id1 (by omega)).evalMat_eq, evalMat_idN, conjGray_one]; rfl
  | Z => exact encodeZ_sound hn hkl
  | CZ => exact encodeCZ_sound hn hkl
  | H => exact encodeH_sound hn hkl
  | CH => exact encodeCH_sound hn hkl
  | swap => exact encodeSwap_sound hn hkl
  | @seq m c2 c1 h2 h1 ih2 ih1 =>
    simp only [Enkl, GenP.evalWordP_append, ih2 hkl, ih1 hkl]
    rw [← conjGray_mul, ← evalMat_seq, (prop_place_seq h1 h2 (by omega)).evalMat_eq]
  | @par n1 n2 c1 c2 h1 h2 ih1 ih2 =>
    have ha1 : c1.arity? = some n1 := arity?_eq_some_iff.mpr h1
    have ha2 : c2.arity? = some n2 := arity?_eq_some_iff.mpr h2
    simp only [Enkl, ha1, ha2, Option.getD_some, GenP.evalWordP_append]
    rw [ih2 (by omega), ih1 (by omega), ← conjGray_mul, ← evalMat_seq,
        (prop_place_par hkl h1 h2).evalMat_eq]

/-- **Unconditional Semantic Preservation of `En n` for ALL `n ≥ 3`**!
Completely eliminates `CompletenessHypotheses.en_sound`! -/
theorem En_sound (n : ℕ) (hn : 3 ≤ n) : EnSoundAt n := by
  intro c hc
  rw [En, Enkl_sound hn (by omega) hc, (prop_place_full hc).evalMat_eq]

end Circ

end RealCliffordCH

end
