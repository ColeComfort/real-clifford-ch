module

public import RealCliffordCH.Algebraic.GrayCode
public import RealCliffordCH.Algebraic.EquationalP
public import RealCliffordCH.Circuits.Shortcuts
public import RealCliffordCH.Circuits.EquationalTheory
public import Mathlib.Tactic

@[expose] public section

/-!
# General `n`-Qubit Decoding `D : 𝒫_{2^n}* → QC` (Section 8, Definition 8.3)

This module formalizes Definition 8.3 of Clément (2026) for arbitrary `n ≥ 3`:
- Routing helpers `placeMc1`, `placeMcH_Hbox`, `placeMcH_boxH`, `mcH_0132` placing
  multi-controlled `Z`, `(-1)^β XZ`, `(-1)^β ZX`, and `H` gates on arbitrary wire positions
  with parameterized controls `Λ^x`, `Λ^y`, `Λ^z`.
- Computable Gray-code adjacency (`grayDiffPos`, matching Footnote 7 / `grayBits_succ_diff`)
  and Gray-box recognizers (`findGrayBox1`, `findGrayBox2`) for the two direct cases of
  `D(H_[a,b] H_[c,d])`.
- All 4 generator families of Definition 8.3 (pp. 11–12):
  1. `DnNegNeg`: `D((-1)_[a] (-1)_[b])` (same, adjacent via `mcZ_anc`, ordered product `∏←`, symmetric)
  2. `DnNegX`: `D((-1)_[c] X_[a,b])` (adjacent via `mcSignedXZ`/`mcSignedZX`, odd/even recurrence
     on `b - a`, symmetric `a > b`, general `c ≠ a, b`)
  3. `DnXX`: `D(X_[a,b] X_[c,d]) := D((-1)_[a] X_[a,b]) ∘ D((-1)_[b] X_[c,d])`
  4. `DnHH`: `D(H_[a,b] H_[c,d])` (Gray-box 1, Gray-box 2, `|{a,b,c,d}| = 4` via `Σ_{a,b,c,d}`
     and `Σ'_{a,b,c,d}`, and `|{a,b,c,d}| < 4` via the two smallest `e < f ∉ {a,b,c,d}`).
- Full monoid homomorphism `Dn : WordP (2^n) → Circ` with zero-`sorry` proofs of:
  - `hasType_Dn`: `HasType (Dn n hn M w) n` for all `w : WordP (2^n)`
  - `Dn_append`: `PROPEqv n (Dn n hn M (u ++ v)) (.seq (Dn n hn M u) (Dn n hn M v))`.
-/

namespace RealCliffordCH

namespace Circ

open GenP (Fig8Macros eight_le_two_pow)

/-! ### Multi-Controlled Gate Placement Helpers (`Λ^x`, `Λ^y`, `Λ^z`) -/

/-- Well-typedness of `mcSignedZX` and `mcSignedXZ` on `k + 1` qubits. -/
lemma hasType_mcSignedZX (k : ℕ) (a : Bool) : HasType (mcSignedZX k a) (k + 1) := by
  unfold mcSignedZX
  cases a
  · exact hasType_mcZX k
  · exact hasType_mcXZ k

lemma hasType_mcSignedXZ (k : ℕ) (a : Bool) : HasType (mcSignedXZ k a) (k + 1) := by
  unfold mcSignedXZ
  cases a
  · exact hasType_mcXZ k
  · exact hasType_mcZX k

/-- Place an `n`-qubit gate `body` (whose controls are on wires `0 .. n-2` and target/ancilla
is on wire `n-1`) so its target/ancilla sits on wire `k < n`, with control bits `x` on
`0 .. k-1` and `y` on `k+1 .. n-1` (`x.length + y.length ≤ n`). -/
def placeMc1 (n k : ℕ) (x y : List Bool) (body : Circ) : Circ :=
  chain n [moveDown n k (n - 1), conjCtrl n (x ++ y) body, moveUp n k (n - 1)]

lemma hasType_placeMc1 {n k : ℕ} {x y : List Bool} {body : Circ}
    (hk : k < n) (hlen : (x ++ y).length ≤ n) (hbody : HasType body n) :
    HasType (placeMc1 n k x y body) n := by
  unfold placeMc1
  apply hasType_chain
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact hasType_moveDown (by omega)
  · exact hasType_conjCtrl hlen hbody
  · exact hasType_moveUp (by omega)

/-- Place `mcH_anc (n - 2)` on `n ≥ 2` qubits with `H` on wire `j1`, dashed box `□` on wire `j2`
(`j1 < j2 < n`), and control bits `x` (wires `0..j1-1`), `y` (`j1+1..j2-1`), `z` (`j2+1..n-1`).
Corresponds to Subcase 1 of `D(H_[a,b] H_[c,d])` on page 12! -/
def placeMcH_Hbox (n j1 j2 : ℕ) (x y z : List Bool) : Circ :=
  chain n
    [ moveDown n j2 (n - 1)
    , moveDown n j1 (n - 2)
    , conjCtrl n (x ++ y ++ z) (mcH_anc (n - 2))
    , moveUp n j1 (n - 2)
    , moveUp n j2 (n - 1) ]

lemma hasType_placeMcH_Hbox {n j1 j2 : ℕ} {x y z : List Bool}
    (hn : 2 ≤ n) (hlen : (x ++ y ++ z).length ≤ n) :
    HasType (placeMcH_Hbox n j1 j2 x y z) n := by
  unfold placeMcH_Hbox
  have hmc : HasType (mcH_anc (n - 2)) n := by
    have h := hasType_mcH_anc (n - 2)
    have heq : n - 2 + 2 = n := by omega
    simpa [heq] using h
  apply hasType_chain
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact hasType_moveDown (by omega)
  · exact hasType_moveDown (by omega)
  · exact hasType_conjCtrl hlen hmc
  · exact hasType_moveUp (by omega)
  · exact hasType_moveUp (by omega)

/-- Place `mcH_anc (n - 2)` on `n ≥ 2` qubits with dashed box `□` on wire `j1`, `H` on wire `j2`
(`j1 < j2 < n`), and control bits `x, y, z`.
Corresponds to Subcase 2 of `D(H_[a,b] H_[c,d])` on page 12! -/
def placeMcH_boxH (n j1 j2 : ℕ) (x y z : List Bool) : Circ :=
  chain n
    [ moveDown n j1 (n - 1)
    , moveDown n (j2 - 1) (n - 2)
    , conjCtrl n (x ++ y ++ z) (mcH_anc (n - 2))
    , moveUp n (j2 - 1) (n - 2)
    , moveUp n j1 (n - 1) ]

lemma hasType_placeMcH_boxH {n j1 j2 : ℕ} {x y z : List Bool}
    (hn : 2 ≤ n) (hlen : (x ++ y ++ z).length ≤ n) :
    HasType (placeMcH_boxH n j1 j2 x y z) n := by
  unfold placeMcH_boxH
  have hmc : HasType (mcH_anc (n - 2)) n := by
    have h := hasType_mcH_anc (n - 2)
    have heq : n - 2 + 2 = n := by omega
    simpa [heq] using h
  apply hasType_chain
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact hasType_moveDown (by omega)
  · exact hasType_moveDown (by omega)
  · exact hasType_conjCtrl hlen hmc
  · exact hasType_moveUp (by omega)
  · exact hasType_moveUp (by omega)

/-- The canonical `H_[0,1] H_[3,2]` circuit on `n ≥ 2` qubits (Definition 8.3, p. 12 middle):
`(n - 2)` white controls on wires `0 .. n-3`, dashed box `□` on wire `n - 2`, `H` on wire `n - 1`. -/
def mcH_0132 (n : ℕ) : Circ :=
  conjCtrl n (List.replicate (n - 2) false)
    (chain n [swapAdj n (n - 2), mcH_anc (n - 2), swapAdj n (n - 2)])

lemma hasType_mcH_0132 {n : ℕ} (hn : 2 ≤ n) : HasType (mcH_0132 n) n := by
  unfold mcH_0132
  apply hasType_conjCtrl (by simp)
  apply hasType_chain
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact hasType_swapAdj (by omega)
  · have h := hasType_mcH_anc (n - 2)
    have heq : n - 2 + 2 = n := by omega
    simpa [heq] using h
  · exact hasType_swapAdj (by omega)

/-! ### Computable Bit Extraction & Gray-Code Adjacency / Box Recognizers -/

/-- Extract bits `[f lo, f (lo + 1), ..., f (hi - 1)]` from `f : Fin n → Bool`. -/
def sliceBits (n : ℕ) (f : Fin n → Bool) (lo hi : ℕ) : List Bool :=
  (List.range (hi - lo)).map fun d =>
    if h : lo + d < n then f ⟨lo + d, h⟩ else false

lemma sliceBits_length (n : ℕ) (f : Fin n → Bool) (lo hi : ℕ) :
    (sliceBits n f lo hi).length = hi - lo := by
  simp [sliceBits]

/-- Computable unique bit index `j < n` where `G_n(a)` and `G_n(a + 1)` differ (Footnote 7). -/
def grayDiffPos (n a : ℕ) (ha : a + 1 < 2 ^ n) : ℕ :=
  let ba := grayBits n ⟨a, by omega⟩
  let ba1 := grayBits n ⟨a + 1, ha⟩
  match (List.finRange n).find? (fun j => ba j != ba1 j) with
  | some j => j.val
  | none => 0

lemma grayDiffPos_lt {n a : ℕ} (hn : 0 < n) (ha : a + 1 < 2 ^ n) :
    grayDiffPos n a ha < n := by
  unfold grayDiffPos
  dsimp only
  cases (List.finRange n).find? (fun j => grayBits n ⟨a, by omega⟩ j != grayBits n ⟨a + 1, ha⟩ j) with
  | none => exact hn
  | some j => exact j.isLt

/-- Subcase 1 recognizer for `D(H_[a,b] H_[c,d])`: finds `(j1, j2)` with `j1 < j2 < n` such that
`G_n(a) = x 0 y 0 z`, `G_n(b) = x 1 y 0 z`, `G_n(c) = x 0 y 1 z`, `G_n(d) = x 1 y 1 z`. -/
def findGrayBox1 (n : ℕ) (a b c d : Fin (2 ^ n)) : Option (ℕ × ℕ) :=
  let ga := grayBits n a
  let gb := grayBits n b
  let gc := grayBits n c
  let gd := grayBits n d
  let pairs := (List.finRange n).flatMap fun j1 =>
    (List.finRange n).filterMap fun j2 =>
      if j1.val < j2.val then some (j1, j2) else none
  match pairs.find? fun (j1, j2) =>
    (ga j1 == false) && (ga j2 == false) &&
    (gb j1 == true)  && (gb j2 == false) &&
    (gc j1 == false) && (gc j2 == true)  &&
    (gd j1 == true)  && (gd j2 == true)  &&
    (List.finRange n).all (fun i =>
      if i == j1 || i == j2 then true
      else (gb i == ga i) && (gc i == ga i) && (gd i == ga i)) with
  | some (j1, j2) => some (j1.val, j2.val)
  | none => none

/-- Subcase 2 recognizer for `D(H_[a,b] H_[c,d])`: finds `(j1, j2)` with `j1 < j2 < n` such that
`G_n(a) = x 0 y 0 z`, `G_n(b) = x 0 y 1 z`, `G_n(c) = x 1 y 0 z`, `G_n(d) = x 1 y 1 z`. -/
def findGrayBox2 (n : ℕ) (a b c d : Fin (2 ^ n)) : Option (ℕ × ℕ) :=
  let ga := grayBits n a
  let gb := grayBits n b
  let gc := grayBits n c
  let gd := grayBits n d
  let pairs := (List.finRange n).flatMap fun j1 =>
    (List.finRange n).filterMap fun j2 =>
      if j1.val < j2.val then some (j1, j2) else none
  match pairs.find? fun (j1, j2) =>
    (ga j1 == false) && (ga j2 == false) &&
    (gb j1 == false) && (gb j2 == true)  &&
    (gc j1 == true)  && (gc j2 == false) &&
    (gd j1 == true)  && (gd j2 == true)  &&
    (List.finRange n).all (fun i =>
      if i == j1 || i == j2 then true
      else (gb i == ga i) && (gc i == ga i) && (gd i == ga i)) with
  | some (j1, j2) => some (j1.val, j2.val)
  | none => none

/-- Return the two smallest elements `e < f` of `Fin (2^n) \ {a, b, c, d}` (used in Subcase 4
of `D(H_[a,b] H_[c,d])` when `|{a, b, c, d}| < 4`; guaranteed to exist since `2^n ≥ 8`). -/
def twoSmallestOutside (n : ℕ) (hn : 3 ≤ n) (a b c d : Fin (2 ^ n)) :
    Fin (2 ^ n) × Fin (2 ^ n) :=
  let avail := (List.finRange (2 ^ n)).filter fun x =>
    x != a && x != b && x != c && x != d
  let h8 : 8 ≤ 2 ^ n := eight_le_two_pow hn
  match avail with
  | e :: f :: _ => (e, f)
  | _ => (⟨0, by omega⟩, ⟨1, by omega⟩)

/-! ### Definition 8.3: Decoding Each of the 4 Generator Families of `𝒫_{2^n}` (`n ≥ 3`) -/

/-- Case 1 (adjacent): `D((-1)_[a] (-1)_[a+1])` on `n ≥ 3` qubits (p. 11). -/
def DnNegNegAdj (n : ℕ) (_hn : 3 ≤ n) (a : ℕ) (ha : a + 1 < 2 ^ n) : Circ :=
  let k := grayDiffPos n a ha
  let ga := grayBits n ⟨a, by omega⟩
  let x := sliceBits n ga 0 k
  let y := sliceBits n ga (k + 1) n
  placeMc1 n k x y (mcZ_anc (n - 1))

lemma hasType_DnNegNegAdj {n : ℕ} (hn : 3 ≤ n) (a : ℕ) (ha : a + 1 < 2 ^ n) :
    HasType (DnNegNegAdj n hn a ha) n := by
  unfold DnNegNegAdj
  have hk : grayDiffPos n a ha < n := grayDiffPos_lt (by omega) ha
  have hmc : HasType (mcZ_anc (n - 1)) n := by
    have h := hasType_mcZ_anc (n - 1)
    have heq : n - 1 + 1 = n := by omega
    simpa [heq] using h
  apply hasType_placeMc1 hk _ hmc
  simp [sliceBits_length]; omega

/-- Leftward sequential product `∏←_{k=lo}^{hi-1} f k = f (hi-1) ∘ ... ∘ f lo` (`idN n` if empty). -/
def seqProdLeft (n lo : ℕ) : (len : ℕ) → (ℕ → Circ) → Circ
  | 0, _ => idN n
  | 1, f => f lo
  | d + 2, f => .seq (f (lo + d + 1)) (seqProdLeft n lo (d + 1) f)

lemma hasType_seqProdLeft {n lo len : ℕ} {f : ℕ → Circ}
    (hf : ∀ k, lo ≤ k → k < lo + len → HasType (f k) n) :
    HasType (seqProdLeft n lo len f) n := by
  induction len with
  | zero => exact hasType_idN n
  | succ len ih =>
    cases len with
    | zero => exact hf lo (le_refl _) (by omega)
    | succ d =>
      exact .seq (hf (lo + d + 1) (by omega) (by omega))
        (ih (fun k h1 h2 => hf k h1 (by omega)))

/-- Case 1 (general): `D((-1)_[a] (-1)_[b])` on `n ≥ 3` qubits (Definition 8.3, p. 11). -/
def DnNegNeg (n : ℕ) (hn : 3 ≤ n) (a b : Fin (2 ^ n)) : Circ :=
  if a.val = b.val then idN n
  else if a.val < b.val then
    seqProdLeft n a.val (b.val - a.val) fun k =>
      if hk : k + 1 < 2 ^ n then DnNegNegAdj n hn k hk else idN n
  else
    seqProdLeft n b.val (a.val - b.val) fun k =>
      if hk : k + 1 < 2 ^ n then DnNegNegAdj n hn k hk else idN n

lemma hasType_DnNegNeg {n : ℕ} (hn : 3 ≤ n) (a b : Fin (2 ^ n)) :
    HasType (DnNegNeg n hn a b) n := by
  unfold DnNegNeg
  split_ifs
  · exact hasType_idN n
  · apply hasType_seqProdLeft; intro k _ _
    split_ifs with hk
    · exact hasType_DnNegNegAdj hn k hk
    · exact hasType_idN n
  · apply hasType_seqProdLeft; intro k _ _
    split_ifs with hk
    · exact hasType_DnNegNegAdj hn k hk
    · exact hasType_idN n

/-- Case 2 (adjacent):
- `useUpper = false` gives `D((-1)_[a] X_[a, a+1])` using `(-1)^β XZ`
- `useUpper = true` gives `D((-1)_[a+1] X_[a, a+1])` using `(-1)^β ZX`
where `G_n(a) = x β y` and `G_n(a + 1) = x (¬β) y` (Definition 8.3, p. 11). -/
def DnNegXAdj (n : ℕ) (hn : 3 ≤ n) (useUpper : Bool) (a : ℕ) (ha : a + 1 < 2 ^ n) : Circ :=
  let k := grayDiffPos n a ha
  let hk : k < n := grayDiffPos_lt (by omega) ha
  let ga := grayBits n ⟨a, by omega⟩
  let β := ga ⟨k, hk⟩
  let x := sliceBits n ga 0 k
  let y := sliceBits n ga (k + 1) n
  let body := if useUpper then mcSignedZX (n - 1) β else mcSignedXZ (n - 1) β
  placeMc1 n k x y body

lemma hasType_DnNegXAdj {n : ℕ} (hn : 3 ≤ n) (useUpper : Bool) (a : ℕ) (ha : a + 1 < 2 ^ n) :
    HasType (DnNegXAdj n hn useUpper a ha) n := by
  unfold DnNegXAdj
  have hk : grayDiffPos n a ha < n := grayDiffPos_lt (by omega) ha
  set β : Bool := grayBits n ⟨a, by omega⟩ ⟨grayDiffPos n a ha, hk⟩
  have hbody : HasType (if useUpper then mcSignedZX (n - 1) β else mcSignedXZ (n - 1) β) n := by
    have heq : n - 1 + 1 = n := by omega
    split_ifs
    · simpa [heq] using hasType_mcSignedZX (n - 1) β
    · simpa [heq] using hasType_mcSignedXZ (n - 1) β
  apply hasType_placeMc1 hk _ hbody
  simp [sliceBits_length]; omega

/-- Case 2 (core inductive recurrence on `b - a` for `a < b < 2^n`, Definition 8.3, p. 11):
- `useUpper = false` computes `D((-1)_[a] X_[a,b])`
- `useUpper = true` computes `D((-1)_[b] X_[a,b])`. -/
def DnNegXCore (n : ℕ) (hn : 3 ≤ n) (useUpper : Bool) (a b : ℕ)
    (hab : a < b) (hb : b < 2 ^ n) : Circ :=
  if h1 : b = a + 1 then
    DnNegXAdj n hn useUpper a (by omega)
  else if (b - a) % 2 = 1 then
    -- b - a ≥ 3 odd
    let left := DnNegXAdj n hn true a (by omega)
    let mid  := DnNegXCore n hn useUpper (a + 1) b (by omega) hb
    let right := DnNegXAdj n hn false a (by omega)
    .seq left (.seq mid right)
  else
    -- b - a ≥ 2 even
    let left := DnNegXAdj n hn false (b - 1) (by omega)
    let mid  := DnNegXCore n hn useUpper a (b - 1) (by omega) (by omega)
    let right := DnNegXAdj n hn true (b - 1) (by omega)
    .seq left (.seq mid right)
termination_by b - a

lemma hasType_DnNegXCore {n : ℕ} (hn : 3 ≤ n) (useUpper : Bool) (a b : ℕ)
    (hab : a < b) (hb : b < 2 ^ n) :
    HasType (DnNegXCore n hn useUpper a b hab hb) n := by
  induction hd : b - a using Nat.strong_induction_on generalizing a b useUpper with
  | _ d ih =>
    unfold DnNegXCore
    split_ifs with h1 hodd
    · exact hasType_DnNegXAdj hn useUpper a (by omega)
    · exact .seq (hasType_DnNegXAdj hn true a (by omega))
        (.seq (ih (b - (a + 1)) (by omega) useUpper (a + 1) b (by omega) hb rfl)
              (hasType_DnNegXAdj hn false a (by omega)))
    · exact .seq (hasType_DnNegXAdj hn false (b - 1) (by omega))
        (.seq (ih (b - 1 - a) (by omega) useUpper a (b - 1) (by omega) (by omega) rfl)
              (hasType_DnNegXAdj hn true (b - 1) (by omega)))

/-- Case 2 (general `c, a, b` with `a ≠ b`, Definition 8.3, pp. 11–12):
- Handles `a < b` and `a > b` symmetrically,
- If `c = a` or `c = b`, uses `DnNegXCore` directly,
- If `c ≠ a, b`, returns `D((-1)_[c] (-1)_[a]) ∘ D((-1)_[a] X_[a,b])`. -/
def DnNegX (n : ℕ) (hn : 3 ≤ n) (c a b : Fin (2 ^ n)) (hab : a ≠ b) : Circ :=
  let base_a : Circ :=
    if hlt : a.val < b.val then DnNegXCore n hn false a.val b.val hlt b.isLt
    else DnNegXCore n hn true b.val a.val (by
      have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv); omega) a.isLt
  let base_b : Circ :=
    if hlt : a.val < b.val then DnNegXCore n hn true a.val b.val hlt b.isLt
    else DnNegXCore n hn false b.val a.val (by
      have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv); omega) a.isLt
  if c = a then base_a
  else if c = b then base_b
  else .seq (DnNegNeg n hn c a) base_a

lemma hasType_DnNegX {n : ℕ} (hn : 3 ≤ n) (c a b : Fin (2 ^ n)) (hab : a ≠ b) :
    HasType (DnNegX n hn c a b hab) n := by
  unfold DnNegX
  dsimp only
  split_ifs <;>
    first
    | exact hasType_DnNegXCore hn _ _ _ _ _
    | exact .seq (hasType_DnNegNeg hn c a) (hasType_DnNegXCore hn _ _ _ _ _)

/-- Case 3: `D(X_[a,b] X_[c,d]) := D((-1)_[a] X_[a,b]) ∘ D((-1)_[b] X_[c,d])` (p. 12). -/
def DnXX (n : ℕ) (hn : 3 ≤ n) (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) : Circ :=
  .seq (DnNegX n hn a a b hab) (DnNegX n hn b c d hcd)

lemma hasType_DnXX {n : ℕ} (hn : 3 ≤ n) (a b c d : Fin (2 ^ n)) (hab : a ≠ b) (hcd : c ≠ d) :
    HasType (DnXX n hn a b c d hab hcd) n :=
  .seq (hasType_DnNegX hn a a b hab) (hasType_DnNegX hn b c d hcd)

/-- Non-`HH` decoder used to decode `Σ_{a,b,c,d}` and `Σ'_{a,b,c,d}` (which by Definition 8.3
and Appendix E.1 contain no `HH` generators, avoiding any circularity in `DnHH`). -/
def DnNoHHGen (n : ℕ) (hn : 3 ≤ n) : GenP (2 ^ n) → Circ
  | .negNeg a b => DnNegNeg n hn a b
  | .negX c a b hab => DnNegX n hn c a b hab
  | .XX a b c d hab hcd => DnXX n hn a b c d hab hcd
  | .HH _ _ _ _ _ _ => idN n

def DnNoHH (n : ℕ) (hn : 3 ≤ n) : WordP (2 ^ n) → Circ
  | [] => idN n
  | g :: ws => .seq (DnNoHHGen n hn g) (DnNoHH n hn ws)

lemma hasType_DnNoHHGen {n : ℕ} (hn : 3 ≤ n) (g : GenP (2 ^ n)) :
    HasType (DnNoHHGen n hn g) n := by
  cases g with
  | negNeg a b => exact hasType_DnNegNeg hn a b
  | negX c a b hab => exact hasType_DnNegX hn c a b hab
  | XX a b c d hab hcd => exact hasType_DnXX hn a b c d hab hcd
  | HH _ _ _ _ _ _ => exact hasType_idN n

lemma hasType_DnNoHH {n : ℕ} (hn : 3 ≤ n) (w : WordP (2 ^ n)) :
    HasType (DnNoHH n hn w) n := by
  induction w with
  | nil => exact hasType_idN n
  | cons g ws ih => exact .seq (hasType_DnNoHHGen hn g) ih

/-- Case 4 (distinct 4-tuple `|{a, b, c, d}| = 4`, Definition 8.3, p. 12):
- Subcase 1: `findGrayBox1` matches `G_n(a)=x0y0z, G_n(b)=x1y0z, G_n(c)=x0y1z, G_n(d)=x1y1z`
- Subcase 2: `findGrayBox2` matches `G_n(a)=x0y0z, G_n(b)=x0y1z, G_n(c)=x1y0z, G_n(d)=x1y1z`
- Subcase 3: `D(Σ_{a,b,c,d}) ∘ mcH_0132 n ∘ D(Σ'_{a,b,c,d})`. -/
def DnHHDistinct (n : ℕ) (hn : 3 ≤ n) (M : Fig8Macros n hn) (a b c d : Fin (2 ^ n)) : Circ :=
  let ga := grayBits n a
  match findGrayBox1 n a b c d with
  | some (j1, j2) =>
    if j1 < j2 ∧ j2 < n then
      placeMcH_Hbox n j1 j2 (sliceBits n ga 0 j1) (sliceBits n ga (j1 + 1) j2) (sliceBits n ga (j2 + 1) n)
    else idN n
  | none =>
    match findGrayBox2 n a b c d with
    | some (j1, j2) =>
      if j1 < j2 ∧ j2 < n then
        placeMcH_boxH n j1 j2 (sliceBits n ga 0 j1) (sliceBits n ga (j1 + 1) j2) (sliceBits n ga (j2 + 1) n)
      else idN n
    | none =>
      .seq (DnNoHH n hn (M.sigma a b c d))
        (.seq (mcH_0132 n) (DnNoHH n hn (M.sigma' a b c d)))

lemma hasType_DnHHDistinct {n : ℕ} (hn : 3 ≤ n) (M : Fig8Macros n hn) (a b c d : Fin (2 ^ n)) :
    HasType (DnHHDistinct n hn M a b c d) n := by
  unfold DnHHDistinct
  cases findGrayBox1 n a b c d with
  | some p =>
    rcases p with ⟨j1, j2⟩
    dsimp only
    split_ifs with h
    · apply hasType_placeMcH_Hbox (by omega)
      simp [sliceBits_length]; omega
    · exact hasType_idN n
  | none =>
    dsimp only
    cases findGrayBox2 n a b c d with
    | some p =>
      rcases p with ⟨j1, j2⟩
      dsimp only
      split_ifs with h
      · apply hasType_placeMcH_boxH (by omega)
        simp [sliceBits_length]; omega
      · exact hasType_idN n
    | none =>
      exact .seq (hasType_DnNoHH hn _) (.seq (hasType_mcH_0132 (by omega)) (hasType_DnNoHH hn _))

/-- Case 4 (general `H_[a,b] H_[c,d]` with `a ≠ b`, `c ≠ d`, Definition 8.3, p. 12):
- If `|{a, b, c, d}| = 4`, uses `DnHHDistinct`.
- Otherwise (`|{a, b, c, d}| < 4`), takes the two smallest `e < f ∉ {a, b, c, d}` and returns
  `D(H_[a,b] H_[e,f]) ∘ D(H_[e,f] H_[c,d])`. -/
def DnHH (n : ℕ) (hn : 3 ≤ n) (M : Fig8Macros n hn) (a b c d : Fin (2 ^ n)) : Circ :=
  if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
    DnHHDistinct n hn M a b c d
  else
    let (e, f) := twoSmallestOutside n hn a b c d
    .seq (DnHHDistinct n hn M a b e f) (DnHHDistinct n hn M e f c d)

lemma hasType_DnHH {n : ℕ} (hn : 3 ≤ n) (M : Fig8Macros n hn) (a b c d : Fin (2 ^ n)) :
    HasType (DnHH n hn M a b c d) n := by
  unfold DnHH
  split_ifs
  · exact hasType_DnHHDistinct hn M a b c d
  · exact .seq (hasType_DnHHDistinct hn M _ _ _ _) (hasType_DnHHDistinct hn M _ _ _ _)

/-- **Definition 8.3 (`D` on generators of `𝒫_{2^n}`, `n ≥ 3`)**. -/
def DnGen (n : ℕ) (hn : 3 ≤ n) (M : Fig8Macros n hn) : GenP (2 ^ n) → Circ
  | .negNeg a b => DnNegNeg n hn a b
  | .negX c a b hab => DnNegX n hn c a b hab
  | .XX a b c d hab hcd => DnXX n hn a b c d hab hcd
  | .HH a b c d _ _ => DnHH n hn M a b c d

lemma hasType_DnGen {n : ℕ} (hn : 3 ≤ n) (M : Fig8Macros n hn) (g : GenP (2 ^ n)) :
    HasType (DnGen n hn M g) n := by
  cases g with
  | negNeg a b => exact hasType_DnNegNeg hn a b
  | negX c a b hab => exact hasType_DnNegX hn c a b hab
  | XX a b c d hab hcd => exact hasType_DnXX hn a b c d hab hcd
  | HH a b c d _ _ => exact hasType_DnHH hn M a b c d

/-- **Definition 8.3 (`D : 𝒫_{2^n}* → QC` for `n ≥ 3`)**: monoid homomorphism decoding any
word in `𝒫_{2^n}*` into an `n`-qubit Real-Clifford+CH circuit. -/
def Dn (n : ℕ) (hn : 3 ≤ n) (M : Fig8Macros n hn) : WordP (2 ^ n) → Circ
  | [] => idN n
  | g :: ws => .seq (DnGen n hn M g) (Dn n hn M ws)

/-- Every decoded circuit `Dn n hn M w` is well-typed on `n` qubits (PROVED zero `sorry`). -/
theorem hasType_Dn {n : ℕ} (hn : 3 ≤ n) (M : Fig8Macros n hn) (w : WordP (2 ^ n)) :
    HasType (Dn n hn M w) n := by
  induction w with
  | nil => exact hasType_idN n
  | cons g ws ih => exact .seq (hasType_DnGen hn M g) ih

/-- `Dn` is a monoid homomorphism modulo PROP (`QC`): `D(u ++ v) = D(u) ∘ D(v)` (PROVED zero `sorry`). -/
theorem Dn_append {n : ℕ} (hn : 3 ≤ n) (M : Fig8Macros n hn) (u v : WordP (2 ^ n)) :
    PROPEqv n (Dn n hn M (u ++ v)) (.seq (Dn n hn M u) (Dn n hn M v)) := by
  induction u with
  | nil =>
    exact PROPEqv.symm (.id_left (hasType_Dn hn M v))
  | cons g us ih =>
    have h1 : PROPEqv n (.seq (DnGen n hn M g) (Dn n hn M (us ++ v)))
                        (.seq (DnGen n hn M g) (.seq (Dn n hn M us) (Dn n hn M v))) :=
      .seq_cong ih (.refl (hasType_DnGen hn M g))
    have h2 : PROPEqv n (.seq (DnGen n hn M g) (.seq (Dn n hn M us) (Dn n hn M v)))
                        (.seq (.seq (DnGen n hn M g) (Dn n hn M us)) (Dn n hn M v)) :=
      PROPEqv.symm (.seq_assoc (hasType_Dn hn M v) (hasType_Dn hn M us) (hasType_DnGen hn M g))
    exact .trans h1 h2

end Circ

end RealCliffordCH

end
