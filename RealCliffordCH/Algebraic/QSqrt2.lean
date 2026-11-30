module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact Arithmetic in `ℚ(√2)` and `ℤ[1/√2]`

This module defines the quadratic field `QSqrt2 = ℚ(√2)` with canonical representation `a + b√2`
(`a, b : ℚ`), decidable equality, `Field` instance, the dyadic subring predicate `IsZInvSqrt2`
characterizing `ℤ[1/√2] ⊂ ℚ(√2)`, and injective ring homomorphisms into `ℝ` and `ℂ`.

Because every generator of Real-Clifford+CH quantum circuits has matrix entries in `ℤ[1/√2]`,
checking matrix equality in `ℂ` reduces via `toComplex_injective` to decidable equality in
`QSqrt2`.
-/

namespace RealCliffordCH

/-- An element `a + b * √2` of the quadratic field `ℚ(√2)`. -/
@[ext]
structure QSqrt2 where
  a : ℚ
  b : ℚ
  deriving DecidableEq, Repr

namespace QSqrt2

/-- Embedding of `ℚ` into `ℚ(√2)`. -/
def ofRat (q : ℚ) : QSqrt2 := ⟨q, 0⟩

/-- The element `√2`. -/
def sqrt2 : QSqrt2 := ⟨0, 1⟩

/-- The element `1 / √2 = (1/2) * √2`. -/
def invSqrt2 : QSqrt2 := ⟨0, 1 / 2⟩

instance : Zero QSqrt2 := ⟨⟨0, 0⟩⟩
instance : One QSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub QSqrt2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg QSqrt2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul QSqrt2 := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : NatCast QSqrt2 := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast QSqrt2 := ⟨fun z => ⟨z, 0⟩⟩
instance : RatCast QSqrt2 := ⟨fun q => ⟨q, 0⟩⟩

/-- Norm `N(a + b√2) = a² - 2b²`. -/
def norm (x : QSqrt2) : ℚ := x.a * x.a - 2 * x.b * x.b

instance : Inv QSqrt2 := ⟨fun x =>
  if x = 0 then 0 else ⟨x.a / x.norm, -x.b / x.norm⟩⟩

@[simp] lemma zero_a : (0 : QSqrt2).a = 0 := rfl
@[simp] lemma zero_b : (0 : QSqrt2).b = 0 := rfl
@[simp] lemma one_a : (1 : QSqrt2).a = 1 := rfl
@[simp] lemma one_b : (1 : QSqrt2).b = 0 := rfl
@[simp] lemma add_a (x y : QSqrt2) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : QSqrt2) : (x + y).b = x.b + y.b := rfl
@[simp] lemma sub_a (x y : QSqrt2) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : QSqrt2) : (x - y).b = x.b - y.b := rfl
@[simp] lemma neg_a (x : QSqrt2) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : QSqrt2) : (-x).b = -x.b := rfl
@[simp] lemma mul_a (x y : QSqrt2) : (x * y).a = x.a * y.a + 2 * x.b * y.b := rfl
@[simp] lemma mul_b (x y : QSqrt2) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : QSqrt2).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : QSqrt2).b = 0 := rfl
@[simp] lemma intCast_a (z : ℤ) : (z : QSqrt2).a = z := rfl
@[simp] lemma intCast_b (z : ℤ) : (z : QSqrt2).b = 0 := rfl
@[simp] lemma ratCast_a (q : ℚ) : (q : QSqrt2).a = q := rfl
@[simp] lemma ratCast_b (q : ℚ) : (q : QSqrt2).b = 0 := rfl

instance : CommRing QSqrt2 where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

lemma norm_ne_zero_of_ne_zero {x : QSqrt2} (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro h
  apply hx
  have h1 : x.a * x.a = 2 * x.b * x.b := by
    unfold norm at h; linarith
  have hsq : (x.a : ℝ) ^ 2 = 2 * (x.b : ℝ) ^ 2 := by
    have h2 : ((x.a * x.a : ℚ) : ℝ) = ((2 * x.b * x.b : ℚ) : ℝ) := congrArg Rat.cast h1
    push_cast at h2
    linarith
  by_cases hb : x.b = 0
  · have ha : x.a = 0 := by
      unfold norm at h
      rw [hb] at h
      nlinarith
    ext <;> simp [ha, hb]
  · exfalso
    have hbr : (x.b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hq : ((x.a / x.b : ℚ) : ℝ) ^ 2 = 2 := by
      push_cast
      rw [div_pow, hsq]
      field_simp [hbr]
    have hsqrt : Real.sqrt 2 = |((x.a / x.b : ℚ) : ℝ)| := by
      rw [← Real.sqrt_sq_eq_abs, hq]
    have hrat : ∃ q : ℚ, (q : ℝ) = Real.sqrt 2 := by
      refine ⟨|x.a / x.b|, ?_⟩
      rw [Rat.cast_abs, ← hsqrt]
    exact irrational_sqrt_two hrat

instance : Field QSqrt2 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := by simp [Inv.inv]
  mul_inv_cancel x hx := by
    have hn : x.norm ≠ 0 := norm_ne_zero_of_ne_zero hx
    change x * (if x = 0 then 0 else ⟨x.a / x.norm, -x.b / x.norm⟩) = 1
    simp only [hx, ↓reduceIte]
    ext
    · simp only [mul_a, one_a]
      have hne : x.a * x.a - 2 * x.b * x.b ≠ 0 := hn
      unfold norm
      rw [mul_div_assoc', mul_div_assoc', ← add_div]
      rw [div_eq_one_iff_eq hne]
      ring
    · simp only [mul_b, one_b]
      unfold norm
      ring
  qsmul := _
  nnqsmul := _
  ratCast_def q := by
    change (⟨q, 0⟩ : QSqrt2) = (⟨(q.num : ℚ), 0⟩ : QSqrt2) * (⟨(q.den : ℚ), 0⟩ : QSqrt2)⁻¹
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hne : (⟨(q.den : ℚ), 0⟩ : QSqrt2) ≠ 0 := by
      intro h
      exact hd (congrArg QSqrt2.a h)
    change (⟨q, 0⟩ : QSqrt2) = (⟨(q.num : ℚ), 0⟩ : QSqrt2) *
      (if (⟨(q.den : ℚ), 0⟩ : QSqrt2) = 0 then 0
       else ⟨(q.den : ℚ) / (⟨(q.den : ℚ), 0⟩ : QSqrt2).norm,
             -0 / (⟨(q.den : ℚ), 0⟩ : QSqrt2).norm⟩)
    simp only [hne, ↓reduceIte]
    ext
    · simp only [mul_a, norm]
      have hsq : (q.den : ℚ) * (q.den : ℚ) - 2 * 0 * 0 = (q.den : ℚ) * (q.den : ℚ) := by ring
      rw [hsq]
      calc
        q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        _ = (q.num : ℚ) * ((q.den : ℚ) / ((q.den : ℚ) * (q.den : ℚ))) + 2 * 0 * (-0 / ((q.den : ℚ) * (q.den : ℚ))) := by
          field_simp [hd]; ring
    · simp [mul_b]

@[simp] lemma invSqrt2_mul_self : invSqrt2 * invSqrt2 = ⟨1 / 2, 0⟩ := by
  ext <;> norm_num [invSqrt2]

@[simp] lemma ofNat_a (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : QSqrt2).a = n := by
  have : (OfNat.ofNat n : QSqrt2) = (n : QSqrt2) := (Nat.cast_ofNat (n := n)).symm
  rw [this]; rfl
@[simp] lemma ofNat_b (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : QSqrt2).b = 0 := by
  have : (OfNat.ofNat n : QSqrt2) = (n : QSqrt2) := (Nat.cast_ofNat (n := n)).symm
  rw [this]; rfl
@[simp] lemma two_a : (2 : QSqrt2).a = 2 := ofNat_a 2
@[simp] lemma two_b : (2 : QSqrt2).b = 0 := ofNat_b 2

@[simp] lemma sqrt2_mul_self : sqrt2 * sqrt2 = (2 : QSqrt2) := by
  change sqrt2 * sqrt2 = ⟨2, 0⟩
  ext <;> norm_num [sqrt2]

@[simp] lemma sqrt2_mul_invSqrt2 : sqrt2 * invSqrt2 = 1 := by
  ext <;> norm_num [sqrt2, invSqrt2]

/-- Ring homomorphism `ℚ(√2) →+* ℝ`. -/
noncomputable def toReal : QSqrt2 →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_b]
    push_cast
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
  map_zero' := by simp
  map_add' x y := by
    simp only [add_a, add_b]
    push_cast
    ring

lemma toReal_injective : Function.Injective toReal := by
  intro x y h
  have hsub : toReal (x - y) = 0 := by rw [map_sub, h, sub_self]
  by_contra hne
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h1 : toReal ((x - y) * (x - y)⁻¹) = 1 := by rw [mul_inv_cancel₀ hxy, map_one]
  rw [map_mul, hsub, zero_mul] at h1
  exact zero_ne_one h1

/-- Ring homomorphism `ℚ(√2) →+* ℂ`. -/
noncomputable def toComplex : QSqrt2 →+* ℂ :=
  (algebraMap ℝ ℂ).comp toReal

lemma toComplex_injective : Function.Injective toComplex :=
  Complex.ofReal_injective.comp toReal_injective

/-- Membership predicate for the subring `ℤ[1/√2] ⊂ ℚ(√2)`:
`x ∈ ℤ[1/√2]` iff `∃ k : ℕ, ∃ m n : ℤ, x = (m / 2^k) + (n / 2^k)√2`. -/
def IsZInvSqrt2 (x : QSqrt2) : Prop :=
  ∃ (k : ℕ) (m n : ℤ), x.a = (m : ℚ) / (2 : ℚ) ^ k ∧ x.b = (n : ℚ) / (2 : ℚ) ^ k

lemma isZInvSqrt2_zero : IsZInvSqrt2 0 :=
  ⟨0, 0, 0, by simp, by simp⟩

lemma isZInvSqrt2_one : IsZInvSqrt2 1 :=
  ⟨0, 1, 0, by simp, by simp⟩

lemma isZInvSqrt2_neg_one : IsZInvSqrt2 (-1) :=
  ⟨0, -1, 0, by simp, by simp⟩

lemma isZInvSqrt2_invSqrt2 : IsZInvSqrt2 invSqrt2 :=
  ⟨1, 0, 1, by simp [invSqrt2], by simp [invSqrt2]⟩

lemma isZInvSqrt2_neg {x : QSqrt2} (hx : IsZInvSqrt2 x) : IsZInvSqrt2 (-x) := by
  rcases hx with ⟨k, m, n, ha, hb⟩
  refine ⟨k, -m, -n, ?_, ?_⟩
  · simp [ha, neg_div]
  · simp [hb, neg_div]

lemma isZInvSqrt2_add {x y : QSqrt2} (hx : IsZInvSqrt2 x) (hy : IsZInvSqrt2 y) :
    IsZInvSqrt2 (x + y) := by
  rcases hx with ⟨k₁, m₁, n₁, ha₁, hb₁⟩
  rcases hy with ⟨k₂, m₂, n₂, ha₂, hb₂⟩
  refine ⟨k₁ + k₂, m₁ * 2 ^ k₂ + m₂ * 2 ^ k₁, n₁ * 2 ^ k₂ + n₂ * 2 ^ k₁, ?_, ?_⟩
  · simp only [add_a, ha₁, ha₂, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have h1 : (2 : ℚ) ^ k₁ ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ k₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_add]
    field_simp [h1, h2]
  · simp only [add_b, hb₁, hb₂, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have h1 : (2 : ℚ) ^ k₁ ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ k₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_add]
    field_simp [h1, h2]

lemma isZInvSqrt2_mul {x y : QSqrt2} (hx : IsZInvSqrt2 x) (hy : IsZInvSqrt2 y) :
    IsZInvSqrt2 (x * y) := by
  rcases hx with ⟨k₁, m₁, n₁, ha₁, hb₁⟩
  rcases hy with ⟨k₂, m₂, n₂, ha₂, hb₂⟩
  refine ⟨k₁ + k₂, m₁ * m₂ + 2 * n₁ * n₂, m₁ * n₂ + n₁ * m₂, ?_, ?_⟩
  · simp only [mul_a, ha₁, ha₂, hb₁, hb₂, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have h1 : (2 : ℚ) ^ k₁ ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ k₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_add]
    field_simp [h1, h2]
  · simp only [mul_b, ha₁, ha₂, hb₁, hb₂, Int.cast_add, Int.cast_mul]
    have h1 : (2 : ℚ) ^ k₁ ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ k₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_add]
    field_simp [h1, h2]

end QSqrt2

/-!
## Pure `Int`-Based Dyadic Arithmetic `Dyadic2` & Computable `MatL` Matrix Checker

In Lean 4 / Mathlib, `Rat.add` is opaque to kernel `decide`, so `decide` gets stuck on `ℚ`
matrix entries. Since every Real-Clifford+CH matrix entry lies in `ℤ[1/√2]`, `Dyadic2` represents
`(a + b√2) / 2^k` using ONLY `Int` and `Nat`. `MatL := List (List Dyadic2)` stores materialized
entries, bridged to `Matrix (Fin k) (Fin k) QSqrt2` via `MatRepresents` and `matBeq`.
This lets `by decide` (100% kernel-checked, ZERO `native_decide`, ZERO custom axioms) verify
concrete `4×4`, `6×6`, and `8×8` matrix identities instantaneously!
-/

/-- Exact unnormalized dyadic element `(a + b√2) / 2^k ∈ ℤ[1/√2]` using pure `Int` and `Nat`. -/
structure Dyadic2 where
  a : ℤ
  b : ℤ
  k : ℕ
  deriving DecidableEq, Repr

namespace Dyadic2

def zero : Dyadic2 := ⟨0, 0, 0⟩
def one : Dyadic2 := ⟨1, 0, 0⟩
def negOne : Dyadic2 := ⟨-1, 0, 0⟩
def invSqrt2 : Dyadic2 := ⟨0, 1, 1⟩
def negInvSqrt2 : Dyadic2 := ⟨0, -1, 1⟩

/-- Exact embedding `Dyadic2 → QSqrt2`: `⟨a, b, k⟩ ↦ (a / 2^k) + (b / 2^k)√2`. -/
def toQSqrt2 (x : Dyadic2) : QSqrt2 :=
  ⟨(x.a : ℚ) / (2 : ℚ) ^ x.k, (x.b : ℚ) / (2 : ℚ) ^ x.k⟩

def neg (x : Dyadic2) : Dyadic2 := ⟨-x.a, -x.b, x.k⟩

def add (x y : Dyadic2) : Dyadic2 :=
  if x.a == 0 && x.b == 0 then y
  else if y.a == 0 && y.b == 0 then x
  else if x.k ≤ y.k then
    let s : ℤ := ((2 ^ (y.k - x.k) : ℕ) : ℤ)
    ⟨x.a * s + y.a, x.b * s + y.b, y.k⟩
  else
    let s : ℤ := ((2 ^ (x.k - y.k) : ℕ) : ℤ)
    ⟨x.a + y.a * s, x.b + y.b * s, x.k⟩

def mul (x y : Dyadic2) : Dyadic2 :=
  if (x.a == 0 && x.b == 0) || (y.a == 0 && y.b == 0) then zero
  else ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a, x.k + y.k⟩

/-- Pure `Int`-only semantic equality test (`x.beq y = true → x.toQSqrt2 = y.toQSqrt2`). -/
def beq (x y : Dyadic2) : Bool :=
  if x.k ≤ y.k then
    let s : ℤ := ((2 ^ (y.k - x.k) : ℕ) : ℤ)
    (x.a * s == y.a) && (x.b * s == y.b)
  else
    let s : ℤ := ((2 ^ (x.k - y.k) : ℕ) : ℤ)
    (x.a == y.a * s) && (x.b == y.b * s)

@[simp] lemma toQSqrt2_zero : zero.toQSqrt2 = 0 := by ext <;> simp [zero, toQSqrt2]
@[simp] lemma toQSqrt2_one : one.toQSqrt2 = 1 := by ext <;> simp [one, toQSqrt2]
@[simp] lemma toQSqrt2_negOne : negOne.toQSqrt2 = -1 := by ext <;> simp [negOne, toQSqrt2]
@[simp] lemma toQSqrt2_invSqrt2 : invSqrt2.toQSqrt2 = QSqrt2.invSqrt2 := by
  ext <;> norm_num [invSqrt2, toQSqrt2, QSqrt2.invSqrt2]
@[simp] lemma toQSqrt2_negInvSqrt2 : negInvSqrt2.toQSqrt2 = -QSqrt2.invSqrt2 := by
  ext <;> norm_num [negInvSqrt2, toQSqrt2, QSqrt2.invSqrt2]

@[simp] lemma toQSqrt2_neg (x : Dyadic2) : x.neg.toQSqrt2 = -x.toQSqrt2 := by
  ext <;> simp [neg, toQSqrt2, neg_div]

private lemma rat_pow_split {m n : ℕ} (h : m ≤ n) :
    (2 : ℚ) ^ n = (2 : ℚ) ^ m * (2 : ℚ) ^ (n - m) := by
  rw [← pow_add, Nat.add_sub_of_le h]

@[simp] lemma toQSqrt2_add (x y : Dyadic2) :
    (x.add y).toQSqrt2 = x.toQSqrt2 + y.toQSqrt2 := by
  unfold add
  split_ifs with hx hy hk
  · simp only [Bool.and_eq_true, beq_iff_eq] at hx
    ext <;> simp [toQSqrt2, hx.1, hx.2]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hy
    ext <;> simp [toQSqrt2, hy.1, hy.2]
  · have h1 : (2 : ℚ) ^ x.k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ (y.k - x.k) ≠ 0 := pow_ne_zero _ (by norm_num)
    ext <;>
    · simp only [toQSqrt2, QSqrt2.add_a, QSqrt2.add_b]
      push_cast
      rw [rat_pow_split hk]
      field_simp [h1, h2]
  · have hk' : y.k ≤ x.k := by omega
    have h1 : (2 : ℚ) ^ y.k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ (x.k - y.k) ≠ 0 := pow_ne_zero _ (by norm_num)
    ext <;>
    · simp only [toQSqrt2, QSqrt2.add_a, QSqrt2.add_b]
      push_cast
      rw [rat_pow_split hk']
      field_simp [h1, h2]

@[simp] lemma toQSqrt2_mul (x y : Dyadic2) :
    (x.mul y).toQSqrt2 = x.toQSqrt2 * y.toQSqrt2 := by
  unfold mul
  split_ifs with h0
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨hxa, hxb⟩ | ⟨hya, hyb⟩
    · ext <;> simp [zero, toQSqrt2, hxa, hxb]
    · ext <;> simp [zero, toQSqrt2, hya, hyb]
  · have h1 : (2 : ℚ) ^ x.k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ y.k ≠ 0 := pow_ne_zero _ (by norm_num)
    ext <;>
    · simp only [toQSqrt2, QSqrt2.mul_a, QSqrt2.mul_b]
      push_cast
      rw [pow_add]
      field_simp [h1, h2]

lemma eq_of_beq {x y : Dyadic2} (h : x.beq y = true) : x.toQSqrt2 = y.toQSqrt2 := by
  unfold beq at h
  by_cases hk : x.k ≤ y.k
  · simp only [hk, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨ha, hb⟩
    have h1 : (2 : ℚ) ^ x.k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ (y.k - x.k) ≠ 0 := pow_ne_zero _ (by norm_num)
    ext
    · simp only [toQSqrt2]
      rw [← ha]; push_cast; rw [rat_pow_split hk]; field_simp [h1, h2]
    · simp only [toQSqrt2]
      rw [← hb]; push_cast; rw [rat_pow_split hk]; field_simp [h1, h2]
  · simp only [hk, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨ha, hb⟩
    have hk' : y.k ≤ x.k := by omega
    have h1 : (2 : ℚ) ^ y.k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℚ) ^ (x.k - y.k) ≠ 0 := pow_ne_zero _ (by norm_num)
    ext
    · simp only [toQSqrt2]
      rw [ha]; push_cast; rw [rat_pow_split hk']; field_simp [h1, h2]
    · simp only [toQSqrt2]
      rw [hb]; push_cast; rw [rat_pow_split hk']; field_simp [h1, h2]

end Dyadic2

abbrev MatL := List (List Dyadic2)

/-- Pure computable entry lookup `(M[i][j])`, defaulting to `Dyadic2.zero` out of bounds. -/
def getEntry (M : MatL) (i j : ℕ) : Dyadic2 :=
  (M[i]?.getD [])[j]?.getD Dyadic2.zero

/-- Pure computable `k × k` dyadic matrix built from an index function. -/
def ofFunL (k : ℕ) (f : ℕ → ℕ → Dyadic2) : MatL :=
  (List.range k).map fun i => (List.range k).map fun j => f i j

lemma getEntry_ofFunL {k i j : ℕ} (hi : i < k) (hj : j < k) (f : ℕ → ℕ → Dyadic2) :
    getEntry (ofFunL k f) i j = f i j := by
  simp only [getEntry, ofFunL, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

/-- Relation stating that a computable `MatL` evaluates entrywise to `M : Matrix (Fin k) (Fin k) QSqrt2`. -/
def MatRepresents {k : ℕ} (L : MatL) (M : Matrix (Fin k) (Fin k) QSqrt2) : Prop :=
  ∀ i j : Fin k, (getEntry L i.val j.val).toQSqrt2 = M i j

/-- Pure `Int`-based semantic equality check on `k × k` dyadic matrices. -/
def matBeq (k : ℕ) (A B : MatL) : Bool :=
  (List.range k).all fun i =>
    (List.range k).all fun j =>
      Dyadic2.beq (getEntry A i j) (getEntry B i j)

lemma MatRepresents.eq_of_matBeq {k : ℕ} {L1 L2 : MatL} {M1 M2 : Matrix (Fin k) (Fin k) QSqrt2}
    (h1 : MatRepresents L1 M1) (h2 : MatRepresents L2 M2) (hL : matBeq k L1 L2 = true) : M1 = M2 := by
  apply Matrix.ext; intro i j
  rw [← h1 i j, ← h2 i j]
  simp only [matBeq, List.all_eq_true, List.mem_range] at hL
  exact Dyadic2.eq_of_beq (hL i.val i.isLt j.val j.isLt)

lemma MatRepresents.ofFun {k : ℕ} {f : ℕ → ℕ → Dyadic2} {M : Matrix (Fin k) (Fin k) QSqrt2}
    (h : ∀ i j : Fin k, (f i.val j.val).toQSqrt2 = M i j) :
    MatRepresents (ofFunL k f) M := by
  intro i j
  rw [getEntry_ofFunL i.isLt j.isLt, h i j]

/-- Pure computable `k × k` identity matrix. -/
def idL (k : ℕ) : MatL :=
  ofFunL k fun i j => if i == j then Dyadic2.one else Dyadic2.zero

lemma MatRepresents.one (k : ℕ) :
    MatRepresents (idL k) (1 : Matrix (Fin k) (Fin k) QSqrt2) := by
  apply MatRepresents.ofFun
  intro i j
  rw [Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [h, beq_eq_false_iff_ne.mpr hne]

lemma foldl_range_dyadic_eq_sum : ∀ {k : ℕ} (f : ℕ → Dyadic2),
    ((List.range k).foldl (fun acc m => acc.add (f m)) Dyadic2.zero).toQSqrt2 =
    ∑ m : Fin k, (f m.val).toQSqrt2
  | 0, _ => by simp
  | k + 1, f => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Dyadic2.toQSqrt2_add, foldl_range_dyadic_eq_sum f, Fin.sum_univ_castSucc]
    rfl

/-- Pure computable `k × k` dyadic matrix multiplication. -/
def mulL (k : ℕ) (A B : MatL) : MatL :=
  ofFunL k fun i j =>
    (List.range k).foldl (fun acc m => acc.add ((getEntry A i m).mul (getEntry B m j))) Dyadic2.zero

lemma MatRepresents.mul {k : ℕ} {A B : MatL} {M1 M2 : Matrix (Fin k) (Fin k) QSqrt2}
    (hA : MatRepresents A M1) (hB : MatRepresents B M2) :
    MatRepresents (mulL k A B) (M1 * M2) := by
  intro i j
  rw [mulL, getEntry_ofFunL i.isLt j.isLt, foldl_range_dyadic_eq_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [Dyadic2.toQSqrt2_mul, hA i m, hB m j]

/-- Pure computable Kronecker product of a `k1 × k1` matrix with a `k2 × k2` matrix. -/
def kronL (k1 k2 : ℕ) (A B : MatL) : MatL :=
  ofFunL (k1 * k2) fun i j =>
    (getEntry A (i / k2) (j / k2)).mul (getEntry B (i % k2) (j % k2))

/-- Direct function representation of a `k × k` dyadic matrix (zero list allocation under `decide`). -/
abbrev FunMat := ℕ → ℕ → Dyadic2

def FunRepresents {k : ℕ} (F : FunMat) (M : Matrix (Fin k) (Fin k) QSqrt2) : Prop :=
  ∀ i j : Fin k, (F i.val j.val).toQSqrt2 = M i j

def funBeq (k : ℕ) (F1 F2 : FunMat) : Bool :=
  (List.range k).all fun i =>
    (List.range k).all fun j =>
      Dyadic2.beq (F1 i j) (F2 i j)

lemma FunRepresents.eq_of_funBeq {k : ℕ} {F1 F2 : FunMat} {M1 M2 : Matrix (Fin k) (Fin k) QSqrt2}
    (h1 : FunRepresents F1 M1) (h2 : FunRepresents F2 M2) (hF : funBeq k F1 F2 = true) : M1 = M2 := by
  apply Matrix.ext; intro i j
  rw [← h1 i j, ← h2 i j]
  simp only [funBeq, List.all_eq_true, List.mem_range] at hF
  exact Dyadic2.eq_of_beq (hF i.val i.isLt j.val j.isLt)

lemma FunRepresents.of_funBeq {k : ℕ} {F1 F2 : FunMat} {M : Matrix (Fin k) (Fin k) QSqrt2}
    (h1 : FunRepresents F1 M) (hF : funBeq k F1 F2 = true) : FunRepresents F2 M := by
  intro i j
  rw [← h1 i j]
  simp only [funBeq, List.all_eq_true, List.mem_range] at hF
  exact (Dyadic2.eq_of_beq (hF i.val i.isLt j.val j.isLt)).symm

def idF (i j : ℕ) : Dyadic2 :=
  if i == j then Dyadic2.one else Dyadic2.zero

lemma FunRepresents.one (k : ℕ) :
    FunRepresents idF (1 : Matrix (Fin k) (Fin k) QSqrt2) := by
  intro i j
  rw [idF, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [h, beq_eq_false_iff_ne.mpr hne]

def mulF (k : ℕ) (A B : FunMat) (i j : ℕ) : Dyadic2 :=
  (List.range k).foldl (fun acc m => acc.add ((A i m).mul (B m j))) Dyadic2.zero

lemma FunRepresents.mul {k : ℕ} {A B : FunMat} {M1 M2 : Matrix (Fin k) (Fin k) QSqrt2}
    (hA : FunRepresents A M1) (hB : FunRepresents B M2) :
    FunRepresents (mulF k A B) (M1 * M2) := by
  intro i j
  rw [mulF, foldl_range_dyadic_eq_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [Dyadic2.toQSqrt2_mul, hA i m, hB m j]

def kronF (k2 : ℕ) (A B : FunMat) (i j : ℕ) : Dyadic2 :=
  (A (i / k2) (j / k2)).mul (B (i % k2) (j % k2))

end RealCliffordCH

end
