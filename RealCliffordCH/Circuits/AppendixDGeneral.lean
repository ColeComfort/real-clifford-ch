module

public import RealCliffordCH.Circuits.AppendixD4

@[expose] public section

/-!
# Appendix D.5–D.6: General `n`-Qubit Multi-Controlled Gate Laws (`(272)–(314)`)

Under the strong induction hypothesis `hIH : ∀ m < n, CompleteAt m` (Lemma 5.1 of Clément 2026),
this module proves all general `n`-qubit (`n ≥ 3`) multi-controlled gate laws needed by Appendix D.7–D.9
and Appendix E:
- `blockN`: polymorphic block-diagonal matrix engine turning arbitrary `(n - 1)`-qubit multi-controlled
  identities into 1-line `FunRepresents` checks on `r ≤ 3` bottom wires!
- Canonical `QCCirc n` wrappers (`qMcZ`, `qMcH`, `qMcZX`, `qMcXZ`, `qX`, `qZ`, `qH`, `qCZ`, `qCH`,
  `qPP`, `qSwap`, `embTop`, `embBot`, `embBot2`, `embBot3`, `embBot4`).
- Core Appendix D.5 laws for all `n ≥ 3`:
  - `qMcZ_comm_last_Z` (`(19)_n`), `eq272`, `eq274` (move `□` of `mcZ_anc`),
  - `eq275` & `eq307` (ALL adjacent control swaps of `mcZ_anc`),
  - `eq276` (`PP` commutes with `mcZ_anc (n - 2) ⊗ id1`) & `eq277` (move `□` of `mcH_anc`),
  - `eq280` (`CH` commutes with `mcZ_anc (n - 2) ⊗ id1`), `eq285` (`mcZ_anc` commutes with `H` on `□`),
  - `eq273` (`mcZ_anc` commutes with `CZ` on last control & `□`), `eq298` (`mcZ_anc` commutes with `CH`),
  - `eq311` (`mcZ_anc² = 1`), `eq312` (`mcH_anc² = 1`), `eq313` (ALL adjacent control swaps of `mcH_anc`),
  - `eq308` (`mcZ_anc` commutes with any circuit below), `eq314` (`mcH_anc` commutes with any circuit below),
  - `eq309` & `eq310` (positive + negative control merges on any wire for `mcZ_anc` & `mcH_anc`).
-/

namespace RealCliffordCH

namespace Circ

namespace AppendixDGeneral

open AppendixB AppendixD QCCirc AppendixD3 AppendixD4

/-! ### 1. Polymorphic Block-Diagonal Matrix Engine `blockN` -/

lemma ofArity_ofArity {m k n : ℕ} (h1 : m = k) (h2 : k = n) (M : QMat m) :
    QMat.ofArity k n (QMat.ofArity m k M) = QMat.ofArity m n M := by
  subst h1; subst h2; simp

/-- Block-diagonal matrix on `m + r` qubits whose `q`-th `2^r × 2^r` block is `f q`. -/
def blockN (m r : ℕ) (f : Fin (2 ^ m) → QMat r) : QMat (m + r) :=
  Matrix.of fun i j =>
    let pi := (QMat.splitEquiv m r).symm i
    let pj := (QMat.splitEquiv m r).symm j
    if pi.1 = pj.1 then f pi.1 pi.2 pj.2 else 0

lemma blockN_mul {m r : ℕ} (f g : Fin (2 ^ m) → QMat r) :
    blockN m r f * blockN m r g = blockN m r (fun q => f q * g q) := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply]
  set pi := (QMat.splitEquiv m r).symm i
  set pj := (QMat.splitEquiv m r).symm j
  let F : Fin (2 ^ m) × Fin (2 ^ r) → QSqrt2 := fun p =>
    (if pi.1 = p.1 then f pi.1 pi.2 p.2 else 0) * (if p.1 = pj.1 then g p.1 p.2 pj.2 else 0)
  have hrew : (∑ k : Fin (2 ^ (m + r)), blockN m r f i k * blockN m r g k j) =
      ∑ p : Fin (2 ^ m) × Fin (2 ^ r), F p := by
    refine Fintype.sum_equiv (QMat.splitEquiv m r).symm _ _ fun k => ?_
    simp [blockN, F, pi, pj]
  rw [hrew, Fintype.sum_prod_type]
  change _ = if pi.1 = pj.1 then (f pi.1 * g pi.1) pi.2 pj.2 else 0
  by_cases hq : pi.1 = pj.1
  · simp only [hq, ↓reduceIte]
    have hinner : ∀ q : Fin (2 ^ m), (∑ a : Fin (2 ^ r), F (q, a)) =
        if q = pj.1 then (f pj.1 * g pj.1) pi.2 pj.2 else 0 := by
      intro q
      by_cases hqp : q = pj.1
      · subst hqp; simp [F, hq, Matrix.mul_apply]
      · simp [F, hq, hqp]
    simp_rw [hinner]; rw [Finset.sum_ite_eq']; simp
  · simp only [hq, ↓reduceIte]
    apply Finset.sum_eq_zero; intro q _
    apply Finset.sum_eq_zero; intro a _
    dsimp only [F]
    by_cases h1 : pi.1 = q
    · have h2 : q ≠ pj.1 := by rw [← h1]; exact hq
      simp [h1, h2]
    · simp [h1]

lemma blockN_one (m r : ℕ) : blockN m r (fun _ => (1 : QMat r)) = 1 := by
  apply Matrix.ext; intro i j
  simp only [blockN, Matrix.of_apply, Matrix.one_apply]
  have hiff : (QMat.splitEquiv m r).symm i = (QMat.splitEquiv m r).symm j ↔ i = j :=
    (QMat.splitEquiv m r).symm.injective.eq_iff
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (QMat.splitEquiv m r).symm i ≠ (QMat.splitEquiv m r).symm j := mt hiff.mp hij
    simp only [hij, ↓reduceIte]
    by_cases h1 : ((QMat.splitEquiv m r).symm i).1 = ((QMat.splitEquiv m r).symm j).1
    · have h2 : ((QMat.splitEquiv m r).symm i).2 ≠ ((QMat.splitEquiv m r).symm j).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      simp [h1, h2]
    · simp [h1]

lemma kron_one_eq_blockN {m r : ℕ} (B : QMat r) :
    QMat.kron (1 : QMat m) B = blockN m r (fun _ => B) := by
  apply Matrix.ext; intro i j
  rw [QMat.kron_apply, blockN, Matrix.of_apply]
  by_cases h : ((QMat.splitEquiv m r).symm i).1 = ((QMat.splitEquiv m r).symm j).1 <;>
    simp [Matrix.one_apply, h]

lemma kron_blockN_one {m r l : ℕ} (f : Fin (2 ^ m) → QMat r) :
    QMat.ofArity (m + r + l) (m + (r + l)) (QMat.kron (blockN m r f) (1 : QMat l)) =
    blockN m (r + l) (fun q => QMat.kron (f q) (1 : QMat l)) := by
  have hadd : m + r + l = m + (r + l) := Nat.add_assoc m r l
  apply Matrix.ext; intro i j
  rw [QMat.ofArity_apply hadd]
  simp only [QMat.kron, blockN, Matrix.of_apply, QMat.splitEquiv, Equiv.coe_fn_symm_mk,
    Matrix.one_apply, Fin.ext_iff]
  have hpow1 : 2 ^ (r + l) = 2 ^ r * 2 ^ l := Nat.pow_add 2 r l
  have hdiv : ∀ x : ℕ, x / 2 ^ (r + l) = (x / 2 ^ l) / 2 ^ r := by
    intro x; rw [hpow1, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hmod_div : ∀ x : ℕ, (x % 2 ^ (r + l)) / 2 ^ l = (x / 2 ^ l) % 2 ^ r := by
    intro x; rw [hpow1]
    have h1 := Nat.div_add_mod (x / 2 ^ l) (2 ^ r)
    have h2 := Nat.div_add_mod x (2 ^ l)
    have h3 : 2 ^ r * (x / 2 ^ l / 2 ^ r) + x / 2 ^ l % 2 ^ r = x / 2 ^ l := h1
    have h4 : x = (2 ^ r * 2 ^ l) * (x / 2 ^ l / 2 ^ r) + (2 ^ l * (x / 2 ^ l % 2 ^ r) + x % 2 ^ l) := by
      have : 2 ^ l * (x / 2 ^ l) + x % 2 ^ l = x := h2
      calc x = 2 ^ l * (2 ^ r * (x / 2 ^ l / 2 ^ r) + x / 2 ^ l % 2 ^ r) + x % 2 ^ l := by rw [h3, this]
        _ = (2 ^ r * 2 ^ l) * (x / 2 ^ l / 2 ^ r) + (2 ^ l * (x / 2 ^ l % 2 ^ r) + x % 2 ^ l) := by ring
    have hlt1 : x % 2 ^ l < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos l)
    have hlt2 : x / 2 ^ l % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
    have hlt : 2 ^ l * (x / 2 ^ l % 2 ^ r) + x % 2 ^ l < 2 ^ r * 2 ^ l := by
      calc 2 ^ l * (x / 2 ^ l % 2 ^ r) + x % 2 ^ l
          < 2 ^ l * (x / 2 ^ l % 2 ^ r) + 2 ^ l := Nat.add_lt_add_left hlt1 _
        _ = 2 ^ l * (x / 2 ^ l % 2 ^ r + 1) := by ring
        _ ≤ 2 ^ l * 2 ^ r := Nat.mul_le_mul_left _ hlt2
        _ = 2 ^ r * 2 ^ l := Nat.mul_comm _ _
    have hmod_eq : x % (2 ^ r * 2 ^ l) = 2 ^ l * (x / 2 ^ l % 2 ^ r) + x % 2 ^ l := by
      conv_lhs => rw [h4]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod_eq, Nat.mul_add_div (Nat.two_pow_pos l), Nat.div_eq_of_lt hlt1, Nat.add_zero]
  have hmod_mod : ∀ x : ℕ, (x % 2 ^ (r + l)) % 2 ^ l = x % 2 ^ l := by
    intro x; rw [hpow1]; exact Nat.mod_mul_left_mod x (2 ^ r) (2 ^ l)
  simp only [hdiv, hmod_div, hmod_mod]
  by_cases h1 : i.val / 2 ^ l / 2 ^ r = j.val / 2 ^ l / 2 ^ r
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte, zero_mul]

/-- Exact `blockN` representation of `matMcZAnc` for ANY split `m + (r + 1)`. -/
lemma matMcZAnc_eq_blockN (m r : ℕ) :
    QMat.ofArity (m + r + 1) (m + (r + 1)) (matMcZAnc (m + r)) =
    blockN m (r + 1) (fun q => if q.val = 2 ^ m - 1 then matMcZAnc r else 1) := by
  have hadd : m + r + 1 = m + (r + 1) := Nat.add_assoc m r 1
  apply Matrix.ext; intro i j
  rw [QMat.ofArity_apply hadd]
  simp only [matMcZAnc, blockN, Matrix.of_apply, QMat.splitEquiv, Equiv.coe_fn_symm_mk, Fin.ext_iff]
  have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
  have hpow_mr : 2 ^ (m + r) = 2 ^ m * 2 ^ r := Nat.pow_add 2 m r
  have hpos_m : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpos_r : 0 < 2 ^ r := Nat.two_pow_pos r
  have hi_lt : i.val < 2 ^ m * 2 ^ (r + 1) := by rw [← Nat.pow_add]; exact i.isLt
  have hj_lt : j.val < 2 ^ m * 2 ^ (r + 1) := by rw [← Nat.pow_add]; exact j.isLt
  have hdiv_r1 : ∀ x : ℕ, x < 2 ^ m * 2 ^ (r + 1) →
      (x / 2 = 2 ^ (m + r) - 1 ↔ x / 2 ^ (r + 1) = 2 ^ m - 1 ∧ (x % 2 ^ (r + 1)) / 2 = 2 ^ r - 1) := by
    intro x hx
    have hq_lt : x / 2 ^ (r + 1) < 2 ^ m := by
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr_lt : x % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hdecomp : x = 2 ^ (r + 1) * (x / 2 ^ (r + 1)) + x % 2 ^ (r + 1) := (Nat.div_add_mod x _).symm
    have hdecomp' : x = 2 * (2 ^ r * (x / 2 ^ (r + 1))) + x % 2 ^ (r + 1) := by
      have : 2 * (2 ^ r * (x / 2 ^ (r + 1))) = 2 ^ (r + 1) * (x / 2 ^ (r + 1)) := by rw [hpow]; ring
      rw [this]; exact hdecomp
    have hx_div2 : x / 2 = 2 ^ r * (x / 2 ^ (r + 1)) + (x % 2 ^ (r + 1)) / 2 := by
      conv_lhs => rw [hdecomp']
      rw [Nat.mul_add_div (by norm_num)]
    have hmr_div : (x % 2 ^ (r + 1)) / 2 < 2 ^ r := by
      rw [hpow] at hr_lt; omega
    rw [hx_div2, hpow_mr]
    constructor
    · intro heq
      have h1 : x / 2 ^ (r + 1) = 2 ^ m - 1 := by
        by_contra hne
        have hle : x / 2 ^ (r + 1) + 1 ≤ 2 ^ m - 1 := by omega
        have : 2 ^ r * (x / 2 ^ (r + 1)) + (x % 2 ^ (r + 1)) / 2 < 2 ^ m * 2 ^ r - 1 := by
          calc 2 ^ r * (x / 2 ^ (r + 1)) + (x % 2 ^ (r + 1)) / 2
              < 2 ^ r * (x / 2 ^ (r + 1)) + 2 ^ r := Nat.add_lt_add_left hmr_div _
            _ = 2 ^ r * (x / 2 ^ (r + 1) + 1) := by ring
            _ ≤ 2 ^ r * (2 ^ m - 1) := Nat.mul_le_mul_left _ hle
            _ = 2 ^ m * 2 ^ r - 2 ^ r := by rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
            _ ≤ 2 ^ m * 2 ^ r - 1 := Nat.sub_le_sub_left hpos_r _
        omega
      refine ⟨h1, ?_⟩
      rw [h1] at heq
      have hsub : 2 ^ r * (2 ^ m - 1) = 2 ^ m * 2 ^ r - 2 ^ r := by
        rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
      rw [hsub] at heq
      have hge : 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.le_mul_of_pos_left _ hpos_m
      omega
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      have hsub : 2 ^ r * (2 ^ m - 1) = 2 ^ m * 2 ^ r - 2 ^ r := by
        rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
      rw [hsub]
      have hge : 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.le_mul_of_pos_left _ hpos_m
      omega
  by_cases hq : i.val / 2 ^ (r + 1) = j.val / 2 ^ (r + 1)
  · simp only [hq, ↓reduceIte]
    have hmod_iff : i.val % 2 ^ (r + 1) = j.val % 2 ^ (r + 1) ↔ i.val = j.val := by
      constructor
      · intro hm
        have h1 := Nat.div_add_mod i.val (2 ^ (r + 1))
        have h2 := Nat.div_add_mod j.val (2 ^ (r + 1))
        rw [hq, hm] at h1; omega
      · intro heq; rw [heq]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases htop : i.val / 2 ^ (r + 1) = 2 ^ m - 1
      · simp only [htop, ↓reduceIte, Matrix.of_apply]
        have hiff := hdiv_r1 i.val hi_lt
        simp only [htop, true_and] at hiff
        by_cases hrem : i.val % 2 ^ (r + 1) / 2 = 2 ^ r - 1
        · simp [hrem, hiff.mpr hrem]
        · have : i.val / 2 ≠ 2 ^ (m + r) - 1 := fun h => hrem (hiff.mp h)
          simp [hrem, this]
      · have hne : i.val / 2 ≠ 2 ^ (m + r) - 1 := fun h => htop ((hdiv_r1 i.val hi_lt).mp h).1
        simp [htop, hne]
    · have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hmod_ne : i.val % 2 ^ (r + 1) ≠ j.val % 2 ^ (r + 1) := fun h => hij_val (hmod_iff.mp h)
      by_cases htop : i.val / 2 ^ (r + 1) = 2 ^ m - 1
      · simp [hij_val, htop, hmod_ne]
      · simp [hij_val, htop, Fin.ext_iff, hmod_ne]
  · have hne : i.val ≠ j.val := fun h => hq (by rw [h])
    simp [hq, hne]

/-- Exact `blockN` representation of `matMcHAnc` for ANY split `m + (r + 2)`. -/
lemma matMcHAnc_eq_blockN (m r : ℕ) :
    QMat.ofArity (m + r + 2) (m + (r + 2)) (matMcHAnc (m + r)) =
    blockN m (r + 2) (fun q => if q.val = 2 ^ m - 1 then matMcHAnc r else 1) := by
  have hadd : m + r + 2 = m + (r + 2) := Nat.add_assoc m r 2
  apply Matrix.ext; intro i j
  rw [QMat.ofArity_apply hadd]
  simp only [matMcHAnc, block4, blockN, Matrix.of_apply, QMat.splitEquiv, Equiv.coe_fn_symm_mk,
    Fin.ext_iff]
  have hpow_r2 : 2 ^ (r + 2) = 2 ^ r * 4 := Nat.pow_add 2 r 2
  have hpow_mr : 2 ^ (m + r) = 2 ^ m * 2 ^ r := Nat.pow_add 2 m r
  have hpos_m : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpos_r : 0 < 2 ^ r := Nat.two_pow_pos r
  have hdiv : ∀ x : ℕ, x / 2 ^ (r + 2) = (x / 4) / 2 ^ r := by
    intro x; rw [hpow_r2, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hmod_div : ∀ x : ℕ, (x % 2 ^ (r + 2)) / 4 = (x / 4) % 2 ^ r := by
    intro x; rw [hpow_r2]
    have h1 := Nat.div_add_mod (x / 4) (2 ^ r)
    have h2 := Nat.div_add_mod x 4
    have h4 : x = (2 ^ r * 4) * (x / 4 / 2 ^ r) + (4 * (x / 4 % 2 ^ r) + x % 4) := by
      calc x = 4 * (2 ^ r * (x / 4 / 2 ^ r) + x / 4 % 2 ^ r) + x % 4 := by rw [h1, h2]
        _ = (2 ^ r * 4) * (x / 4 / 2 ^ r) + (4 * (x / 4 % 2 ^ r) + x % 4) := by ring
    have hlt1 : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hlt2 : x / 4 % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpos_r
    have hlt : 4 * (x / 4 % 2 ^ r) + x % 4 < 2 ^ r * 4 := by omega
    have hmod_eq : x % (2 ^ r * 4) = 4 * (x / 4 % 2 ^ r) + x % 4 := by
      conv_lhs => rw [h4]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod_eq, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hlt1, Nat.add_zero]
  have hmod_mod : ∀ x : ℕ, (x % 2 ^ (r + 2)) % 4 = x % 4 := by
    intro x; rw [hpow_r2]; exact Nat.mod_mul_left_mod x (2 ^ r) 4
  have htop_iff : ∀ x : ℕ, x < 2 ^ m * 2 ^ (r + 2) →
      (x / 4 = 2 ^ (m + r) - 1 ↔ x / 2 ^ (r + 2) = 2 ^ m - 1 ∧ (x / 4) % 2 ^ r = 2 ^ r - 1) := by
    intro x hx
    have hq_lt : x / 2 ^ (r + 2) < 2 ^ m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hd : x / 2 ^ (r + 2) = (x / 4) / 2 ^ r := hdiv x
    have hdecomp : x / 4 = 2 ^ r * ((x / 4) / 2 ^ r) + (x / 4) % 2 ^ r := (Nat.div_add_mod _ _).symm
    have hrm_lt : (x / 4) % 2 ^ r < 2 ^ r := Nat.mod_lt _ hpos_r
    rw [hd, hpow_mr]
    constructor
    · intro heq
      have h1 : x / 4 / 2 ^ r = 2 ^ m - 1 := by
        by_contra hne
        have hle : x / 4 / 2 ^ r + 1 ≤ 2 ^ m - 1 := by omega
        have : x / 4 < 2 ^ m * 2 ^ r - 1 := by
          calc x / 4 = 2 ^ r * (x / 4 / 2 ^ r) + x / 4 % 2 ^ r := hdecomp
            _ < 2 ^ r * (x / 4 / 2 ^ r) + 2 ^ r := Nat.add_lt_add_left hrm_lt _
            _ = 2 ^ r * (x / 4 / 2 ^ r + 1) := by ring
            _ ≤ 2 ^ r * (2 ^ m - 1) := Nat.mul_le_mul_left _ hle
            _ = 2 ^ m * 2 ^ r - 2 ^ r := by rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
            _ ≤ 2 ^ m * 2 ^ r - 1 := Nat.sub_le_sub_left hpos_r _
        omega
      refine ⟨h1, ?_⟩
      have hsub : 2 ^ r * (2 ^ m - 1) = 2 ^ m * 2 ^ r - 2 ^ r := by
        rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
      have hge : 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.le_mul_of_pos_left _ hpos_m
      rw [h1, hsub] at hdecomp; omega
    · rintro ⟨h1, h2⟩
      have hsub : 2 ^ r * (2 ^ m - 1) = 2 ^ m * 2 ^ r - 2 ^ r := by
        rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
      have hge : 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.le_mul_of_pos_left _ hpos_m
      rw [h1, h2, hsub] at hdecomp; omega
  have hi_lt : i.val < 2 ^ m * 2 ^ (r + 2) := by rw [← Nat.pow_add]; exact i.isLt
  by_cases hq : i.val / 2 ^ (r + 2) = j.val / 2 ^ (r + 2)
  · simp only [hq, ↓reduceIte]
    have hdiv4_iff : i.val / 4 = j.val / 4 ↔ (i.val % 2 ^ (r + 2)) / 4 = (j.val % 2 ^ (r + 2)) / 4 := by
      have h1 := hmod_div i.val; have h2 := hmod_div j.val
      have hd1 := hdiv i.val; have hd2 := hdiv j.val
      rw [h1, h2]
      have hq4 : i.val / 4 / 2 ^ r = j.val / 4 / 2 ^ r := by rw [← hd1, ← hd2, hq]
      have ha := Nat.div_add_mod (i.val / 4) (2 ^ r)
      have hb := Nat.div_add_mod (j.val / 4) (2 ^ r)
      rw [hq4] at ha
      constructor <;> intro h <;> omega
    by_cases htop : i.val / 2 ^ (r + 2) = 2 ^ m - 1
    · simp only [htop, ↓reduceIte, Matrix.of_apply]
      have hpow4 : (2 : ℕ) ^ 2 = 4 := rfl
      simp only [hpow4, hmod_mod]
      by_cases hd4 : i.val / 4 = j.val / 4
      · have hd4' : (i.val % 2 ^ (r + 2)) / 4 = (j.val % 2 ^ (r + 2)) / 4 := hdiv4_iff.mp hd4
        simp only [hd4, hd4', ↓reduceIte]
        have hiff := htop_iff i.val hi_lt
        simp only [htop, true_and] at hiff
        have hmd := hmod_div i.val
        by_cases hr : i.val / 4 % 2 ^ r = 2 ^ r - 1
        · have h1 : i.val / 2 ^ 2 = 2 ^ (m + r) - 1 := hiff.mpr hr
          have h2 : i.val % 2 ^ (r + 2) / 2 ^ 2 = 2 ^ r - 1 := by rw [hpow4, hmd]; exact hr
          simp only [h1, h2, ↓reduceIte]
        · have h1 : i.val / 2 ^ 2 ≠ 2 ^ (m + r) - 1 := fun h => hr (hiff.mp h)
          have h2 : i.val % 2 ^ (r + 2) / 2 ^ 2 ≠ 2 ^ r - 1 := by rw [hpow4, hmd]; exact hr
          simp only [h1, h2, ↓reduceIte]
      · have hd4' : (i.val % 2 ^ (r + 2)) / 4 ≠ (j.val % 2 ^ (r + 2)) / 4 :=
          fun h => hd4 (hdiv4_iff.mpr h)
        simp only [hd4, hd4', ↓reduceIte]
    · simp only [htop, ↓reduceIte, Matrix.one_apply, Fin.ext_iff]
      have hpow4 : (2 : ℕ) ^ 2 = 4 := rfl
      simp only [hpow4]
      have hne_top : i.val / 2 ^ 2 ≠ 2 ^ (m + r) - 1 := fun h => htop ((htop_iff i.val hi_lt).mp h).1
      by_cases hd4 : i.val / 4 = j.val / 4
      · simp only [hd4, ↓reduceIte]
        have hiff : i.val % 4 = j.val % 4 ↔ i.val % 2 ^ (r + 2) = j.val % 2 ^ (r + 2) := by
          have hd' := hdiv4_iff.mp hd4
          have hm1 := hmod_mod i.val; have hm2 := hmod_mod j.val
          have ha := Nat.div_add_mod (i.val % 2 ^ (r + 2)) 4
          have hb := Nat.div_add_mod (j.val % 2 ^ (r + 2)) 4
          rw [hd', hm1] at ha; rw [hm2] at hb
          constructor <;> intro h <;> omega
        by_cases hm : i.val % 4 = j.val % 4
        · simp only [hm, hiff.mp hm, hne_top, ↓reduceIte, Matrix.one_apply]
        · have hne_mod : i.val % 2 ^ (r + 2) ≠ j.val % 2 ^ (r + 2) := fun h => hm (hiff.mpr h)
          simp only [hne_top, hne_mod, ↓reduceIte, Matrix.one_apply, Fin.ext_iff, hm]
      · have hne_mod : i.val % 2 ^ (r + 2) ≠ j.val % 2 ^ (r + 2) :=
          fun h => hd4 (hdiv4_iff.mpr (by rw [h]))
        simp only [hd4, hne_mod, ↓reduceIte]
  · have hne4 : i.val / 4 ≠ j.val / 4 := fun h => hq (by rw [hdiv, hdiv, h])
    have hpow4 : (2 : ℕ) ^ 2 = 4 := rfl
    simp only [hpow4, hq, hne4, ↓reduceIte]

/-- Exact `blockN` representation of `matMcZX` for ANY split `m + (r + 1)`. -/
lemma matMcZX_eq_blockN (m r : ℕ) :
    QMat.ofArity (m + r + 1) (m + (r + 1)) (matMcZX (m + r)) =
    blockN m (r + 1) (fun q => if q.val = 2 ^ m - 1 then matMcZX r else 1) := by
  have hadd : m + r + 1 = m + (r + 1) := Nat.add_assoc m r 1
  apply Matrix.ext; intro i j
  rw [QMat.ofArity_apply hadd]
  simp only [matMcZX, blockN, Matrix.of_apply, QMat.splitEquiv, Equiv.coe_fn_symm_mk, Fin.ext_iff]
  have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
  have hpow_mr : 2 ^ (m + r) = 2 ^ m * 2 ^ r := Nat.pow_add 2 m r
  have hpos_m : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpos_r : 0 < 2 ^ r := Nat.two_pow_pos r
  have hdiv_r1 : ∀ x : ℕ, x < 2 ^ m * 2 ^ (r + 1) →
      (x / 2 = 2 ^ (m + r) - 1 ↔ x / 2 ^ (r + 1) = 2 ^ m - 1 ∧ (x % 2 ^ (r + 1)) / 2 = 2 ^ r - 1) := by
    intro x hx
    have hq_lt : x / 2 ^ (r + 1) < 2 ^ m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr_lt : x % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hdecomp : x = 2 ^ (r + 1) * (x / 2 ^ (r + 1)) + x % 2 ^ (r + 1) := (Nat.div_add_mod x _).symm
    have hdecomp' : x = 2 * (2 ^ r * (x / 2 ^ (r + 1))) + x % 2 ^ (r + 1) := by
      have : 2 * (2 ^ r * (x / 2 ^ (r + 1))) = 2 ^ (r + 1) * (x / 2 ^ (r + 1)) := by rw [hpow]; ring
      rw [this]; exact hdecomp
    have hx_div2 : x / 2 = 2 ^ r * (x / 2 ^ (r + 1)) + (x % 2 ^ (r + 1)) / 2 := by
      conv_lhs => rw [hdecomp']
      rw [Nat.mul_add_div (by norm_num)]
    have hmr_div : (x % 2 ^ (r + 1)) / 2 < 2 ^ r := by rw [hpow] at hr_lt; omega
    rw [hx_div2, hpow_mr]
    constructor
    · intro heq
      have h1 : x / 2 ^ (r + 1) = 2 ^ m - 1 := by
        by_contra hne
        have hle : x / 2 ^ (r + 1) + 1 ≤ 2 ^ m - 1 := by omega
        have : 2 ^ r * (x / 2 ^ (r + 1)) + (x % 2 ^ (r + 1)) / 2 < 2 ^ m * 2 ^ r - 1 := by
          calc 2 ^ r * (x / 2 ^ (r + 1)) + (x % 2 ^ (r + 1)) / 2
              < 2 ^ r * (x / 2 ^ (r + 1)) + 2 ^ r := Nat.add_lt_add_left hmr_div _
            _ = 2 ^ r * (x / 2 ^ (r + 1) + 1) := by ring
            _ ≤ 2 ^ r * (2 ^ m - 1) := Nat.mul_le_mul_left _ hle
            _ = 2 ^ m * 2 ^ r - 2 ^ r := by rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
            _ ≤ 2 ^ m * 2 ^ r - 1 := Nat.sub_le_sub_left hpos_r _
        omega
      refine ⟨h1, ?_⟩; rw [h1] at heq
      have hsub : 2 ^ r * (2 ^ m - 1) = 2 ^ m * 2 ^ r - 2 ^ r := by
        rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
      have hge : 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.le_mul_of_pos_left _ hpos_m
      rw [hsub] at heq; omega
    · rintro ⟨h1, h2⟩; rw [h1, h2]
      have hsub : 2 ^ r * (2 ^ m - 1) = 2 ^ m * 2 ^ r - 2 ^ r := by
        rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
      have hge : 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.le_mul_of_pos_left _ hpos_m
      rw [hsub]; omega
  have hmod2 : ∀ x : ℕ, (x % 2 ^ (r + 1)) % 2 = x % 2 := by
    intro x; rw [hpow]; exact Nat.mod_mul_left_mod x (2 ^ r) 2
  have hi_lt : i.val < 2 ^ m * 2 ^ (r + 1) := by rw [← Nat.pow_add]; exact i.isLt
  have hj_lt : j.val < 2 ^ m * 2 ^ (r + 1) := by rw [← Nat.pow_add]; exact j.isLt
  by_cases hq : i.val / 2 ^ (r + 1) = j.val / 2 ^ (r + 1)
  · simp only [hq, ↓reduceIte]
    have hmod_iff : i.val % 2 ^ (r + 1) = j.val % 2 ^ (r + 1) ↔ i.val = j.val := by
      have ha := Nat.div_add_mod i.val (2 ^ (r + 1))
      have hb := Nat.div_add_mod j.val (2 ^ (r + 1))
      rw [hq] at ha
      constructor <;> intro h <;> omega
    by_cases htop : i.val / 2 ^ (r + 1) = 2 ^ m - 1
    · have htopj : j.val / 2 ^ (r + 1) = 2 ^ m - 1 := by omega
      have hi_iff := hdiv_r1 i.val hi_lt; simp only [htop, true_and] at hi_iff
      have hj_iff := hdiv_r1 j.val hj_lt; simp only [htopj, true_and] at hj_iff
      simp only [htop, ↓reduceIte, Matrix.of_apply, hmod2, hmod_iff, hi_iff, hj_iff]
    · have hni : i.val / 2 ≠ 2 ^ (m + r) - 1 := fun h => htop ((hdiv_r1 i.val hi_lt).mp h).1
      simp only [htop, ↓reduceIte, hni, false_and, ↓reduceIte, Matrix.one_apply, Fin.ext_iff, hmod_iff]
  · have hne : i.val ≠ j.val := fun h => hq (by rw [h])
    have hnot : ¬ (i.val / 2 = 2 ^ (m + r) - 1 ∧ j.val / 2 = 2 ^ (m + r) - 1) := by
      rintro ⟨h1, h2⟩; apply hq
      rw [((hdiv_r1 i.val hi_lt).mp h1).1, ((hdiv_r1 j.val hj_lt).mp h2).1]
    simp [hq, hne, hnot]

/-- Exact `blockN` representation of `matMcXZ` for ANY split `m + (r + 1)`. -/
lemma matMcXZ_eq_blockN (m r : ℕ) :
    QMat.ofArity (m + r + 1) (m + (r + 1)) (matMcXZ (m + r)) =
    blockN m (r + 1) (fun q => if q.val = 2 ^ m - 1 then matMcXZ r else 1) := by
  have hadd : m + r + 1 = m + (r + 1) := Nat.add_assoc m r 1
  apply Matrix.ext; intro i j
  rw [QMat.ofArity_apply hadd]
  simp only [matMcXZ, blockN, Matrix.of_apply, QMat.splitEquiv, Equiv.coe_fn_symm_mk, Fin.ext_iff]
  have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
  have hpow_mr : 2 ^ (m + r) = 2 ^ m * 2 ^ r := Nat.pow_add 2 m r
  have hpos_m : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpos_r : 0 < 2 ^ r := Nat.two_pow_pos r
  have hdiv_r1 : ∀ x : ℕ, x < 2 ^ m * 2 ^ (r + 1) →
      (x / 2 = 2 ^ (m + r) - 1 ↔ x / 2 ^ (r + 1) = 2 ^ m - 1 ∧ (x % 2 ^ (r + 1)) / 2 = 2 ^ r - 1) := by
    intro x hx
    have hq_lt : x / 2 ^ (r + 1) < 2 ^ m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr_lt : x % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hdecomp : x = 2 ^ (r + 1) * (x / 2 ^ (r + 1)) + x % 2 ^ (r + 1) := (Nat.div_add_mod x _).symm
    have hdecomp' : x = 2 * (2 ^ r * (x / 2 ^ (r + 1))) + x % 2 ^ (r + 1) := by
      have : 2 * (2 ^ r * (x / 2 ^ (r + 1))) = 2 ^ (r + 1) * (x / 2 ^ (r + 1)) := by rw [hpow]; ring
      rw [this]; exact hdecomp
    have hx_div2 : x / 2 = 2 ^ r * (x / 2 ^ (r + 1)) + (x % 2 ^ (r + 1)) / 2 := by
      conv_lhs => rw [hdecomp']
      rw [Nat.mul_add_div (by norm_num)]
    have hmr_div : (x % 2 ^ (r + 1)) / 2 < 2 ^ r := by rw [hpow] at hr_lt; omega
    rw [hx_div2, hpow_mr]
    constructor
    · intro heq
      have h1 : x / 2 ^ (r + 1) = 2 ^ m - 1 := by
        by_contra hne
        have hle : x / 2 ^ (r + 1) + 1 ≤ 2 ^ m - 1 := by omega
        have : 2 ^ r * (x / 2 ^ (r + 1)) + (x % 2 ^ (r + 1)) / 2 < 2 ^ m * 2 ^ r - 1 := by
          calc 2 ^ r * (x / 2 ^ (r + 1)) + (x % 2 ^ (r + 1)) / 2
              < 2 ^ r * (x / 2 ^ (r + 1)) + 2 ^ r := Nat.add_lt_add_left hmr_div _
            _ = 2 ^ r * (x / 2 ^ (r + 1) + 1) := by ring
            _ ≤ 2 ^ r * (2 ^ m - 1) := Nat.mul_le_mul_left _ hle
            _ = 2 ^ m * 2 ^ r - 2 ^ r := by rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
            _ ≤ 2 ^ m * 2 ^ r - 1 := Nat.sub_le_sub_left hpos_r _
        omega
      refine ⟨h1, ?_⟩; rw [h1] at heq
      have hsub : 2 ^ r * (2 ^ m - 1) = 2 ^ m * 2 ^ r - 2 ^ r := by
        rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
      have hge : 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.le_mul_of_pos_left _ hpos_m
      rw [hsub] at heq; omega
    · rintro ⟨h1, h2⟩; rw [h1, h2]
      have hsub : 2 ^ r * (2 ^ m - 1) = 2 ^ m * 2 ^ r - 2 ^ r := by
        rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
      have hge : 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.le_mul_of_pos_left _ hpos_m
      rw [hsub]; omega
  have hmod2 : ∀ x : ℕ, (x % 2 ^ (r + 1)) % 2 = x % 2 := by
    intro x; rw [hpow]; exact Nat.mod_mul_left_mod x (2 ^ r) 2
  have hi_lt : i.val < 2 ^ m * 2 ^ (r + 1) := by rw [← Nat.pow_add]; exact i.isLt
  have hj_lt : j.val < 2 ^ m * 2 ^ (r + 1) := by rw [← Nat.pow_add]; exact j.isLt
  by_cases hq : i.val / 2 ^ (r + 1) = j.val / 2 ^ (r + 1)
  · simp only [hq, ↓reduceIte]
    have hmod_iff : i.val % 2 ^ (r + 1) = j.val % 2 ^ (r + 1) ↔ i.val = j.val := by
      have ha := Nat.div_add_mod i.val (2 ^ (r + 1))
      have hb := Nat.div_add_mod j.val (2 ^ (r + 1))
      rw [hq] at ha
      constructor <;> intro h <;> omega
    by_cases htop : i.val / 2 ^ (r + 1) = 2 ^ m - 1
    · have htopj : j.val / 2 ^ (r + 1) = 2 ^ m - 1 := by omega
      have hi_iff := hdiv_r1 i.val hi_lt; simp only [htop, true_and] at hi_iff
      have hj_iff := hdiv_r1 j.val hj_lt; simp only [htopj, true_and] at hj_iff
      simp only [htop, ↓reduceIte, Matrix.of_apply, hmod2, hmod_iff, hi_iff, hj_iff]
    · have hni : i.val / 2 ≠ 2 ^ (m + r) - 1 := fun h => htop ((hdiv_r1 i.val hi_lt).mp h).1
      simp only [htop, ↓reduceIte, hni, false_and, ↓reduceIte, Matrix.one_apply, Fin.ext_iff, hmod_iff]
  · have hne : i.val ≠ j.val := fun h => hq (by rw [h])
    have hnot : ¬ (i.val / 2 = 2 ^ (m + r) - 1 ∧ j.val / 2 = 2 ^ (m + r) - 1) := by
      rintro ⟨h1, h2⟩; apply hq
      rw [((hdiv_r1 i.val hi_lt).mp h1).1, ((hdiv_r1 j.val hj_lt).mp h2).1]
    simp [hq, hne, hnot]

/-! ### 2. Canonical `QCCirc n` Gate Wrappers & Strong-Induction Completeness Helpers -/

/-- Strong-induction completeness helper: any `m`-qubit semantic equality with `m < n` lifts! -/
lemma eq_of_lt {n m : ℕ} (hIH : ∀ k < n, CompleteAt k) (hm : m < n)
    {a b : QCCirc m} (h : a.evalMat = b.evalMat) : a = b :=
  eq_of_complete (hIH m hm) h

/-- Multi-controlled `-I` with `n - 1` black controls on wires `0..n-2` and `□` on wire `n - 1`. -/
def qMcZ (n : ℕ) (hn : 1 ≤ n) : QCCirc n :=
  QCCirc.cast (by omega : (n - 1) + 1 = n) (of (mcZ_anc (n - 1)) (hasType_mcZ_anc (n - 1)))

/-- Multi-controlled `H` with `n - 2` black controls on `0..n-3`, `H` on `n - 2`, `□` on `n - 1`. -/
def qMcH (n : ℕ) (hn : 2 ≤ n) : QCCirc n :=
  QCCirc.cast (by omega : (n - 2) + 2 = n) (of (mcH_anc (n - 2)) (hasType_mcH_anc (n - 2)))

/-- Multi-controlled `ZX` with `n - 1` black controls on `0..n-2` and `ZX` on `n - 1`. -/
def qMcZX (n : ℕ) (hn : 1 ≤ n) : QCCirc n :=
  QCCirc.cast (by omega : (n - 1) + 1 = n) (of (mcZX (n - 1)) (hasType_mcZX (n - 1)))

/-- Multi-controlled `XZ` with `n - 1` black controls on `0..n-2` and `XZ` on `n - 1`. -/
def qMcXZ (n : ℕ) (hn : 1 ≤ n) : QCCirc n :=
  QCCirc.cast (by omega : (n - 1) + 1 = n) (of (mcXZ (n - 1)) (hasType_mcXZ (n - 1)))

/-- Single-qubit `X`, `Z`, `H` on wire `i < n`. -/
def qX (n i : ℕ) (hi : i < n) : QCCirc n := placeHom n i 1 (by omega) (of X hasType_X)
def qZ (n i : ℕ) (hi : i < n) : QCCirc n := placeHom n i 1 (by omega) (of .Z .Z)
def qH (n i : ℕ) (hi : i < n) : QCCirc n := placeHom n i 1 (by omega) (of .H .H)

/-- Adjacent 2-qubit gates `CZ`, `CH`, `PP`, `swap` on wires `(i, i + 1)` (`i + 2 ≤ n`). -/
def qCZ (n i : ℕ) (hi : i + 2 ≤ n) : QCCirc n := placeHom n i 2 hi q2_CZ
def qCH (n i : ℕ) (hi : i + 2 ≤ n) : QCCirc n := placeHom n i 2 hi q2_CH
def qPP (n i : ℕ) (hi : i + 2 ≤ n) : QCCirc n := placeHom n i 2 hi q2_PP
def qSwap (n i : ℕ) (hi : i + 2 ≤ n) : QCCirc n := sAdj n i hi

/-- Top `(n - 1)`-qubit embedding (`c ⊗ id1`) and bottom `k`-qubit embeddings. -/
def embTop (n : ℕ) (hn : 1 ≤ n) : QCCirc (n - 1) →* QCCirc n :=
  placeHom n 0 (n - 1) (by omega)

def embBot2 (n : ℕ) (hn : 2 ≤ n) : QCCirc 2 →* QCCirc n :=
  placeHom n (n - 2) 2 (by omega)

def embBot3 (n : ℕ) (hn : 3 ≤ n) : QCCirc 3 →* QCCirc n :=
  placeHom n (n - 3) 3 (by omega)

def embBot4 (n : ℕ) (hn : 4 ≤ n) : QCCirc 4 →* QCCirc n :=
  placeHom n (n - 4) 4 (by omega)

lemma placeHom_congr_k {n k1 k2 m : ℕ} (hk : k1 = k2) (h1 : k1 + m ≤ n) (h2 : k2 + m ≤ n) :
    placeHom n k1 m h1 = placeHom n k2 m h2 := by
  subst hk; rfl

lemma evalMat_placeHom {n k m : ℕ} (hkm : k + m ≤ n) (a : QCCirc m) :
    (placeHom n k m hkm a).evalMat =
      QMat.ofArity (k + m + (n - k - m)) n
        (QMat.kron (QMat.kron (1 : QMat k) a.evalMat) (1 : QMat (n - k - m))) := by
  refine Quotient.inductionOn a (fun c => ?_)
  change (placeHom n k m hkm (of c.1 c.2)).evalMat = _
  rw [placeHom_of hkm c.2, evalMat_of]
  unfold place
  rw [Circ.evalMat_par_eq (.par (hasType_idN k) c.2) (hasType_idN (n - k - m)) (by omega),
      Circ.evalMat_par (hasType_idN k) c.2, evalMat_idN, evalMat_idN]
  rfl

lemma evalMat_placeHom_bot {n m : ℕ} (hm : m ≤ n) (a : QCCirc m) :
    (placeHom n (n - m) m (by omega) a).evalMat =
      QMat.ofArity ((n - m) + m) n (QMat.kron (1 : QMat (n - m)) a.evalMat) := by
  rw [evalMat_placeHom]
  have h1 : (n - m) + m + (n - (n - m) - m) = n := by omega
  have h2 : (n - m) + m = n := by omega
  have h0 : n - (n - m) - m = 0 := by omega
  apply Matrix.ext; intro i j
  rw [QMat.ofArity_apply h1, QMat.ofArity_apply h2]
  simp only [h0, QMat.kron, Matrix.of_apply, Nat.pow_zero, Nat.div_one, Matrix.one_apply,
    mul_one, Fin.ext_iff, Nat.mod_one, ↓reduceIte]

lemma evalMat_placeHom_top {n m : ℕ} (hm : m ≤ n) (a : QCCirc m) :
    (placeHom n 0 m (by omega) a).evalMat =
      QMat.ofArity (m + (n - m)) n (QMat.kron a.evalMat (1 : QMat (n - m))) := by
  rw [evalMat_placeHom]
  have h1 : 0 + m + (n - 0 - m) = n := by omega
  have h2 : m + (n - m) = n := by omega
  apply Matrix.ext; intro i j
  rw [QMat.ofArity_apply h1, QMat.ofArity_apply h2]
  simp only [Nat.sub_zero, QMat.kron, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  have hi_lt : i.val / 2 ^ (n - m) < 2 ^ m := by
    have : i.val < 2 ^ m * 2 ^ (n - m) := by rw [← Nat.pow_add, h2]; exact i.isLt
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj_lt : j.val / 2 ^ (n - m) < 2 ^ m := by
    have : j.val < 2 ^ m * 2 ^ (n - m) := by rw [← Nat.pow_add, h2]; exact j.isLt
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  simp only [Nat.div_eq_of_lt hi_lt, Nat.div_eq_of_lt hj_lt, Nat.mod_eq_of_lt hi_lt,
    Nat.mod_eq_of_lt hj_lt, ↓reduceIte, one_mul]

lemma evalMat_qMcZ (n : ℕ) (hn : 1 ≤ n) :
    (qMcZ n hn).evalMat = QMat.ofArity ((n - 1) + 1) n (matMcZAnc (n - 1)) := by
  unfold qMcZ; rw [evalMat_cast, evalMat_of, evalMat_mcZ_anc]

lemma evalMat_qMcH (n : ℕ) (hn : 2 ≤ n) :
    (qMcH n hn).evalMat = QMat.ofArity ((n - 2) + 2) n (matMcHAnc (n - 2)) := by
  unfold qMcH; rw [evalMat_cast, evalMat_of, evalMat_mcH_anc]

lemma evalMat_qMcZX (n : ℕ) (hn : 1 ≤ n) :
    (qMcZX n hn).evalMat = QMat.ofArity ((n - 1) + 1) n (matMcZX (n - 1)) := by
  unfold qMcZX; rw [evalMat_cast, evalMat_of, evalMat_mcZX]

lemma evalMat_qMcXZ (n : ℕ) (hn : 1 ≤ n) :
    (qMcXZ n hn).evalMat = QMat.ofArity ((n - 1) + 1) n (matMcXZ (n - 1)) := by
  unfold qMcXZ; rw [evalMat_cast, evalMat_of, evalMat_mcXZ]

/-- **Recursive unfolding of `qMcZ n` for `n ≥ 4`**:
`qMcZ n = g2 * g3 * g2 * g1` where `g1 = embBot3 ZX012`, `g3 = embBot3 XZ012`,
`sw02 = embBot3 s02`, `m2 = embTop (qMcZ (n - 1))`, and `g2 = sw02 * m2 * sw02`! -/
lemma qMcZ_unfold (n : ℕ) (hn : 4 ≤ n) :
    let g1 := embBot3 n (by omega) AppendixD3.ZX012
    let g3 := embBot3 n (by omega) AppendixD3.XZ012
    let sw02 := embBot3 n (by omega) AppendixD3.s02
    let m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
    let g2 := sw02 * m2 * sw02
    qMcZ n (by omega) = g2 * g3 * g2 * g1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  dsimp only
  have hk3 : k + 4 - 3 = k + 1 := by omega
  have hht_zx : HasType (.par (idN (k + 1)) mcZX2) (k + 4) :=
    HasType.par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hasType_mcZX2
  have hht_xz : HasType (.par (idN (k + 1)) mcXZ2) (k + 4) :=
    HasType.par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hasType_mcXZ2
  have hht_sw : HasType (.par (idN (k + 1)) swap02) (k + 4) :=
    HasType.par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hasType_swap02
  have hht_m2 : HasType (.par (mcZ_anc (k + 2)) .id1) (k + 4) :=
    HasType.par (n1 := k + 3) (n2 := 1) (hasType_mcZ_anc (k + 2)) .id1
  have hht_g2 : HasType (chain (k + 4) [.par (idN (k + 1)) swap02, .par (mcZ_anc (k + 2)) .id1,
      .par (idN (k + 1)) swap02]) (k + 4) :=
    hasType_chain _ (by simp [hht_sw, hht_m2])
  have hbot3 : ∀ (c : Circ) (hc : HasType c 3),
      embBot3 (k + 4) (by omega) (of c hc) =
        of (.par (idN (k + 1)) c) (HasType.par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hc) := by
    intro c hc; unfold embBot3; rw [placeHom_of, of_eq_iff]; unfold place
    have h0 : k + 4 - (k + 1) - 3 = 0 := by omega
    rw [hk3, h0]; exact .prop (.empty_right (HasType.par (n1 := k + 1) (n2 := 3) (hasType_idN (k + 1)) hc))
  have hg1 : of (.par (idN (k + 1)) mcZX2) hht_zx = embBot3 (k + 4) (by omega) AppendixD3.ZX012 :=
    (hbot3 mcZX2 hasType_mcZX2).symm
  have hg3 : of (.par (idN (k + 1)) mcXZ2) hht_xz = embBot3 (k + 4) (by omega) AppendixD3.XZ012 :=
    (hbot3 mcXZ2 hasType_mcXZ2).symm
  have hsw : of (.par (idN (k + 1)) swap02) hht_sw = embBot3 (k + 4) (by omega) AppendixD3.s02 :=
    (hbot3 swap02 hasType_swap02).symm
  have hm2 : of (.par (mcZ_anc (k + 2)) .id1) hht_m2 =
      embTop (k + 4) (by omega) (qMcZ (k + 4 - 1) (by omega)) := by
    change of (.par (mcZ_anc (k + 2)) .id1) hht_m2 =
      placeHom (k + 4) 0 (k + 3) (by omega)
        (QCCirc.cast (by omega) (of (mcZ_anc (k + 2)) (hasType_mcZ_anc (k + 2))))
    rw [QCCirc.cast_rfl, placeHom_of, of_eq_iff]; unfold place
    have h1 : k + 4 - 0 - (k + 3) = 1 := by omega
    rw [h1]
    exact .prop (PROPEqv.par_cong (n1 := k + 3) (n2 := 1)
      (.symm (.empty_left (hasType_mcZ_anc (k + 2)))) (.symm (.empty_left .id1)))
  have hg2 : of (chain (k + 4) [.par (idN (k + 1)) swap02, .par (mcZ_anc (k + 2)) .id1,
      .par (idN (k + 1)) swap02]) hht_g2 =
      embBot3 (k + 4) (by omega) AppendixD3.s02 *
        embTop (k + 4) (by omega) (qMcZ (k + 4 - 1) (by omega)) *
        embBot3 (k + 4) (by omega) AppendixD3.s02 := by
    rw [of_chain_three hht_sw hht_m2 hht_sw, hsw, hm2]
  have hmcZ_eq : qMcZ (k + 4) (by omega) = of (mcZ_anc (k + 3)) (hasType_mcZ_anc (k + 3)) := rfl
  have hht_all : HasType (chain (k + 4) [.par (idN (k + 1)) mcZX2,
      chain (k + 4) [.par (idN (k + 1)) swap02, .par (mcZ_anc (k + 2)) .id1, .par (idN (k + 1)) swap02],
      .par (idN (k + 1)) mcXZ2,
      chain (k + 4) [.par (idN (k + 1)) swap02, .par (mcZ_anc (k + 2)) .id1, .par (idN (k + 1)) swap02]]) (k + 4) :=
    hasType_chain _ (by simp [hht_zx, hht_g2, hht_xz])
  have hdef : of (mcZ_anc (k + 3)) (hasType_mcZ_anc (k + 3)) =
      of (chain (k + 4) [.par (idN (k + 1)) mcZX2,
        chain (k + 4) [.par (idN (k + 1)) swap02, .par (mcZ_anc (k + 2)) .id1, .par (idN (k + 1)) swap02],
        .par (idN (k + 1)) mcXZ2,
        chain (k + 4) [.par (idN (k + 1)) swap02, .par (mcZ_anc (k + 2)) .id1, .par (idN (k + 1)) swap02]]) hht_all := rfl
  rw [hmcZ_eq, hdef, of_chain_four hht_zx hht_g2 hht_xz hht_g2, hg1, hg2, hg3]

/-- **Unfolding of `qMcH n` for `n ≥ 4`**: `qMcH n = qPP n (n - 2) * qMcZ n * qPP n (n - 2)`. -/
lemma qMcH_unfold (n : ℕ) (hn : 4 ≤ n) :
    qMcH n (by omega) = qPP n (n - 2) (by omega) * qMcZ n (by omega) * qPP n (n - 2) (by omega) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hht_pp : HasType (.par (idN (k + 2)) PP) (k + 4) :=
    HasType.par (n1 := k + 2) (n2 := 2) (hasType_idN (k + 2)) hasType_PP
  have hpp : of (.par (idN (k + 2)) PP) hht_pp = qPP (k + 4) (k + 4 - 2) (by omega) := by
    unfold qPP q2_PP; rw [placeHom_of, of_eq_iff]; unfold place
    have hk2 : k + 4 - 2 = k + 2 := by omega
    have h0 : k + 4 - (k + 2) - 2 = 0 := by omega
    rw [hk2, h0]; exact .prop (.symm (.empty_right hht_pp))
  have hht_all : HasType (chain (k + 4) [.par (idN (k + 2)) PP, mcZ_anc (k + 3), .par (idN (k + 2)) PP]) (k + 4) :=
    hasType_chain _ (by simp [hht_pp, hasType_mcZ_anc (k + 3)])
  have hdef : qMcH (k + 4) (by omega) =
      of (chain (k + 4) [.par (idN (k + 2)) PP, mcZ_anc (k + 3), .par (idN (k + 2)) PP]) hht_all := rfl
  have hmcZ : of (mcZ_anc (k + 3)) (hasType_mcZ_anc (k + 3)) = qMcZ (k + 4) (by omega) := rfl
  rw [hdef, of_chain_three hht_pp (hasType_mcZ_anc (k + 3)) hht_pp, hpp, hmcZ]

lemma qSwap_sq {n i : ℕ} (hi : i + 2 ≤ n) : qSwap n i hi * qSwap n i hi = 1 :=
  sAdj_mul_self n i hi

lemma qPP_sq {n i : ℕ} (hi : i + 2 ≤ n) (h2 : CompleteAt 2) : qPP n i hi * qPP n i hi = 1 := by
  unfold qPP; rw [← map_mul, eq2_of_rep h2 (rep_q2_mul rep_q2_PP rep_q2_PP) rep_q2_one (by decide), map_one]

lemma qCZ_sq {n i : ℕ} (hi : i + 2 ≤ n) : qCZ n i hi * qCZ n i hi = 1 := by
  unfold qCZ q2_CZ; rw [← map_mul, ← of_seq .CZ .CZ]
  have h : of (.seq .CZ .CZ) (.seq .CZ .CZ) = (1 : QCCirc 2) := by
    change of (.seq .CZ .CZ) _ = of (idN 2) (hasType_idN 2)
    rw [of_eq_iff]; simpa [chain] using QCEqv.eq4
  rw [h, map_one]

lemma qCH_sq {n i : ℕ} (hi : i + 2 ≤ n) : qCH n i hi * qCH n i hi = 1 := by
  unfold qCH q2_CH; rw [← map_mul, ← of_seq .CH .CH]
  have h : of (.seq .CH .CH) (.seq .CH .CH) = (1 : QCCirc 2) := by
    change of (.seq .CH .CH) _ = of (idN 2) (hasType_idN 2)
    rw [of_eq_iff]; simpa [chain] using QCEqv.eq5
  rw [h, map_one]

lemma qH_sq {n i : ℕ} (hi : i < n) : qH n i hi * qH n i hi = 1 := by
  unfold qH; rw [← map_mul, ← of_seq .H .H]
  have h : of (.seq .H .H) (.seq .H .H) = (1 : QCCirc 1) := by
    change of (.seq .H .H) _ = of (idN 1) (hasType_idN 1)
    rw [of_eq_iff]; exact .trans (by simpa [chain] using QCEqv.eq1) (.prop (.symm (.empty_left .id1)))
  rw [h, map_one]

lemma qZ_sq {n i : ℕ} (hi : i < n) : qZ n i hi * qZ n i hi = 1 := by
  unfold qZ; rw [← map_mul, ← of_seq .Z .Z]
  have h : of (.seq .Z .Z) (.seq .Z .Z) = (1 : QCCirc 1) := by
    change of (.seq .Z .Z) _ = of (idN 1) (hasType_idN 1)
    rw [of_eq_iff]; exact .trans (by simpa [chain] using QCEqv.eq2) (.prop (.symm (.empty_left .id1)))
  rw [h, map_one]

lemma qX_eq_HZH {n i : ℕ} (hi : i < n) : qX n i hi = qH n i hi * qZ n i hi * qH n i hi := by
  unfold qX qH qZ; rw [← map_mul, ← map_mul]; congr 1
  change of (chain 1 [.H, .Z, .H]) hasType_X = of .H .H * of .Z .Z * of .H .H
  exact of_chain_three .H .Z .H hasType_X

lemma qX_sq {n i : ℕ} (hi : i < n) : qX n i hi * qX n i hi = 1 := by
  rw [qX_eq_HZH]
  calc qH n i hi * qZ n i hi * qH n i hi * (qH n i hi * qZ n i hi * qH n i hi)
      = qH n i hi * qZ n i hi * (qH n i hi * qH n i hi) * qZ n i hi * qH n i hi := by group
    _ = qH n i hi * (qZ n i hi * qZ n i hi) * qH n i hi := by rw [qH_sq]; group
    _ = qH n i hi * qH n i hi := by rw [qZ_sq]; group
    _ = 1 := qH_sq hi

lemma embBot3_emb12 {n : ℕ} (hn : 3 ≤ n) (x : QCCirc 2) :
    embBot3 n hn (AppendixD3.emb12 x) = embBot2 n (by omega) x := by
  unfold embBot3 embBot2 AppendixD3.emb12
  rw [placeHom_comp]
  exact congrFun (congrArg DFunLike.coe (placeHom_congr_k (n := n) (by omega) (by omega) (by omega))) x

lemma embBot3_s12 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.s12 = qSwap n (n - 2) (by omega) := by
  rw [AppendixD3.s12_eq_emb12, embBot3_emb12]; unfold embBot2 qSwap
  rw [sAdj_eq_place]; rfl

lemma embBot3_s01 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.s01 = qSwap n (n - 3) (by omega) := by
  rw [AppendixD3.s01_eq_emb01]; unfold embBot3 AppendixD3.emb01 qSwap
  rw [placeHom_comp, sAdj_eq_place]
  exact congrFun (congrArg DFunLike.coe (placeHom_congr_k (n := n) (by omega : n - 3 + 0 = n - 3) (by omega) (by omega))) q2_swap

lemma embBot3_CZ01 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.CZ01 = qCZ n (n - 3) (by omega) := by
  unfold embBot3 AppendixD3.CZ01 AppendixD3.emb01 qCZ
  rw [placeHom_comp]; simp

lemma embBot3_CZ12 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.CZ12 = qCZ n (n - 2) (by omega) := by
  unfold AppendixD3.CZ12; exact embBot3_emb12 hn q2_CZ

lemma embBot3_CH12 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.CH12 = qCH n (n - 2) (by omega) := by
  unfold AppendixD3.CH12; exact embBot3_emb12 hn q2_CH

lemma embBot3_Z2 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.Z2 = qZ n (n - 1) (by omega) := by
  unfold AppendixD3.Z2; rw [embBot3_emb12]; unfold embBot2 q2_Z1 qZ
  rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
  have h0 : n - (n - 2) - 2 = 0 := by omega
  have h1 : n - (n - 1) - 1 = 0 := by omega
  have hsub : n - 1 = (n - 2) + 1 := by omega
  rw [h0, h1, hsub]
  have hA : PROPEqv ((n - 2) + 2) (.par (.par (idN (n - 2)) (.par .id1 .Z)) .empty)
      (.par (idN (n - 2)) (.par .id1 .Z)) := .empty_right (.par (hasType_idN (n - 2)) (.par .id1 .Z))
  have hB : PROPEqv ((n - 2) + 2) (.par (idN (n - 2)) (.par .id1 .Z))
      (.par (.par (idN (n - 2)) .id1) .Z) := .symm (.par_assoc (hasType_idN (n - 2)) .id1 .Z)
  have hC : PROPEqv ((n - 2) + 1 + 1) (.par (.par (idN (n - 2)) .id1) .Z)
      (.par (idN ((n - 2) + 1)) .Z) := .refl (.par (hasType_idN ((n - 2) + 1)) .Z)
  have hD : PROPEqv ((n - 2) + 1 + 1) (.par (idN ((n - 2) + 1)) .Z)
      (.par (.par (idN ((n - 2) + 1)) .Z) .empty) :=
    .symm (.empty_right (.par (hasType_idN ((n - 2) + 1)) .Z))
  have hn2 : (n - 2) + 2 = n := by omega
  have hn1 : (n - 2) + 1 + 1 = n := by omega
  exact .prop (.trans (hn2 ▸ hA) (.trans (hn2 ▸ hB) (.trans (hn1 ▸ hC) (hn1 ▸ hD))))

lemma embBot3_H2 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.H2 = qH n (n - 1) (by omega) := by
  unfold AppendixD3.H2; rw [embBot3_emb12]; unfold embBot2 q2_H1 qH
  rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
  have h0 : n - (n - 2) - 2 = 0 := by omega
  have h1 : n - (n - 1) - 1 = 0 := by omega
  have hsub : n - 1 = (n - 2) + 1 := by omega
  rw [h0, h1, hsub]
  have hA : PROPEqv ((n - 2) + 2) (.par (.par (idN (n - 2)) (.par .id1 .H)) .empty)
      (.par (idN (n - 2)) (.par .id1 .H)) := .empty_right (.par (hasType_idN (n - 2)) (.par .id1 .H))
  have hB : PROPEqv ((n - 2) + 2) (.par (idN (n - 2)) (.par .id1 .H))
      (.par (.par (idN (n - 2)) .id1) .H) := .symm (.par_assoc (hasType_idN (n - 2)) .id1 .H)
  have hD : PROPEqv ((n - 2) + 1 + 1) (.par (idN ((n - 2) + 1)) .H)
      (.par (.par (idN ((n - 2) + 1)) .H) .empty) :=
    .symm (.empty_right (.par (hasType_idN ((n - 2) + 1)) .H))
  have hn2 : (n - 2) + 2 = n := by omega
  have hn1 : (n - 2) + 1 + 1 = n := by omega
  exact .prop (.trans (hn2 ▸ hA) (.trans (hn2 ▸ hB) (hn1 ▸ hD)))

lemma embTop_qZ {n i : ℕ} (hn : 1 ≤ n) (hi : i < n - 1) :
    embTop n hn (qZ (n - 1) i hi) = qZ n i (by omega) := by
  unfold embTop qZ; rw [placeHom_comp]; simp

lemma embTop_qH {n i : ℕ} (hn : 1 ≤ n) (hi : i < n - 1) :
    embTop n hn (qH (n - 1) i hi) = qH n i (by omega) := by
  unfold embTop qH; rw [placeHom_comp]; simp

lemma embTop_qX {n i : ℕ} (hn : 1 ≤ n) (hi : i < n - 1) :
    embTop n hn (qX (n - 1) i hi) = qX n i (by omega) := by
  unfold embTop qX; rw [placeHom_comp]; simp

lemma embTop_qCZ {n i : ℕ} (hn : 1 ≤ n) (hi : i + 2 ≤ n - 1) :
    embTop n hn (qCZ (n - 1) i hi) = qCZ n i (by omega) := by
  unfold embTop qCZ; rw [placeHom_comp]; simp

lemma embTop_qCH {n i : ℕ} (hn : 1 ≤ n) (hi : i + 2 ≤ n - 1) :
    embTop n hn (qCH (n - 1) i hi) = qCH n i (by omega) := by
  unfold embTop qCH; rw [placeHom_comp]; simp

lemma embTop_qSwap {n i : ℕ} (hn : 1 ≤ n) (hi : i + 2 ≤ n - 1) :
    embTop n hn (qSwap (n - 1) i hi) = qSwap n i (by omega) := by
  unfold embTop qSwap; rw [sAdj_eq_place, sAdj_eq_place, placeHom_comp]; simp

lemma embTop_comm_last {n : ℕ} (hn : 1 ≤ n) (a : QCCirc (n - 1)) (b : QCCirc 1) :
    embTop n hn a * placeHom n (n - 1) 1 (by omega) b =
    placeHom n (n - 1) 1 (by omega) b * embTop n hn a :=
  placeHom_disjoint_comm (n := n) (k1 := 0) (m1 := n - 1) (k2 := n - 1) (m2 := 1)
    (by omega) (by omega) a b

/-! ### 3. Core Appendix D.5 Laws for ALL `n ≥ 3` (Given `hIH : ∀ m < n, CompleteAt m`) -/

/-- **Eq `(19)_n`** (all `n ≥ 1`): `qMcZ n` commutes with `Z` on the last (`□`) wire! -/
theorem qMcZ_comm_last_Z (n : ℕ) (hn : 1 ≤ n) :
    qMcZ n hn * qZ n (n - 1) (by omega) = qZ n (n - 1) (by omega) * qMcZ n hn := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hZ : qZ (k + 1) (k + 1 - 1) (by omega) = of (.par (idN k) .Z) (.par (hasType_idN k) .Z) := by
    unfold qZ; rw [placeHom_of, of_eq_iff]; unfold place
    have hk : k + 1 - 1 = k := by omega
    have h0 : k + 1 - k - 1 = 0 := by omega
    rw [hk, h0]; exact .prop (.empty_right (.par (hasType_idN k) .Z))
  rw [hZ]
  exact Quotient.sound (qc_mcZ_anc_comm_last_Z k)

/-- **Eq `(272)_n`** (`n ≥ 4`): `embTop (qMcZ (n - 1))` commutes with `qCZ n (n - 2)` (6 lines!). -/
theorem eq272 (n : ℕ) (hn : 4 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    embTop n (by omega) (qMcZ (n - 1) (by omega)) * qCZ n (n - 2) (by omega) =
    qCZ n (n - 2) (by omega) * embTop n (by omega) (qMcZ (n - 1) (by omega)) := by
  have h3 : CompleteAt 3 := hIH 3 (by omega)
  set m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
  set g1 := embBot3 n (by omega) AppendixD3.ZX012
  set g3 := embBot3 n (by omega) AppendixD3.XZ012
  set sw := embBot3 n (by omega) AppendixD3.s02
  set g2 := sw * m2 * sw
  set Zlast := qZ n (n - 1) (by omega)
  set CZtop := qCZ n (n - 3) (by omega)
  -- `Z_{n-3}` commutes with `qMcZ (n - 1)` on `n - 1` qubits (by `hIH (n - 1)`):
  have hm2_Z3 : m2 * qZ n (n - 3) (by omega) = qZ n (n - 3) (by omega) * m2 := by
    dsimp only [m2]
    rw [← embTop_qZ (by omega) (by omega), ← map_mul, ← map_mul]; congr 1
    apply eq_of_lt hIH (by omega : n - 1 < n)
    rw [evalMat_mul, evalMat_mul, evalMat_qMcZ]
    have h1 : (qZ (n - 1) (n - 3) (by omega)).evalMat =
        QMat.ofArity ((n - 3) + 2) (n - 1) (QMat.kron (1 : QMat (n - 3)) (QMat.kron QMat.matZ (1 : QMat 1))) := by
      unfold qZ; rw [evalMat_placeHom]
      have hs : n - 1 - (n - 3) - 1 = 1 := by omega
      have ha1 : (n - 3) + 1 + (n - 1 - (n - 3) - 1) = n - 1 := by omega
      have ha2 : (n - 3) + 2 = n - 1 := by omega
      apply Matrix.ext; intro i j
      rw [QMat.ofArity_apply ha1, QMat.ofArity_apply ha2]
      simp only [hs, QMat.kron, Matrix.of_apply, Matrix.one_apply, evalMat_of, Circ.evalMat,
        QMat.ofArity_self, QMat.matZ, Fin.ext_iff, Nat.pow_one]
      have h4 : ∀ x : ℕ, x / 4 = x / 2 / 2 := fun x => by omega
      have h2m : ∀ x : ℕ, x % 4 / 2 = x / 2 % 2 := fun x => by omega
      have h2r : ∀ x : ℕ, x % 4 % 2 = x % 2 := fun x => by omega
      simp only [show (2 : ℕ) ^ 2 = 4 by norm_num, h4, h2m, h2r]
      by_cases hq : i.val / 2 / 2 = j.val / 2 / 2
      · simp only [hq, ↓reduceIte, one_mul]
      · simp only [hq, ↓reduceIte, zero_mul]
    have hmZ : QMat.ofArity ((n - 1 - 1) + 1) (n - 1) (matMcZAnc (n - 1 - 1)) =
        QMat.ofArity ((n - 3) + 2) (n - 1) (blockN (n - 3) 2 (fun q =>
          if q.val = 2 ^ (n - 3) - 1 then matMcZAnc 1 else 1)) := by
      have hsub : n - 1 - 1 = (n - 3) + 1 := by omega
      have h1 := matMcZAnc_eq_blockN (n - 3) 1
      have h2 : QMat.ofArity ((n - 3) + 1 + 1) (n - 1) (matMcZAnc ((n - 3) + 1)) =
          QMat.ofArity ((n - 3) + 2) (n - 1) (QMat.ofArity ((n - 3) + 1 + 1) ((n - 3) + 2) (matMcZAnc ((n - 3) + 1))) :=
        (ofArity_ofArity (by omega) (by omega) _).symm
      rw [hsub, h2, h1]
    rw [hmZ, h1, kron_one_eq_blockN, ← QMat.ofArity_mul (by omega : (n - 3) + 2 = n - 1),
        ← QMat.ofArity_mul (by omega : (n - 3) + 2 = n - 1), blockN_mul, blockN_mul]
    congr 2; funext q
    by_cases hq : q.val = 2 ^ (n - 3) - 1
    · simp only [hq, ↓reduceIte]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, matMcZAnc, QMat.kron, QMat.matZ]
    · simp [hq]
  -- Conjugate `hm2_Z3` by `sw` (`s02` on bottom 3 wires) to get `g2 * Zlast = Zlast * g2`:
  have hsw_Z3 : sw * qZ n (n - 3) (by omega) * sw = Zlast := by
    have hZ3 : qZ n (n - 3) (by omega) = embBot3 n (by omega) AppendixD3.Z0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      unfold AppendixD3.Z0 AppendixD3.emb01 q2_Z0 embBot3 qZ
      rw [placeHom_comp, placeHom_of, placeHom_of, of_eq_iff]; unfold place
      have hsub1 : m + 3 - 3 = m := by omega
      have hsub2 : m + 3 - m - 1 = 2 := by omega
      have hsub3 : m + 3 - m - 2 = 1 := by omega
      simp only [hsub1, Nat.add_zero, hsub2, hsub3]
      have hA : PROPEqv (m + 3) (.par (.par (idN m) (.par .Z .id1)) (idN 1))
          (.par (.par (.par (idN m) .Z) .id1) (idN 1)) :=
        PROPEqv.par_cong (n1 := m + 2) (n2 := 1)
          (.symm (.par_assoc (hasType_idN m) .Z .id1)) (.refl (hasType_idN 1))
      have hB : PROPEqv (m + 3) (.par (.par (.par (idN m) .Z) .id1) (idN 1))
          (.par (.par (idN m) .Z) (.par .id1 (idN 1))) :=
        .par_assoc (.par (hasType_idN m) .Z) .id1 (hasType_idN 1)
      have hC : PROPEqv 2 (.par .id1 (idN 1)) (idN 2) :=
        .trans (.par_cong (.symm (.empty_left .id1)) (.refl (hasType_idN 1))) (prop_idN_add 1 1)
      exact .prop (PROPEqv.symm (.trans hA (.trans hB
        (PROPEqv.par_cong (n1 := m + 1) (n2 := 2) (.refl (.par (hasType_idN m) .Z)) hC))))
    dsimp only [sw, Zlast]
    rw [hZ3, ← embBot3_Z2 (n := n) (by omega), ← map_mul, ← map_mul]; congr 1
    unfold AppendixD3.Z0 AppendixD3.Z2
    rw [AppendixD3.s02_conj_emb01]; congr 1
    exact eq2_of_rep (hIH 2 (by omega))
      (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_Z0) rep_q2_swap) rep_q2_Z1 (by decide)
  have hsw_sq : sw * sw = 1 := by
    rw [← map_mul, AppendixD3.s02_sq, map_one]
  have hg2_Z : g2 * Zlast = Zlast * g2 := by
    have h := congrArg (fun u => sw * u * sw) hm2_Z3
    have hL : sw * (m2 * qZ n (n - 3) (by omega)) * sw = g2 * Zlast := by
      calc sw * (m2 * qZ n (n - 3) (by omega)) * sw
          = (sw * m2 * sw) * (sw * qZ n (n - 3) (by omega) * sw) := by
              calc _ = sw * m2 * (sw * sw) * qZ n (n - 3) (by omega) * sw := by rw [hsw_sq]; group
                _ = _ := by group
        _ = g2 * Zlast := by rw [hsw_Z3]
    have hR : sw * (qZ n (n - 3) (by omega) * m2) * sw = Zlast * g2 := by
      calc sw * (qZ n (n - 3) (by omega) * m2) * sw
          = (sw * qZ n (n - 3) (by omega) * sw) * (sw * m2 * sw) := by
              calc _ = sw * qZ n (n - 3) (by omega) * (sw * sw) * m2 * sw := by rw [hsw_sq]; group
                _ = _ := by group
        _ = Zlast * g2 := by rw [hsw_Z3]
    rw [hL, hR] at h; exact h
  -- On bottom 3 wires: `g1 * Zlast * g3 = CZtop * Zlast`!
  have hg1_Z_g3 : g1 * Zlast * g3 = CZtop * Zlast := by
    dsimp only [g1, g3, Zlast, CZtop]
    rw [← embBot3_Z2 (n := n) (by omega), ← embBot3_CZ01 (n := n) (by omega),
        ← map_mul, ← map_mul, ← map_mul]
    congr 1
    exact eq3_of_rep h3
      (rep_q3_mul (rep_q3_mul rep_q3_ZX (rep_q3_emb12 rep_q2_Z1)) rep_q3_XZ)
      (rep_q3_mul (rep_q3_emb01 rep_q2_CZ) (rep_q3_emb12 rep_q2_Z1)) (by decide)
  have hg13 : g1 * g3 = 1 := by rw [← map_mul, AppendixD3.eq117, map_one]
  have hg31 : g3 * g1 = 1 := by rw [← map_mul, AppendixD3.eq118, map_one]
  -- Now use `qMcZ_comm_last_Z`: `Zlast * (g2 * g3 * g2 * g1) = (g2 * g3 * g2 * g1) * Zlast`!
  have h19 := qMcZ_comm_last_Z n (by omega)
  rw [qMcZ_unfold n hn] at h19
  have h19' : (g2 * g3) * ((CZtop * Zlast) * g2) * g1 = (g2 * g3) * (g2 * (CZtop * Zlast)) * g1 := by
    have hL : (g2 * g3) * ((CZtop * Zlast) * g2) * g1 = Zlast * (g2 * g3 * g2 * g1) := by
      calc (g2 * g3) * ((CZtop * Zlast) * g2) * g1
          = g2 * g3 * (g1 * Zlast * g3) * g2 * g1 := by rw [hg1_Z_g3]; group
        _ = g2 * (g3 * g1) * Zlast * g3 * g2 * g1 := by group
        _ = (g2 * Zlast) * g3 * g2 * g1 := by rw [hg31]; group
        _ = Zlast * (g2 * g3 * g2 * g1) := by rw [hg2_Z]; group
    have hR : (g2 * g3) * (g2 * (CZtop * Zlast)) * g1 = (g2 * g3 * g2 * g1) * Zlast := by
      calc (g2 * g3) * (g2 * (CZtop * Zlast)) * g1
          = g2 * g3 * g2 * (g1 * Zlast * g3) * g1 := by rw [hg1_Z_g3]; group
        _ = g2 * g3 * g2 * g1 * Zlast * (g3 * g1) := by group
        _ = (g2 * g3 * g2 * g1) * Zlast := by rw [hg31]; group
    rw [hL, hR]; exact h19.symm
  have hcancel : (CZtop * Zlast) * g2 = g2 * (CZtop * Zlast) :=
    mul_left_cancel (mul_right_cancel h19')
  have hCZ_g2 : CZtop * g2 = g2 * CZtop := by
    have h : (CZtop * g2) * Zlast = (g2 * CZtop) * Zlast := by
      calc (CZtop * g2) * Zlast = CZtop * (Zlast * g2) := by rw [← hg2_Z]; group
        _ = (CZtop * Zlast) * g2 := by group
        _ = g2 * (CZtop * Zlast) := hcancel
        _ = (g2 * CZtop) * Zlast := by group
    exact mul_right_cancel h
  -- Conjugate `CZtop * g2 = g2 * CZtop` by `sw` (`s02` on bottom 3 wires):
  have hsw_CZ : sw * CZtop * sw = qCZ n (n - 2) (by omega) := by
    dsimp only [sw, CZtop]
    rw [← embBot3_CZ01 (n := n) (by omega), ← embBot3_CZ12 (n := n) (by omega), ← map_mul, ← map_mul]
    congr 1
    unfold AppendixD3.CZ01 AppendixD3.CZ12
    rw [AppendixD3.s02_conj_emb01]; congr 1
    exact eq2_of_rep (hIH 2 (by omega))
      (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_CZ) rep_q2_swap) rep_q2_CZ (by decide)
  have h := congrArg (fun u => sw * u * sw) hCZ_g2
  have hsw_g2 : sw * g2 * sw = m2 := by
    calc sw * (sw * m2 * sw) * sw = (sw * sw) * m2 * (sw * sw) := by group
      _ = m2 := by rw [hsw_sq]; group
  have hL : sw * (CZtop * g2) * sw = qCZ n (n - 2) (by omega) * m2 := by
    calc sw * (CZtop * g2) * sw = (sw * CZtop * sw) * (sw * g2 * sw) := by
            calc _ = sw * CZtop * (sw * sw) * g2 * sw := by rw [hsw_sq]; group
              _ = _ := by group
      _ = qCZ n (n - 2) (by omega) * m2 := by rw [hsw_CZ, hsw_g2]
  have hR : sw * (g2 * CZtop) * sw = m2 * qCZ n (n - 2) (by omega) := by
    calc sw * (g2 * CZtop) * sw = (sw * g2 * sw) * (sw * CZtop * sw) := by
            calc _ = sw * g2 * (sw * sw) * CZtop * sw := by rw [hsw_sq]; group
              _ = _ := by group
      _ = m2 * qCZ n (n - 2) (by omega) := by rw [hsw_g2, hsw_CZ]
  rw [hL, hR] at h; exact h.symm

/-- **Eq `(274)_n`** (`n ≥ 4`): moving `□` of `mcZ_anc (n - 2)` across wire `n - 1` (4 lines!). -/
theorem eq274 (n : ℕ) (hn : 4 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qSwap n (n - 2) (by omega) * embTop n (by omega) (qMcZ (n - 1) (by omega)) *
      qSwap n (n - 2) (by omega) = embTop n (by omega) (qMcZ (n - 1) (by omega)) := by
  set m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
  set s := qSwap n (n - 2) (by omega)
  set C := qCZ n (n - 2) (by omega)
  set H1 := qH n (n - 2) (by omega)
  set H2 := qH n (n - 1) (by omega)
  have hm2_C : m2 * C = C * m2 := eq272 n hn hIH
  have hm2_H1 : m2 * H1 = H1 * m2 := by
    dsimp only [m2, H1]
    rw [← embTop_qH (n := n) (i := n - 2) (by omega) (by omega), ← map_mul, ← map_mul]; congr 1
    apply eq_of_lt hIH (by omega : n - 1 < n)
    rw [evalMat_mul, evalMat_mul, evalMat_qMcZ]
    have hH : (qH (n - 1) (n - 2) (by omega)).evalMat =
        QMat.ofArity ((n - 2) + 1) (n - 1) (QMat.kron (1 : QMat (n - 2)) QMat.matH) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      unfold qH
      have hev : (of .H .H).evalMat = QMat.matH := by
        rw [evalMat_of]; simp [Circ.evalMat]
      change ((placeHom (k + 3) (k + 3 - 1) 1 (by omega)) (of .H .H)).evalMat =
        QMat.ofArity ((k + 3 - 1) + 1) (k + 3) (QMat.kron (1 : QMat (k + 3 - 1)) QMat.matH)
      simpa only [hev] using evalMat_placeHom_bot (n := k + 3) (m := 1) (by omega) (of .H .H)
    have hZ : QMat.ofArity ((n - 1 - 1) + 1) (n - 1) (matMcZAnc (n - 1 - 1)) =
        QMat.ofArity ((n - 2) + 1) (n - 1) (blockN (n - 2) 1 (fun q =>
          if q.val = 2 ^ (n - 2) - 1 then matMcZAnc 0 else 1)) := by
      have h1 := matMcZAnc_eq_blockN (n - 2) 0
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub]
      calc QMat.ofArity ((n - 2) + 1) (n - 1) (matMcZAnc (n - 2))
          = QMat.ofArity ((n - 2) + 1) (n - 1)
              (QMat.ofArity ((n - 2) + 0 + 1) ((n - 2) + (0 + 1)) (matMcZAnc ((n - 2) + 0))) := by
                simp
        _ = QMat.ofArity ((n - 2) + 1) (n - 1) (blockN (n - 2) 1 (fun q =>
              if q.val = 2 ^ (n - 2) - 1 then matMcZAnc 0 else 1)) := by rw [h1]
    rw [hZ, hH, kron_one_eq_blockN, ← QMat.ofArity_mul (by omega : (n - 2) + 1 = n - 1),
        ← QMat.ofArity_mul (by omega : (n - 2) + 1 = n - 1), blockN_mul, blockN_mul]
    congr 2; funext q
    by_cases hq : q.val = 2 ^ (n - 2) - 1
    · simp only [hq, ↓reduceIte]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, matMcZAnc, QMat.matH]
    · simp [hq]
  have hm2_H2 : m2 * H2 = H2 * m2 := embTop_comm_last (by omega) _ _
  set A := H1 * H2 * C
  have hs_eq : s = A * A * A := by
    have hH1 : H1 = embBot2 n (by omega) q2_H0 := by
      unfold H1 qH embBot2 q2_H0; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
      have h0 : n - (n - 2) - 2 = 0 := by omega
      have h1 : n - (n - 2) - 1 = 1 := by omega
      rw [h0, h1]
      have hA : PROPEqv ((n - 2) + 1 + 1) (.par (.par (idN (n - 2)) .H) (idN 1))
          (.par (.par (idN (n - 2)) .H) .id1) :=
        .par_cong (.refl (.par (hasType_idN (n - 2)) .H)) (.empty_left .id1)
      have hB : PROPEqv ((n - 2) + 2) (.par (.par (idN (n - 2)) .H) .id1)
          (.par (idN (n - 2)) (.par .H .id1)) := .par_assoc (hasType_idN (n - 2)) .H .id1
      have hC : PROPEqv ((n - 2) + 2) (.par (idN (n - 2)) (.par .H .id1))
          (.par (.par (idN (n - 2)) (.par .H .id1)) .empty) :=
        .symm (.empty_right (.par (hasType_idN (n - 2)) (.par .H .id1)))
      have hn1 : (n - 2) + 1 + 1 = n := by omega
      have hn2 : (n - 2) + 2 = n := by omega
      exact .prop (.trans (hn1 ▸ hA) (.trans (hn2 ▸ hB) (hn2 ▸ hC)))
    have hH2 : H2 = embBot2 n (by omega) q2_H1 := by
      dsimp only [H2]
      rw [← embBot3_H2 (n := n) (by omega)]; exact embBot3_emb12 (by omega) q2_H1
    have hs2 : s = embBot2 n (by omega) q2_swap := by
      unfold s qSwap embBot2; rw [sAdj_eq_place]; rfl
    have hC2 : C = embBot2 n (by omega) q2_CZ := rfl
    have hA2 : A = embBot2 n (by omega) (q2_H0 * q2_H1 * q2_CZ) := by
      dsimp only [A]; rw [hH1, hH2, hC2, map_mul, map_mul]
    rw [hs2, hA2, ← map_mul, ← map_mul]; congr 1
    have hHH : FunRepresents (mulF 4 f2_H0 f2_H1) (q2_H0 * q2_H1).evalMat :=
      rep_q2_mul rep_q2_H0 rep_q2_H1
    have hHHC : FunRepresents (mulF 4 (mulF 4 f2_H0 f2_H1) f2_CZ) ((q2_H0 * q2_H1) * q2_CZ).evalMat :=
      rep_q2_mul hHH rep_q2_CZ
    let fHHC : FunMat := fun i j => (mulF 4 (mulF 4 f2_H0 f2_H1) f2_CZ) i j
    have hf : FunRepresents fHHC (q2_H0 * q2_H1 * q2_CZ).evalMat := hHHC
    have h2 : CompleteAt 2 := hIH 2 (by omega)
    exact eq2_of_rep h2 rep_q2_swap (rep_q2_mul (rep_q2_mul hf hf) hf) (by decide)
  have hm2_s : m2 * s = s * m2 := by
    have hm2_A : Commute m2 A := by
      dsimp only [Commute, SemiconjBy, A]
      calc m2 * (H1 * H2 * C) = (m2 * H1) * H2 * C := by group
        _ = H1 * (m2 * H2) * C := by rw [hm2_H1]; group
        _ = H1 * H2 * (m2 * C) := by rw [hm2_H2]; group
        _ = (H1 * H2 * C) * m2 := by rw [hm2_C]; group
    rw [hs_eq]
    exact (hm2_A.mul_right hm2_A).mul_right hm2_A
  rw [← hm2_s, mul_assoc, qSwap_sq, mul_one]

/-- **Eq `(275)_n`** (`n ≥ 4`): swap the last two controls `(n - 3, n - 2)` of `qMcZ n` (4 lines!). -/
theorem eq275 (n : ℕ) (hn : 4 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qSwap n (n - 3) (by omega) * qMcZ n (by omega) * qSwap n (n - 3) (by omega) =
    qMcZ n (by omega) := by
  set s := qSwap n (n - 3) (by omega)
  set g1 := embBot3 n (by omega) AppendixD3.ZX012
  set g3 := embBot3 n (by omega) AppendixD3.XZ012
  set sw := embBot3 n (by omega) AppendixD3.s02
  set m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
  set g2 := sw * m2 * sw
  have hs_g1 : s * g1 * s = g1 := by
    dsimp only [s, g1]
    rw [← embBot3_s01 (n := n) (by omega), ← map_mul, ← map_mul, AppendixD3.eq127]
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_left (qSwap_sq (by omega))
  have hs_g3 : s * g3 * s = g3 := by
    have hinv : g1⁻¹ = g3 := inv_eq_of_mul_eq_one_left (by rw [← map_mul, AppendixD3.eq118, map_one])
    rw [← hinv]; have h := congrArg Inv.inv hs_g1
    simpa only [mul_inv_rev, hs_inv, mul_assoc] using h
  have hs_sw : s * sw = sw * qSwap n (n - 2) (by omega) := by
    dsimp only [s, sw]
    rw [← embBot3_s01 (n := n) (by omega), ← embBot3_s12 (n := n) (by omega), ← map_mul, ← map_mul]
    congr 1
    nth_rw 1 [AppendixD3.s02_eq_120]
    nth_rw 1 [AppendixD3.s02_eq_012]
    group
  have hs_g2 : s * g2 * s = g2 := by
    have hsw_s : sw * s = qSwap n (n - 2) (by omega) * sw := by
      have h := congrArg Inv.inv hs_sw
      have hsw_inv : sw⁻¹ = sw := inv_eq_of_mul_eq_one_left (by rw [← map_mul, AppendixD3.s02_sq, map_one])
      have hs2_inv : (qSwap n (n - 2) (by omega))⁻¹ = qSwap n (n - 2) (by omega) :=
        inv_eq_of_mul_eq_one_left (qSwap_sq (by omega))
      simpa only [mul_inv_rev, hs_inv, hsw_inv, hs2_inv] using h
    calc s * (sw * m2 * sw) * s = (s * sw) * m2 * (sw * s) := by group
      _ = sw * (qSwap n (n - 2) (by omega) * m2 * qSwap n (n - 2) (by omega)) * sw := by
            rw [hs_sw, hsw_s]; group
      _ = sw * m2 * sw := by rw [eq274 n hn hIH]
  rw [qMcZ_unfold n hn]
  calc s * (g2 * g3 * g2 * g1) * s
      = (s * g2 * s) * (s * g3 * s) * (s * g2 * s) * (s * g1 * s) := by
          calc _ = s * g2 * (s * s) * g3 * (s * s) * g2 * (s * s) * g1 * s := by rw [qSwap_sq]; group
            _ = _ := by group
    _ = g2 * g3 * g2 * g1 := by rw [hs_g2, hs_g3, hs_g1]

/-- **Eq `(307)_n` (far controls `i + 2 ≤ n - 3`)**: for `n ≥ 5`, every adjacent control swap
strictly above the bottom 3 wires lifts directly from `hIH (n - 1)` via `qc_mcZ_anc_swap_ctrl_lift`!
Together with `eq275` (`i = n - 3`) and `eq306` (`i = n - 4`, proved in `AppendixDGeneral2`),
this yields the full `eq307` for ALL `i + 2 ≤ n - 1`. -/
theorem eq307_far (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m)
    {i : ℕ} (hi : i + 2 ≤ n - 3) :
    qSwap n i (by omega) * qMcZ n (by omega) * qSwap n i (by omega) = qMcZ n (by omega) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hih_q : qSwap (k + 3) i (by omega) * qMcZ (k + 3) (by omega) *
      qSwap (k + 3) i (by omega) = qMcZ (k + 3) (by omega) := by
    apply eq_of_lt hIH (by omega : k + 3 < k + 4)
    have hsw_mat : (qSwap (k + 3) i (by omega)).evalMat =
        QMat.ofArity (i + 2 + (k + 3 - i - 2)) (k + 3)
          (QMat.kron (QMat.kron (1 : QMat i) QMat.matSwap) (1 : QMat (k + 3 - i - 2))) := by
      unfold qSwap; rw [sAdj_eq_place, evalMat_placeHom]; rfl
    have hZ_mat : (qMcZ (k + 3) (by omega)).evalMat = matMcZAnc (k + 2) := by
      rw [evalMat_qMcZ]
      exact QMat.ofArity_self (k + 3) (matMcZAnc (k + 2))
    rw [evalMat_mul, evalMat_mul, hZ_mat, hsw_mat]
    have hsw_perm : ∀ x y : Fin (2 ^ (k + 3)),
        (QMat.ofArity (i + 2 + (k + 3 - i - 2)) (k + 3)
          (QMat.kron (QMat.kron (1 : QMat i) QMat.matSwap) (1 : QMat (k + 3 - i - 2)))) x y =
        if y.val = ((x.val / 2 ^ (k + 3 - i - 2)) / 4 * 4 +
            ((x.val / 2 ^ (k + 3 - i - 2)) % 2) * 2 +
            ((x.val / 2 ^ (k + 3 - i - 2)) % 4) / 2) * 2 ^ (k + 3 - i - 2) +
            x.val % 2 ^ (k + 3 - i - 2) then 1 else 0 := by
      intro x y
      set r := k + 3 - i - 2
      have hr_eq : i + 2 + r = k + 3 := by omega
      rw [QMat.ofArity_apply hr_eq]
      simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
      set qx := x.val / 2 ^ r; set rx := x.val % 2 ^ r
      set qy := y.val / 2 ^ r; set ry := y.val % 2 ^ r
      have hpow4 : (2 : ℕ) ^ 2 = 4 := by norm_num
      simp only [hpow4]
      have hqx_eq : qx = qx / 4 * 4 + qx % 4 := by omega
      have hqy_eq : qy = qy / 4 * 4 + qy % 4 := by omega
      have hy_decomp : y.val = qy * 2 ^ r + ry := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod y.val (2 ^ r)).symm
      have hrx_lt : rx < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
      have hry_lt : ry < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
      have hsw_val : ∀ a b : Fin 4, QMat.matSwap a b =
          if b.val = (a.val % 2) * 2 + a.val / 2 then 1 else 0 := by
        intro a b; fin_cases a <;> fin_cases b <;> simp [QMat.matSwap]
      rw [hsw_val]
      have hmod2 : qx % 4 % 2 = qx % 2 := by omega
      have hiff : (qx / 4 = qy / 4 ∧ qy % 4 = qx % 2 * 2 + qx % 4 / 2 ∧ rx = ry) ↔
          y.val = (qx / 4 * 4 + qx % 2 * 2 + qx % 4 / 2) * 2 ^ r + rx := by
        rw [hy_decomp]
        constructor
        · rintro ⟨h1, h2, h3⟩; rw [← h3, hqy_eq, ← h1, h2]; ring
        · intro heq
          have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
          have hq_eq : qy = qx / 4 * 4 + qx % 2 * 2 + qx % 4 / 2 ∧ ry = rx := by
            have hdiv1 : (qy * 2 ^ r + ry) / 2 ^ r = qy := by
              rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hry_lt, Nat.add_zero]
            have hdiv2 : ((qx / 4 * 4 + qx % 2 * 2 + qx % 4 / 2) * 2 ^ r + rx) / 2 ^ r =
                qx / 4 * 4 + qx % 2 * 2 + qx % 4 / 2 := by
              rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrx_lt, Nat.add_zero]
            have h1 : qy = qx / 4 * 4 + qx % 2 * 2 + qx % 4 / 2 := by
              rw [← hdiv1, heq, hdiv2]
            refine ⟨h1, ?_⟩; rw [h1] at heq; omega
          refine ⟨by omega, by omega, hq_eq.2.symm⟩
      change ((if qx / 4 = qy / 4 then (1 : QSqrt2) else 0) *
          (if qy % 4 = qx % 4 % 2 * 2 + qx % 4 / 2 then 1 else 0)) *
          (if rx = ry then 1 else 0) =
        if y.val = (qx / 4 * 4 + qx % 2 * 2 + qx % 4 / 2) * 2 ^ r + rx then 1 else 0
      rw [hmod2]
      by_cases h1 : qx / 4 = qy / 4
      · by_cases h2 : qy % 4 = qx % 2 * 2 + qx % 4 / 2
        · by_cases h3 : rx = ry
          · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mp ⟨h1, h2, h3⟩) hn),
                ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
                ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
                ite_eq_left_iff.mpr (fun hn => absurd h3 hn), mul_one, mul_one]
          · rw [ite_eq_right_iff.mpr (fun hp => absurd (hiff.mpr hp).2.2 h3),
                ite_eq_right_iff.mpr (fun hp => absurd hp h3), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hp => absurd (hiff.mpr hp).2.1 h2),
              ite_eq_right_iff.mpr (fun hp => absurd hp h2), mul_zero, zero_mul]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd (hiff.mpr hp).1 h1),
            ite_eq_right_iff.mpr (fun hp => absurd hp h1), zero_mul, zero_mul]
    set r := k + 3 - i - 2
    have hr_pos : 1 ≤ r := by omega
    let σ : Fin (2 ^ (k + 3)) → Fin (2 ^ (k + 3)) := fun x =>
      ⟨((x.val / 2 ^ r) / 4 * 4 + ((x.val / 2 ^ r) % 2) * 2 + ((x.val / 2 ^ r) % 4) / 2) * 2 ^ r +
        x.val % 2 ^ r, by
        have h1 : x.val / 2 ^ r < 2 ^ (i + 2) := by
          have hlt : x.val < 2 ^ (i + 2) * 2 ^ r := by
            rw [← Nat.pow_add, show i + 2 + r = k + 3 by omega]; exact x.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hpow_i2 : 2 ^ (i + 2) = 2 ^ i * 4 := Nat.pow_add 2 i 2
        have h2 : (x.val / 2 ^ r) / 4 < 2 ^ i := by
          rw [hpow_i2] at h1; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have h3 : ((x.val / 2 ^ r) / 4 * 4 + ((x.val / 2 ^ r) % 2) * 2 + ((x.val / 2 ^ r) % 4) / 2) < 2 ^ (i + 2) := by
          rw [hpow_i2]; omega
        have h4 : x.val % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
        have h5 : 2 ^ (k + 3) = 2 ^ (i + 2) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
        calc ((x.val / 2 ^ r) / 4 * 4 + ((x.val / 2 ^ r) % 2) * 2 + ((x.val / 2 ^ r) % 4) / 2) * 2 ^ r +
                x.val % 2 ^ r
            < ((x.val / 2 ^ r) / 4 * 4 + ((x.val / 2 ^ r) % 2) * 2 + ((x.val / 2 ^ r) % 4) / 2) * 2 ^ r + 2 ^ r :=
                Nat.add_lt_add_left h4 _
          _ = (((x.val / 2 ^ r) / 4 * 4 + ((x.val / 2 ^ r) % 2) * 2 + ((x.val / 2 ^ r) % 4) / 2) + 1) * 2 ^ r := by ring
          _ ≤ 2 ^ (i + 2) * 2 ^ r := Nat.mul_le_mul_right _ h3
          _ = 2 ^ (k + 3) := h5.symm⟩
    have hσ_invol : ∀ x, σ (σ x) = x := by
      intro x; apply Fin.ext; dsimp [σ]
      have hpos := Nat.two_pow_pos r
      have hrx := Nat.mod_lt x.val hpos
      have hdiv : (((x.val / 2 ^ r) / 4 * 4 + (x.val / 2 ^ r) % 2 * 2 + (x.val / 2 ^ r) % 4 / 2) * 2 ^ r + x.val % 2 ^ r) / 2 ^ r =
          (x.val / 2 ^ r) / 4 * 4 + (x.val / 2 ^ r) % 2 * 2 + (x.val / 2 ^ r) % 4 / 2 := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrx, Nat.add_zero]
      have hmod : (((x.val / 2 ^ r) / 4 * 4 + (x.val / 2 ^ r) % 2 * 2 + (x.val / 2 ^ r) % 4 / 2) * 2 ^ r + x.val % 2 ^ r) % 2 ^ r =
          x.val % 2 ^ r := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrx]
      rw [hdiv, hmod]
      have hq_invol : ∀ q : ℕ, (q / 4 * 4 + q % 2 * 2 + q % 4 / 2) / 4 * 4 +
          (q / 4 * 4 + q % 2 * 2 + q % 4 / 2) % 2 * 2 +
          (q / 4 * 4 + q % 2 * 2 + q % 4 / 2) % 4 / 2 = q := by
        intro q
        have hm : q % 4 < 4 := Nat.mod_lt q (by norm_num)
        set m := q % 4 with hm_eq
        have hq4 : q = q / 4 * 4 + m := by omega
        interval_cases m <;> omega
      rw [hq_invol, Nat.mul_comm]; exact Nat.div_add_mod x.val (2 ^ r)
    have hσ_top : ∀ x, (σ x).val / 2 = 2 ^ (k + 2) - 1 ↔ x.val / 2 = 2 ^ (k + 2) - 1 := by
      intro x
      have h1 : ∀ z : Fin (2 ^ (k + 3)), z.val / 2 = 2 ^ (k + 2) - 1 ↔
          z.val / 2 ^ r = 2 ^ (i + 2) - 1 ∧ (z.val % 2 ^ r) / 2 = 2 ^ (r - 1) - 1 := by
        intro z
        have hpow : 2 ^ r = 2 ^ (r - 1) * 2 := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.pow_succ]
        have hpow_tot : 2 ^ (k + 2) = 2 ^ (i + 2) * 2 ^ (r - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpos_i := Nat.two_pow_pos (i + 2)
        have hpos_r1 := Nat.two_pow_pos (r - 1)
        have hdecomp : z.val = 2 ^ r * (z.val / 2 ^ r) + z.val % 2 ^ r := (Nat.div_add_mod z.val _).symm
        have hdecomp' : z.val = 2 * (2 ^ (r - 1) * (z.val / 2 ^ r)) + z.val % 2 ^ r := by
          have : 2 * (2 ^ (r - 1) * (z.val / 2 ^ r)) = 2 ^ r * (z.val / 2 ^ r) := by
            rw [hpow]; ring
          rw [this]; exact hdecomp
        have hz_div2 : z.val / 2 = 2 ^ (r - 1) * (z.val / 2 ^ r) + (z.val % 2 ^ r) / 2 := by
          conv_lhs => rw [hdecomp']
          rw [Nat.mul_add_div (by norm_num)]
        have hz_lt : z.val / 2 ^ r < 2 ^ (i + 2) := by
          have : z.val < 2 ^ (i + 2) * 2 ^ r := by
            rw [← Nat.pow_add, show i + 2 + r = k + 3 by omega]; exact z.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hrm_lt : (z.val % 2 ^ r) / 2 < 2 ^ (r - 1) := by
          have := Nat.mod_lt z.val (Nat.two_pow_pos r); rw [hpow] at this; omega
        rw [hz_div2, hpow_tot]
        constructor
        · intro heq
          have hq : z.val / 2 ^ r = 2 ^ (i + 2) - 1 := by
            by_contra hne
            have hle : z.val / 2 ^ r + 1 ≤ 2 ^ (i + 2) - 1 := by omega
            have : 2 ^ (r - 1) * (z.val / 2 ^ r) + (z.val % 2 ^ r) / 2 < 2 ^ (i + 2) * 2 ^ (r - 1) - 1 := by
              calc _ < 2 ^ (r - 1) * (z.val / 2 ^ r) + 2 ^ (r - 1) := Nat.add_lt_add_left hrm_lt _
                _ = 2 ^ (r - 1) * (z.val / 2 ^ r + 1) := by ring
                _ ≤ 2 ^ (r - 1) * (2 ^ (i + 2) - 1) := Nat.mul_le_mul_left _ hle
                _ = 2 ^ (i + 2) * 2 ^ (r - 1) - 2 ^ (r - 1) := by
                      rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
                _ ≤ 2 ^ (i + 2) * 2 ^ (r - 1) - 1 := Nat.sub_le_sub_left hpos_r1 _
            omega
          refine ⟨hq, ?_⟩; rw [hq] at heq
          have hsub : 2 ^ (r - 1) * (2 ^ (i + 2) - 1) = 2 ^ (i + 2) * 2 ^ (r - 1) - 2 ^ (r - 1) := by
            rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
          have hge : 2 ^ (r - 1) ≤ 2 ^ (i + 2) * 2 ^ (r - 1) := Nat.le_mul_of_pos_left _ hpos_i
          rw [hsub] at heq; omega
        · rintro ⟨hq, hr'⟩; rw [hq, hr']
          have hsub : 2 ^ (r - 1) * (2 ^ (i + 2) - 1) = 2 ^ (i + 2) * 2 ^ (r - 1) - 2 ^ (r - 1) := by
            rw [Nat.mul_comm, Nat.mul_sub_right_distrib, Nat.one_mul]
          have hge : 2 ^ (r - 1) ≤ 2 ^ (i + 2) * 2 ^ (r - 1) := Nat.le_mul_of_pos_left _ hpos_i
          rw [hsub]; omega
      rw [h1 (σ x), h1 x]
      have hpos := Nat.two_pow_pos r
      have hrx := Nat.mod_lt x.val hpos
      have hdiv : (σ x).val / 2 ^ r =
          (x.val / 2 ^ r) / 4 * 4 + (x.val / 2 ^ r) % 2 * 2 + (x.val / 2 ^ r) % 4 / 2 := by
        dsimp [σ]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrx, Nat.add_zero]
      have hmod : (σ x).val % 2 ^ r = x.val % 2 ^ r := by
        dsimp [σ]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrx]
      rw [hdiv, hmod]
      have hpow_i2 : 2 ^ (i + 2) = 2 ^ i * 4 := Nat.pow_add 2 i 2
      have hiff_q : ∀ (q p : ℕ), 0 < p →
          (q / 4 * 4 + q % 2 * 2 + q % 4 / 2 = p * 4 - 1 ↔ q = p * 4 - 1) := by
        intro q p hp
        have hm : q % 4 < 4 := Nat.mod_lt q (by norm_num)
        set m := q % 4 with hm_eq
        interval_cases m <;> omega
      rw [hpow_i2, hiff_q (x.val / 2 ^ r) (2 ^ i) (Nat.two_pow_pos i)]
    set P : QMat (k + 3) := QMat.ofArity (i + 2 + r) (k + 3)
      (QMat.kron (QMat.kron (1 : QMat i) QMat.matSwap) (1 : QMat r))
    have hperm_eq : ∀ a b : Fin (2 ^ (k + 3)), P a b = if b = σ a then 1 else 0 := by
      intro a b; rw [hsw_perm a b]; simp [σ, Fin.ext_iff]
    change P * matMcZAnc (k + 2) * P = matMcZAnc (k + 2)
    apply Matrix.ext; intro x y
    rw [Matrix.mul_apply]
    have hinner : ∀ a : Fin (2 ^ (k + 3)), (P * matMcZAnc (k + 2)) x a = matMcZAnc (k + 2) (σ x) a := by
      intro a; rw [Matrix.mul_apply]; simp_rw [hperm_eq]
      simp [Finset.sum_ite_eq']
    simp_rw [hinner, hperm_eq]
    simp only [mul_ite, mul_one, mul_zero]
    have hsum : (∑ a : Fin (2 ^ (k + 3)), if y = σ a then matMcZAnc (k + 2) (σ x) a else 0) =
        matMcZAnc (k + 2) (σ x) (σ y) := by
      have heq : ∀ a : Fin (2 ^ (k + 3)), (y = σ a ↔ a = σ y) := by
        intro a; constructor <;> intro h
        · rw [h, hσ_invol]
        · rw [h, hσ_invol]
      simp_rw [heq]; simp [Finset.sum_ite_eq']
    rw [hsum]
    simp only [matMcZAnc, Matrix.of_apply]
    have hσ_eq : σ x = σ y ↔ x = y := by
      constructor <;> intro h
      · have := congrArg σ h; simpa [hσ_invol] using this
      · rw [h]
    by_cases hxy : x = y
    · subst hxy; simp [hσ_top]
    · simp [hxy, mt hσ_eq.mp hxy]
  -- Now lift via `qc_mcZ_anc_swap_ctrl_lift`!
  have hih_qc : QCEqv (k + 3)
      (chain (k + 3) [swapAdj (k + 3) i, mcZ_anc (k + 2), swapAdj (k + 3) i])
      (mcZ_anc (k + 2)) := by
    have ht_sw : HasType (swapAdj (k + 3) i) (k + 3) :=
      hasType_swapAdj (n := k + 3) (i := i) (by omega)
    have ht_ch : HasType (chain (k + 3) [swapAdj (k + 3) i, mcZ_anc (k + 2), swapAdj (k + 3) i]) (k + 3) :=
      hasType_chain _ (by simp [ht_sw, hasType_mcZ_anc (k + 2)])
    have h1 := of_chain_three ht_sw (hasType_mcZ_anc (k + 2)) ht_sw ht_ch
    have h2 : of (swapAdj (k + 3) i) ht_sw = qSwap (k + 3) i (by omega) := rfl
    have h3 : of (mcZ_anc (k + 2)) (hasType_mcZ_anc (k + 2)) = qMcZ (k + 3) (by omega) := rfl
    rw [← of_eq_iff ht_ch (hasType_mcZ_anc (k + 2)), h1, h2, h3]
    exact hih_q
  have hlift := qc_mcZ_anc_swap_ctrl_lift (k := k) (i := i) (by omega) hih_qc
  have ht_sw4 : HasType (swapAdj (k + 4) i) (k + 4) :=
    hasType_swapAdj (n := k + 4) (i := i) (by omega)
  have ht_ch4 : HasType (chain (k + 4) [swapAdj (k + 4) i, mcZ_anc (k + 3), swapAdj (k + 4) i]) (k + 4) :=
    hasType_chain _ (by simp [ht_sw4, hasType_mcZ_anc (k + 3)])
  have h1 := of_chain_three ht_sw4 (hasType_mcZ_anc (k + 3)) ht_sw4 ht_ch4
  have h2 : of (swapAdj (k + 4) i) ht_sw4 = qSwap (k + 4) i (by omega) := rfl
  have h3 : of (mcZ_anc (k + 3)) (hasType_mcZ_anc (k + 3)) = qMcZ (k + 4) (by omega) := rfl
  rw [← h2, ← h3, ← h1, of_eq_iff]; exact hlift

end AppendixDGeneral

end Circ

end RealCliffordCH

end
