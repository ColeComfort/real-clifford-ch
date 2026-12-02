module

public import RealCliffordCH.Circuits.AppendixDGeneral3
public import Mathlib.Tactic

@[expose] public section

/-!
# General `n`-Qubit Multi-Controlled Gate Laws (Appendix D.6: Eqs `(301)`, `(308)–(310)`, `(314)`)

This module proves the remaining core multi-controlled gate laws from Appendix D.6:
- `embSkip n i hi`: universal embedding of `QCCirc (n - 1)` into `QCCirc n` leaving wire `i` idle
  (unifying `embTop`, `embSkip2`, `embSkip3`, `embSkip4`).
- `placeHom_par`: structural decomposition of `placeHom` across parallel composition `par`.
- **`eq301`**: merging adjacent positive/negative control `X_{n-3}` on `qMcZ n` (`n ≥ 4`).
- **`eq309`**: merging positive/negative control on ANY wire `i < n - 1` of `qMcZ n` (`n ≥ 3`).
- **`eq310`**: merging positive/negative control on ANY wire `i < n - 2` of `qMcH n` (`n ≥ 3`).
- **`eq308_one` & `eq308`** (Lemma D.9): any circuit touching only wires `≥ n - 1` commutes
  with `qMcZ n` on wires `0 .. n - 1`.
- **`eq314_one` & `eq314`** (Lemma D.11): any circuit touching only wires `≥ n - 1` commutes
  with `qMcH n` on wires `0 .. n - 1`.
-/

namespace RealCliffordCH

namespace Circ

namespace AppendixDGeneral4

open AppendixB AppendixD QCCirc AppendixD3 AppendixDGeneral AppendixDGeneral2 AppendixDGeneral3

/-! ### 1. Universal Skip-Wire Embedding `embSkip` & `mUp` Algebra -/

/-- Universal embedding of `QCCirc (n - 1)` into `QCCirc n` leaving wire `i < n` idle:
`embSkip n i hi = conjHom (mUp n i (n - 1)) ∘ embTop n`. -/
def embSkip (n i : ℕ) (hi : i < n) : QCCirc (n - 1) →* QCCirc n :=
  (conjHom (mUp n i (n - 1) (by omega))).comp (embTop n (by omega))

lemma mUp_self {n i : ℕ} (hi : i < n) : mUp n i i hi = 1 := by
  rw [mUp_eq_prod n i i (le_refl i) hi]
  simp

lemma mUp_step {n i j : ℕ} (hij : i < j) (hj : j < n) :
    mUp n i j hj = qSwap n i (by omega) * mUp n (i + 1) j hj := by
  rw [mUp_eq_prod n i j (by omega) hj, mUp_eq_prod n (i + 1) j (by omega) hj]
  have hsub : j - i = (j - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  congr 1
  · unfold qSwap sAdjOrOne
    simp [show i + 2 ≤ n by omega]
  · congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp]
    congr 1; omega

lemma mUp_split {n i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < n) :
    mUp n i k hk = mUp n i j (by omega) * mUp n j k hk := by
  induction hd : j - i generalizing i with
  | zero =>
    have hji : i = j := by omega
    subst hji; rw [mUp_self, one_mul]
  | succ d ih =>
    have hij' : i < j := by omega
    rw [mUp_step (by omega) hk, mUp_step hij' (by omega),
      ih (i := i + 1) (by omega) (by omega), mul_assoc]

lemma mUp_comm_placeHom_right {n i j k m : ℕ} (hij : i ≤ j) (hjk : j < k) (hkm : k + m ≤ n)
    (a : QCCirc m) :
    mUp n i j (by omega) * placeHom n k m hkm a =
      placeHom n k m hkm a * mUp n i j (by omega) := by
  induction hd : j - i generalizing i with
  | zero =>
    have hji : i = j := by omega
    subst hji; rw [mUp_self, one_mul, mul_one]
  | succ d ih =>
    have hij' : i < j := by omega
    rw [mUp_step hij' (by omega)]
    have hs : qSwap n i (by omega) * placeHom n k m hkm a =
        placeHom n k m hkm a * qSwap n i (by omega) := by
      unfold qSwap; rw [sAdj_eq_place]
      exact placeHom_disjoint_comm (n := n) (k1 := i) (m1 := 2) (k2 := k) (m2 := m)
        (by omega) (by omega) q2_swap a
    have hrec := ih (i := i + 1) (by omega) (by omega)
    calc qSwap n i (by omega) * mUp n (i + 1) j (by omega) * placeHom n k m hkm a
        = qSwap n i (by omega) * (mUp n (i + 1) j (by omega) * placeHom n k m hkm a) := by
            simp only [mul_assoc]
      _ = qSwap n i (by omega) * (placeHom n k m hkm a * mUp n (i + 1) j (by omega)) := by
            rw [hrec]
      _ = (qSwap n i (by omega) * placeHom n k m hkm a) * mUp n (i + 1) j (by omega) := by
            simp only [mul_assoc]
      _ = placeHom n k m hkm a * (qSwap n i (by omega) * mUp n (i + 1) j (by omega)) := by
            rw [hs]; simp only [mul_assoc]

lemma embSkip_last {n : ℕ} (hn : 1 ≤ n) (x : QCCirc (n - 1)) :
    embSkip n (n - 1) (by omega) x = embTop n hn x := by
  unfold embSkip conjHom
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, mUp_self, inv_one, one_mul, mul_one]

lemma embSkip_eq_embSkip2 {n : ℕ} (hn : 2 ≤ n) (x : QCCirc (n - 1)) :
    embSkip n (n - 2) (by omega) x = embSkip2 n hn x := by
  unfold embSkip embSkip2 conjHom uSkip2
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  have hm : mUp n (n - 2) (n - 1) (by omega) = qSwap n (n - 2) (by omega) := by
    rw [mUp_step (by omega) (by omega)]
    have h1 : n - 2 + 1 = n - 1 := by omega
    have hself : mUp n (n - 2 + 1) (n - 1) (by omega) = 1 := by
      simp only [h1, mUp_self]
    rw [hself, mul_one]
  rw [hm]

lemma embSkip_eq_embSkip3 {n : ℕ} (hn : 3 ≤ n) (x : QCCirc (n - 1)) :
    embSkip n (n - 3) (by omega) x = embSkip3 n hn x := by
  unfold embSkip embSkip3 conjHom uSkip3
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  have hm : mUp n (n - 3) (n - 1) (by omega) =
      qSwap n (n - 3) (by omega) * qSwap n (n - 2) (by omega) := by
    rw [mUp_step (by omega) (by omega)]
    have h1 : n - 3 + 1 = n - 2 := by omega
    have h2 : mUp n (n - 3 + 1) (n - 1) (by omega) = qSwap n (n - 2) (by omega) := by
      have : mUp n (n - 2) (n - 1) (by omega) = qSwap n (n - 2) (by omega) := by
        rw [mUp_step (by omega) (by omega)]
        have h3 : n - 2 + 1 = n - 1 := by omega
        simp only [h3, mUp_self, mul_one]
      simpa only [h1] using this
    rw [h2]
  rw [hm]

lemma embSkip_step {n i : ℕ} (hi : i + 1 < n) (x : QCCirc (n - 1)) :
    embSkip n i (by omega) x =
      qSwap n i (by omega) * embSkip n (i + 1) hi x * qSwap n i (by omega) := by
  unfold embSkip conjHom
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [mUp_step (by omega) (by omega), mul_inv_rev, qSwap_inv]
  simp only [mul_assoc]

lemma embSkip_embBot2 {n i : ℕ} (hn : 3 ≤ n) (hi : i + 2 < n) (x : QCCirc 2) :
    embSkip n i (by omega) (embBot2 (n - 1) (by omega) x) = embBot2 n (by omega) x := by
  unfold embSkip conjHom
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [mUp_split (j := n - 3) (by omega) (by omega) (by omega), mul_inv_rev]
  have hu3 : mUp n (n - 3) (n - 1) (by omega) * embTop n (by omega) (embBot2 (n - 1) (by omega) x) *
      (mUp n (n - 3) (n - 1) (by omega))⁻¹ = embBot2 n (by omega) x := by
    have h := embSkip_eq_embSkip3 hn (embBot2 (n - 1) (by omega) x)
    rw [embSkip3_embBot2 hn x] at h
    simpa only [embSkip, conjHom, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk] using h
  have hcomm : mUp n i (n - 3) (by omega) * embBot2 n (by omega) x =
      embBot2 n (by omega) x * mUp n i (n - 3) (by omega) := by
    unfold embBot2
    exact mUp_comm_placeHom_right (by omega) (by omega) (by omega) x
  set A := mUp n i (n - 3) (by omega)
  set B := mUp n (n - 3) (n - 1) (by omega)
  set y := embTop n (by omega) (embBot2 (n - 1) (by omega) x)
  calc A * B * y * (B⁻¹ * A⁻¹)
      = A * (B * y * B⁻¹) * A⁻¹ := by simp only [mul_assoc]
    _ = A * embBot2 n (by omega) x * A⁻¹ := by rw [hu3]
    _ = embBot2 n (by omega) x * (A * A⁻¹) := by rw [hcomm, mul_assoc]
    _ = embBot2 n (by omega) x := by rw [mul_inv_cancel, mul_one]

lemma qSwap_conj_qX_right {n i : ℕ} (hi : i + 2 ≤ n) (h2 : CompleteAt 2) :
    qSwap n i hi * qX n (i + 1) (by omega) * qSwap n i hi = qX n i (by omega) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + 2 + r := ⟨n - i - 2, by omega⟩
  have hL : qX (i + 2 + r) (i + 1) (by omega) = placeHom (i + 2 + r) i 2 hi q2_X1 := by
    unfold qX q2_X1; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
    have hsub1 : i + 2 + r - (i + 1) - 1 = r := by omega
    have hsub2 : i + 2 + r - i - 2 = r := by omega
    rw [hsub1, hsub2]
    have h1 : PROPEqv ((i + 1) + 1) (.par (idN (i + 1)) X) (.par (idN i) (.par .id1 X)) :=
      .par_assoc (hasType_idN i) .id1 hasType_X
    exact .prop (.par_cong h1 (.refl (hasType_idN r)))
  have hR : qX (i + 2 + r) i (by omega) = placeHom (i + 2 + r) i 2 hi q2_X0 := by
    unfold qX q2_X0; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
    have hsub1 : i + 2 + r - i - 1 = 1 + r := by omega
    have hsub2 : i + 2 + r - i - 2 = r := by omega
    rw [hsub1, hsub2]
    have h1 : PROPEqv (1 + r) (idN (1 + r)) (.par .id1 (idN r)) :=
      .trans (.symm (AppendixD.prop_idN_add 1 r))
        (.par_cong (.empty_left .id1) (.refl (hasType_idN r)))
    have h2' : PROPEqv ((i + 1) + (1 + r))
        (.par (.par (idN i) X) (idN (1 + r)))
        (.par (.par (idN i) X) (.par .id1 (idN r))) :=
      .par_cong (.refl (.par (hasType_idN i) hasType_X)) h1
    have h3' : PROPEqv (((i + 1) + 1) + r)
        (.par (.par (idN i) X) (.par .id1 (idN r)))
        (.par (.par (.par (idN i) X) .id1) (idN r)) :=
      .symm (.par_assoc (n1 := i + 1) (n2 := 1) (n3 := r)
        (.par (hasType_idN i) hasType_X) .id1 (hasType_idN r))
    have h4' : PROPEqv (((i + 1) + 1) + r)
        (.par (.par (.par (idN i) X) .id1) (idN r))
        (.par (.par (idN i) (.par X .id1)) (idN r)) :=
      .par_cong (.par_assoc (hasType_idN i) hasType_X .id1) (.refl (hasType_idN r))
    have hnat1 : (i + 1) + (1 + r) = ((i + 1) + 1) + r := by omega
    exact .prop (.trans (.trans (hnat1 ▸ h2') h3') h4')
  rw [hL, hR]; unfold qSwap; rw [sAdj_eq_place, ← map_mul, ← map_mul]; congr 1
  apply eq_of_complete h2
  exact FunRepresents.eq_of_funBeq
    ((rep_q2_swap.mul rep_q2_X1).mul rep_q2_swap) rep_q2_X0 (by decide)

lemma qSwap_conj_qX_left {n i : ℕ} (hi : i + 2 ≤ n) (h2 : CompleteAt 2) :
    qSwap n i hi * qX n i (by omega) * qSwap n i hi = qX n (i + 1) (by omega) := by
  rw [← qSwap_conj_qX_right hi h2]
  calc qSwap n i hi * (qSwap n i hi * qX n (i + 1) (by omega) * qSwap n i hi) * qSwap n i hi
      = (qSwap n i hi * qSwap n i hi) * qX n (i + 1) (by omega) * (qSwap n i hi * qSwap n i hi) := by
          simp only [mul_assoc]
    _ = qX n (i + 1) (by omega) := by rw [qSwap_sq, one_mul, mul_one]

lemma embBot3_X0 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.X0 = qX n (n - 3) (by omega) := by
  have h3 : AppendixD3.X0 = placeHom 3 0 1 (by omega) (of X hasType_X) := by
    unfold AppendixD3.X0 AppendixD3.emb01 q2_X0; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
    have h1 : PROPEqv 3 (.par (.par .empty (.par X .id1)) (idN 1))
        (.par (.par X .id1) (idN 1)) :=
      .par_cong (.empty_left (.par hasType_X .id1)) (.refl (hasType_idN 1))
    have h2 : PROPEqv 3 (.par (.par X .id1) (idN 1)) (.par X (.par .id1 (idN 1))) :=
      .par_assoc hasType_X .id1 (hasType_idN 1)
    have h3' : PROPEqv 2 (.par .id1 (idN 1)) (idN 2) :=
      .trans (.par_cong (.symm (.empty_left .id1)) (.refl (hasType_idN 1)))
        (AppendixD.prop_idN_add 1 1)
    have h4 : PROPEqv 3 (.par X (idN 2)) (.par (.par .empty X) (idN 2)) :=
      .par_cong (.symm (.empty_left hasType_X)) (.refl (hasType_idN 2))
    exact .prop (.trans (.trans (.trans h1 h2) (.par_cong (.refl hasType_X) h3')) h4)
  rw [h3]; unfold embBot3 qX; rw [placeHom_comp]
  exact congrFun (congrArg DFunLike.coe
    (placeHom_congr_k (n := n) (by omega) (by omega) (by omega))) (of X hasType_X)

lemma embBot3_X2 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.X2 = qX n (n - 1) (by omega) := by
  have h3 : AppendixD3.X2 = placeHom 3 2 1 (by omega) (of X hasType_X) := by
    unfold AppendixD3.X2 AppendixD3.emb12 q2_X1; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
    have h1 : PROPEqv 3 (.par (.par (idN 1) (.par .id1 X)) .empty)
        (.par (idN 1) (.par .id1 X)) :=
      .empty_right (.par (hasType_idN 1) (.par .id1 hasType_X))
    have h2 : PROPEqv 3 (.par (idN 1) (.par .id1 X)) (.par (.par (idN 1) .id1) X) :=
      .symm (.par_assoc (hasType_idN 1) .id1 hasType_X)
    have h3' : PROPEqv 3 (.par (idN 2) X) (.par (.par (idN 2) X) .empty) :=
      .symm (.empty_right (.par (hasType_idN 2) hasType_X))
    exact .prop (.trans (.trans h1 h2) h3')
  rw [h3]; unfold embBot3 qX; rw [placeHom_comp]
  exact congrFun (congrArg DFunLike.coe
    (placeHom_congr_k (n := n) (by omega) (by omega) (by omega))) (of X hasType_X)

/-! ### 2. `placeHom` Decomposition Across Parallel Composition -/

lemma placeHom_par {N k m1 m2 : ℕ} (h : k + (m1 + m2) ≤ N) (a : QCCirc m1) (b : QCCirc m2) :
    placeHom N k (m1 + m2) h (QCCirc.par a b) =
      placeHom N k m1 (by omega) a * placeHom N (k + m1) m2 (by omega) b := by
  have h1 : placeHom (m1 + m2) 0 m1 (by omega) a = QCCirc.par a (1 : QCCirc m2) := by
    induction a using Quotient.inductionOn with
    | h ca =>
      rcases ca with ⟨ca, hca⟩
      change placeHom (m1 + m2) 0 m1 (by omega) (of ca hca) =
        QCCirc.par (of ca hca) (of (idN m2) (hasType_idN m2))
      rw [placeHom_of, ← of_par, of_eq_iff]; unfold place
      have hsub : m1 + m2 - 0 - m1 = m2 := by omega
      rw [hsub]
      exact .prop (.par_cong (.empty_left hca) (.refl (hasType_idN m2)))
  have h2 : placeHom (m1 + m2) m1 m2 (by omega) b = QCCirc.par (1 : QCCirc m1) b := by
    induction b using Quotient.inductionOn with
    | h cb =>
      rcases cb with ⟨cb, hcb⟩
      change placeHom (m1 + m2) m1 m2 (by omega) (of cb hcb) =
        QCCirc.par (of (idN m1) (hasType_idN m1)) (of cb hcb)
      rw [placeHom_of, ← of_par, of_eq_iff]; unfold place
      have hsub : m1 + m2 - m1 - m2 = 0 := by omega
      rw [hsub]
      exact .prop (.empty_right (.par (hasType_idN m1) hcb))
  have hpar : QCCirc.par a b = placeHom (m1 + m2) 0 m1 (by omega) a *
      placeHom (m1 + m2) m1 m2 (by omega) b := by
    rw [h1, h2, ← par_mul, mul_one, one_mul]
  rw [hpar, map_mul, placeHom_comp, placeHom_comp]
  congr 1

/-! ### 3. Equations `(301)`, `(309)`, `(310)` (Positive + Negative Control Merge) -/

/-- **Equation `(301)_n`** (`n ≥ 4`): merging `X_{n-3}`-conjugated and unconjugated `qMcZ n`
yields `embSkip3 n (qMcZ (n - 1))`! -/
theorem eq301 (n : ℕ) (hn : 4 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    (qX n (n - 3) (by omega) * qMcZ n (by omega) * qX n (n - 3) (by omega)) * qMcZ n (by omega) =
    embSkip3 n (by omega) (qMcZ (n - 1) (by omega)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h3 : CompleteAt 3 := hIH 3 (by omega)
  set Z := qMcZ (k + 4) (by omega)
  set g1 := embBot3 (k + 4) (by omega) AppendixD3.ZX012
  set g3 := embBot3 (k + 4) (by omega) AppendixD3.XZ012
  set sw02 := embBot3 (k + 4) (by omega) AppendixD3.s02
  set m2 := embTop (k + 4) (by omega) (qMcZ (k + 3) (by omega))
  set g2 := sw02 * m2 * sw02
  set X0 := qX (k + 4) (k + 1) (by omega)
  set g1w := X0 * g1 * X0
  set g3w := X0 * g3 * X0
  set CZ01 := embBot3 (k + 4) (by omega) AppendixD3.CZ01
  set ZX12 := embBot2 (k + 4) (by omega) (qMcZX 2 (by omega))
  set M := embSkip3 (k + 4) (by omega) (qMcZ (k + 3) (by omega))
  -- Basic identities on `g1, g2, g3, Z`:
  have hsw_sq : sw02 * sw02 = 1 := by simp only [sw02, ← map_mul, AppendixD3.s02_sq, map_one]
  have hm2_sq : m2 * m2 = 1 := by
    dsimp only [m2]; rw [← map_mul, ← map_one (embTop (k + 4) (by omega))]; congr 1
    exact eq311 (k + 3) (by omega) (fun m hm => hIH m (by omega))
  have hg2_sq : g2 * g2 = 1 := by
    calc g2 * g2 = sw02 * m2 * (sw02 * sw02) * m2 * sw02 := by dsimp only [g2]; simp only [mul_assoc]
      _ = sw02 * (m2 * m2) * sw02 := by rw [hsw_sq, mul_one]; simp only [mul_assoc]
      _ = sw02 * sw02 := by rw [hm2_sq, mul_one]
      _ = 1 := hsw_sq
  have hg1_g3 : g1 * g3 = 1 := by simp only [g1, g3, ← map_mul, AppendixD3.eq117, map_one]
  have hg3_g1 : g3 * g1 = 1 := by simp only [g1, g3, ← map_mul, AppendixD3.eq118, map_one]
  have hZ_unfold : Z = g2 * g3 * g2 * g1 := qMcZ_unfold (k + 4) (by omega)
  have hZ_rev : Z = g3 * g2 * g1 * g2 := by
    have hZ2 : Z * Z = 1 := eq311 (k + 4) (by omega) hIH
    have hprod : (g3 * g2 * g1 * g2) * Z = 1 := by
      rw [hZ_unfold]
      calc g3 * g2 * g1 * g2 * (g2 * g3 * g2 * g1)
          = g3 * g2 * g1 * (g2 * g2) * g3 * g2 * g1 := by simp only [mul_assoc]
        _ = g3 * g2 * (g1 * g3) * g2 * g1 := by rw [hg2_sq, mul_one]; simp only [mul_assoc]
        _ = g3 * (g2 * g2) * g1 := by rw [hg1_g3, mul_one]; simp only [mul_assoc]
        _ = g3 * g1 := by rw [hg2_sq, mul_one]
        _ = 1 := hg3_g1
    calc Z = 1 * Z := (one_mul Z).symm
      _ = ((g3 * g2 * g1 * g2) * Z) * Z := by rw [hprod]
      _ = g3 * g2 * g1 * g2 * (Z * Z) := by simp only [mul_assoc]
      _ = g3 * g2 * g1 * g2 := by rw [hZ2, mul_one]
  -- Step 1: `X0 * g2 * X0 = g2`
  have hX0_eq : X0 = embBot3 (k + 4) (by omega) AppendixD3.X0 := (embBot3_X0 (n := k + 4) (by omega)).symm
  have hX2_eq : embBot3 (k + 4) (by omega) AppendixD3.X2 = qX (k + 4) (k + 3) (by omega) :=
    embBot3_X2 (n := k + 4) (by omega)
  have hrep_X0 := AppendixD4.rep_q3_emb01 rep_q2_X0
  have hrep_X2 := AppendixD4.rep_q3_emb12 rep_q2_X1
  have hrep_CZ01 := AppendixD4.rep_q3_emb01 rep_q2_CZ
  have hrep_CZ12 := AppendixD4.rep_q3_emb12 rep_q2_CZ
  have hrep_CZ02 := AppendixD4.rep_q3_emb02 rep_q2_CZ
  have hrep_s01 := AppendixD4.rep_q3_emb01 rep_q2_swap
  have hrep_s12 := AppendixD4.rep_q3_emb12 rep_q2_swap
  have hX0_g2 : X0 * g2 * X0 = g2 := by
    have hsw_X0 : X0 * sw02 = sw02 * qX (k + 4) (k + 3) (by omega) := by
      rw [hX0_eq, ← hX2_eq]
      dsimp only [sw02]; rw [← map_mul, ← map_mul]; congr 1
      exact AppendixD4.eq3_of_rep h3
        (AppendixD4.rep_q3_mul hrep_X0 rep_q3_s02)
        (AppendixD4.rep_q3_mul rep_q3_s02 hrep_X2) (by decide)
    have hX2_m2 : qX (k + 4) (k + 3) (by omega) * m2 = m2 * qX (k + 4) (k + 3) (by omega) :=
      (embTop_comm_last (n := k + 4) (by omega) (qMcZ (k + 3) (by omega)) (of X hasType_X)).symm
    have hsw_X0_R : sw02 * X0 = qX (k + 4) (k + 3) (by omega) * sw02 := by
      calc sw02 * X0 = sw02 * X0 * (sw02 * sw02) := by rw [hsw_sq, mul_one]
        _ = sw02 * (X0 * sw02) * sw02 := by simp only [mul_assoc]
        _ = (sw02 * sw02) * qX (k + 4) (k + 3) (by omega) * sw02 := by rw [hsw_X0]; simp only [mul_assoc]
        _ = qX (k + 4) (k + 3) (by omega) * sw02 := by rw [hsw_sq, one_mul]
    calc X0 * (sw02 * m2 * sw02) * X0
        = (X0 * sw02) * m2 * (sw02 * X0) := by simp only [mul_assoc]
      _ = sw02 * (qX (k + 4) (k + 3) (by omega) * m2) * qX (k + 4) (k + 3) (by omega) * sw02 := by
            rw [hsw_X0, hsw_X0_R]; simp only [mul_assoc]
      _ = sw02 * m2 * (qX (k + 4) (k + 3) (by omega) * qX (k + 4) (k + 3) (by omega)) * sw02 := by
            rw [hX2_m2]; simp only [mul_assoc]
      _ = sw02 * m2 * sw02 := by rw [qX_sq, mul_one]
  -- Step 2: 3-qubit identities `g1w * g3 = CZ01 * ZX12` and `g3w * CZ01 * ZX12 * g1 = 1`
  have hZX12_emb3 : ZX12 = embBot3 (k + 4) (by omega) (AppendixD3.emb12 (qMcZX 2 (by omega))) :=
    (embBot3_emb12 (n := k + 4) (by omega) (qMcZX 2 (by omega))).symm
  have hrep_ZX12 : FunRepresents (kronF 4 idF f2_mcZX1)
      (AppendixD3.emb12 (qMcZX 2 (by omega))).evalMat := by
    have h2 : FunRepresents f2_mcZX1 (qMcZX 2 (by omega)).evalMat := by
      rw [evalMat_qMcZX]; exact rep_matMcZX1
    exact AppendixD4.rep_q3_emb12 h2
  have hg1w_g3 : g1w * g3 = CZ01 * ZX12 := by
    dsimp only [g1w, g1, g3, CZ01]; rw [hX0_eq, hZX12_emb3]
    simp only [← map_mul]; congr 1
    let f3_g1w : FunMat := fun i j => AppendixD4.f3_ZX (i ^^^ 4) (j ^^^ 4)
    have hrep_g1w : FunRepresents f3_g1w (AppendixD3.X0 * AppendixD3.ZX012 * AppendixD3.X0).evalMat := by
      have h1 : FunRepresents (mulF 8 (mulF 8 (kronF 2 f2_X0 idF) AppendixD4.f3_ZX) (kronF 2 f2_X0 idF))
          (AppendixD3.X0 * AppendixD3.ZX012 * AppendixD3.X0).evalMat :=
        AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul hrep_X0 AppendixD4.rep_q3_ZX) hrep_X0
      intro i j
      rw [← h1 i j]
      exact Dyadic2.eq_of_beq (by revert i j; decide)
    exact AppendixD4.eq3_of_rep h3
      (AppendixD4.rep_q3_mul hrep_g1w AppendixD4.rep_q3_XZ)
      (AppendixD4.rep_q3_mul hrep_CZ01 hrep_ZX12) (by decide)
  have hX0_sq : X0 * X0 = 1 := qX_sq (n := k + 4) (i := k + 1) (by omega)
  have hcancel3 : g3w * CZ01 * ZX12 * g1 = 1 := by
    have hg3w_g1w : g3w * g1w = 1 := by
      dsimp only [g3w, g1w]
      calc (X0 * g3 * X0) * (X0 * g1 * X0)
          = X0 * g3 * (X0 * X0) * g1 * X0 := by simp only [mul_assoc]
        _ = X0 * (g3 * g1) * X0 := by rw [hX0_sq, mul_one]; simp only [mul_assoc]
        _ = X0 * X0 := by rw [hg3_g1, mul_one]
        _ = 1 := hX0_sq
    calc g3w * CZ01 * ZX12 * g1
        = g3w * (CZ01 * ZX12) * g1 := by simp only [mul_assoc]
      _ = g3w * (g1w * g3) * g1 := by rw [← hg1w_g3]
      _ = (g3w * g1w) * (g3 * g1) := by simp only [mul_assoc]
      _ = 1 := by rw [hg3w_g1w, hg3_g1, one_mul]
  -- Step 3: `g2 * CZ01 = CZ01 * g2` (via `sw02 * CZ01 * sw02 = qCZ (k+4) (k+2)` + `eq272`)
  have hsw_CZ : sw02 * CZ01 * sw02 = qCZ (k + 4) (k + 2) (by omega) := by
    have hq : qCZ (k + 4) (k + 2) (by omega) = embBot3 (k + 4) (by omega) AppendixD3.CZ12 :=
      (embBot3_CZ12 (n := k + 4) (by omega)).symm
    rw [hq]; dsimp only [sw02, CZ01]; simp only [← map_mul]; congr 1
    exact AppendixD4.eq3_of_rep h3
      (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul rep_q3_s02 hrep_CZ01) rep_q3_s02)
      hrep_CZ12 (by decide)
  have hg2_CZ01 : g2 * CZ01 = CZ01 * g2 := by
    have hCZ_sw : CZ01 * sw02 = sw02 * qCZ (k + 4) (k + 2) (by omega) := by
      rw [← hsw_CZ]; calc CZ01 * sw02 = (sw02 * sw02) * CZ01 * sw02 := by rw [hsw_sq, one_mul]
        _ = sw02 * (sw02 * CZ01 * sw02) := by simp only [mul_assoc]
    have hsw_CZ_L : sw02 * CZ01 = qCZ (k + 4) (k + 2) (by omega) * sw02 := by
      rw [← hsw_CZ, mul_assoc, hsw_sq, mul_one]
    have hm2_CZ : m2 * qCZ (k + 4) (k + 2) (by omega) = qCZ (k + 4) (k + 2) (by omega) * m2 :=
      eq272 (k + 4) (by omega) hIH
    calc g2 * CZ01 = sw02 * m2 * (sw02 * CZ01) := by dsimp only [g2]; simp only [mul_assoc]
      _ = sw02 * (m2 * qCZ (k + 4) (k + 2) (by omega)) * sw02 := by rw [hsw_CZ_L]; simp only [mul_assoc]
      _ = (sw02 * qCZ (k + 4) (k + 2) (by omega)) * m2 * sw02 := by rw [hm2_CZ]; simp only [mul_assoc]
      _ = CZ01 * (sw02 * m2 * sw02) := by rw [← hCZ_sw]; simp only [mul_assoc]
  -- Step 4: `g2 * ZX12 * g2 = ZX12 * M` (all 3 live in `embSkip3`, closed by `eq_of_blockN`!)
  have hg2_embSkip3 : g2 = embSkip3 (k + 4) (by omega)
      (qSwap (k + 3) (k + 1) (by omega) * qMcZ (k + 3) (by omega) * qSwap (k + 3) (k + 1) (by omega)) := by
    unfold embSkip3 conjHom uSkip3
    simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    have htop_s : embTop (k + 4) (by omega) (qSwap (k + 3) (k + 1) (by omega)) =
        qSwap (k + 4) (k + 1) (by omega) := embTop_qSwap (n := k + 4) (i := k + 1) (by omega) (by omega)
    rw [map_mul, map_mul, htop_s, mul_inv_rev, qSwap_inv, qSwap_inv]
    have hsw_eq : qSwap (k + 4) (k + 1) (by omega) * qSwap (k + 4) (k + 2) (by omega) *
        qSwap (k + 4) (k + 1) (by omega) = sw02 := by
      have hs01 : embBot3 (k + 4) (by omega) AppendixD3.s01 = qSwap (k + 4) (k + 1) (by omega) :=
        embBot3_s01 (n := k + 4) (by omega)
      have hs12 : embBot3 (k + 4) (by omega) AppendixD3.s12 = qSwap (k + 4) (k + 2) (by omega) :=
        embBot3_s12 (n := k + 4) (by omega)
      dsimp only [sw02]; rw [← hs01, ← hs12]
      simp only [← map_mul]; congr 1
      exact AppendixD3.s02_eq_012.symm
    change sw02 * m2 * sw02 = qSwap (k + 4) (k + 1) (by omega) * qSwap (k + 4) (k + 2) (by omega) *
        (qSwap (k + 4) (k + 1) (by omega) * m2 * qSwap (k + 4) (k + 1) (by omega)) *
        (qSwap (k + 4) (k + 2) (by omega) * qSwap (k + 4) (k + 1) (by omega))
    rw [← hsw_eq]; simp only [mul_assoc]
  have hg2_ZX12 : g2 * ZX12 * g2 = ZX12 * M := by
    have hZX_s3 : ZX12 = embSkip3 (k + 4) (by omega) (embBot2 (k + 3) (by omega) (qMcZX 2 (by omega))) :=
      (embSkip3_embBot2 (n := k + 4) (by omega) (qMcZX 2 (by omega))).symm
    rw [hg2_embSkip3, hZX_s3]; dsimp only [M]
    simp only [← map_mul]; congr 1
    set s := qSwap (k + 3) (k + 1) (by omega)
    set Z3 := qMcZ (k + 3) (by omega)
    set B := embBot2 (k + 3) (by omega) (qMcZX 2 (by omega))
    have hs_blk : s.evalMat = blockN (k + 1) 2 (fun _ => q2_swap.evalMat) := by
      have : s = embBot2 (k + 3) (by omega) q2_swap := by
        dsimp only [s]; unfold qSwap embBot2; rw [sAdj_eq_place]; rfl
      rw [this, evalMat_embBot2_blockN]
    have hZ3_blk : Z3.evalMat =
        blockN (k + 1) 2 (fun q => if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 1 else 1) :=
      evalMat_qMcZ_blockN (k + 1) 1
    have hB_blk : B.evalMat = blockN (k + 1) 2 (fun _ => matMcZX 1) := by
      dsimp only [B]; rw [evalMat_embBot2_blockN]; congr 1; funext _; exact evalMat_qMcZX 2 (by omega)
    have hL_blk : (s * Z3 * s * B * (s * Z3 * s)).evalMat =
        blockN (k + 1) 2 (fun q =>
          (q2_swap.evalMat * (if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 1 else 1) * q2_swap.evalMat) *
          matMcZX 1 *
          (q2_swap.evalMat * (if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 1 else 1) * q2_swap.evalMat)) := by
      simp only [evalMat_mul, hs_blk, hZ3_blk, hB_blk, blockN_mul]
    have hR_blk : (B * Z3).evalMat =
        blockN (k + 1) 2 (fun q => matMcZX 1 * (if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 1 else 1)) := by
      simp only [evalMat_mul, hB_blk, hZ3_blk, blockN_mul]
    apply eq_of_blockN hIH (m := k + 1) (r := 2) (by omega) hL_blk hR_blk
    intro q; by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq
        (((((rep_q2_swap.mul rep_matMcZAnc1).mul rep_q2_swap).mul rep_matMcZX1).mul
          ((rep_q2_swap.mul rep_matMcZAnc1).mul rep_q2_swap)))
        (rep_matMcZX1.mul rep_matMcZAnc1) (by decide)
    · simp only [hq, ↓reduceIte, mul_one]
      have hsq : q2_swap * q2_swap = 1 := by
        unfold q2_swap; rw [← of_seq, ← of_idN 2, of_eq_iff]
        exact .prop (.trans .swap_invol (.symm (.par_cong (.empty_left .id1) (.refl .id1))))
      have hss : q2_swap.evalMat * q2_swap.evalMat = 1 := by
        rw [← evalMat_mul, hsq, evalMat_one]
      rw [hss, one_mul, mul_one]
  -- Step 5: `M * g1 = g1 * M`
  have hM_g1 : M * g1 = g1 * M := by
    have hg1_def : g1 = embBot3 (k + 4) (by omega) AppendixD3.CZ02 *
        qCH (k + 4) (k + 2) (by omega) *
        embBot3 (k + 4) (by omega) AppendixD3.CZ02 *
        qCH (k + 4) (k + 2) (by omega) := by
      have hq : qCH (k + 4) (k + 2) (by omega) = embBot3 (k + 4) (by omega) AppendixD3.CH12 :=
        (embBot3_CH12 (n := k + 4) (by omega)).symm
      rw [hq]; dsimp only [g1]; simp only [← map_mul]; congr 1
      exact AppendixD3.ZX012_eq
    have hM_CH12 : M * qCH (k + 4) (k + 2) (by omega) = qCH (k + 4) (k + 2) (by omega) * M := by
      have hCH_s3 : qCH (k + 4) (k + 2) (by omega) =
          embSkip3 (k + 4) (by omega) (qCH (k + 3) (k + 1) (by omega)) :=
        (embSkip3_qCH (n := k + 4) (by omega)).symm
      rw [hCH_s3]; dsimp only [M]; simp only [← map_mul]; congr 1
      have hZ3_blk : (qMcZ (k + 3) (by omega)).evalMat =
          blockN (k + 1) 2 (fun q => if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 1 else 1) :=
        evalMat_qMcZ_blockN (k + 1) 1
      have hCH_blk : (qCH (k + 3) (k + 1) (by omega)).evalMat = blockN (k + 1) 2 (fun _ => q2_CH.evalMat) := by
        have : qCH (k + 3) (k + 1) (by omega) = embBot2 (k + 3) (by omega) q2_CH := rfl
        rw [this, evalMat_embBot2_blockN]
      apply eq_of_blockN hIH (m := k + 1) (r := 2) (by omega)
        (by rw [evalMat_mul, hZ3_blk, hCH_blk, blockN_mul])
        (by rw [evalMat_mul, hCH_blk, hZ3_blk, blockN_mul])
      intro q; by_cases hq : q.val = 2 ^ (k + 1) - 1
      · simp only [hq, ↓reduceIte]
        exact FunRepresents.eq_of_funBeq
          (rep_matMcZAnc1.mul rep_q2_CH) (rep_q2_CH.mul rep_matMcZAnc1) (by decide)
      · simp [hq]
    have hM_CZ02 : M * embBot3 (k + 4) (by omega) AppendixD3.CZ02 =
        embBot3 (k + 4) (by omega) AppendixD3.CZ02 * M := by
      set u := uSkip3 (k + 4) (by omega)
      have hu_CZ : u⁻¹ * embBot3 (k + 4) (by omega) AppendixD3.CZ02 * u =
          qCZ (k + 4) (k + 2) (by omega) := by
        have hq : qCZ (k + 4) (k + 2) (by omega) = embBot3 (k + 4) (by omega) AppendixD3.CZ12 :=
          (embBot3_CZ12 (n := k + 4) (by omega)).symm
        have hsw_CZ3 : AppendixD3.s02 * AppendixD3.CZ01 * AppendixD3.s02 = AppendixD3.CZ12 :=
          AppendixD4.eq3_of_rep h3
            (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul rep_q3_s02 hrep_CZ01) rep_q3_s02)
            hrep_CZ12 (by decide)
        rw [hq]; dsimp only [u, uSkip3]
        rw [mul_inv_rev, qSwap_inv, qSwap_inv,
          ← embBot3_s01 (n := k + 4) (by omega), ← embBot3_s12 (n := k + 4) (by omega)]
        simp only [← map_mul]; congr 1
        have hcz02 : AppendixD3.CZ02 = AppendixD3.s12 * AppendixD3.CZ01 * AppendixD3.s12 := rfl
        rw [hcz02]
        calc AppendixD3.s12 * AppendixD3.s01 * (AppendixD3.s12 * AppendixD3.CZ01 * AppendixD3.s12) *
              (AppendixD3.s01 * AppendixD3.s12)
            = (AppendixD3.s12 * AppendixD3.s01 * AppendixD3.s12) * AppendixD3.CZ01 *
              (AppendixD3.s12 * AppendixD3.s01 * AppendixD3.s12) := by simp only [mul_assoc]
          _ = AppendixD3.s02 * AppendixD3.CZ01 * AppendixD3.s02 := by rw [← AppendixD3.s02_eq_120]
          _ = AppendixD3.CZ12 := hsw_CZ3
      have hCZ_eq : embBot3 (k + 4) (by omega) AppendixD3.CZ02 =
          u * qCZ (k + 4) (k + 2) (by omega) * u⁻¹ := by
        rw [← hu_CZ]; group
      have hM_eq : M = u * m2 * u⁻¹ := rfl
      have hm2_CZ : m2 * qCZ (k + 4) (k + 2) (by omega) = qCZ (k + 4) (k + 2) (by omega) * m2 :=
        eq272 (k + 4) (by omega) hIH
      rw [hM_eq, hCZ_eq]
      calc (u * m2 * u⁻¹) * (u * qCZ (k + 4) (k + 2) (by omega) * u⁻¹)
          = u * (m2 * qCZ (k + 4) (k + 2) (by omega)) * u⁻¹ := by group
        _ = u * (qCZ (k + 4) (k + 2) (by omega) * m2) * u⁻¹ := by rw [hm2_CZ]
        _ = (u * qCZ (k + 4) (k + 2) (by omega) * u⁻¹) * (u * m2 * u⁻¹) := by group
    rw [hg1_def]
    exact Commute.mul_right (Commute.mul_right (Commute.mul_right hM_CZ02 hM_CH12) hM_CZ02) hM_CH12
  -- Final assembly!
  have hXZX : X0 * Z * X0 = g3w * g2 * g1w * g2 := by
    rw [hZ_rev]
    calc X0 * (g3 * g2 * g1 * g2) * X0
        = (X0 * g3 * X0) * (X0 * g2 * X0) * (X0 * g1 * X0) * (X0 * g2 * X0) := by
            calc _ = X0 * g3 * (X0 * X0) * g2 * (X0 * X0) * g1 * (X0 * X0) * g2 * X0 := by
                       rw [hX0_sq]; simp only [mul_assoc, mul_one]
              _ = _ := by simp only [mul_assoc]
      _ = g3w * g2 * g1w * g2 := by rw [hX0_g2]
  calc (X0 * Z * X0) * Z
      = (g3w * g2 * g1w * g2) * (g2 * g3 * g2 * g1) := by rw [hXZX, hZ_unfold]
    _ = g3w * g2 * g1w * (g2 * g2) * g3 * g2 * g1 := by simp only [mul_assoc]
    _ = g3w * g2 * (g1w * g3) * g2 * g1 := by rw [hg2_sq, mul_one]; simp only [mul_assoc]
    _ = g3w * (g2 * CZ01) * ZX12 * g2 * g1 := by rw [hg1w_g3]; simp only [mul_assoc]
    _ = g3w * CZ01 * (g2 * ZX12 * g2) * g1 := by rw [hg2_CZ01]; simp only [mul_assoc]
    _ = g3w * CZ01 * ZX12 * (M * g1) := by rw [hg2_ZX12]; simp only [mul_assoc]
    _ = (g3w * CZ01 * ZX12 * g1) * M := by rw [hM_g1]; simp only [mul_assoc]
    _ = M := by rw [hcancel3, one_mul]

/-- **Equation `(309)_n`** (ALL `n ≥ 3`, ALL `i < n - 1`): merging a positive and negative
control on wire `i` of `qMcZ n` yields `embSkip n i (qMcZ (n - 1))`! -/
theorem eq309 (n : ℕ) (hn : 3 ≤ n) (hIH : ∀ m < n, CompleteAt m)
    (i : ℕ) (hi : i < n - 1) :
    (qX n i (by omega) * qMcZ n (by omega) * qX n i (by omega)) * qMcZ n (by omega) =
    embSkip n i (by omega) (qMcZ (n - 1) (by omega)) := by
  -- First prove the base case `i = n - 2`:
  have hbase : (qX n (n - 2) (by omega) * qMcZ n (by omega) * qX n (n - 2) (by omega)) *
      qMcZ n (by omega) = embSkip n (n - 2) (by omega) (qMcZ (n - 1) (by omega)) := by
    by_cases h3 : n = 3
    · subst h3
      have hX1 : qX 3 1 (by omega) = embTop 3 (by omega) q2_X1 := by
        unfold qX embTop q2_X1; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
        have h1 : PROPEqv 2 (.par (idN 1) X) (.par .id1 X) :=
          .par_cong (.empty_left .id1) (.refl hasType_X)
        have h2 : PROPEqv 2 (.par .id1 X) (.par .empty (.par .id1 X)) :=
          .symm (.empty_left (.par .id1 hasType_X))
        exact .prop (.par_cong (.trans h1 h2) (.refl (hasType_idN 1)))
      have hZ3 : qMcZ 3 (by omega) = embTop 3 (by omega) q2_CZ := by
        unfold qMcZ embTop q2_CZ; rw [QCCirc.cast_rfl, placeHom_of, of_eq_iff]; unfold place mcZ_anc
        exact .prop (.symm (.par_cong (.empty_left .CZ) (.empty_left .id1)))
      have hRHS : embSkip 3 1 (by omega) (qMcZ 2 (by omega)) =
          embTop 3 (by omega) (of (.par .Z .id1) (.par .Z .id1)) := by
        rw [embSkip_eq_embSkip2 (n := 3) (by omega)]
        unfold embSkip2 conjHom uSkip2
        simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, qSwap_inv]
        have hZ2 : qMcZ 2 (by omega) = of (.par .Z .id1) (.par .Z .id1) := by
          unfold qMcZ; rw [QCCirc.cast_rfl]; rfl
        rw [hZ2]
        have htop : embTop 3 (by omega) (of (.par .Z .id1) (.par .Z .id1)) =
            placeHom 3 0 1 (by omega) (of .Z .Z) := by
          unfold embTop; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
          have h1 : PROPEqv 3 (.par (.par .empty (.par .Z .id1)) (idN 1)) (.par (.par .Z .id1) (idN 1)) :=
            .par_cong (.empty_left (.par .Z .id1)) (.refl (hasType_idN 1))
          have h2 : PROPEqv 3 (.par (.par .Z .id1) (idN 1)) (.par .Z (.par .id1 (idN 1))) :=
            .par_assoc .Z .id1 (hasType_idN 1)
          have h3' : PROPEqv 2 (.par .id1 (idN 1)) (idN 2) :=
            .trans (.par_cong (.symm (.empty_left .id1)) (.refl (hasType_idN 1)))
              (AppendixD.prop_idN_add 1 1)
          have h4 : PROPEqv 3 (.par .Z (idN 2)) (.par (.par .empty .Z) (idN 2)) :=
            .par_cong (.symm (.empty_left .Z)) (.refl (hasType_idN 2))
          exact .prop (.trans (.trans (.trans h1 h2) (.par_cong (.refl .Z) h3')) h4)
        rw [htop]
        have hcomm : qSwap 3 1 (by omega) * placeHom 3 0 1 (by omega) (of .Z .Z) =
            placeHom 3 0 1 (by omega) (of .Z .Z) * qSwap 3 1 (by omega) := by
          unfold qSwap; rw [sAdj_eq_place]
          exact (placeHom_disjoint_comm (n := 3) (k1 := 0) (m1 := 1) (k2 := 1) (m2 := 2)
            (by omega) (by omega) (of .Z .Z) q2_swap).symm
        rw [hcomm, mul_assoc, qSwap_sq, mul_one]
      rw [hX1, hZ3, hRHS]; simp only [← map_mul]; congr 1
      apply eq_of_complete (hIH 2 (by omega))
      have hrep_Z0 : FunRepresents (kronF 2 matZF idF) (of (.par .Z .id1) (.par .Z .id1)).evalMat := by
        have hpar : of (.par .Z .id1) (.par .Z .id1) = QCCirc.par (of .Z .Z) (of .id1 .id1) :=
          of_par .Z .id1
        have hid : of .id1 .id1 = (1 : QCCirc 1) := by
          rw [← of_idN 1, of_eq_iff]; exact .prop (.symm (.empty_left .id1))
        rw [hpar, QCCirc.evalMat_par, hid, evalMat_one]
        exact FunRepresents.kron rep_matZ (FunRepresents.one 2)
      exact FunRepresents.eq_of_funBeq
        (((rep_q2_X1.mul rep_q2_CZ).mul rep_q2_X1).mul rep_q2_CZ) hrep_Z0 (by decide)
    · -- `n ≥ 4`: conjugate `eq301` by `s = qSwap n (n - 3)`!
      have hn4 : 4 ≤ n := by omega
      set s := qSwap n (n - 3) (by omega)
      have hsX : s * qX n (n - 3) (by omega) * s = qX n (n - 2) (by omega) := by
        have h := qSwap_conj_qX_left (n := n) (i := n - 3) (by omega) (hIH 2 (by omega))
        have heq : n - 3 + 1 = n - 2 := by omega
        simpa only [heq] using h
      have hsZ : s * qMcZ n (by omega) * s = qMcZ n (by omega) := eq275 n hn4 hIH
      have hsSkip : s * embSkip3 n (by omega) (qMcZ (n - 1) (by omega)) * s =
          embSkip n (n - 2) (by omega) (qMcZ (n - 1) (by omega)) := by
        rw [← embSkip_eq_embSkip3 (by omega), embSkip_step (n := n) (i := n - 3) (by omega)]
        have heq : n - 3 + 1 = n - 2 := by omega
        have hstep : s * (s * embSkip n (n - 2) (by omega) (qMcZ (n - 1) (by omega)) * s) * s =
            embSkip n (n - 2) (by omega) (qMcZ (n - 1) (by omega)) := by
          calc s * (s * embSkip n (n - 2) (by omega) (qMcZ (n - 1) (by omega)) * s) * s
              = (s * s) * embSkip n (n - 2) (by omega) (qMcZ (n - 1) (by omega)) * (s * s) := by
                  simp only [mul_assoc]
            _ = embSkip n (n - 2) (by omega) (qMcZ (n - 1) (by omega)) := by
                  rw [qSwap_sq, one_mul, mul_one]
        simpa only [heq] using hstep
      have h301 := eq301 n hn4 hIH
      calc (qX n (n - 2) (by omega) * qMcZ n (by omega) * qX n (n - 2) (by omega)) * qMcZ n (by omega)
          = (s * qX n (n - 3) (by omega) * s) * (s * qMcZ n (by omega) * s) *
              (s * qX n (n - 3) (by omega) * s) * (s * qMcZ n (by omega) * s) := by
                rw [hsX, hsZ]
        _ = s * ((qX n (n - 3) (by omega) * qMcZ n (by omega) * qX n (n - 3) (by omega)) *
              qMcZ n (by omega)) * s := by
                calc _ = s * qX n (n - 3) (by omega) * (s * s) * qMcZ n (by omega) * (s * s) *
                           qX n (n - 3) (by omega) * (s * s) * qMcZ n (by omega) * s := by
                             simp only [mul_assoc]
                  _ = _ := by rw [qSwap_sq]; simp only [mul_one, mul_assoc]
        _ = s * embSkip3 n (by omega) (qMcZ (n - 1) (by omega)) * s := by rw [h301]
        _ = embSkip n (n - 2) (by omega) (qMcZ (n - 1) (by omega)) := hsSkip
  -- Downward induction on `d = (n - 2) - i`:
  suffices ∀ d i (hi : i < n - 1), (n - 2) - i = d →
      (qX n i (by omega) * qMcZ n (by omega) * qX n i (by omega)) * qMcZ n (by omega) =
      embSkip n i (by omega) (qMcZ (n - 1) (by omega)) by
    exact this ((n - 2) - i) i hi rfl
  intro d
  induction d with
  | zero =>
    intro i hi hd
    have heq : i = n - 2 := by omega
    subst heq; exact hbase
  | succ d ih =>
    intro i hi hd
    have hrec := ih (i + 1) (by omega) (by omega)
    set s := qSwap n i (by omega)
    have hsX : s * qX n (i + 1) (by omega) * s = qX n i (by omega) :=
      qSwap_conj_qX_right (n := n) (i := i) (by omega) (hIH 2 (by omega))
    have hsZ : s * qMcZ n (by omega) * s = qMcZ n (by omega) :=
      eq307 n hn hIH i (by omega)
    calc (qX n i (by omega) * qMcZ n (by omega) * qX n i (by omega)) * qMcZ n (by omega)
        = (s * qX n (i + 1) (by omega) * s) * (s * qMcZ n (by omega) * s) *
            (s * qX n (i + 1) (by omega) * s) * (s * qMcZ n (by omega) * s) := by
              rw [hsX, hsZ]
      _ = s * ((qX n (i + 1) (by omega) * qMcZ n (by omega) * qX n (i + 1) (by omega)) *
            qMcZ n (by omega)) * s := by
              calc _ = s * qX n (i + 1) (by omega) * (s * s) * qMcZ n (by omega) * (s * s) *
                         qX n (i + 1) (by omega) * (s * s) * qMcZ n (by omega) * s := by
                           simp only [mul_assoc]
                _ = _ := by rw [qSwap_sq]; simp only [mul_one, mul_assoc]
      _ = s * embSkip n (i + 1) (by omega) (qMcZ (n - 1) (by omega)) * s := by rw [hrec]
      _ = embSkip n i (by omega) (qMcZ (n - 1) (by omega)) := (embSkip_step (by omega) _).symm

/-- **Equation `(310)_n`** (ALL `n ≥ 3`, ALL `i < n - 2`): merging a positive and negative
control on wire `i` of `qMcH n` yields `embSkip n i (qMcH (n - 1))`! -/
theorem eq310 (n : ℕ) (hn : 3 ≤ n) (hIH : ∀ m < n, CompleteAt m)
    (i : ℕ) (hi : i < n - 2) :
    (qX n i (by omega) * qMcH n (by omega) * qX n i (by omega)) * qMcH n (by omega) =
    embSkip n i (by omega) (qMcH (n - 1) (by omega)) := by
  by_cases h3 : n = 3
  · subst h3
    have hi0 : i = 0 := by omega
    subst hi0
    have hid1 : of .id1 .id1 = (1 : QCCirc 1) := by
      rw [← of_idN 1, of_eq_iff]; exact .prop (.symm (.empty_left .id1))
    have hrep_H1 : FunRepresents (kronF 2 idF matHF) (of (.par .id1 .H) (.par .id1 .H)).evalMat := by
      have hpar : of (.par .id1 .H) (.par .id1 .H) = QCCirc.par (of .id1 .id1) (of .H .H) :=
        of_par .id1 .H
      rw [hpar, QCCirc.evalMat_par, hid1, evalMat_one]
      exact FunRepresents.kron (FunRepresents.one 2) rep_matH
    have hrep_H0 : FunRepresents (kronF 2 matHF idF) (of (.par .H .id1) (.par .H .id1)).evalMat := by
      have hpar : of (.par .H .id1) (.par .H .id1) = QCCirc.par (of .H .H) (of .id1 .id1) :=
        of_par .H .id1
      rw [hpar, QCCirc.evalMat_par, hid1, evalMat_one]
      exact FunRepresents.kron rep_matH (FunRepresents.one 2)
    have hX0 : qX 3 0 (by omega) = embTop 3 (by omega) q2_X0 := by
      unfold qX embTop q2_X0; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
      have h1 : PROPEqv 3 (.par (.par .empty Circ.X) (idN 2)) (.par Circ.X (idN 2)) :=
        .par_cong (.empty_left hasType_X) (.refl (hasType_idN 2))
      have h2 : PROPEqv 2 (idN 2) (.par .id1 (idN 1)) :=
        .trans (.symm (AppendixD.prop_idN_add 1 1))
          (.par_cong (.empty_left .id1) (.refl (hasType_idN 1)))
      have h3' : PROPEqv 3 (.par Circ.X (.par .id1 (idN 1))) (.par (.par Circ.X .id1) (idN 1)) :=
        .symm (.par_assoc hasType_X .id1 (hasType_idN 1))
      have h4 : PROPEqv 3 (.par (.par Circ.X .id1) (idN 1)) (.par (.par .empty (.par Circ.X .id1)) (idN 1)) :=
        .par_cong (.symm (.empty_left (.par hasType_X .id1))) (.refl (hasType_idN 1))
      exact .prop (.trans (.trans (.trans h1 (.par_cong (.refl hasType_X) h2)) h3') h4)
    have hH3 : qMcH 3 (by omega) = embTop 3 (by omega) q2_CH := by
      unfold qMcH embTop q2_CH; rw [QCCirc.cast_rfl, placeHom_of, of_eq_iff]
      change QCEqv 3 (.par .CH .id1) (.par (.par .empty .CH) (idN 1))
      exact .prop (.symm (.par_cong (.empty_left .CH) (.empty_left .id1)))
    have hRHS : embSkip 3 0 (by omega) (qMcH 2 (by omega)) =
        embTop 3 (by omega) (of (.par .id1 .H) (.par .id1 .H)) := by
      rw [embSkip_eq_embSkip3 (n := 3) (by omega)]
      unfold embSkip3 conjHom uSkip3
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, mul_inv_rev, qSwap_inv]
      have hH2 : embTop 3 (by omega) (qMcH 2 (by omega)) =
          placeHom 3 0 1 (by omega) (of .H .H) := by
        have hmc : qMcH 2 (by omega) = of (.par .H .id1) (.par .H .id1) := by
          unfold qMcH; rw [QCCirc.cast_rfl]; rfl
        rw [hmc]; unfold embTop; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
        have h1 : PROPEqv 3 (.par (.par .empty (.par .H .id1)) (idN 1)) (.par (.par .H .id1) (idN 1)) :=
          .par_cong (.empty_left (.par .H .id1)) (.refl (hasType_idN 1))
        have h2 : PROPEqv 3 (.par (.par .H .id1) (idN 1)) (.par .H (.par .id1 (idN 1))) :=
          .par_assoc .H .id1 (hasType_idN 1)
        have h3' : PROPEqv 2 (.par .id1 (idN 1)) (idN 2) :=
          .trans (.par_cong (.symm (.empty_left .id1)) (.refl (hasType_idN 1)))
            (AppendixD.prop_idN_add 1 1)
        have h4 : PROPEqv 3 (.par .H (idN 2)) (.par (.par .empty .H) (idN 2)) :=
          .par_cong (.symm (.empty_left .H)) (.refl (hasType_idN 2))
        exact .prop (.trans (.trans (.trans h1 h2) (.par_cong (.refl .H) h3')) h4)
      rw [hH2]
      have hs12_comm : qSwap 3 1 (by omega) * placeHom 3 0 1 (by omega) (of .H .H) =
          placeHom 3 0 1 (by omega) (of .H .H) * qSwap 3 1 (by omega) := by
        unfold qSwap; rw [sAdj_eq_place]
        exact (placeHom_disjoint_comm (n := 3) (k1 := 0) (m1 := 1) (k2 := 1) (m2 := 2)
          (by omega) (by omega) (of .H .H) q2_swap).symm
      calc qSwap 3 0 (by omega) * qSwap 3 1 (by omega) * placeHom 3 0 1 (by omega) (of .H .H) *
            (qSwap 3 1 (by omega) * qSwap 3 0 (by omega))
          = qSwap 3 0 (by omega) * placeHom 3 0 1 (by omega) (of .H .H) *
              (qSwap 3 1 (by omega) * qSwap 3 1 (by omega)) * qSwap 3 0 (by omega) := by
                rw [mul_assoc (qSwap 3 0 (by omega)), hs12_comm]; simp only [mul_assoc]
        _ = qSwap 3 0 (by omega) * placeHom 3 0 1 (by omega) (of .H .H) * qSwap 3 0 (by omega) := by
              rw [qSwap_sq, mul_one]
        _ = embTop 3 (by omega) (of (.par .id1 .H) (.par .id1 .H)) := by
              have h0 : placeHom 3 0 1 (by omega) (of .H .H) =
                  embTop 3 (by omega) (of (.par .H .id1) (.par .H .id1)) := by
                rw [← hH2]; unfold qMcH; rw [QCCirc.cast_rfl]; rfl
              have hs0 : qSwap 3 0 (by omega) = embTop 3 (by omega) q2_swap := by
                unfold qSwap embTop; rw [sAdj_eq_place]; rfl
              rw [h0, hs0, ← map_mul, ← map_mul]; congr 1
              apply eq_of_complete (hIH 2 (by omega))
              exact FunRepresents.eq_of_funBeq ((rep_q2_swap.mul hrep_H0).mul rep_q2_swap) hrep_H1 (by decide)
    rw [hX0, hH3, hRHS]; simp only [← map_mul]; congr 1
    apply eq_of_complete (hIH 2 (by omega))
    exact FunRepresents.eq_of_funBeq
      (((rep_q2_X0.mul rep_q2_CH).mul rep_q2_X0).mul rep_q2_CH) hrep_H1 (by decide)
  · -- `n ≥ 4`: conjugate `eq309` by `qPP n (n - 2)`!
    have hn4 : 4 ≤ n := by omega
    rw [qMcH_unfold n hn4]
    set qXi := qX n i (by omega)
    set P := qPP n (n - 2) (by omega)
    set Z := qMcZ n (by omega)
    have hP2 : P * P = 1 := qPP_sq (by omega) (hIH 2 (by omega))
    have hXP : qXi * P = P * qXi := by
      dsimp only [qXi, P]; unfold qX qPP
      exact placeHom_disjoint_comm (n := n) (k1 := i) (m1 := 1) (k2 := n - 2) (m2 := 2)
        (by omega) (by omega) (of Circ.X hasType_X) q2_PP
    have hP_skip : embSkip n i (by omega) (qPP (n - 1) (n - 3) (by omega)) = P := by
      have : qPP (n - 1) (n - 3) (by omega) = embBot2 (n - 1) (by omega) q2_PP := by
        unfold qPP embBot2
        exact congrFun (congrArg DFunLike.coe
          (placeHom_congr_k (n := n - 1) (by omega) (by omega) (by omega))) q2_PP
      rw [this, embSkip_embBot2 (by omega) (by omega) q2_PP]; rfl
    have hMcH_sub : qPP (n - 1) (n - 3) (by omega) * qMcZ (n - 1) (by omega) *
        qPP (n - 1) (n - 3) (by omega) = qMcH (n - 1) (by omega) := by
      by_cases h4 : n = 4
      · subst h4
        apply eq_of_complete (hIH 3 (by omega))
        have hZ3 : (qMcZ 3 (by omega)).evalMat = matMcZAnc 2 := evalMat_qMcZ 3 (by omega)
        have hH3 : (qMcH 3 (by omega)).evalMat = matMcHAnc 1 := evalMat_qMcH 3 (by omega)
        have hrep_P3 : FunRepresents (kronF 4 idF matPPF) (qPP 3 1 (by omega)).evalMat := by
          have : qPP 3 1 (by omega) = AppendixD3.emb12 q2_PP := rfl
          rw [this]; exact AppendixD4.rep_q3_emb12 rep_q2_PP
        have hrep_Z3 : FunRepresents f3_mcZAnc2 (qMcZ 3 (by omega)).evalMat := by
          rw [hZ3]; exact rep_matMcZAnc2
        have hrep_H3 : FunRepresents f3_mcHAnc1 (qMcH 3 (by omega)).evalMat := by
          rw [hH3]; exact rep_matMcHAnc1
        exact FunRepresents.eq_of_funBeq ((hrep_P3.mul hrep_Z3).mul hrep_P3) hrep_H3 (by decide)
      · have hn5 : 5 ≤ n := by omega
        have h := qMcH_unfold (n - 1) (by omega)
        have hsub : n - 1 - 2 = n - 3 := by omega
        simpa only [hsub] using h.symm
    calc (qXi * (P * Z * P) * qXi) * (P * Z * P)
        = (qXi * P) * Z * (P * qXi) * P * Z * P := by simp only [mul_assoc]
      _ = P * qXi * Z * (qXi * (P * P)) * Z * P := by rw [hXP, ← hXP]; simp only [mul_assoc]
      _ = P * ((qXi * Z * qXi) * Z) * P := by rw [hP2, mul_one]; simp only [mul_assoc]
      _ = P * embSkip n i (by omega) (qMcZ (n - 1) (by omega)) * P := by rw [eq309 n hn hIH i (by omega)]
      _ = embSkip n i (by omega) (qPP (n - 1) (n - 3) (by omega) * qMcZ (n - 1) (by omega) *
            qPP (n - 1) (n - 3) (by omega)) := by rw [← hP_skip, ← map_mul, ← map_mul]
      _ = embSkip n i (by omega) (qMcH (n - 1) (by omega)) := by rw [hMcH_sub]

/-! ### 4. Lemmas D.9 & D.11 (`eq308_one`, `eq308`, `eq314_one`, `eq314`) -/

/-- Helper: `qMcZ 2 = Z ⊗ id1` placed at `0` in `N` qubits equals `qZ N 0`. -/
private lemma placeHom_qMcZ_2 {N : ℕ} (hN : 0 + 2 ≤ N) :
    placeHom N 0 2 hN (qMcZ 2 (by omega)) = placeHom N 0 1 (by omega) (of .Z .Z) := by
  have hmc : qMcZ 2 (by omega) = QCCirc.par (of .Z .Z) (1 : QCCirc 1) := by
    unfold qMcZ; rw [QCCirc.cast_rfl]; change of (.par .Z .id1) (.par .Z .id1) = _
    rw [← of_idN 1, ← of_par, of_eq_iff]
    exact .prop (.par_cong (.refl .Z) (.symm (.empty_left .id1)))
  rw [hmc, placeHom_par (m1 := 1) (m2 := 1), map_one, mul_one]

/-- Helper: `qMcZ 3 = CZ ⊗ id1` placed at `0` in `N` qubits equals `placeHom N 0 2 _ q2_CZ`. -/
private lemma placeHom_qMcZ_3 {N : ℕ} (hN : 0 + 3 ≤ N) :
    placeHom N 0 3 hN (qMcZ 3 (by omega)) = placeHom N 0 2 (by omega) q2_CZ := by
  have hmc : qMcZ 3 (by omega) = QCCirc.par q2_CZ (1 : QCCirc 1) := by
    unfold qMcZ q2_CZ; rw [QCCirc.cast_rfl]; change of (.par .CZ .id1) (.par .CZ .id1) = _
    rw [← of_idN 1, ← of_par, of_eq_iff]
    exact .prop (.par_cong (.refl .CZ) (.symm (.empty_left .id1)))
  rw [hmc, placeHom_par (m1 := 2) (m2 := 1), map_one, mul_one]

/-- Helper: `qMcH 2 = H ⊗ id1` placed at `0` in `N` qubits equals `qH N 0`. -/
private lemma placeHom_qMcH_2 {N : ℕ} (hN : 0 + 2 ≤ N) :
    placeHom N 0 2 hN (qMcH 2 (by omega)) = placeHom N 0 1 (by omega) (of .H .H) := by
  have hmc : qMcH 2 (by omega) = QCCirc.par (of .H .H) (1 : QCCirc 1) := by
    unfold qMcH; rw [QCCirc.cast_rfl]; change of (.par .H .id1) (.par .H .id1) = _
    rw [← of_idN 1, ← of_par, of_eq_iff]
    exact .prop (.par_cong (.refl .H) (.symm (.empty_left .id1)))
  rw [hmc, placeHom_par (m1 := 1) (m2 := 1), map_one, mul_one]

/-- Helper: `qMcH 3 = CH ⊗ id1` placed at `0` in `N` qubits equals `placeHom N 0 2 _ q2_CH`. -/
private lemma placeHom_qMcH_3 {N : ℕ} (hN : 0 + 3 ≤ N) :
    placeHom N 0 3 hN (qMcH 3 (by omega)) = placeHom N 0 2 (by omega) q2_CH := by
  have hmc : qMcH 3 (by omega) = QCCirc.par q2_CH (1 : QCCirc 1) := by
    unfold qMcH q2_CH; rw [QCCirc.cast_rfl]; change of (.par .CH .id1) (.par .CH .id1) = _
    rw [← of_idN 1, ← of_par, of_eq_iff]
    exact .prop (.par_cong (.refl .CH) (.symm (.empty_left .id1)))
  rw [hmc, placeHom_par (m1 := 2) (m2 := 1), map_one, mul_one]

/-- Helper: `of .id1 .id1 = 1` in `QCCirc 1`. -/
private lemma of_id1_eq_one : of .id1 .id1 = (1 : QCCirc 1) := by
  rw [← of_idN 1, of_eq_iff]; exact .prop (.symm (.empty_left .id1))

/-- **Equation `(308)_n` (1-qubit case, sharp `hIH : ∀ m < n, CompleteAt m`)**:
any 1-qubit circuit `C` on wire `n - 1` commutes with `qMcZ n`! -/
theorem eq308_one (n : ℕ) (hn : 2 ≤ n) (hIH : ∀ m < n, CompleteAt m) (C : QCCirc 1) :
    qMcZ n (by omega) * placeHom n (n - 1) 1 (by omega) C =
    placeHom n (n - 1) 1 (by omega) C * qMcZ n (by omega) := by
  have hZ : qMcZ n (by omega) * qZ n (n - 1) (by omega) =
      qZ n (n - 1) (by omega) * qMcZ n (by omega) := qMcZ_comm_last_Z n (by omega)
  have hH : qMcZ n (by omega) * qH n (n - 1) (by omega) =
      qH n (n - 1) (by omega) * qMcZ n (by omega) := by
    by_cases h2 : n = 2
    · subst h2
      have h0 : qMcZ 2 (by omega) = placeHom 2 0 1 (by omega) (of .Z .Z) := by
        simpa only [placeHom_zero_full] using placeHom_qMcZ_2 (N := 2) (by omega)
      rw [h0]; unfold qH
      exact placeHom_disjoint_comm (n := 2) (k1 := 0) (m1 := 1) (k2 := 1) (m2 := 1)
        (by omega) (by omega) (of .Z .Z) (of .H .H)
    · by_cases h3 : n = 3
      · subst h3
        have h0 : qMcZ 3 (by omega) = placeHom 3 0 2 (by omega) q2_CZ := by
          simpa only [placeHom_zero_full] using placeHom_qMcZ_3 (N := 3) (by omega)
        rw [h0]; unfold qH
        exact placeHom_disjoint_comm (n := 3) (k1 := 0) (m1 := 2) (k2 := 2) (m2 := 1)
          (by omega) (by omega) q2_CZ (of .H .H)
      · exact eq285 n (by omega) hIH
  induction C using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨c, hc⟩
    change qMcZ n (by omega) * placeHom n (n - 1) 1 (by omega) (of c hc) =
      placeHom n (n - 1) 1 (by omega) (of c hc) * qMcZ n (by omega)
    suffices ∀ {k j : ℕ} (hk : n - 1 ≤ j) (hjk : j + k ≤ n) (c : Circ) (hc : HasType c k),
        qMcZ n (by omega) * placeHom n j k hjk (of c hc) =
        placeHom n j k hjk (of c hc) * qMcZ n (by omega) by
      exact this (le_refl _) (by omega) c hc
    intro k j hj hjk c hc
    induction hc generalizing j with
    | empty =>
      have : of .empty .empty = (1 : QCCirc 0) := rfl
      rw [this, map_one, mul_one, one_mul]
    | id1 => rw [of_id1_eq_one, map_one, mul_one, one_mul]
    | Z =>
      have hjeq : j = n - 1 := by omega
      subst hjeq; exact hZ
    | H =>
      have hjeq : j = n - 1 := by omega
      subst hjeq; exact hH
    | swap => omega
    | CZ => omega
    | CH => omega
    | seq h2' h1' ih2 ih1 =>
      rw [of_seq h2' h1', map_mul]
      exact Commute.mul_right (ih2 hj hjk) (ih1 hj hjk)
    | par h1' h2' ih1 ih2 =>
      rw [of_par h1' h2', placeHom_par]
      exact Commute.mul_right (ih1 hj (by omega)) (ih2 (by omega) (by omega))

/-- **Equation `(308)_n` (Lemma D.9, full general version)**: for ANY `N ≥ n ≥ 2`, ANY `k` with
`n - 1 + k ≤ N`, and ANY `k`-qubit circuit `C` placed on wires `n - 1 .. n - 1 + k - 1`,
`qMcZ n` on wires `0 .. n - 1` commutes with `C`! -/
theorem eq308 (N n k : ℕ) (hn : 2 ≤ n) (hN : 0 + n ≤ N) (hk : n - 1 + k ≤ N)
    (hIH : ∀ m ≤ n, CompleteAt m) (C : QCCirc k) :
    placeHom N 0 n hN (qMcZ n (by omega)) * placeHom N (n - 1) k hk C =
    placeHom N (n - 1) k hk C * placeHom N 0 n hN (qMcZ n (by omega)) := by
  by_cases h2 : n = 2
  · subst h2; rw [placeHom_qMcZ_2 hN]
    exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := 1) (k2 := 1) (m2 := k)
      (by omega) hk (of .Z .Z) C
  · by_cases h3 : n = 3
    · subst h3; rw [placeHom_qMcZ_3 hN]
      exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := 2) (k2 := 2) (m2 := k)
        (by omega) hk q2_CZ C
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
      have hZ_comm : qMcZ (r + 4) (by omega) * qZ (r + 4) (r + 3) (by omega) =
          qZ (r + 4) (r + 3) (by omega) * qMcZ (r + 4) (by omega) :=
        qMcZ_comm_last_Z (r + 4) (by omega)
      have hH_comm : qMcZ (r + 4) (by omega) * qH (r + 4) (r + 3) (by omega) =
          qH (r + 4) (r + 3) (by omega) * qMcZ (r + 4) (by omega) :=
        eq285 (r + 4) (by omega) (fun m hm => hIH m (by omega))
      have h274 : qSwap (r + 5) (r + 3) (by omega) *
          embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) *
          qSwap (r + 5) (r + 3) (by omega) =
          embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) :=
        eq274 (r + 5) (by omega) (fun m hm => hIH m (by omega))
      have h272 : embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) *
          qCZ (r + 5) (r + 3) (by omega) =
          qCZ (r + 5) (r + 3) (by omega) *
          embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) :=
        eq272 (r + 5) (by omega) (fun m hm => hIH m (by omega))
      have h280 : embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) *
          qCH (r + 5) (r + 3) (by omega) =
          qCH (r + 5) (r + 3) (by omega) *
          embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) :=
        (eq280 (r + 5) (by omega) (fun m hm => hIH m (by omega))).symm
      induction C using Quotient.inductionOn with
      | h c =>
        rcases c with ⟨c, hc⟩
        change placeHom N 0 (r + 4) hN (qMcZ (r + 4) (by omega)) *
            placeHom N (r + 3) k hk (of c hc) =
          placeHom N (r + 3) k hk (of c hc) *
            placeHom N 0 (r + 4) hN (qMcZ (r + 4) (by omega))
        suffices ∀ {m j : ℕ} (hj : r + 3 ≤ j) (hjm : j + m ≤ N) (c : Circ) (hc : HasType c m),
            placeHom N 0 (r + 4) hN (qMcZ (r + 4) (by omega)) * placeHom N j m hjm (of c hc) =
            placeHom N j m hjm (of c hc) * placeHom N 0 (r + 4) hN (qMcZ (r + 4) (by omega)) by
          exact this (le_refl _) hk c hc
        intro m j hj hjm c hc
        induction hc generalizing j with
        | empty =>
          have : of .empty .empty = (1 : QCCirc 0) := rfl
          rw [this, map_one, mul_one, one_mul]
        | id1 => rw [of_id1_eq_one, map_one, mul_one, one_mul]
        | Z =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hpl : placeHom N (r + 3) 1 hjm (of .Z .Z) =
                placeHom N 0 (r + 4) hN (qZ (r + 4) (r + 3) (by omega)) := by
              unfold qZ; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) (of .Z .Z)).symm
            rw [hpl, ← map_mul, ← map_mul, hZ_comm]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 1)
              (by omega) hjm (qMcZ (r + 4) (by omega)) (of .Z .Z)
        | H =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hpl : placeHom N (r + 3) 1 hjm (of .H .H) =
                placeHom N 0 (r + 4) hN (qH (r + 4) (r + 3) (by omega)) := by
              unfold qH; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) (of .H .H)).symm
            rw [hpl, ← map_mul, ← map_mul, hH_comm]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 1)
              (by omega) hjm (qMcZ (r + 4) (by omega)) (of .H .H)
        | swap =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hN1 : 0 + (r + 5) ≤ N := by omega
            have hZ : placeHom N 0 (r + 4) hN (qMcZ (r + 4) (by omega)) =
                placeHom N 0 (r + 5) hN1 (embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega))) := by
              unfold embTop; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hN)) (qMcZ (r + 4) (by omega))).symm
            have hsw : placeHom N (r + 3) 2 hjm (of .swap .swap) =
                placeHom N 0 (r + 5) hN1 (qSwap (r + 5) (r + 3) (by omega)) := by
              unfold qSwap; rw [sAdj_eq_place, placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) q2_swap).symm
            rw [hZ, hsw, ← map_mul, ← map_mul]; congr 1
            calc embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) * qSwap (r + 5) (r + 3) (by omega)
                = (qSwap (r + 5) (r + 3) (by omega) *
                    embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) *
                    qSwap (r + 5) (r + 3) (by omega)) * qSwap (r + 5) (r + 3) (by omega) := by
                      rw [h274]
              _ = qSwap (r + 5) (r + 3) (by omega) *
                    embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) := by
                    rw [mul_assoc, qSwap_sq, mul_one]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 2)
              (by omega) hjm (qMcZ (r + 4) (by omega)) (of .swap .swap)
        | CZ =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hN1 : 0 + (r + 5) ≤ N := by omega
            have hZ : placeHom N 0 (r + 4) hN (qMcZ (r + 4) (by omega)) =
                placeHom N 0 (r + 5) hN1 (embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega))) := by
              unfold embTop; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hN)) (qMcZ (r + 4) (by omega))).symm
            have hcz : placeHom N (r + 3) 2 hjm (of .CZ .CZ) =
                placeHom N 0 (r + 5) hN1 (qCZ (r + 5) (r + 3) (by omega)) := by
              unfold qCZ; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) q2_CZ).symm
            rw [hZ, hcz, ← map_mul, ← map_mul, h272]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 2)
              (by omega) hjm (qMcZ (r + 4) (by omega)) (of .CZ .CZ)
        | CH =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hN1 : 0 + (r + 5) ≤ N := by omega
            have hZ : placeHom N 0 (r + 4) hN (qMcZ (r + 4) (by omega)) =
                placeHom N 0 (r + 5) hN1 (embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega))) := by
              unfold embTop; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hN)) (qMcZ (r + 4) (by omega))).symm
            have hch : placeHom N (r + 3) 2 hjm (of .CH .CH) =
                placeHom N 0 (r + 5) hN1 (qCH (r + 5) (r + 3) (by omega)) := by
              unfold qCH; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) q2_CH).symm
            rw [hZ, hch, ← map_mul, ← map_mul, h280]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 2)
              (by omega) hjm (qMcZ (r + 4) (by omega)) (of .CH .CH)
        | seq h2' h1' ih2 ih1 =>
          rw [of_seq h2' h1', map_mul]
          exact Commute.mul_right (ih2 hj hjm) (ih1 hj hjm)
        | par h1' h2' ih1 ih2 =>
          rw [of_par h1' h2', placeHom_par]
          exact Commute.mul_right (ih1 hj (by omega)) (ih2 (by omega) (by omega))

/-- Helper: `qMcH n` commutes with `qZ n (n - 1)` and `qH n (n - 1)` for all `n ≥ 4`. -/
private lemma qMcH_comm_last_Z_H (n : ℕ) (hn : 4 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qMcH n (by omega) * qZ n (n - 1) (by omega) = qZ n (n - 1) (by omega) * qMcH n (by omega) ∧
    qMcH n (by omega) * qH n (n - 1) (by omega) = qH n (n - 1) (by omega) * qMcH n (by omega) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
  have h2 : CompleteAt 2 := hIH 2 (by omega)
  have hPP_Z : qPP (r + 4) (r + 2) (by omega) * qZ (r + 4) (r + 3) (by omega) *
      qPP (r + 4) (r + 2) (by omega) = qH (r + 4) (r + 3) (by omega) := by
    have hZ2 : qZ (r + 4) (r + 3) (by omega) =
        placeHom (r + 4) (r + 2) 2 (by omega) (of (.par .id1 .Z) (.par .id1 .Z)) := by
      unfold qZ; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
      have h0 : r + 4 - (r + 3) - 1 = 0 := by omega
      have h0' : r + 4 - (r + 2) - 2 = 0 := by omega
      rw [h0, h0']
      have h1 : PROPEqv ((r + 2 + 1) + 1) (.par (idN (r + 2 + 1)) .Z)
          (.par (idN (r + 2)) (.par .id1 .Z)) :=
        .par_assoc (hasType_idN (r + 2)) .id1 .Z
      exact .prop (PROPEqv.par_cong (n1 := r + 4) (n2 := 0) h1 (.refl .empty))
    have hH2 : qH (r + 4) (r + 3) (by omega) =
        placeHom (r + 4) (r + 2) 2 (by omega) (of (.par .id1 .H) (.par .id1 .H)) := by
      unfold qH; rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
      have h0 : r + 4 - (r + 3) - 1 = 0 := by omega
      have h0' : r + 4 - (r + 2) - 2 = 0 := by omega
      rw [h0, h0']
      have h1 : PROPEqv ((r + 2 + 1) + 1) (.par (idN (r + 2 + 1)) .H)
          (.par (idN (r + 2)) (.par .id1 .H)) :=
        .par_assoc (hasType_idN (r + 2)) .id1 .H
      exact .prop (PROPEqv.par_cong (n1 := r + 4) (n2 := 0) h1 (.refl .empty))
    rw [hZ2, hH2]; unfold qPP; simp only [← map_mul]; congr 1
    have hcomm : q2_PP * of (.par .id1 .Z) (.par .id1 .Z) =
        of (.par .id1 .H) (.par .id1 .H) * q2_PP := by
      unfold q2_PP; rw [← of_seq, ← of_seq, of_eq_iff]
      exact qc_PP_conj_id1_Z h2
    have hPP2 : q2_PP * q2_PP = 1 := by
      unfold q2_PP; rw [← of_seq, ← of_idN 2, of_eq_iff]; exact qc_PP_invol h2
    calc q2_PP * of (.par .id1 .Z) (.par .id1 .Z) * q2_PP
        = of (.par .id1 .H) (.par .id1 .H) * (q2_PP * q2_PP) := by rw [hcomm, mul_assoc]
      _ = of (.par .id1 .H) (.par .id1 .H) := by rw [hPP2, mul_one]
  have hP2 : qPP (r + 4) (r + 2) (by omega) * qPP (r + 4) (r + 2) (by omega) = 1 :=
    qPP_sq (by omega) h2
  have hPP_H : qPP (r + 4) (r + 2) (by omega) * qH (r + 4) (r + 3) (by omega) *
      qPP (r + 4) (r + 2) (by omega) = qZ (r + 4) (r + 3) (by omega) := by
    rw [← hPP_Z]
    calc qPP (r + 4) (r + 2) (by omega) * (qPP (r + 4) (r + 2) (by omega) *
          qZ (r + 4) (r + 3) (by omega) * qPP (r + 4) (r + 2) (by omega)) *
          qPP (r + 4) (r + 2) (by omega)
        = (qPP (r + 4) (r + 2) (by omega) * qPP (r + 4) (r + 2) (by omega)) *
          qZ (r + 4) (r + 3) (by omega) *
          (qPP (r + 4) (r + 2) (by omega) * qPP (r + 4) (r + 2) (by omega)) := by
            simp only [mul_assoc]
      _ = qZ (r + 4) (r + 3) (by omega) := by rw [hP2, one_mul, mul_one]
  set P := qPP (r + 4) (r + 2) (by omega)
  set Z := qMcZ (r + 4) (by omega)
  rw [qMcH_unfold (r + 4) (by omega)]
  constructor
  · have hZ_H : Z * qH (r + 4) (r + 3) (by omega) = qH (r + 4) (r + 3) (by omega) * Z :=
      eq285 (r + 4) (by omega) hIH
    calc (P * Z * P) * qZ (r + 4) (r + 3) (by omega)
        = P * Z * (P * qZ (r + 4) (r + 3) (by omega) * P) * P := by
            calc _ = P * Z * P * qZ (r + 4) (r + 3) (by omega) * (P * P) := by rw [hP2, mul_one]
              _ = _ := by simp only [mul_assoc]
      _ = P * (Z * qH (r + 4) (r + 3) (by omega)) * P := by rw [hPP_Z]; simp only [mul_assoc]
      _ = P * (qH (r + 4) (r + 3) (by omega) * Z) * P := by rw [hZ_H]
      _ = (P * qH (r + 4) (r + 3) (by omega) * P) * (P * Z * P) := by
            calc _ = P * qH (r + 4) (r + 3) (by omega) * (P * P) * Z * P := by
                       rw [hP2, mul_one]; simp only [mul_assoc]
              _ = _ := by simp only [mul_assoc]
      _ = qZ (r + 4) (r + 3) (by omega) * (P * Z * P) := by rw [hPP_H]
  · have hZ_Z : Z * qZ (r + 4) (r + 3) (by omega) = qZ (r + 4) (r + 3) (by omega) * Z :=
      qMcZ_comm_last_Z (r + 4) (by omega)
    calc (P * Z * P) * qH (r + 4) (r + 3) (by omega)
        = P * Z * (P * qH (r + 4) (r + 3) (by omega) * P) * P := by
            calc _ = P * Z * P * qH (r + 4) (r + 3) (by omega) * (P * P) := by rw [hP2, mul_one]
              _ = _ := by simp only [mul_assoc]
      _ = P * (Z * qZ (r + 4) (r + 3) (by omega)) * P := by rw [hPP_H]; simp only [mul_assoc]
      _ = P * (qZ (r + 4) (r + 3) (by omega) * Z) * P := by rw [hZ_Z]
      _ = (P * qZ (r + 4) (r + 3) (by omega) * P) * (P * Z * P) := by
            calc _ = P * qZ (r + 4) (r + 3) (by omega) * (P * P) * Z * P := by
                       rw [hP2, mul_one]; simp only [mul_assoc]
              _ = _ := by simp only [mul_assoc]
      _ = qH (r + 4) (r + 3) (by omega) * (P * Z * P) := by rw [hPP_Z]

/-- **Equation `(314)_n` (1-qubit case, sharp `hIH : ∀ m < n, CompleteAt m`)**:
any 1-qubit circuit `C` on wire `n - 1` commutes with `qMcH n`! -/
theorem eq314_one (n : ℕ) (hn : 2 ≤ n) (hIH : ∀ m < n, CompleteAt m) (C : QCCirc 1) :
    qMcH n (by omega) * placeHom n (n - 1) 1 (by omega) C =
    placeHom n (n - 1) 1 (by omega) C * qMcH n (by omega) := by
  by_cases h2 : n = 2
  · subst h2
    have h0 : qMcH 2 (by omega) = placeHom 2 0 1 (by omega) (of .H .H) := by
      simpa only [placeHom_zero_full] using placeHom_qMcH_2 (N := 2) (by omega)
    rw [h0]
    exact placeHom_disjoint_comm (n := 2) (k1 := 0) (m1 := 1) (k2 := 1) (m2 := 1)
      (by omega) (by omega) (of .H .H) C
  · by_cases h3 : n = 3
    · subst h3
      have h0 : qMcH 3 (by omega) = placeHom 3 0 2 (by omega) q2_CH := by
        simpa only [placeHom_zero_full] using placeHom_qMcH_3 (N := 3) (by omega)
      rw [h0]
      exact placeHom_disjoint_comm (n := 3) (k1 := 0) (m1 := 2) (k2 := 2) (m2 := 1)
        (by omega) (by omega) q2_CH C
    · have ⟨hZ, hH⟩ := qMcH_comm_last_Z_H n (by omega) hIH
      induction C using Quotient.inductionOn with
      | h c =>
        rcases c with ⟨c, hc⟩
        change qMcH n (by omega) * placeHom n (n - 1) 1 (by omega) (of c hc) =
          placeHom n (n - 1) 1 (by omega) (of c hc) * qMcH n (by omega)
        suffices ∀ {k j : ℕ} (hj : n - 1 ≤ j) (hjk : j + k ≤ n) (c : Circ) (hc : HasType c k),
            qMcH n (by omega) * placeHom n j k hjk (of c hc) =
            placeHom n j k hjk (of c hc) * qMcH n (by omega) by
          exact this (le_refl _) (by omega) c hc
        intro k j hj hjk c hc
        induction hc generalizing j with
        | empty =>
          have : of .empty .empty = (1 : QCCirc 0) := rfl
          rw [this, map_one, mul_one, one_mul]
        | id1 => rw [of_id1_eq_one, map_one, mul_one, one_mul]
        | Z =>
          have hjeq : j = n - 1 := by omega
          subst hjeq; exact hZ
        | H =>
          have hjeq : j = n - 1 := by omega
          subst hjeq; exact hH
        | swap => omega
        | CZ => omega
        | CH => omega
        | seq h2' h1' ih2 ih1 =>
          rw [of_seq h2' h1', map_mul]
          exact Commute.mul_right (ih2 hj hjk) (ih1 hj hjk)
        | par h1' h2' ih1 ih2 =>
          rw [of_par h1' h2', placeHom_par]
          exact Commute.mul_right (ih1 hj (by omega)) (ih2 (by omega) (by omega))

/-- **Equation `(314)_n` (Lemma D.11, full general version)**: for ANY `N ≥ n ≥ 2`, ANY `k` with
`n - 1 + k ≤ N`, and ANY `k`-qubit circuit `C` placed on wires `n - 1 .. n - 1 + k - 1`,
`qMcH n` on wires `0 .. n - 1` commutes with `C`! -/
theorem eq314 (N n k : ℕ) (hn : 2 ≤ n) (hN : 0 + n ≤ N) (hk : n - 1 + k ≤ N)
    (hIH : ∀ m ≤ n, CompleteAt m) (C : QCCirc k) :
    placeHom N 0 n hN (qMcH n (by omega)) * placeHom N (n - 1) k hk C =
    placeHom N (n - 1) k hk C * placeHom N 0 n hN (qMcH n (by omega)) := by
  by_cases h2 : n = 2
  · subst h2; rw [placeHom_qMcH_2 hN]
    exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := 1) (k2 := 1) (m2 := k)
      (by omega) hk (of .H .H) C
  · by_cases h3 : n = 3
    · subst h3; rw [placeHom_qMcH_3 hN]
      exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := 2) (k2 := 2) (m2 := k)
        (by omega) hk q2_CH C
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
      have hZH_last := qMcH_comm_last_Z_H (r + 4) (by omega) (fun m hm => hIH m (by omega))
      have hZ_last : qMcH (r + 4) (by omega) * qZ (r + 4) (r + 3) (by omega) =
          qZ (r + 4) (r + 3) (by omega) * qMcH (r + 4) (by omega) := hZH_last.1
      have hH_last : qMcH (r + 4) (by omega) * qH (r + 4) (r + 3) (by omega) =
          qH (r + 4) (r + 3) (by omega) * qMcH (r + 4) (by omega) := hZH_last.2
      have h277 : qSwap (r + 5) (r + 3) (by omega) *
          embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) *
          qSwap (r + 5) (r + 3) (by omega) =
          embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) :=
        eq277 (r + 5) (by omega) (fun m hm => hIH m (by omega))
      have hP_top : embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) =
          qPP (r + 5) (r + 2) (by omega) * embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega)) *
          qPP (r + 5) (r + 2) (by omega) := by
        have htop_P : embTop (r + 5) (by omega) (qPP (r + 4) (r + 4 - 2) (by omega)) =
            qPP (r + 5) (r + 2) (by omega) :=
          embTop_qPP (n := r + 5) (i := r + 2) (by omega) (by omega)
        rw [qMcH_unfold (r + 4) (by omega), map_mul, map_mul, htop_P]
      have hP2_5 : qPP (r + 5) (r + 2) (by omega) * qPP (r + 5) (r + 2) (by omega) = 1 :=
        qPP_sq (by omega) (hIH 2 (by omega))
      have hPP_CZ_eq : qPP (r + 5) (r + 2) (by omega) * qCZ (r + 5) (r + 3) (by omega) *
          qPP (r + 5) (r + 2) (by omega) =
          qSwap (r + 5) (r + 3) (by omega) * qCH (r + 5) (r + 3) (by omega) *
          qSwap (r + 5) (r + 3) (by omega) := by
        have hP3 : embBot3 (r + 5) (by omega) (AppendixD3.emb01 q2_PP) = qPP (r + 5) (r + 2) (by omega) :=
          embBot3_PP01 (n := r + 5) (by omega)
        have hCZ3 : embBot3 (r + 5) (by omega) AppendixD3.CZ12 = qCZ (r + 5) (r + 3) (by omega) :=
          embBot3_CZ12 (n := r + 5) (by omega)
        have hs3 : embBot3 (r + 5) (by omega) AppendixD3.s12 = qSwap (r + 5) (r + 3) (by omega) :=
          embBot3_s12 (n := r + 5) (by omega)
        have hCH3 : embBot3 (r + 5) (by omega) AppendixD3.CH12 = qCH (r + 5) (r + 3) (by omega) :=
          embBot3_CH12 (n := r + 5) (by omega)
        rw [← hP3, ← hCZ3, ← hs3, ← hCH3]; simp only [← map_mul]; congr 1
        exact AppendixD4.eq3_of_rep (hIH 3 (by omega))
          (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_emb01 rep_q2_PP)
            (AppendixD4.rep_q3_emb12 rep_q2_CZ)) (AppendixD4.rep_q3_emb01 rep_q2_PP))
          (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_emb12 rep_q2_swap)
            (AppendixD4.rep_q3_emb12 rep_q2_CH)) (AppendixD4.rep_q3_emb12 rep_q2_swap)) (by decide)
      have hPP_CHr_eq : qPP (r + 5) (r + 2) (by omega) *
          (qSwap (r + 5) (r + 3) (by omega) * qCH (r + 5) (r + 3) (by omega) *
            qSwap (r + 5) (r + 3) (by omega)) * qPP (r + 5) (r + 2) (by omega) =
          qCZ (r + 5) (r + 3) (by omega) := by
        rw [← hPP_CZ_eq]
        calc qPP (r + 5) (r + 2) (by omega) * (qPP (r + 5) (r + 2) (by omega) *
              qCZ (r + 5) (r + 3) (by omega) * qPP (r + 5) (r + 2) (by omega)) *
              qPP (r + 5) (r + 2) (by omega)
            = (qPP (r + 5) (r + 2) (by omega) * qPP (r + 5) (r + 2) (by omega)) *
              qCZ (r + 5) (r + 3) (by omega) *
              (qPP (r + 5) (r + 2) (by omega) * qPP (r + 5) (r + 2) (by omega)) := by
                simp only [mul_assoc]
          _ = qCZ (r + 5) (r + 3) (by omega) := by rw [hP2_5, one_mul, mul_one]
      have h3_PP_CZ : embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) *
            qCZ (r + 5) (r + 3) (by omega) =
          qCZ (r + 5) (r + 3) (by omega) *
            embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) := by
        set P := qPP (r + 5) (r + 2) (by omega)
        set mZ := embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega))
        set CHr := qSwap (r + 5) (r + 3) (by omega) * qCH (r + 5) (r + 3) (by omega) *
            qSwap (r + 5) (r + 3) (by omega)
        have hmZ_CHr : mZ * CHr = CHr * mZ :=
          (eq280_rev (r + 5) (by omega) (fun m hm => hIH m (by omega))).symm
        rw [hP_top]
        calc (P * mZ * P) * qCZ (r + 5) (r + 3) (by omega)
            = P * mZ * (P * qCZ (r + 5) (r + 3) (by omega) * P) * P := by
                calc _ = P * mZ * P * qCZ (r + 5) (r + 3) (by omega) * (P * P) := by rw [hP2_5, mul_one]
                  _ = _ := by simp only [mul_assoc]
          _ = P * (mZ * CHr) * P := by rw [hPP_CZ_eq]; simp only [mul_assoc]
          _ = P * (CHr * mZ) * P := by rw [hmZ_CHr]
          _ = (P * CHr * P) * (P * mZ * P) := by
                calc _ = P * CHr * (P * P) * mZ * P := by rw [hP2_5, mul_one]; simp only [mul_assoc]
                  _ = _ := by simp only [mul_assoc]
          _ = qCZ (r + 5) (r + 3) (by omega) * (P * mZ * P) := by rw [hPP_CHr_eq]
      have h3_PP_CH : embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) *
            qCH (r + 5) (r + 3) (by omega) =
          qCH (r + 5) (r + 3) (by omega) *
            embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) := by
        set P := qPP (r + 5) (r + 2) (by omega)
        set mZ := embTop (r + 5) (by omega) (qMcZ (r + 4) (by omega))
        set mH := embTop (r + 5) (by omega) (qMcH (r + 4) (by omega))
        set s := qSwap (r + 5) (r + 3) (by omega)
        set CHr := s * qCH (r + 5) (r + 3) (by omega) * s
        have hmH_CHr : mH * CHr = CHr * mH := by
          have hmZ_CZ : mZ * qCZ (r + 5) (r + 3) (by omega) =
              qCZ (r + 5) (r + 3) (by omega) * mZ :=
            eq272 (r + 5) (by omega) (fun m hm => hIH m (by omega))
          rw [hP_top]
          calc (P * mZ * P) * CHr
              = P * mZ * (P * CHr * P) * P := by
                  calc _ = P * mZ * P * CHr * (P * P) := by rw [hP2_5, mul_one]
                    _ = _ := by simp only [mul_assoc]
            _ = P * (mZ * qCZ (r + 5) (r + 3) (by omega)) * P := by rw [hPP_CHr_eq]; simp only [mul_assoc]
            _ = P * (qCZ (r + 5) (r + 3) (by omega) * mZ) * P := by rw [hmZ_CZ]
            _ = (P * qCZ (r + 5) (r + 3) (by omega) * P) * (P * mZ * P) := by
                  calc _ = P * qCZ (r + 5) (r + 3) (by omega) * (P * P) * mZ * P := by
                             rw [hP2_5, mul_one]; simp only [mul_assoc]
                    _ = _ := by simp only [mul_assoc]
            _ = CHr * (P * mZ * P) := by rw [hPP_CZ_eq]
        have hmH_s : mH * s = s * mH := by
          calc mH * s = (s * mH * s) * s := by rw [h277]
            _ = s * mH := by rw [mul_assoc, qSwap_sq, mul_one]
        have hCH_eq : qCH (r + 5) (r + 3) (by omega) = s * CHr * s := by
          dsimp only [CHr]
          calc qCH (r + 5) (r + 3) (by omega)
              = (s * s) * qCH (r + 5) (r + 3) (by omega) * (s * s) := by rw [qSwap_sq, one_mul, mul_one]
            _ = s * (s * qCH (r + 5) (r + 3) (by omega) * s) * s := by simp only [mul_assoc]
        rw [hCH_eq]
        exact Commute.mul_right (Commute.mul_right hmH_s hmH_CHr) hmH_s
      induction C using Quotient.inductionOn with
      | h c =>
        rcases c with ⟨c, hc⟩
        change placeHom N 0 (r + 4) hN (qMcH (r + 4) (by omega)) *
            placeHom N (r + 3) k hk (of c hc) =
          placeHom N (r + 3) k hk (of c hc) *
            placeHom N 0 (r + 4) hN (qMcH (r + 4) (by omega))
        suffices ∀ {m j : ℕ} (hj : r + 3 ≤ j) (hjm : j + m ≤ N) (c : Circ) (hc : HasType c m),
            placeHom N 0 (r + 4) hN (qMcH (r + 4) (by omega)) * placeHom N j m hjm (of c hc) =
            placeHom N j m hjm (of c hc) * placeHom N 0 (r + 4) hN (qMcH (r + 4) (by omega)) by
          exact this (le_refl _) hk c hc
        intro m j hj hjm c hc
        induction hc generalizing j with
        | empty =>
          have : of .empty .empty = (1 : QCCirc 0) := rfl
          rw [this, map_one, mul_one, one_mul]
        | id1 => rw [of_id1_eq_one, map_one, mul_one, one_mul]
        | Z =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hpl : placeHom N (r + 3) 1 hjm (of .Z .Z) =
                placeHom N 0 (r + 4) hN (qZ (r + 4) (r + 3) (by omega)) := by
              unfold qZ; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) (of .Z .Z)).symm
            rw [hpl, ← map_mul, ← map_mul, hZ_last]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 1)
              (by omega) hjm (qMcH (r + 4) (by omega)) (of .Z .Z)
        | H =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hpl : placeHom N (r + 3) 1 hjm (of .H .H) =
                placeHom N 0 (r + 4) hN (qH (r + 4) (r + 3) (by omega)) := by
              unfold qH; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) (of .H .H)).symm
            rw [hpl, ← map_mul, ← map_mul, hH_last]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 1)
              (by omega) hjm (qMcH (r + 4) (by omega)) (of .H .H)
        | swap =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hN1 : 0 + (r + 5) ≤ N := by omega
            have hH : placeHom N 0 (r + 4) hN (qMcH (r + 4) (by omega)) =
                placeHom N 0 (r + 5) hN1 (embTop (r + 5) (by omega) (qMcH (r + 4) (by omega))) := by
              unfold embTop; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hN)) (qMcH (r + 4) (by omega))).symm
            have hsw : placeHom N (r + 3) 2 hjm (of .swap .swap) =
                placeHom N 0 (r + 5) hN1 (qSwap (r + 5) (r + 3) (by omega)) := by
              unfold qSwap; rw [sAdj_eq_place, placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) q2_swap).symm
            rw [hH, hsw, ← map_mul, ← map_mul]; congr 1
            calc embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) * qSwap (r + 5) (r + 3) (by omega)
                = (qSwap (r + 5) (r + 3) (by omega) *
                    embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) *
                    qSwap (r + 5) (r + 3) (by omega)) * qSwap (r + 5) (r + 3) (by omega) := by
                      rw [h277]
              _ = qSwap (r + 5) (r + 3) (by omega) *
                    embTop (r + 5) (by omega) (qMcH (r + 4) (by omega)) := by
                    rw [mul_assoc, qSwap_sq, mul_one]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 2)
              (by omega) hjm (qMcH (r + 4) (by omega)) (of .swap .swap)
        | CZ =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hN1 : 0 + (r + 5) ≤ N := by omega
            have hH : placeHom N 0 (r + 4) hN (qMcH (r + 4) (by omega)) =
                placeHom N 0 (r + 5) hN1 (embTop (r + 5) (by omega) (qMcH (r + 4) (by omega))) := by
              unfold embTop; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hN)) (qMcH (r + 4) (by omega))).symm
            have hcz : placeHom N (r + 3) 2 hjm (of .CZ .CZ) =
                placeHom N 0 (r + 5) hN1 (qCZ (r + 5) (r + 3) (by omega)) := by
              unfold qCZ; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) q2_CZ).symm
            rw [hH, hcz, ← map_mul, ← map_mul, h3_PP_CZ]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 2)
              (by omega) hjm (qMcH (r + 4) (by omega)) (of .CZ .CZ)
        | CH =>
          by_cases hjeq : j = r + 3
          · subst hjeq
            have hN1 : 0 + (r + 5) ≤ N := by omega
            have hH : placeHom N 0 (r + 4) hN (qMcH (r + 4) (by omega)) =
                placeHom N 0 (r + 5) hN1 (embTop (r + 5) (by omega) (qMcH (r + 4) (by omega))) := by
              unfold embTop; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hN)) (qMcH (r + 4) (by omega))).symm
            have hch : placeHom N (r + 3) 2 hjm (of .CH .CH) =
                placeHom N 0 (r + 5) hN1 (qCH (r + 5) (r + 3) (by omega)) := by
              unfold qCH; rw [placeHom_comp]
              exact (congrFun (congrArg DFunLike.coe
                (placeHom_congr_k (n := N) (by omega) (by omega) hjm)) q2_CH).symm
            rw [hH, hch, ← map_mul, ← map_mul, h3_PP_CH]
          · exact placeHom_disjoint_comm (n := N) (k1 := 0) (m1 := r + 4) (k2 := j) (m2 := 2)
              (by omega) hjm (qMcH (r + 4) (by omega)) (of .CH .CH)
        | seq h2' h1' ih2 ih1 =>
          rw [of_seq h2' h1', map_mul]
          exact Commute.mul_right (ih2 hj hjm) (ih1 hj hjm)
        | par h1' h2' ih1 ih2 =>
          rw [of_par h1' h2', placeHom_par]
          exact Commute.mul_right (ih1 hj (by omega)) (ih2 (by omega) (by omega))

end AppendixDGeneral4

end Circ

end RealCliffordCH

end
