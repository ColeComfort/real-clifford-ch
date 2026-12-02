module

public import RealCliffordCH.Circuits.AppendixDGeneral

@[expose] public section

/-!
# Appendix D.5–D.6 (Part 2): Multi-Controlled Gate Laws on `n ≥ 3` Qubits

Continuing `AppendixDGeneral.lean`, this module proves all remaining multi-controlled gate laws of
Appendices D.5–D.6 of Clément (2026) under strong induction `hIH : ∀ m < n, CompleteAt m`:
- **Section 1**: Conjugation & wire-skipping embeddings (`conjHom`, `embSkip2`, `embSkip3`,
  `embSkip4`), polymorphic `blockN` completeness helpers (`eq_of_blockN`), and 4-qubit
  `FunRepresents` automation (`eq4_of_rep`).
- **Section 2**: `eq276`, `eq277`, `eq278`, `eq279`, `eq280`, `eq285`, `eq273`.
-/

namespace RealCliffordCH

namespace Circ

namespace AppendixDGeneral2

open AppendixB AppendixD QCCirc AppendixD3 AppendixDGeneral

/-! ### 1. Conjugation, Wire-Skipping Embeddings, `blockN` Helpers, and 4-Qubit `FunRepresents` -/

/-- Monoid automorphism `x ↦ u * x * u⁻¹` on `QCCirc n`. -/
def conjHom {n : ℕ} (u : QCCirc n) : QCCirc n →* QCCirc n where
  toFun x := u * x * u⁻¹
  map_one' := by simp
  map_mul' x y := by group

lemma conjHom_apply {n : ℕ} (u x : QCCirc n) : conjHom u x = u * x * u⁻¹ := rfl

lemma conjHom_invol {n : ℕ} {u : QCCirc n} (hu : u * u = 1) (x : QCCirc n) :
    conjHom u x = u * x * u := by
  have hinv : u⁻¹ = u := eq_inv_of_mul_eq_one_right hu |>.symm
  simp [conjHom, hinv]

lemma conjHom_comp {n : ℕ} (u v : QCCirc n) :
    (conjHom u).comp (conjHom v) = conjHom (u * v) := by
  ext x; simp [conjHom]; group

/-- Swap product moving wire `n - 2` to `n - 1` (skipping wire `n - 2`). -/
def uSkip2 (n : ℕ) (hn : 2 ≤ n) : QCCirc n := qSwap n (n - 2) (by omega)

/-- Swap product moving wire `n - 3` to `n - 1` while preserving order of `{0..n-4, n-2, n-1}`. -/
def uSkip3 (n : ℕ) (hn : 3 ≤ n) : QCCirc n :=
  qSwap n (n - 3) (by omega) * qSwap n (n - 2) (by omega)

/-- Swap product moving wire `n - 4` to `n - 1` while preserving order of `{0..n-5, n-3, n-2, n-1}`. -/
def uSkip4 (n : ℕ) (hn : 4 ≤ n) : QCCirc n :=
  qSwap n (n - 4) (by omega) * qSwap n (n - 3) (by omega) * qSwap n (n - 2) (by omega)

/-- Embed `QCCirc (n - 1)` on `{0..n-3, n-1}` (skipping wire `n - 2`). -/
def embSkip2 (n : ℕ) (hn : 2 ≤ n) : QCCirc (n - 1) →* QCCirc n :=
  (conjHom (uSkip2 n hn)).comp (embTop n (by omega))

/-- Embed `QCCirc (n - 1)` on `{0..n-4, n-2, n-1}` (skipping wire `n - 3`). -/
def embSkip3 (n : ℕ) (hn : 3 ≤ n) : QCCirc (n - 1) →* QCCirc n :=
  (conjHom (uSkip3 n hn)).comp (embTop n (by omega))

/-- Embed `QCCirc (n - 1)` on `{0..n-5, n-3, n-2, n-1}` (skipping wire `n - 4`). -/
def embSkip4 (n : ℕ) (hn : 4 ≤ n) : QCCirc (n - 1) →* QCCirc n :=
  (conjHom (uSkip4 n hn)).comp (embTop n (by omega))

@[simp] lemma qSwap_inv {n i : ℕ} (hi : i + 2 ≤ n) : (qSwap n i hi)⁻¹ = qSwap n i hi :=
  sAdj_inv n i hi

lemma uSkip2_inv (n : ℕ) (hn : 2 ≤ n) : (uSkip2 n hn)⁻¹ = uSkip2 n hn :=
  qSwap_inv (by omega)

lemma uSkip3_inv (n : ℕ) (hn : 3 ≤ n) :
    (uSkip3 n hn)⁻¹ = qSwap n (n - 2) (by omega) * qSwap n (n - 3) (by omega) := by
  unfold uSkip3; rw [mul_inv_rev, qSwap_inv, qSwap_inv]

lemma uSkip4_inv (n : ℕ) (hn : 4 ≤ n) :
    (uSkip4 n hn)⁻¹ =
      qSwap n (n - 2) (by omega) * qSwap n (n - 3) (by omega) * qSwap n (n - 4) (by omega) := by
  unfold uSkip4; rw [mul_inv_rev, mul_inv_rev, qSwap_inv, qSwap_inv, qSwap_inv, mul_assoc]

lemma embSkip2_apply {n : ℕ} (hn : 2 ≤ n) (x : QCCirc (n - 1)) :
    embSkip2 n hn x = qSwap n (n - 2) (by omega) * embTop n (by omega) x * qSwap n (n - 2) (by omega) := by
  simp [embSkip2, conjHom, uSkip2]

lemma embSkip3_apply {n : ℕ} (hn : 3 ≤ n) (x : QCCirc (n - 1)) :
    embSkip3 n hn x = qSwap n (n - 3) (by omega) * qSwap n (n - 2) (by omega) *
      embTop n (by omega) x * (qSwap n (n - 2) (by omega) * qSwap n (n - 3) (by omega)) := by
  simp [embSkip3, conjHom, uSkip3, mul_inv_rev]

lemma embTop_qPP {n i : ℕ} (hn : 1 ≤ n) (hi : i + 2 ≤ n - 1) :
    embTop n hn (qPP (n - 1) i hi) = qPP n i (by omega) := by
  unfold embTop qPP; rw [placeHom_comp]; simp

lemma embBot3_PP01 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.PP01 = qPP n (n - 3) (by omega) := by
  unfold embBot3 AppendixD3.PP01 AppendixD3.emb01 qPP
  rw [placeHom_comp]; simp

lemma embBot3_PP12 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.PP12 = qPP n (n - 2) (by omega) := by
  unfold AppendixD3.PP12; exact embBot3_emb12 hn q2_PP

lemma embBot3_CH01 {n : ℕ} (hn : 3 ≤ n) :
    embBot3 n hn AppendixD3.CH01 = qCH n (n - 3) (by omega) := by
  unfold embBot3 AppendixD3.CH01 AppendixD3.emb01 qCH
  rw [placeHom_comp]; simp

lemma embBot3_emb01 {n : ℕ} (hn : 3 ≤ n) (x : QCCirc 2) :
    embBot3 n hn (AppendixD3.emb01 x) = placeHom n (n - 3) 2 (by omega) x := by
  unfold embBot3 AppendixD3.emb01; rw [placeHom_comp]; simp

lemma embTop_embBot3 {n : ℕ} (hn : 4 ≤ n) (x : QCCirc 3) :
    embTop n (by omega) (embBot3 (n - 1) (by omega) x) = placeHom n (n - 4) 3 (by omega) x := by
  unfold embTop embBot3; rw [placeHom_comp]
  exact congrFun (congrArg DFunLike.coe
    (placeHom_congr_k (n := n) (by omega : 0 + (n - 1 - 3) = n - 4) (by omega) (by omega))) x

lemma embTop_embTop {n : ℕ} (hn : 2 ≤ n) (x : QCCirc (n - 2)) :
    embTop n (by omega) (embTop (n - 1) (by omega) x) =
      placeHom n 0 (n - 2) (by omega) (QCCirc.cast (by omega) x) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  unfold embTop; rw [QCCirc.cast_rfl, placeHom_comp]; rfl

lemma embTop_embSkip3_eq_embSkip4_embTop {n : ℕ} (hn : 5 ≤ n) (x : QCCirc (n - 2)) :
    embTop n (by omega) (embSkip3 (n - 1) (by omega) (QCCirc.cast (by omega) x)) =
      embSkip4 n (by omega) (embTop (n - 1) (by omega) (QCCirc.cast (by omega) x)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp only [QCCirc.cast_rfl]
  unfold embSkip3 embSkip4 conjHom uSkip3 uSkip4
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv]
  have h1 : embTop (k + 5) (by omega) (qSwap (k + 5 - 1) (k + 5 - 1 - 3) (by omega)) =
      qSwap (k + 5) (k + 5 - 4) (by omega) := by
    simpa only [show k + 5 - 1 - 3 = k + 1 by omega, show k + 5 - 4 = k + 1 by omega] using
      embTop_qSwap (n := k + 5) (i := k + 1) (by omega) (by omega)
  have h2 : embTop (k + 5) (by omega) (qSwap (k + 5 - 1) (k + 5 - 1 - 2) (by omega)) =
      qSwap (k + 5) (k + 5 - 3) (by omega) := by
    simpa only [show k + 5 - 1 - 2 = k + 2 by omega, show k + 5 - 3 = k + 2 by omega] using
      embTop_qSwap (n := k + 5) (i := k + 2) (by omega) (by omega)
  have hcomm : qSwap (k + 5) (k + 5 - 2) (by omega) *
        embTop (k + 5) (by omega) (embTop (k + 5 - 1) (by omega) x) =
      embTop (k + 5) (by omega) (embTop (k + 5 - 1) (by omega) x) *
        qSwap (k + 5) (k + 5 - 2) (by omega) := by
    rw [embTop_embTop (n := k + 5) (by omega) x, QCCirc.cast_rfl, qSwap, sAdj_eq_place]
    exact (placeHom_disjoint_comm (n := k + 5) (k1 := 0) (m1 := k + 3) (k2 := k + 3) (m2 := 2)
      (by omega) (by omega) x q2_swap).symm
  rw [h1, h2]
  have hinv3 : (qSwap (k + 5) (k + 5 - 4) (by omega) * qSwap (k + 5) (k + 5 - 3) (by omega))⁻¹ =
      qSwap (k + 5) (k + 5 - 3) (by omega) * qSwap (k + 5) (k + 5 - 4) (by omega) := by
    rw [mul_inv_rev, qSwap_inv, qSwap_inv]
  have hinv4 : (qSwap (k + 5) (k + 5 - 4) (by omega) * qSwap (k + 5) (k + 5 - 3) (by omega) *
        qSwap (k + 5) (k + 5 - 2) (by omega))⁻¹ =
      qSwap (k + 5) (k + 5 - 2) (by omega) * qSwap (k + 5) (k + 5 - 3) (by omega) *
        qSwap (k + 5) (k + 5 - 4) (by omega) := by
    rw [mul_inv_rev, mul_inv_rev, qSwap_inv, qSwap_inv, qSwap_inv, mul_assoc]
  rw [hinv3, hinv4]
  set s1 := qSwap (k + 5) (k + 5 - 4) (by omega)
  set s2 := qSwap (k + 5) (k + 5 - 3) (by omega)
  set s3 := qSwap (k + 5) (k + 5 - 2) (by omega)
  set y := embTop (k + 5) (by omega) (embTop (k + 5 - 1) (by omega) x)
  have hs3 : s3 * s3 = 1 := qSwap_sq (by omega)
  calc s1 * s2 * y * (s2 * s1)
      = s1 * s2 * y * (s3 * s3) * (s2 * s1) := by rw [hs3, mul_one]
    _ = s1 * s2 * (y * s3) * s3 * s2 * s1 := by group
    _ = s1 * s2 * (s3 * y) * s3 * s2 * s1 := by rw [← hcomm]
    _ = s1 * s2 * s3 * y * (s3 * s2 * s1) := by group

lemma embSkip3_embBot2 {n : ℕ} (hn : 3 ≤ n) (x : QCCirc 2) :
    embSkip3 n hn (embBot2 (n - 1) (by omega) x) = embBot2 n (by omega) x := by
  unfold embSkip3 conjHom uSkip3
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [mul_inv_rev, qSwap_inv, qSwap_inv]
  have h1 : embTop n (by omega) (embBot2 (n - 1) (by omega) x) =
      embBot3 n hn (AppendixD3.emb01 x) := by
    unfold embTop embBot2 embBot3 AppendixD3.emb01
    rw [placeHom_comp, placeHom_comp]
    exact congrFun (congrArg DFunLike.coe
      (placeHom_congr_k (n := n) (by omega) (by omega) (by omega))) x
  rw [h1, ← embBot3_s01 hn, ← embBot3_s12 hn, ← embBot3_emb12 hn x]
  simp only [← map_mul]; congr 1
  have h12 : AppendixD3.s12 * AppendixD3.emb01 x * AppendixD3.s12 = AppendixD3.emb02 x := rfl
  calc AppendixD3.s01 * AppendixD3.s12 * AppendixD3.emb01 x * (AppendixD3.s12 * AppendixD3.s01)
      = AppendixD3.s01 * (AppendixD3.s12 * AppendixD3.emb01 x * AppendixD3.s12) * AppendixD3.s01 := by group
    _ = AppendixD3.s01 * AppendixD3.emb02 x * AppendixD3.s01 := by rw [h12]
    _ = AppendixD3.emb12 x := AppendixD3.s01_conj_emb02 x

lemma embSkip4_embBot2 {n : ℕ} (hn : 4 ≤ n) (x : QCCirc 2) :
    embSkip4 n hn (embBot2 (n - 1) (by omega) x) = embBot2 n (by omega) x := by
  unfold embSkip4 conjHom uSkip4
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [mul_inv_rev, mul_inv_rev, qSwap_inv, qSwap_inv, qSwap_inv]
  have hmid : qSwap n (n - 3) (by omega) * qSwap n (n - 2) (by omega) *
      embTop n (by omega) (embBot2 (n - 1) (by omega) x) *
      (qSwap n (n - 2) (by omega) * qSwap n (n - 3) (by omega)) = embBot2 n (by omega) x := by
    have := embSkip3_embBot2 (n := n) (by omega) x
    unfold embSkip3 conjHom uSkip3 at this
    simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk] at this
    rw [mul_inv_rev, qSwap_inv, qSwap_inv] at this; exact this
  have hcomm : qSwap n (n - 4) (by omega) * embBot2 n (by omega) x =
      embBot2 n (by omega) x * qSwap n (n - 4) (by omega) := by
    unfold embBot2 qSwap; rw [sAdj_eq_place]
    exact placeHom_disjoint_comm (n := n) (k1 := n - 4) (m1 := 2) (k2 := n - 2) (m2 := 2)
      (by omega) (by omega) q2_swap x
  set s1 := qSwap n (n - 4) (by omega)
  set s2 := qSwap n (n - 3) (by omega)
  set s3 := qSwap n (n - 2) (by omega)
  set y := embTop n (by omega) (embBot2 (n - 1) (by omega) x)
  calc s1 * s2 * s3 * y * (s3 * (s2 * s1))
      = s1 * (s2 * s3 * y * (s3 * s2)) * s1 := by group
    _ = s1 * embBot2 n (by omega) x * s1 := by rw [hmid]
    _ = embBot2 n (by omega) x * (s1 * s1) := by rw [hcomm, mul_assoc]
    _ = embBot2 n (by omega) x := by rw [qSwap_sq, mul_one]

lemma embSkip4_qPP {n : ℕ} (hn : 4 ≤ n) :
    embSkip4 n hn (qPP (n - 1) (n - 3) (by omega)) = qPP n (n - 2) (by omega) := by
  have h : qPP (n - 1) (n - 3) (by omega) = embBot2 (n - 1) (by omega) q2_PP := by
    unfold qPP embBot2
    exact congrFun (congrArg DFunLike.coe
      (placeHom_congr_k (n := n - 1) (by omega) (by omega) (by omega))) q2_PP
  rw [h, embSkip4_embBot2 hn q2_PP]; rfl

lemma embSkip3_qCH {n : ℕ} (hn : 3 ≤ n) :
    embSkip3 n hn (qCH (n - 1) (n - 3) (by omega)) = qCH n (n - 2) (by omega) := by
  have h : qCH (n - 1) (n - 3) (by omega) = embBot2 (n - 1) (by omega) q2_CH := by
    unfold qCH embBot2
    exact congrFun (congrArg DFunLike.coe
      (placeHom_congr_k (n := n - 1) (by omega) (by omega) (by omega))) q2_CH
  rw [h, embSkip3_embBot2 hn q2_CH]; rfl

lemma embSkip3_qCZ {n : ℕ} (hn : 3 ≤ n) :
    embSkip3 n hn (qCZ (n - 1) (n - 3) (by omega)) = qCZ n (n - 2) (by omega) := by
  have h : qCZ (n - 1) (n - 3) (by omega) = embBot2 (n - 1) (by omega) q2_CZ := by
    unfold qCZ embBot2
    exact congrFun (congrArg DFunLike.coe
      (placeHom_congr_k (n := n - 1) (by omega) (by omega) (by omega))) q2_CZ
  rw [h, embSkip3_embBot2 hn q2_CZ]; rfl

lemma embSkip3_qSwap {n : ℕ} (hn : 3 ≤ n) :
    embSkip3 n hn (qSwap (n - 1) (n - 3) (by omega)) = qSwap n (n - 2) (by omega) := by
  have h : qSwap (n - 1) (n - 3) (by omega) = embBot2 (n - 1) (by omega) q2_swap := by
    unfold qSwap embBot2; rw [sAdj_eq_place]
    exact congrFun (congrArg DFunLike.coe
      (placeHom_congr_k (n := n - 1) (by omega) (by omega) (by omega))) q2_swap
  rw [h, embSkip3_embBot2 hn q2_swap]; unfold embBot2 qSwap; rw [sAdj_eq_place]; rfl

lemma embBot4_emb012 {n : ℕ} (hn : 4 ≤ n) (x : QCCirc 3) :
    embBot4 n hn (AppendixD4.emb012 x) = placeHom n (n - 4) 3 (by omega) x := by
  unfold embBot4 AppendixD4.emb012; rw [placeHom_comp]; simp

lemma embBot4_emb123 {n : ℕ} (hn : 4 ≤ n) (x : QCCirc 3) :
    embBot4 n hn (AppendixD4.emb123 x) = embBot3 n (by omega) x := by
  unfold embBot4 AppendixD4.emb123 embBot3; rw [placeHom_comp]
  exact congrFun (congrArg DFunLike.coe
    (placeHom_congr_k (n := n) (by omega) (by omega) (by omega))) x

lemma embBot4_e23 {n : ℕ} (hn : 4 ≤ n) (x : QCCirc 2) :
    embBot4 n hn (AppendixD4.e23 x) = embBot2 n (by omega) x := by
  rw [AppendixD4.e23_eq_place]; unfold embBot4 embBot2; rw [placeHom_comp]
  exact congrFun (congrArg DFunLike.coe
    (placeHom_congr_k (n := n) (by omega) (by omega) (by omega))) x

lemma embBot4_PP23 {n : ℕ} (hn : 4 ≤ n) :
    embBot4 n hn AppendixD4.PP23 = qPP n (n - 2) (by omega) :=
  embBot4_e23 hn q2_PP

/-- Polymorphic `blockN` completeness lemma: if two `(m + r)`-qubit circuits (`m + r < n`) have
matching `blockN` matrices on every block `q : Fin (2 ^ m)`, they are equal in `QCCirc (m + r)`. -/
lemma eq_of_blockN {n m r : ℕ} (hIH : ∀ k < n, CompleteAt k) (hmn : m + r < n)
    {a b : QCCirc (m + r)} {fa fb : Fin (2 ^ m) → QMat r}
    (ha : a.evalMat = blockN m r fa) (hb : b.evalMat = blockN m r fb)
    (hf : ∀ q : Fin (2 ^ m), fa q = fb q) : a = b := by
  apply eq_of_lt hIH hmn; rw [ha, hb]; congr 1; funext q; exact hf q

lemma ofArity_self {m : ℕ} (M : QMat m) : QMat.ofArity m m M = M := by
  apply Matrix.ext; intro i j; rw [QMat.ofArity_apply rfl]

/-- `QMat.ofArity` preserves matrix multiplication. -/
lemma ofArity_mul {m n : ℕ} (h : m = n) (A B : QMat m) :
    QMat.ofArity m n (A * B) = QMat.ofArity m n A * QMat.ofArity m n B := by
  subst h; simp only [ofArity_self]

/-- `QMat.ofArity` preserves `1`. -/
lemma ofArity_one {m n : ℕ} (h : m = n) : QMat.ofArity m n (1 : QMat m) = 1 := by
  subst h; exact ofArity_self 1

/-- Kronecker product of identities is the identity (`1 ⊗ 1 = 1`), proved without `fin_cases`. -/
lemma kron_one_one (a b : ℕ) : QMat.kron (1 : QMat a) (1 : QMat b) = (1 : QMat (a + b)) := by
  apply Matrix.ext; intro i j
  simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  by_cases h1 : i.val / 2 ^ b = j.val / 2 ^ b <;> by_cases h2 : i.val % 2 ^ b = j.val % 2 ^ b
  · have hij : i.val = j.val := by
      rw [← Nat.div_add_mod i.val (2 ^ b), ← Nat.div_add_mod j.val (2 ^ b), h1, h2]
    simp [hij]
  · have hij : i.val ≠ j.val := fun h => h2 (congrArg (· % 2 ^ b) h)
    simp [h1, h2, hij]
  · have hij : i.val ≠ j.val := fun h => h1 (congrArg (· / 2 ^ b) h)
    simp [h1, h2, hij]
  · have hij : i.val ≠ j.val := fun h => h1 (congrArg (· / 2 ^ b) h)
    simp [h1, h2, hij]

/-- `blockN` representation of `embBot2 (m + 2) x`. -/
lemma evalMat_embBot2_blockN (m : ℕ) (x : QCCirc 2) :
    (embBot2 (m + 2) (by omega) x).evalMat = blockN m 2 (fun _ => x.evalMat) := by
  unfold embBot2
  rw [evalMat_placeHom_bot (n := m + 2) (m := 2) (by omega) x, kron_one_eq_blockN]
  have hsub : m + 2 - 2 = m := by omega
  revert hsub; generalize m + 2 - 2 = k; rintro rfl; exact ofArity_self _

/-- `blockN` representation of `embBot3 (m + 3) x`. -/
lemma evalMat_embBot3_blockN (m : ℕ) (x : QCCirc 3) :
    (embBot3 (m + 3) (by omega) x).evalMat = blockN m 3 (fun _ => x.evalMat) := by
  unfold embBot3
  rw [evalMat_placeHom_bot (n := m + 3) (m := 3) (by omega) x, kron_one_eq_blockN]
  have hsub : m + 3 - 3 = m := by omega
  revert hsub; generalize m + 3 - 3 = k; rintro rfl; exact ofArity_self _

/-- `blockN` representation of `qMcZ (m + (r + 1))` split as `m + (r + 1)`. -/
lemma evalMat_qMcZ_blockN (m r : ℕ) :
    (qMcZ (m + (r + 1)) (by omega)).evalMat =
      blockN m (r + 1) (fun q => if q.val = 2 ^ m - 1 then matMcZAnc r else 1) := by
  rw [evalMat_qMcZ, ← matMcZAnc_eq_blockN m r]
  have h1 : m + (r + 1) - 1 = m + r := by omega
  revert h1; generalize m + (r + 1) - 1 = k; rintro rfl; rfl

/-- `blockN` representation of `qMcH (m + (r + 2))` split as `m + (r + 2)`. -/
lemma evalMat_qMcH_blockN (m r : ℕ) :
    (qMcH (m + (r + 2)) (by omega)).evalMat =
      blockN m (r + 2) (fun q => if q.val = 2 ^ m - 1 then matMcHAnc r else 1) := by
  rw [evalMat_qMcH, ← matMcHAnc_eq_blockN m r]
  have h1 : m + (r + 2) - 2 = m + r := by omega
  revert h1; generalize m + (r + 2) - 2 = k; rintro rfl; rfl

/-- `blockN` representation of `qMcZX (m + (r + 1))` split as `m + (r + 1)`. -/
lemma evalMat_qMcZX_blockN (m r : ℕ) :
    (qMcZX (m + (r + 1)) (by omega)).evalMat =
      blockN m (r + 1) (fun q => if q.val = 2 ^ m - 1 then matMcZX r else 1) := by
  rw [evalMat_qMcZX, ← matMcZX_eq_blockN m r]
  have h1 : m + (r + 1) - 1 = m + r := by omega
  revert h1; generalize m + (r + 1) - 1 = k; rintro rfl; rfl

/-- `blockN` representation of `qMcXZ (m + (r + 1))` split as `m + (r + 1)`. -/
lemma evalMat_qMcXZ_blockN (m r : ℕ) :
    (qMcXZ (m + (r + 1)) (by omega)).evalMat =
      blockN m (r + 1) (fun q => if q.val = 2 ^ m - 1 then matMcXZ r else 1) := by
  rw [evalMat_qMcXZ, ← matMcXZ_eq_blockN m r]
  have h1 : m + (r + 1) - 1 = m + r := by omega
  revert h1; generalize m + (r + 1) - 1 = k; rintro rfl; rfl

/-- `blockN` representation of `embTop (m + (r + 1)) a` when `a : QCCirc (m + r)` has `blockN m r f`. -/
lemma evalMat_embTop_blockN {m r : ℕ} {a : QCCirc (m + r)} {f : Fin (2 ^ m) → QMat r}
    (ha : a.evalMat = blockN m r f) :
    (embTop (m + (r + 1)) (by omega) (QCCirc.cast (by omega) a)).evalMat =
      blockN m (r + 1) (fun q => QMat.kron (f q) (1 : QMat 1)) := by
  unfold embTop
  rw [evalMat_placeHom_top (n := m + (r + 1)) (m := m + (r + 1) - 1) (by omega), evalMat_cast]
  have h1 : m + (r + 1) - 1 = m + r := by omega
  have h2 : m + (r + 1) - (m + (r + 1) - 1) = 1 := by omega
  have hmain : QMat.ofArity (m + (r + 1) - 1 + (m + (r + 1) - (m + (r + 1) - 1))) (m + (r + 1))
      (QMat.kron (QMat.ofArity (m + r) (m + (r + 1) - 1) a.evalMat)
        (1 : QMat (m + (r + 1) - (m + (r + 1) - 1)))) =
      QMat.ofArity (m + r + 1) (m + (r + 1)) (QMat.kron a.evalMat (1 : QMat 1)) := by
    revert h1 h2; generalize m + (r + 1) - 1 = k; generalize m + (r + 1) - k = l
    rintro rfl rfl; rw [ofArity_self]
  rw [hmain, ha, kron_blockN_one (l := 1) f]

/-- `blockN` representation of `embSkip3 (m + 3) a` when `a : QCCirc (m + 2)` has `blockN m 2 f`. -/
lemma evalMat_embSkip3_blockN {m : ℕ} {a : QCCirc (m + 2)} {f : Fin (2 ^ m) → QMat 2}
    (ha : a.evalMat = blockN m 2 f) :
    (embSkip3 (m + 3) (by omega) (QCCirc.cast (by omega) a)).evalMat =
      blockN m 3 (fun q => QMat.kron (1 : QMat 1) (f q)) := by
  have heq : embSkip3 (m + 3) (by omega) (QCCirc.cast (by omega) a) =
      embBot3 (m + 3) (by omega) AppendixD3.s01 *
      embBot3 (m + 3) (by omega) AppendixD3.s12 *
      embTop (m + 3) (by omega) (QCCirc.cast (by omega) a) *
      embBot3 (m + 3) (by omega) AppendixD3.s12 *
      embBot3 (m + 3) (by omega) AppendixD3.s01 := by
    unfold embSkip3 conjHom uSkip3
    simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [mul_inv_rev, qSwap_inv, qSwap_inv, ← embBot3_s01 (by omega), ← embBot3_s12 (by omega)]
    group
  rw [heq, evalMat_mul, evalMat_mul, evalMat_mul, evalMat_mul]
  rw [evalMat_embBot3_blockN m AppendixD3.s01, evalMat_embBot3_blockN m AppendixD3.s12]
  have htop := evalMat_embTop_blockN (m := m) (r := 2) ha
  rw [htop]
  simp only [blockN_mul]
  congr 1; funext q
  have hs01 : AppendixD3.s01.evalMat = QMat.kron QMat.matSwap (1 : QMat 1) := by
    rw [AppendixD3.s01_eq_emb01, q2_swap, AppendixD3.emb01_of .swap, evalMat_of,
        Circ.evalMat_par .swap .id1]; rfl
  have hs12 : AppendixD3.s12.evalMat = QMat.kron (1 : QMat 1) QMat.matSwap := by
    rw [AppendixD3.s12_eq_emb12, q2_swap, AppendixD3.emb12_of .swap, evalMat_of,
        Circ.evalMat_par .id1 .swap]; rfl
  rw [hs01, hs12]
  -- 3-qubit matrix identity: `(SW⊗I) * (I⊗SW) * (A⊗I) * (I⊗SW) * (SW⊗I) = I ⊗ A` for ANY `A : QMat 2`!
  apply Matrix.ext; intro i j
  let σ : Fin 8 → Fin 8 := fun x => ⟨(x.val % 4) * 2 + x.val / 4, by omega⟩
  let τ1 : Fin 8 → Fin 8 := fun a => ⟨(a.val / 2 % 2) * 4 + (a.val / 4) * 2 + a.val % 2, by omega⟩
  let τ2 : Fin 8 → Fin 8 := fun a => ⟨(a.val / 4) * 4 + (a.val % 2) * 2 + (a.val / 2) % 2, by omega⟩
  have hsw1 : ∀ a b : Fin 8, (QMat.kron QMat.matSwap (1 : QMat 1)) a b =
      if b = τ1 a then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [QMat.kron, QMat.matSwap, Matrix.one_apply, τ1]
  have hsw2 : ∀ a b : Fin 8, (QMat.kron (1 : QMat 1) QMat.matSwap) a b =
      if b = τ2 a then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [QMat.kron, QMat.matSwap, Matrix.one_apply, τ2]
  have hL : (QMat.kron QMat.matSwap (1 : QMat 1) * QMat.kron (1 : QMat 1) QMat.matSwap) =
      Matrix.of (fun x y : Fin 8 => if y = σ x then (1 : QSqrt2) else 0) := by
    apply Matrix.ext; intro x y
    change (∑ k : Fin 8, (QMat.kron QMat.matSwap (1 : QMat 1)) x k *
      (QMat.kron (1 : QMat 1) QMat.matSwap) k y) = _
    simp only [hsw1, hsw2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.of_apply]
    have hcomp : τ2 (τ1 x) = σ x := by fin_cases x <;> decide
    rw [hcomp]
  have hR : (QMat.kron (1 : QMat 1) QMat.matSwap * QMat.kron QMat.matSwap (1 : QMat 1)) =
      Matrix.of (fun x y : Fin 8 => if x = σ y then (1 : QSqrt2) else 0) := by
    apply Matrix.ext; intro x y
    change (∑ k : Fin 8, (QMat.kron (1 : QMat 1) QMat.matSwap) x k *
      (QMat.kron QMat.matSwap (1 : QMat 1)) k y) = _
    simp only [hsw1, hsw2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.of_apply]
    have hcomp : (y = τ1 (τ2 x)) ↔ (x = σ y) := by fin_cases x <;> fin_cases y <;> decide
    simp only [hcomp]
  have hassoc : QMat.kron QMat.matSwap (1 : QMat 1) * QMat.kron (1 : QMat 1) QMat.matSwap *
      QMat.kron (f q) (1 : QMat 1) * QMat.kron (1 : QMat 1) QMat.matSwap *
      QMat.kron QMat.matSwap (1 : QMat 1) =
      (QMat.kron QMat.matSwap (1 : QMat 1) * QMat.kron (1 : QMat 1) QMat.matSwap) *
      QMat.kron (f q) (1 : QMat 1) *
      (QMat.kron (1 : QMat 1) QMat.matSwap * QMat.kron QMat.matSwap (1 : QMat 1)) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hL, hR]
  simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [QMat.kron, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff, σ]
  have h1 : ((i.val % 4) * 2 + i.val / 4) % 2 = i.val / 4 := by omega
  have h2 : ((j.val % 4) * 2 + j.val / 4) % 2 = j.val / 4 := by omega
  have h3 : ((i.val % 4) * 2 + i.val / 4) / 2 = i.val % 4 := by omega
  have h4 : ((j.val % 4) * 2 + j.val / 4) / 2 = j.val % 4 := by omega
  simp only [Nat.pow_one, show (2 : ℕ) ^ 2 = 4 from rfl, h1, h2, h3, h4]
  by_cases hq : i.val / 4 = j.val / 4
  · simp [hq]
  · simp [hq]

/-- `FunRepresents` for `matMcZAnc 1` (`2`-qubit `Z ⊗ I`), `matMcZAnc 2`, `matMcHAnc 0`, `matMcHAnc 1`,
`matMcZX 0`, `matMcXZ 0`, `matMcZX 1`, `matMcXZ 1`. -/
def f2_mcZAnc1 : FunMat := kronF 2 matZF idF
def f2_mcHAnc0 : FunMat := kronF 2 matHF idF
def f3_mcZAnc2 : FunMat := fun i j =>
  if i == j then (if i == 6 || i == 7 then Dyadic2.negOne else Dyadic2.one) else Dyadic2.zero
def f3_mcHAnc1 : FunMat := fun i j =>
  if i < 4 && j < 4 then (if i == j then Dyadic2.one else Dyadic2.zero)
  else if 4 ≤ i && 4 ≤ j && i % 2 == j % 2 then matHF ((i - 4) / 2) ((j - 4) / 2)
  else Dyadic2.zero
def f1_mcZX0 : FunMat := fun i j =>
  if i == 0 && j == 1 then Dyadic2.one
  else if i == 1 && j == 0 then Dyadic2.negOne
  else Dyadic2.zero
def f1_mcXZ0 : FunMat := fun i j =>
  if i == 0 && j == 1 then Dyadic2.negOne
  else if i == 1 && j == 0 then Dyadic2.one
  else Dyadic2.zero
def f2_mcZX0_top : FunMat := kronF 2 f1_mcZX0 idF
def f2_mcXZ0_top : FunMat := kronF 2 f1_mcXZ0 idF
def f3_s02 : FunMat := fun i j =>
  if j == (i % 2) * 4 + ((i / 2) % 2) * 2 + i / 4 then Dyadic2.one else Dyadic2.zero

lemma rep_q3_s02 : FunRepresents f3_s02 AppendixD3.s02.evalMat := by
  rw [AppendixD3.s02_eq_120]
  exact FunRepresents.of_funBeq
    (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_emb12 rep_q2_swap)
      (AppendixD4.rep_q3_emb01 rep_q2_swap)) (AppendixD4.rep_q3_emb12 rep_q2_swap)) (by decide)

lemma rep_matMcZAnc1 : FunRepresents f2_mcZAnc1 (matMcZAnc 1) := by
  have h : matMcZAnc 1 = QMat.kron QMat.matZ (1 : QMat 1) := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [matMcZAnc, QMat.kron, QMat.matZ, Matrix.one_apply]
  rw [h]; exact FunRepresents.kron rep_matZ (FunRepresents.one (2 ^ 1))

lemma rep_matMcHAnc0 : FunRepresents f2_mcHAnc0 (matMcHAnc 0) := by
  have h : matMcHAnc 0 = QMat.kron QMat.matH (1 : QMat 1) := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [matMcHAnc, block4, QMat.splitEquiv, QMat.kron, QMat.matH, Matrix.one_apply]
  rw [h]; exact FunRepresents.kron rep_matH (FunRepresents.one (2 ^ 1))

lemma rep_matMcZAnc2 : FunRepresents f3_mcZAnc2 (matMcZAnc 2) := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [f3_mcZAnc2, matMcZAnc, Dyadic2.toQSqrt2, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero] <;> rfl

lemma rep_matMcHAnc1 : FunRepresents f3_mcHAnc1 (matMcHAnc 1) := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [f3_mcHAnc1, matMcHAnc, block4, QMat.splitEquiv, QMat.kron, matHF, QMat.matH,
      Matrix.one_apply, Dyadic2.toQSqrt2, Dyadic2.invSqrt2, Dyadic2.negInvSqrt2,
      Dyadic2.one, Dyadic2.zero, QSqrt2.invSqrt2] <;>
    (try rfl) <;> (ext <;> norm_num)

lemma rep_matMcZX1 : FunRepresents f2_mcZX1 (matMcZX 1) := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [f2_mcZX1, matMcZX, Dyadic2.toQSqrt2, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero] <;> rfl

lemma rep_matMcXZ1 : FunRepresents f2_mcXZ1 (matMcXZ 1) := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [f2_mcXZ1, matMcXZ, Dyadic2.toQSqrt2, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero] <;> rfl

lemma rep_matMcZX0 : FunRepresents f1_mcZX0 (matMcZX 0) := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [f1_mcZX0, matMcZX, Dyadic2.toQSqrt2, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero] <;> rfl

lemma rep_matMcXZ0 : FunRepresents f1_mcXZ0 (matMcXZ 0) := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [f1_mcXZ0, matMcXZ, Dyadic2.toQSqrt2, Dyadic2.one, Dyadic2.negOne, Dyadic2.zero] <;> rfl

lemma rep_matMcZX0_kron : FunRepresents f2_mcZX0_top (QMat.kron (matMcZX 0) (1 : QMat 1)) :=
  FunRepresents.kron rep_matMcZX0 (FunRepresents.one (2 ^ 1))

lemma rep_matMcXZ0_kron : FunRepresents f2_mcXZ0_top (QMat.kron (matMcXZ 0) (1 : QMat 1)) :=
  FunRepresents.kron rep_matMcXZ0 (FunRepresents.one (2 ^ 1))

/-- Fast 4-qubit `FunRepresents` helper (`16×16` matrices). -/
lemma rep_q4_one : FunRepresents idF (1 : QCCirc 4).evalMat := by
  rw [evalMat_one]; exact FunRepresents.one 16

lemma rep_q4_mul {a b : QCCirc 4} {FA FB : FunMat}
    (ha : FunRepresents FA a.evalMat) (hb : FunRepresents FB b.evalMat) :
    FunRepresents (mulF 16 FA FB) (a * b).evalMat := by
  rw [evalMat_mul]; exact FunRepresents.mul ha hb

lemma rep_q4_emb012 {a : QCCirc 3} {F : FunMat} (h : FunRepresents F a.evalMat) :
    FunRepresents (kronF 2 F idF) (AppendixD4.emb012 a).evalMat := by
  unfold AppendixD4.emb012
  rw [evalMat_placeHom_top (n := 4) (m := 3) (by omega) a, ofArity_self]
  exact FunRepresents.kron h (FunRepresents.one (2 ^ 1))

lemma rep_q4_emb123 {a : QCCirc 3} {F : FunMat} (h : FunRepresents F a.evalMat) :
    FunRepresents (kronF 8 idF F) (AppendixD4.emb123 a).evalMat := by
  unfold AppendixD4.emb123
  rw [evalMat_placeHom_bot (n := 4) (m := 3) (by omega) a, ofArity_self]
  exact FunRepresents.kron (FunRepresents.one (2 ^ 1)) h

lemma rep_q4_e23 {a : QCCirc 2} {F : FunMat} (h : FunRepresents F a.evalMat) :
    FunRepresents (kronF 4 idF F) (AppendixD4.e23 a).evalMat := by
  rw [AppendixD4.e23_eq_place, evalMat_placeHom_bot (n := 4) (m := 2) (by omega) a, ofArity_self]
  exact FunRepresents.kron (FunRepresents.one (2 ^ 2)) h

lemma rep_q4_e01 {a : QCCirc 2} {F : FunMat} (h : FunRepresents F a.evalMat) :
    FunRepresents (kronF 4 F idF) (AppendixD4.e01 a).evalMat := by
  rw [AppendixD4.e01_eq_place, evalMat_placeHom_top (n := 4) (m := 2) (by omega) a, ofArity_self]
  exact FunRepresents.kron h (FunRepresents.one (2 ^ 2))

lemma eq4_of_rep (h4 : CompleteAt 4) {a b : QCCirc 4} {FA FB : FunMat}
    (ha : FunRepresents FA a.evalMat) (hb : FunRepresents FB b.evalMat)
    (heq : funBeq 16 FA FB = true) : a = b :=
  eq_of_complete h4 (FunRepresents.eq_of_funBeq ha hb heq)


/-! ### 2. Appendix D.5 Core Laws (`eq276`, `eq277`, `eq278`, `eq279`, `eq280`, `eq285`, `eq273`) -/

private lemma eq276_rE2 : FunRepresents (kronF 2 idF matHF)
    (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) :=
  FunRepresents.of_funBeq ((rep_matSwap.mul rep_matMcHAnc0).mul rep_matSwap) (by decide)

private lemma eq276_rD2 : FunRepresents (kronF 2 idF matZF)
    (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) :=
  FunRepresents.of_funBeq ((rep_matSwap.mul rep_matMcZAnc1).mul rep_matSwap) (by decide)

private lemma eq276_mat1 :
    matMcZAnc 2 =
      QMat.kron (1 : QMat 1) (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) * AppendixD3.XZ012.evalMat *
      QMat.kron (1 : QMat 1) (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) * AppendixD3.ZX012.evalMat := by
  have rE : FunRepresents (kronF 4 idF (kronF 2 idF matHF))
      (QMat.kron (1 : QMat 1) (QMat.matSwap * matMcHAnc 0 * QMat.matSwap)) :=
    FunRepresents.kron (FunRepresents.one (2 ^ 1)) eq276_rE2
  let h2Mul : FunMat → FunMat := fun F i j =>
    if i % 2 == 0 then Dyadic2.mul Dyadic2.invSqrt2 (Dyadic2.add (F i j) (F (i + 1) j))
    else Dyadic2.mul Dyadic2.invSqrt2 (Dyadic2.add (F (i - 1) j) (Dyadic2.neg (F i j)))
  have rEXZ : FunRepresents (h2Mul AppendixD4.f3_XZ)
      (QMat.kron (1 : QMat 1) (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) * AppendixD3.XZ012.evalMat) :=
    FunRepresents.of_funBeq (rE.mul AppendixD4.rep_q3_XZ) (by decide)
  have rEZX : FunRepresents (h2Mul AppendixD4.f3_ZX)
      (QMat.kron (1 : QMat 1) (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) * AppendixD3.ZX012.evalMat) :=
    FunRepresents.of_funBeq (rE.mul AppendixD4.rep_q3_ZX) (by decide)
  rw [Matrix.mul_assoc _ (QMat.kron (1 : QMat 1) (QMat.matSwap * matMcHAnc 0 * QMat.matSwap))
      AppendixD3.ZX012.evalMat]
  exact FunRepresents.eq_of_funBeq rep_matMcZAnc2 (rEXZ.mul rEZX) (by decide)

private lemma eq276_mat2 :
    matMcZAnc 2 =
      QMat.kron (1 : QMat 1) (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) * AppendixD3.ZX012.evalMat *
      QMat.kron (1 : QMat 1) (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) * AppendixD3.XZ012.evalMat := by
  have rD : FunRepresents (kronF 4 idF (kronF 2 idF matZF))
      (QMat.kron (1 : QMat 1) (QMat.matSwap * matMcZAnc 1 * QMat.matSwap)) :=
    FunRepresents.kron (FunRepresents.one (2 ^ 1)) eq276_rD2
  let z2Mul : FunMat → FunMat := fun F i j =>
    if i % 2 == 1 then Dyadic2.neg (F i j) else F i j
  have rDZX : FunRepresents (z2Mul AppendixD4.f3_ZX)
      (QMat.kron (1 : QMat 1) (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) * AppendixD3.ZX012.evalMat) :=
    FunRepresents.of_funBeq (rD.mul AppendixD4.rep_q3_ZX) (by decide)
  have rDXZ : FunRepresents (z2Mul AppendixD4.f3_XZ)
      (QMat.kron (1 : QMat 1) (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) * AppendixD3.XZ012.evalMat) :=
    FunRepresents.of_funBeq (rD.mul AppendixD4.rep_q3_XZ) (by decide)
  rw [Matrix.mul_assoc _ (QMat.kron (1 : QMat 1) (QMat.matSwap * matMcZAnc 1 * QMat.matSwap))
      AppendixD3.XZ012.evalMat]
  exact FunRepresents.eq_of_funBeq rep_matMcZAnc2 (rDZX.mul rDXZ) (by decide)

private lemma eq276_step3 (h2 : CompleteAt 2) (h4 : CompleteAt 4) :
    AppendixD4.PP23 * AppendixD4.emb012 AppendixD3.ZX012 * AppendixD4.PP23 =
      AppendixD4.emb012 AppendixD3.XZ012 := by
  have hcomm : AppendixD4.PP23 * AppendixD4.emb012 AppendixD3.ZX012 =
      AppendixD4.emb012 AppendixD3.XZ012 * AppendixD4.PP23 :=
    eq4_of_rep h4
      (rep_q4_mul (rep_q4_e23 rep_q2_PP) (rep_q4_emb012 AppendixD4.rep_q3_ZX))
      (rep_q4_mul (rep_q4_emb012 AppendixD4.rep_q3_XZ) (rep_q4_e23 rep_q2_PP)) (by decide)
  rw [hcomm, mul_assoc, AppendixD4.PP23_sq h2, mul_one]

private lemma eq276_mat4 :
    AppendixD3.PP12.evalMat * QMat.kron (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) (1 : QMat 1) =
      QMat.kron (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) (1 : QMat 1) * AppendixD3.PP12.evalMat := by
  have rE : FunRepresents (kronF 2 (kronF 2 idF matHF) idF)
      (QMat.kron (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) (1 : QMat 1)) :=
    FunRepresents.kron eq276_rE2 (FunRepresents.one (2 ^ 1))
  have rD : FunRepresents (kronF 2 (kronF 2 idF matZF) idF)
      (QMat.kron (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) (1 : QMat 1)) :=
    FunRepresents.kron eq276_rD2 (FunRepresents.one (2 ^ 1))
  have rP : FunRepresents (kronF 4 idF f2_PP) AppendixD3.PP12.evalMat :=
    AppendixD4.rep_q3_emb12 rep_q2_PP
  exact FunRepresents.eq_of_funBeq (rP.mul rE) (rD.mul rP) (by decide)

/-- **Equation `(276)_n`** (`n ≥ 5`): `PP_{n-2, n-1}` commutes with `embTop (qMcZ (n - 1))`.
Proved in 4 algebraic lines via wire `n - 4` skipping (`embSkip4`) + `hIH (n - 1)` + `hIH 4`! -/
theorem eq276 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qPP n (n - 2) (by omega) * embTop n (by omega) (qMcZ (n - 1) (by omega)) *
      qPP n (n - 2) (by omega) = embTop n (by omega) (qMcZ (n - 1) (by omega)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h2 : CompleteAt 2 := hIH 2 (by omega)
  have h4 : CompleteAt 4 := hIH 4 (by omega)
  set PP := qPP (k + 5) (k + 5 - 2) (by omega)
  set m2 := embTop (k + 5) (by omega) (qMcZ (k + 5 - 1) (by omega))
  set K1 := placeHom (k + 5) (k + 5 - 4) 3 (by omega) AppendixD3.ZX012
  set K3 := placeHom (k + 5) (k + 5 - 4) 3 (by omega) AppendixD3.XZ012
  -- `E_small` on `k + 3` wires: `mcH` with controls `0..k`, `□` on `k+1`, `H` on `k+2`.
  set E_small : QCCirc (k + 3) :=
    qSwap (k + 3) (k + 1) (by omega) * qMcH (k + 3) (by omega) * qSwap (k + 3) (k + 1) (by omega)
  -- `D_small` on `k + 3` wires: `mcZ` with controls `0..k, k+2`, `□` on `k+1`.
  set D_small : QCCirc (k + 3) :=
    qSwap (k + 3) (k + 1) (by omega) * qMcZ (k + 3) (by omega) * qSwap (k + 3) (k + 1) (by omega)
  set E_top : QCCirc (k + 4) := embSkip3 (k + 4) (by omega) E_small
  set D_top : QCCirc (k + 4) := embSkip3 (k + 4) (by omega) D_small
  set E : QCCirc (k + 5) := embTop (k + 5) (by omega) E_top
  set D : QCCirc (k + 5) := embTop (k + 5) (by omega) D_top
  -- Compute `blockN` of `E_small` and `D_small` on `k + 1 + 2` wires:
  have hE_sm : E_small.evalMat =
      blockN (k + 1) 2 (fun q => if q.val = 2 ^ (k + 1) - 1 then
        QMat.matSwap * matMcHAnc 0 * QMat.matSwap else 1) := by
    dsimp only [E_small]
    rw [evalMat_mul, evalMat_mul]
    have hsw : (qSwap (k + 3) (k + 1) (by omega)).evalMat = blockN (k + 1) 2 (fun _ => QMat.matSwap) := by
      have hq : qSwap (k + 3) (k + 1) (by omega) = embBot2 (k + 1 + 2) (by omega) q2_swap := by
        unfold qSwap embBot2; rw [sAdj_eq_place]; rfl
      rw [hq, evalMat_embBot2_blockN (k + 1) q2_swap]; rfl
    have hmcH : (qMcH (k + 3) (by omega)).evalMat =
        blockN (k + 1) 2 (fun q => if q.val = 2 ^ (k + 1) - 1 then matMcHAnc 0 else 1) :=
      evalMat_qMcH_blockN (k + 1) 0
    rw [hsw, hmcH, blockN_mul, blockN_mul]
    congr 1; funext q
    by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp [hq]
    · simp only [hq, ↓reduceIte, mul_one]; exact QMat.matSwap_mul_self
  have hD_sm : D_small.evalMat =
      blockN (k + 1) 2 (fun q => if q.val = 2 ^ (k + 1) - 1 then
        QMat.matSwap * matMcZAnc 1 * QMat.matSwap else 1) := by
    dsimp only [D_small]
    rw [evalMat_mul, evalMat_mul]
    have hsw : (qSwap (k + 3) (k + 1) (by omega)).evalMat = blockN (k + 1) 2 (fun _ => QMat.matSwap) := by
      have hq : qSwap (k + 3) (k + 1) (by omega) = embBot2 (k + 1 + 2) (by omega) q2_swap := by
        unfold qSwap embBot2; rw [sAdj_eq_place]; rfl
      rw [hq, evalMat_embBot2_blockN (k + 1) q2_swap]; rfl
    have hmcZ : (qMcZ (k + 3) (by omega)).evalMat =
        blockN (k + 1) 2 (fun q => if q.val = 2 ^ (k + 1) - 1 then matMcZAnc 1 else 1) :=
      evalMat_qMcZ_blockN (k + 1) 1
    rw [hsw, hmcZ, blockN_mul, blockN_mul]
    congr 1; funext q
    by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp [hq]
    · simp only [hq, ↓reduceIte, mul_one]; exact QMat.matSwap_mul_self
  -- Step 1: `m2 = E * K3 * E * K1` (idle on `k + 4`, 1 line by `hIH (k + 4)`!).
  have hstep1 : m2 = E * K3 * E * K1 := by
    have hK1 : K1 = embTop (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.ZX012) :=
      (embTop_embBot3 (n := k + 5) (by omega) AppendixD3.ZX012).symm
    have hK3 : K3 = embTop (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.XZ012) :=
      (embTop_embBot3 (n := k + 5) (by omega) AppendixD3.XZ012).symm
    rw [hK1, hK3]
    change embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega)) =
      embTop (k + 5) (by omega) E_top * embTop (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.XZ012) *
      embTop (k + 5) (by omega) E_top * embTop (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.ZX012)
    simp only [← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
      (evalMat_qMcZ_blockN (k + 1) 2)
      (by
        rw [evalMat_mul, evalMat_mul, evalMat_mul]
        have hEt : E_top.evalMat = blockN (k + 1) 3 (fun q =>
            QMat.kron (1 : QMat 1) (if q.val = 2 ^ (k + 1) - 1 then
              QMat.matSwap * matMcHAnc 0 * QMat.matSwap else 1)) := by
          simpa [E_top] using evalMat_embSkip3_blockN (m := k + 1) hE_sm
        rw [hEt, evalMat_embBot3_blockN (k + 1) AppendixD3.XZ012,
            evalMat_embBot3_blockN (k + 1) AppendixD3.ZX012]
        simp only [blockN_mul]; rfl)
    intro q
    by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]; exact eq276_mat1
    · simp only [hq, ↓reduceIte, kron_one_one 1 2, one_mul, mul_one]
      exact (FunRepresents.eq_of_funBeq (AppendixD4.rep_q3_XZ.mul AppendixD4.rep_q3_ZX)
        (FunRepresents.one (2 ^ 3)) (by decide)).symm
  -- Step 2: `m2 = D * K1 * D * K3` (idle on `k + 4`, 1 line by `hIH (k + 4)`!).
  have hstep2 : m2 = D * K1 * D * K3 := by
    have hK1 : K1 = embTop (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.ZX012) :=
      (embTop_embBot3 (n := k + 5) (by omega) AppendixD3.ZX012).symm
    have hK3 : K3 = embTop (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.XZ012) :=
      (embTop_embBot3 (n := k + 5) (by omega) AppendixD3.XZ012).symm
    rw [hK1, hK3]
    change embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega)) =
      embTop (k + 5) (by omega) D_top * embTop (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.ZX012) *
      embTop (k + 5) (by omega) D_top * embTop (k + 5) (by omega) (embBot3 (k + 4) (by omega) AppendixD3.XZ012)
    simp only [← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
      (evalMat_qMcZ_blockN (k + 1) 2)
      (by
        rw [evalMat_mul, evalMat_mul, evalMat_mul]
        have hDt : D_top.evalMat = blockN (k + 1) 3 (fun q =>
            QMat.kron (1 : QMat 1) (if q.val = 2 ^ (k + 1) - 1 then
              QMat.matSwap * matMcZAnc 1 * QMat.matSwap else 1)) := by
          simpa [D_top] using evalMat_embSkip3_blockN (m := k + 1) hD_sm
        rw [hDt, evalMat_embBot3_blockN (k + 1) AppendixD3.ZX012,
            evalMat_embBot3_blockN (k + 1) AppendixD3.XZ012]
        simp only [blockN_mul]; rfl)
    intro q
    by_cases hq : q.val = 2 ^ (k + 1) - 1
    · simp only [hq, ↓reduceIte]; exact eq276_mat2
    · simp only [hq, ↓reduceIte, kron_one_one 1 2, one_mul, mul_one]
      exact (FunRepresents.eq_of_funBeq (AppendixD4.rep_q3_ZX.mul AppendixD4.rep_q3_XZ)
        (FunRepresents.one (2 ^ 3)) (by decide)).symm
  -- Step 3: `PP * K1 * PP = K3` and `PP * K3 * PP = K1` (1 line by `hIH 4`!).
  have hstep3_K1 : PP * K1 * PP = K3 := by
    have h1 : PP = embBot4 (k + 5) (by omega) AppendixD4.PP23 := (embBot4_PP23 (by omega)).symm
    have h2' : K1 = embBot4 (k + 5) (by omega) (AppendixD4.emb012 AppendixD3.ZX012) :=
      (embBot4_emb012 (by omega) AppendixD3.ZX012).symm
    have h3' : K3 = embBot4 (k + 5) (by omega) (AppendixD4.emb012 AppendixD3.XZ012) :=
      (embBot4_emb012 (by omega) AppendixD3.XZ012).symm
    rw [h1, h2', h3', ← map_mul, ← map_mul]; congr 1
    exact eq276_step3 h2 h4
  have hstep3_K3 : PP * K3 * PP = K1 := by
    rw [← hstep3_K1]
    calc PP * (PP * K1 * PP) * PP = (PP * PP) * K1 * (PP * PP) := by simp only [mul_assoc]
      _ = K1 := by rw [qPP_sq (by omega) h2, one_mul, mul_one]
  -- Step 4: `PP * E * PP = D` (skipping wire `n - 4` via `embSkip4`, 1 line by `hIH (k + 4)`!).
  have hstep4 : PP * E * PP = D := by
    have hE' : E = embSkip4 (k + 5) (by omega) (embTop (k + 4) (by omega) E_small) := by
      simpa [E, E_top] using embTop_embSkip3_eq_embSkip4_embTop (n := k + 5) (by omega) E_small
    have hD' : D = embSkip4 (k + 5) (by omega) (embTop (k + 4) (by omega) D_small) := by
      simpa [D, D_top] using embTop_embSkip3_eq_embSkip4_embTop (n := k + 5) (by omega) D_small
    have hP' : PP = embSkip4 (k + 5) (by omega) (qPP (k + 4) (k + 2) (by omega)) :=
      (embSkip4_qPP (n := k + 5) (by omega)).symm
    rw [hP', hE', hD', ← map_mul, ← map_mul]; congr 1
    have hqP : qPP (k + 4) (k + 2) (by omega) = embBot3 (k + 1 + 3) (by omega) AppendixD3.PP12 :=
      (embBot3_PP12 (n := k + 4) (by omega)).symm
    have hEt : (embTop (k + 4) (by omega) E_small).evalMat =
        blockN (k + 1) 3 (fun q => QMat.kron
          (if q.val = 2 ^ (k + 1) - 1 then QMat.matSwap * matMcHAnc 0 * QMat.matSwap else 1) (1 : QMat 1)) := by
      have h := evalMat_embTop_blockN (m := k + 1) (r := 2) hE_sm
      rw [QCCirc.cast_rfl] at h; exact h
    have hDt : (embTop (k + 4) (by omega) D_small).evalMat =
        blockN (k + 1) 3 (fun q => QMat.kron
          (if q.val = 2 ^ (k + 1) - 1 then QMat.matSwap * matMcZAnc 1 * QMat.matSwap else 1) (1 : QMat 1)) := by
      have h := evalMat_embTop_blockN (m := k + 1) (r := 2) hD_sm
      rw [QCCirc.cast_rfl] at h; exact h
    have hcomm : qPP (k + 4) (k + 2) (by omega) * embTop (k + 4) (by omega) E_small =
        embTop (k + 4) (by omega) D_small * qPP (k + 4) (k + 2) (by omega) := by
      apply eq_of_blockN hIH (m := k + 1) (r := 3) (by omega)
        (by rw [evalMat_mul, hqP, evalMat_embBot3_blockN (k + 1) AppendixD3.PP12, hEt, blockN_mul])
        (by rw [evalMat_mul, hDt, hqP, evalMat_embBot3_blockN (k + 1) AppendixD3.PP12, blockN_mul])
      intro q
      by_cases hq : q.val = 2 ^ (k + 1) - 1
      · simp only [hq, ↓reduceIte]; exact eq276_mat4
      · simp only [hq, ↓reduceIte, kron_one_one 2 1, mul_one, one_mul]
    rw [hcomm, mul_assoc, qPP_sq (by omega) h2, mul_one]
  -- Step 5: Combine!
  have hPP2 : PP * PP = 1 := qPP_sq (by omega) h2
  calc PP * m2 * PP
      = PP * (E * K3 * E * K1) * PP := by rw [hstep1]
    _ = (PP * E * PP) * (PP * K3 * PP) * (PP * E * PP) * (PP * K1 * PP) := by
          calc PP * (E * K3 * E * K1) * PP
              = PP * E * (PP * PP) * K3 * (PP * PP) * E * (PP * PP) * K1 * PP := by rw [hPP2]; group
            _ = (PP * E * PP) * (PP * K3 * PP) * (PP * E * PP) * (PP * K1 * PP) := by group
    _ = D * K1 * D * K3 := by rw [hstep4, hstep3_K3, hstep3_K1]
    _ = m2 := hstep2.symm

/-- **Equation `(277)_n`** (`n ≥ 5`): `qSwap n (n - 2)` commutes with `embTop (qMcH (n - 1))`.
5-line proof from `eq276`, `eq274`, and `AppendixD3.eq130`! -/
theorem eq277 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qSwap n (n - 2) (by omega) * embTop n (by omega) (qMcH (n - 1) (by omega)) *
      qSwap n (n - 2) (by omega) = embTop n (by omega) (qMcH (n - 1) (by omega)) := by
  have h2 : CompleteAt 2 := hIH 2 (by omega)
  set m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
  set s := qSwap n (n - 2) (by omega)
  set PP01 := qPP n (n - 3) (by omega)
  set PP12 := qPP n (n - 2) (by omega)
  have hmH : embTop n (by omega) (qMcH (n - 1) (by omega)) = PP01 * m2 * PP01 := by
    rw [qMcH_unfold (n - 1) (by omega), map_mul, map_mul]
    have hP : embTop n (by omega) (qPP (n - 1) (n - 1 - 2) (by omega)) = PP01 := by
      have hk : n - 1 - 2 = n - 3 := by omega
      dsimp only [PP01]
      rw [show qPP (n - 1) (n - 1 - 2) (by omega) = qPP (n - 1) (n - 3) (by omega) by
        unfold qPP; exact congrFun (congrArg DFunLike.coe
          (placeHom_congr_k (n := n - 1) hk (by omega) (by omega))) q2_PP]
      exact embTop_qPP (n := n) (i := n - 3) (by omega) (by omega)
    rw [hP]
  have hP01_P12 : s * PP01 * s = PP01 * PP12 := by
    dsimp only [s, PP01, PP12]
    rw [← embBot3_s12 (n := n) (by omega), ← embBot3_PP01 (n := n) (by omega),
        ← embBot3_PP12 (n := n) (by omega)]
    simp only [← map_mul]; congr 1
    exact (AppendixD3.eq130 h2).symm
  have hP01_P12' : s * PP01 * s = PP12 * PP01 := by
    dsimp only [s, PP01, PP12]
    rw [← embBot3_s12 (n := n) (by omega), ← embBot3_PP01 (n := n) (by omega),
        ← embBot3_PP12 (n := n) (by omega)]
    simp only [← map_mul]; congr 1
    exact (AppendixD3.PP12_mul_PP01 h2).symm
  have hs2 : s * s = 1 := qSwap_sq (by omega)
  have h274 : s * m2 * s = m2 := eq274 n (by omega) hIH
  have h276 : PP12 * m2 * PP12 = m2 := eq276 n hn hIH
  rw [hmH]
  calc s * (PP01 * m2 * PP01) * s
      = (s * PP01 * s) * (s * m2 * s) * (s * PP01 * s) := by
          calc s * (PP01 * m2 * PP01) * s
              = s * PP01 * (s * s) * m2 * (s * s) * PP01 * s := by rw [hs2]; group
            _ = (s * PP01 * s) * (s * m2 * s) * (s * PP01 * s) := by group
    _ = (PP01 * PP12) * m2 * (PP12 * PP01) := by rw [hP01_P12, h274]; nth_rw 2 [← hP01_P12]; rw [hP01_P12']
    _ = PP01 * (PP12 * m2 * PP12) * PP01 := by group
    _ = PP01 * m2 * PP01 := by rw [h276]

/-- Concrete flat `FunMat` for `q2_CZ * (q2_swap * q2_CH * q2_swap)` (`A34`) to keep `decide` fast. -/
def f2_A34 : FunMat := fun i j =>
  match i, j with
  | 0, 0 => Dyadic2.one
  | 1, 1 => Dyadic2.invSqrt2 | 1, 3 => Dyadic2.invSqrt2
  | 2, 2 => Dyadic2.one
  | 3, 1 => Dyadic2.negInvSqrt2 | 3, 3 => Dyadic2.invSqrt2
  | _, _ => Dyadic2.zero

lemma rep_matA34 : FunRepresents f2_A34 (QMat.matCZ * (QMat.matSwap * QMat.matCH * QMat.matSwap)) := by
  have h1 : FunRepresents (mulF 4 matSwapF (mulF 4 matCHF matSwapF))
      (QMat.matSwap * QMat.matCH * QMat.matSwap) := by
    rw [Matrix.mul_assoc]; exact rep_matSwap.mul (rep_matCH.mul rep_matSwap)
  exact FunRepresents.of_funBeq (rep_matCZ.mul h1) (by decide)

def f2_Z1H1 : FunMat := kronF 2 idF (mulF 2 matZF matHF)
def f2_CZCH : FunMat := mulF 4 matCZF matCHF
def f2_CHCZ : FunMat := mulF 4 matCHF matCZF

/-- **Equation `(278)_n`** (`n ≥ 5`): `A34 = CZ_{n-2,n-1} * CH_{n-1→n-2}` commutes with
`embTop (qMcZX (n - 1))`. 4-line proof replacing 2 pages of Appendix D.5! -/
theorem eq278 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    let ZX3 := embTop n (by omega) (qMcZX (n - 1) (by omega))
    let CHr := qSwap n (n - 2) (by omega) * qCH n (n - 2) (by omega) * qSwap n (n - 2) (by omega)
    let A34 := qCZ n (n - 2) (by omega) * CHr
    A34 * ZX3 = ZX3 * A34 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h3 : CompleteAt 3 := hIH 3 (by omega)
  dsimp only
  change (qCZ (k + 5) (k + 3) (by omega) *
      (qSwap (k + 5) (k + 3) (by omega) * qCH (k + 5) (k + 3) (by omega) * qSwap (k + 5) (k + 3) (by omega))) *
      embTop (k + 5) (by omega) (qMcZX (k + 4) (by omega)) = _
  set ZX3 := embTop (k + 5) (by omega) (qMcZX (k + 4) (by omega))
  set s23 := qSwap (k + 5) (k + 2) (by omega)
  set s34 := qSwap (k + 5) (k + 3) (by omega)
  set m2 := embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega))
  set mH := embTop (k + 5) (by omega) (qMcH (k + 4) (by omega))
  set MZ := s23 * m2 * s23
  set MH := s23 * mH * s23
  set CZ23 := qCZ (k + 5) (k + 2) (by omega)
  set CH23 := qCH (k + 5) (k + 2) (by omega)
  set CZ34 := qCZ (k + 5) (k + 3) (by omega)
  set CHr := s34 * qCH (k + 5) (k + 3) (by omega) * s34
  set A34 := CZ34 * CHr
  set ZXt := placeHom (k + 5) 0 (k + 3) (by omega) (qMcZX (k + 3) (by omega))
  set XZt := placeHom (k + 5) 0 (k + 3) (by omega) (qMcXZ (k + 3) (by omega))
  have hmcZ4 : (qMcZ (k + 4) (by omega)).evalMat =
      blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then matMcZAnc 1 else 1) :=
    evalMat_qMcZ_blockN (k + 2) 1
  have hmcH4 : (qMcH (k + 4) (by omega)).evalMat =
      blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then matMcHAnc 0 else 1) :=
    evalMat_qMcH_blockN (k + 2) 0
  have hmcZX4 : (qMcZX (k + 4) (by omega)).evalMat =
      blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then matMcZX 1 else 1) :=
    evalMat_qMcZX_blockN (k + 2) 1
  have hsw4 : (qSwap (k + 4) (k + 2) (by omega)).evalMat = blockN (k + 2) 2 (fun _ => QMat.matSwap) := by
    have h : qSwap (k + 4) (k + 2) (by omega) = embBot2 (k + 2 + 2) (by omega) q2_swap := by
      unfold qSwap embBot2; rw [sAdj_eq_place]; rfl
    rw [h, evalMat_embBot2_blockN (k + 2) q2_swap]; rfl
  have hcz4 : (qCZ (k + 4) (k + 2) (by omega)).evalMat = blockN (k + 2) 2 (fun _ => QMat.matCZ) := by
    have h : qCZ (k + 4) (k + 2) (by omega) = embBot2 (k + 2 + 2) (by omega) q2_CZ := by
      unfold qCZ embBot2; rfl
    rw [h, evalMat_embBot2_blockN (k + 2) q2_CZ]; rfl
  have hch4 : (qCH (k + 4) (k + 2) (by omega)).evalMat = blockN (k + 2) 2 (fun _ => QMat.matCH) := by
    have h : qCH (k + 4) (k + 2) (by omega) = embBot2 (k + 2 + 2) (by omega) q2_CH := by
      unfold qCH embBot2; rfl
    rw [h, evalMat_embBot2_blockN (k + 2) q2_CH]; rfl
  -- Step 1: `ZX3 = (MZ * MH) * (CZ23 * CH23) * ZXt * (CH23 * CZ23) * XZt` (1 line by `hIH (k + 4)`!).
  have hstep1 : ZX3 = (MZ * MH) * (CZ23 * CH23) * ZXt * (CH23 * CZ23) * XZt := by
    have hZXt : ZXt = embTop (k + 5) (by omega) (embTop (k + 4) (by omega) (qMcZX (k + 3) (by omega))) := by
      have h := embTop_embTop (n := k + 5) (by omega) (qMcZX (k + 3) (by omega))
      rw [QCCirc.cast_rfl] at h; exact h.symm
    have hXZt : XZt = embTop (k + 5) (by omega) (embTop (k + 4) (by omega) (qMcXZ (k + 3) (by omega))) := by
      have h := embTop_embTop (n := k + 5) (by omega) (qMcXZ (k + 3) (by omega))
      rw [QCCirc.cast_rfl] at h; exact h.symm
    have hs23' : s23 = embTop (k + 5) (by omega) (qSwap (k + 4) (k + 2) (by omega)) :=
      (embTop_qSwap (n := k + 5) (i := k + 2) (by omega) (by omega)).symm
    have hCZ23' : CZ23 = embTop (k + 5) (by omega) (qCZ (k + 4) (k + 2) (by omega)) :=
      (embTop_qCZ (n := k + 5) (i := k + 2) (by omega) (by omega)).symm
    have hCH23' : CH23 = embTop (k + 5) (by omega) (qCH (k + 4) (k + 2) (by omega)) :=
      (embTop_qCH (n := k + 5) (i := k + 2) (by omega) (by omega)).symm
    rw [hZXt, hXZt]
    change embTop (k + 5) (by omega) (qMcZX (k + 4) (by omega)) =
      (s23 * embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega)) * s23 *
        (s23 * embTop (k + 5) (by omega) (qMcH (k + 4) (by omega)) * s23)) *
      (CZ23 * CH23) * embTop (k + 5) (by omega) (embTop (k + 4) (by omega) (qMcZX (k + 3) (by omega))) *
      (CH23 * CZ23) * embTop (k + 5) (by omega) (embTop (k + 4) (by omega) (qMcXZ (k + 3) (by omega)))
    rw [hs23', hCZ23', hCH23']
    simp only [← map_mul]; congr 1
    -- Now in `QCCirc (k + 4)` split as `(k + 2) + 2`!
    have hzt : (embTop (k + 4) (by omega) (qMcZX (k + 3) (by omega))).evalMat =
        blockN (k + 2) 2 (fun q => QMat.kron (if q.val = 2 ^ (k + 2) - 1 then matMcZX 0 else 1) (1 : QMat 1)) := by
      have h := evalMat_embTop_blockN (m := k + 2) (r := 1) (evalMat_qMcZX_blockN (k + 2) 0)
      rw [QCCirc.cast_rfl] at h; exact h
    have hxt : (embTop (k + 4) (by omega) (qMcXZ (k + 3) (by omega))).evalMat =
        blockN (k + 2) 2 (fun q => QMat.kron (if q.val = 2 ^ (k + 2) - 1 then matMcXZ 0 else 1) (1 : QMat 1)) := by
      have h := evalMat_embTop_blockN (m := k + 2) (r := 1) (evalMat_qMcXZ_blockN (k + 2) 0)
      rw [QCCirc.cast_rfl] at h; exact h
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega) hmcZX4
      (by simp only [evalMat_mul, hsw4, hcz4, hch4, hzt, hxt, hmcZ4, hmcH4, blockN_mul]; rfl)
    intro q
    by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      have rZ : FunRepresents (kronF 2 idF matZF) (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) :=
        FunRepresents.of_funBeq ((rep_matSwap.mul rep_matMcZAnc1).mul rep_matSwap) (by decide)
      have rH : FunRepresents (kronF 2 idF matHF) (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) :=
        FunRepresents.of_funBeq ((rep_matSwap.mul rep_matMcHAnc0).mul rep_matSwap) (by decide)
      have rZH : FunRepresents f2_Z1H1
          (QMat.matSwap * matMcZAnc 1 * QMat.matSwap * (QMat.matSwap * matMcHAnc 0 * QMat.matSwap)) :=
        FunRepresents.of_funBeq (rZ.mul rH) (by decide)
      have rA : FunRepresents (mulF 4 f2_Z1H1 f2_CZCH)
          (QMat.matSwap * matMcZAnc 1 * QMat.matSwap * (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) *
            (QMat.matCZ * QMat.matCH)) := rZH.mul (rep_matCZ.mul rep_matCH)
      have rB : FunRepresents (mulF 4 f2_CHCZ f2_mcXZ0_top)
          ((QMat.matCH * QMat.matCZ) * QMat.kron (matMcXZ 0) (1 : QMat 1)) :=
        (rep_matCH.mul rep_matCZ).mul rep_matMcXZ0_kron
      -- Flatten `rA * rep_matMcZX0_kron` and `rB` into simple 4x4 matrices!
      have rL1 : FunRepresents (fun i j =>
          match i, j with
          | 0, 2 => Dyadic2.invSqrt2 | 0, 3 => Dyadic2.invSqrt2
          | 1, 2 => Dyadic2.negInvSqrt2 | 1, 3 => Dyadic2.invSqrt2
          | 2, 1 => Dyadic2.negOne
          | 3, 0 => Dyadic2.one
          | _, _ => Dyadic2.zero)
          ((QMat.matSwap * matMcZAnc 1 * QMat.matSwap * (QMat.matSwap * matMcHAnc 0 * QMat.matSwap) *
            (QMat.matCZ * QMat.matCH)) * QMat.kron (matMcZX 0) (1 : QMat 1)) :=
        FunRepresents.of_funBeq (rA.mul rep_matMcZX0_kron) (by decide)
      have rR1 : FunRepresents (fun i j =>
          match i, j with
          | 0, 2 => Dyadic2.negOne
          | 1, 3 => Dyadic2.negOne
          | 2, 0 => Dyadic2.invSqrt2 | 2, 1 => Dyadic2.negInvSqrt2
          | 3, 0 => Dyadic2.invSqrt2 | 3, 1 => Dyadic2.invSqrt2
          | _, _ => Dyadic2.zero)
          ((QMat.matCH * QMat.matCZ) * QMat.kron (matMcXZ 0) (1 : QMat 1)) :=
        FunRepresents.of_funBeq rB (by decide)
      rw [Matrix.mul_assoc _ (QMat.matCH * QMat.matCZ) (QMat.kron (matMcXZ 0) (1 : QMat 1))]
      exact FunRepresents.eq_of_funBeq rep_matMcZX1 (rL1.mul rR1) (by decide)
    · simp only [hq, ↓reduceIte]
      have h1 : QMat.kron (1 : QMat 1) (1 : QMat 1) = (1 : QMat 2) := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          simp [QMat.kron, Matrix.one_apply]
      rw [h1]
      have hsw2 : QMat.matSwap * (1 : QMat 2) * QMat.matSwap = 1 := by
        rw [mul_one, QMat.matSwap_mul_self]
      rw [hsw2, one_mul, mul_one, mul_one, one_mul]
      exact (FunRepresents.eq_of_funBeq ((rep_matCZ.mul rep_matCH).mul (rep_matCH.mul rep_matCZ))
        (FunRepresents.one (2 ^ 2)) (by decide)).symm
  -- Step 2: `A34` commutes with `MZ * MH` (using `eq274`, `eq277`, `embSkip3`, `hIH (k + 4)`!).
  have hstep2 : A34 * (MZ * MH) = (MZ * MH) * A34 := by
    have hMZ_eq : MZ = embSkip3 (k + 5) (by omega) (qMcZ (k + 4) (by omega)) := by
      unfold embSkip3 conjHom uSkip3
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [mul_inv_rev, qSwap_inv, qSwap_inv]
      have h274 : s34 * m2 * s34 = m2 := eq274 (k + 5) (by omega) hIH
      calc MZ = s23 * m2 * s23 := rfl
        _ = s23 * (s34 * m2 * s34) * s23 := by rw [h274]
        _ = s23 * s34 * m2 * (s34 * s23) := by group
    have hMH_eq : MH = embSkip3 (k + 5) (by omega) (qMcH (k + 4) (by omega)) := by
      unfold embSkip3 conjHom uSkip3
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [mul_inv_rev, qSwap_inv, qSwap_inv]
      have h277 : s34 * mH * s34 = mH := eq277 (k + 5) (by omega) hIH
      calc MH = s23 * mH * s23 := rfl
        _ = s23 * (s34 * mH * s34) * s23 := by rw [h277]
        _ = s23 * s34 * mH * (s34 * s23) := by group
    have hA_eq : A34 = embSkip3 (k + 5) (by omega)
        (qCZ (k + 4) (k + 2) (by omega) *
          (qSwap (k + 4) (k + 2) (by omega) * qCH (k + 4) (k + 2) (by omega) *
            qSwap (k + 4) (k + 2) (by omega))) := by
      have hcz' : embSkip3 (k + 5) (by omega) (qCZ (k + 4) (k + 2) (by omega)) = CZ34 :=
        embSkip3_qCZ (n := k + 5) (by omega)
      have hsw' : embSkip3 (k + 5) (by omega) (qSwap (k + 4) (k + 2) (by omega)) = s34 :=
        embSkip3_qSwap (n := k + 5) (by omega)
      have hch' : embSkip3 (k + 5) (by omega) (qCH (k + 4) (k + 2) (by omega)) =
          qCH (k + 5) (k + 3) (by omega) :=
        embSkip3_qCH (n := k + 5) (by omega)
      simp only [map_mul, hcz', hsw', hch']; rfl
    rw [hMZ_eq, hMH_eq, hA_eq]
    simp only [← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
      (by simp only [evalMat_mul, hsw4, hcz4, hch4, hmcZ4, hmcH4, blockN_mul]; rfl)
      (by simp only [evalMat_mul, hsw4, hcz4, hch4, hmcZ4, hmcH4, blockN_mul]; rfl)
    intro q
    by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      have rZH := rep_matMcZAnc1.mul rep_matMcHAnc0
      exact FunRepresents.eq_of_funBeq (rep_matA34.mul rZH) (rZH.mul rep_matA34) (by decide)
    · simp only [hq, ↓reduceIte, mul_one, one_mul]
  -- Step 3: `A34` commutes with `CZ23 * CH23` and `CH23 * CZ23` (1 line by `hIH 3`!).
  have hA3_rep : FunRepresents (kronF 4 idF f2_A34)
      (AppendixD3.CZ12 * (AppendixD3.s12 * AppendixD3.CH12 * AppendixD3.s12)).evalMat := by
    have h : (AppendixD3.CZ12 * (AppendixD3.s12 * AppendixD3.CH12 * AppendixD3.s12)) =
        AppendixD3.emb12 (q2_CZ * (q2_swap * q2_CH * q2_swap)) := by
      simp only [map_mul, AppendixD3.s12_eq_emb12]
    rw [h]
    exact AppendixD4.rep_q3_emb12 (by
      rw [evalMat_mul, evalMat_mul, evalMat_mul]; exact rep_matA34)
  have hA3_eq : A34 = embBot3 (k + 5) (by omega)
      (AppendixD3.CZ12 * (AppendixD3.s12 * AppendixD3.CH12 * AppendixD3.s12)) := by
    have hcz12 : embBot3 (k + 5) (by omega) AppendixD3.CZ12 = CZ34 := embBot3_CZ12 (n := k + 5) (by omega)
    have hs12 : embBot3 (k + 5) (by omega) AppendixD3.s12 = s34 := embBot3_s12 (n := k + 5) (by omega)
    have hch12 : embBot3 (k + 5) (by omega) AppendixD3.CH12 = qCH (k + 5) (k + 3) (by omega) :=
      embBot3_CH12 (n := k + 5) (by omega)
    simp only [map_mul, hcz12, hs12, hch12]; rfl
  have hcz01 : embBot3 (k + 5) (by omega) AppendixD3.CZ01 = CZ23 := embBot3_CZ01 (n := k + 5) (by omega)
  have hch01 : embBot3 (k + 5) (by omega) AppendixD3.CH01 = CH23 := embBot3_CH01 (n := k + 5) (by omega)
  have hstep3a : A34 * (CZ23 * CH23) = (CZ23 * CH23) * A34 := by
    have h2' : CZ23 * CH23 = embBot3 (k + 5) (by omega) (AppendixD3.emb01 (q2_CZ * q2_CH)) := by
      rw [map_mul, map_mul, hcz01, hch01]
    rw [hA3_eq, h2']; simp only [← map_mul]; congr 1
    have rB : FunRepresents (kronF 2 f2_CZCH idF) (AppendixD3.emb01 (q2_CZ * q2_CH)).evalMat :=
      AppendixD4.rep_q3_emb01 (rep_q2_mul rep_q2_CZ rep_q2_CH)
    exact AppendixD4.eq3_of_rep h3 (AppendixD4.rep_q3_mul hA3_rep rB) (AppendixD4.rep_q3_mul rB hA3_rep) (by decide)
  have hstep3b : A34 * (CH23 * CZ23) = (CH23 * CZ23) * A34 := by
    have h2' : CH23 * CZ23 = embBot3 (k + 5) (by omega) (AppendixD3.emb01 (q2_CH * q2_CZ)) := by
      rw [map_mul, map_mul, hcz01, hch01]
    rw [hA3_eq, h2']; simp only [← map_mul]; congr 1
    have rB : FunRepresents (kronF 2 f2_CHCZ idF) (AppendixD3.emb01 (q2_CH * q2_CZ)).evalMat :=
      AppendixD4.rep_q3_emb01 (rep_q2_mul rep_q2_CH rep_q2_CZ)
    exact AppendixD4.eq3_of_rep h3 (AppendixD4.rep_q3_mul hA3_rep rB) (AppendixD4.rep_q3_mul rB hA3_rep) (by decide)
  -- Step 4: `A34` commutes disjointly with `ZXt` and `XZt` (`{0..k+2}` vs `{k+3, k+4}`)!
  have hA_bot2 : A34 = embBot2 (k + 5) (by omega) (q2_CZ * (q2_swap * q2_CH * q2_swap)) := by
    dsimp only [A34, CZ34, CHr, s34]
    simp only [map_mul]; unfold embBot2 qCZ qSwap qCH; rw [sAdj_eq_place]; rfl
  have hstep4a : A34 * ZXt = ZXt * A34 := by
    rw [hA_bot2]; unfold embBot2 ZXt
    exact (placeHom_disjoint_comm (n := k + 5) (k1 := 0) (m1 := k + 3) (k2 := k + 3) (m2 := 2)
      (by omega) (by omega) _ _).symm
  have hstep4b : A34 * XZt = XZt * A34 := by
    rw [hA_bot2]; unfold embBot2 XZt
    exact (placeHom_disjoint_comm (n := k + 5) (k1 := 0) (m1 := k + 3) (k2 := k + 3) (m2 := 2)
      (by omega) (by omega) _ _).symm
  -- Step 5: Combine!
  change A34 * ZX3 = ZX3 * A34
  rw [hstep1]
  have hc : Commute A34 ((MZ * MH) * (CZ23 * CH23) * ZXt * (CH23 * CZ23) * XZt) :=
    (((Commute.mul_right hstep2 hstep3a).mul_right hstep4a).mul_right hstep3b).mul_right hstep4b
  exact hc

/-- **Equation `(279)_n`** (`n ≥ 5`): `A34` commutes with `embTop (qMcZ (n - 1))`. -/
theorem eq279 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    let m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
    let CHr := qSwap n (n - 2) (by omega) * qCH n (n - 2) (by omega) * qSwap n (n - 2) (by omega)
    let A34 := qCZ n (n - 2) (by omega) * CHr
    A34 * m2 = m2 * A34 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  dsimp only
  have hm2_eq : embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega)) =
      embTop (k + 5) (by omega) (qMcZX (k + 4) (by omega)) *
      embTop (k + 5) (by omega) (qMcZX (k + 4) (by omega)) := by
    rw [← map_mul]; congr 1
    have hmcZ4 : (qMcZ (k + 4) (by omega)).evalMat =
        blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then matMcZAnc 1 else 1) :=
      evalMat_qMcZ_blockN (k + 2) 1
    have hmcZX4 : (qMcZX (k + 4) (by omega)).evalMat =
        blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then matMcZX 1 else 1) :=
      evalMat_qMcZX_blockN (k + 2) 1
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega) hmcZ4
      (by rw [evalMat_mul, hmcZX4, blockN_mul])
    intro q
    by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq rep_matMcZAnc1 (rep_matMcZX1.mul rep_matMcZX1) (by decide)
    · simp only [hq, ↓reduceIte, mul_one]
  change (qCZ (k + 5) (k + 3) (by omega) *
      (qSwap (k + 5) (k + 3) (by omega) * qCH (k + 5) (k + 3) (by omega) * qSwap (k + 5) (k + 3) (by omega))) *
      embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega)) =
      embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega)) *
      (qCZ (k + 5) (k + 3) (by omega) *
      (qSwap (k + 5) (k + 3) (by omega) * qCH (k + 5) (k + 3) (by omega) * qSwap (k + 5) (k + 3) (by omega)))
  rw [hm2_eq]
  have h278 : (qCZ (k + 5) (k + 3) (by omega) *
      (qSwap (k + 5) (k + 3) (by omega) * qCH (k + 5) (k + 3) (by omega) * qSwap (k + 5) (k + 3) (by omega))) *
      embTop (k + 5) (by omega) (qMcZX (k + 4) (by omega)) =
      embTop (k + 5) (by omega) (qMcZX (k + 4) (by omega)) *
      (qCZ (k + 5) (k + 3) (by omega) *
      (qSwap (k + 5) (k + 3) (by omega) * qCH (k + 5) (k + 3) (by omega) * qSwap (k + 5) (k + 3) (by omega))) :=
    eq278 (k + 5) (by omega) hIH
  exact Commute.mul_right h278 h278


/-- **Equation `(280)_n`** (`n ≥ 5`): `qCH n (n - 2)` AND its reverse `CHr` commute with
`embTop (qMcZ (n - 1))`. -/
theorem eq280_rev (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    let m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
    let CHr := qSwap n (n - 2) (by omega) * qCH n (n - 2) (by omega) * qSwap n (n - 2) (by omega)
    CHr * m2 = m2 * CHr := by
  dsimp only
  set m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
  set cz := qCZ n (n - 2) (by omega)
  set CHr := qSwap n (n - 2) (by omega) * qCH n (n - 2) (by omega) * qSwap n (n - 2) (by omega)
  have h279 : (cz * CHr) * m2 = m2 * (cz * CHr) := eq279 n hn hIH
  have h272 : m2 * cz = cz * m2 := eq272 n (by omega) hIH
  have hcz2 : cz * cz = 1 := qCZ_sq (by omega)
  calc CHr * m2 = cz * (cz * CHr * m2) := by rw [← mul_assoc, ← mul_assoc, hcz2, one_mul]
    _ = cz * (m2 * (cz * CHr)) := by rw [h279]
    _ = (cz * m2) * cz * CHr := by group
    _ = (m2 * cz) * cz * CHr := by rw [← h272]
    _ = m2 * (cz * cz) * CHr := by group
    _ = m2 * CHr := by rw [hcz2, mul_one]

theorem eq280 (n : ℕ) (hn : 5 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    let m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
    qCH n (n - 2) (by omega) * m2 = m2 * qCH n (n - 2) (by omega) := by
  dsimp only
  set m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
  set s := qSwap n (n - 2) (by omega)
  set ch := qCH n (n - 2) (by omega)
  have hrev : (s * ch * s) * m2 = m2 * (s * ch * s) := eq280_rev n hn hIH
  have h274 : s * m2 * s = m2 := eq274 n (by omega) hIH
  have hs2 : s * s = 1 := qSwap_sq (by omega)
  calc ch * m2 = ch * (s * m2 * s) := by rw [h274]
    _ = (s * s) * ch * (s * m2 * s) := by rw [hs2, one_mul]
    _ = s * ((s * ch * s) * m2) * s := by group
    _ = s * (m2 * (s * ch * s)) * s := by rw [hrev]
    _ = (s * m2 * s) * ch * (s * s) := by group
    _ = m2 * ch := by rw [h274, hs2, mul_one]

private lemma eq285_X_g3 (k : ℕ) (hIH : ∀ m < k + 5, CompleteAt m) :
    let Xtop_s3 : QCCirc (k + 4) :=
      qSwap (k + 4) (k + 2) (by omega) * embTop (k + 4) (by omega) (qMcXZ (k + 3) (by omega)) *
      qSwap (k + 4) (k + 2) (by omega)
    embSkip3 (k + 5) (by omega) Xtop_s3 * embBot3 (k + 5) (by omega) AppendixD3.XZ012 =
      embBot3 (k + 5) (by omega) AppendixD3.XZ012 * embSkip3 (k + 5) (by omega) Xtop_s3 := by
  dsimp only
  set g3 := embBot3 (k + 5) (by omega) AppendixD3.XZ012
  set s23 := qSwap (k + 5) (k + 2) (by omega)
  set s34 := qSwap (k + 5) (k + 3) (by omega)
  set m2 := embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega))
  set Xtop_s3 : QCCirc (k + 4) :=
    qSwap (k + 4) (k + 2) (by omega) * embTop (k + 4) (by omega) (qMcXZ (k + 3) (by omega)) *
    qSwap (k + 4) (k + 2) (by omega)
  set Xtop := embSkip3 (k + 5) (by omega) Xtop_s3
  set Y_X := embTop (k + 5) (by omega) (embTop (k + 4) (by omega) (qMcXZ (k + 3) (by omega)))
  set CH34 := qCH (k + 5) (k + 3) (by omega)
  set CZ24 := embBot3 (k + 5) (by omega) AppendixD3.CZ02
  set Zc3 := embSkip3 (k + 5) (by omega) (qMcZ (k + 4) (by omega))
  set Zc2 := m2
  have hmcZ4 : (qMcZ (k + 4) (by omega)).evalMat =
      blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then matMcZAnc 1 else 1) :=
    evalMat_qMcZ_blockN (k + 2) 1
  have hs01_3 : embBot3 (k + 5) (by omega) AppendixD3.s01 = s23 := embBot3_s01 (n := k + 5) (by omega)
  have hs12_3 : embBot3 (k + 5) (by omega) AppendixD3.s12 = s34 := embBot3_s12 (n := k + 5) (by omega)
  have hcz01_3 : embBot3 (k + 5) (by omega) AppendixD3.CZ01 = qCZ (k + 5) (k + 2) (by omega) :=
    embBot3_CZ01 (n := k + 5) (by omega)
  have hcz12_3 : embBot3 (k + 5) (by omega) AppendixD3.CZ12 = qCZ (k + 5) (k + 3) (by omega) :=
    embBot3_CZ12 (n := k + 5) (by omega)
  have hch12_3 : embBot3 (k + 5) (by omega) AppendixD3.CH12 = qCH (k + 5) (k + 3) (by omega) :=
    embBot3_CH12 (n := k + 5) (by omega)
  have hs23_top : embTop (k + 5) (by omega) (qSwap (k + 4) (k + 2) (by omega)) = s23 :=
    embTop_qSwap (n := k + 5) (i := k + 2) (by omega) (by omega)
  have hsw4 : (qSwap (k + 4) (k + 2) (by omega)).evalMat = blockN (k + 2) 2 (fun _ => QMat.matSwap) := by
    have h : qSwap (k + 4) (k + 2) (by omega) = embBot2 (k + 2 + 2) (by omega) q2_swap := by
      unfold qSwap embBot2; rw [sAdj_eq_place]; rfl
    rw [h, evalMat_embBot2_blockN (k + 2) q2_swap]; rfl
  have hcz4 : (qCZ (k + 4) (k + 2) (by omega)).evalMat = blockN (k + 2) 2 (fun _ => QMat.matCZ) := by
    have h : qCZ (k + 4) (k + 2) (by omega) = embBot2 (k + 2 + 2) (by omega) q2_CZ := by
      unfold qCZ embBot2; rfl
    rw [h, evalMat_embBot2_blockN (k + 2) q2_CZ]; rfl
  have hch4 : (qCH (k + 4) (k + 2) (by omega)).evalMat = blockN (k + 2) 2 (fun _ => QMat.matCH) := by
    have h : qCH (k + 4) (k + 2) (by omega) = embBot2 (k + 2 + 2) (by omega) q2_CH := by
      unfold qCH embBot2; rfl
    rw [h, evalMat_embBot2_blockN (k + 2) q2_CH]; rfl
  have hXtop_mat : Xtop_s3.evalMat = blockN (k + 2) 2 (fun q =>
      if q.val = 2 ^ (k + 2) - 1 then
        QMat.matSwap * QMat.kron (matMcXZ 0) (1 : QMat 1) * QMat.matSwap
      else 1) := by
    dsimp only [Xtop_s3]; rw [evalMat_mul, evalMat_mul, hsw4]
    have ht := evalMat_embTop_blockN (m := k + 2) (r := 1) (evalMat_qMcXZ_blockN (k + 2) 0)
    rw [QCCirc.cast_rfl] at ht
    rw [ht, blockN_mul, blockN_mul]; congr 1; funext q
    by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      have h1 : QMat.kron (1 : QMat 1) (1 : QMat 1) = (1 : QMat 2) := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [QMat.kron, Matrix.one_apply]
      rw [h1, mul_one, QMat.matSwap_mul_self]
  have hXtop_skip2 : Xtop = embSkip2 (k + 5) (by omega) Xtop_s3 := by
    have hsw_braid : s23 * s34 * s23 = s34 * s23 * s34 := sAdj_braid (n := k + 5) (i := k + 2) (by omega)
    have hY_s34 : s34 * Y_X = Y_X * s34 := by
      have hY : Y_X = placeHom (k + 5) 0 (k + 3) (by omega) (qMcXZ (k + 3) (by omega)) := by
        have h := embTop_embTop (n := k + 5) (by omega) (qMcXZ (k + 3) (by omega))
        rw [QCCirc.cast_rfl] at h; exact h
      rw [hY]; dsimp only [s34]; unfold qSwap; rw [sAdj_eq_place]
      exact (placeHom_disjoint_comm (n := k + 5) (k1 := 0) (m1 := k + 3) (k2 := k + 3) (m2 := 2)
        (by omega) (by omega) _ _).symm
    have hY_conj : s34 * Y_X * s34 = Y_X := by rw [hY_s34, mul_assoc, qSwap_sq, mul_one]
    have h1 : Xtop = (s23 * s34 * s23) * Y_X * (s23 * s34 * s23) := by
      dsimp only [Xtop]; rw [embSkip3_apply]; simp only [Xtop_s3, map_mul, hs23_top]
      change s23 * s34 * (s23 * Y_X * s23) * (s34 * s23) = _
      simp only [mul_assoc]
    have h2' : embSkip2 (k + 5) (by omega) Xtop_s3 = s34 * (s23 * Y_X * s23) * s34 := by
      rw [embSkip2_apply]; simp only [Xtop_s3, map_mul, hs23_top]; rfl
    rw [h1, hsw_braid, h2']
    calc s34 * s23 * s34 * Y_X * (s34 * s23 * s34)
        = s34 * s23 * (s34 * Y_X * s34) * s23 * s34 := by simp only [mul_assoc]
      _ = s34 * (s23 * Y_X * s23) * s34 := by rw [hY_conj]; simp only [mul_assoc]
  have rXs : FunRepresents (kronF 2 idF f1_mcXZ0)
      (QMat.matSwap * QMat.kron (matMcXZ 0) (1 : QMat 1) * QMat.matSwap) :=
    FunRepresents.of_funBeq ((rep_matSwap.mul rep_matMcXZ0_kron).mul rep_matSwap) (by decide)
  have rGs : FunRepresents (kronF 2 idF matZF)
      (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) :=
    FunRepresents.of_funBeq ((rep_matSwap.mul rep_matMcZAnc1).mul rep_matSwap) (by decide)
  have hch_skip3 : CH34 = embSkip3 (k + 5) (by omega) (qCH (k + 4) (k + 2) (by omega)) :=
    (embSkip3_qCH (n := k + 5) (by omega)).symm
  have hg3_eq : g3 = CH34 * CZ24 * CH34 * CZ24 := by
    have h1 : g3 = embBot3 (k + 5) (by omega) AppendixD3.XZ012 := rfl
    dsimp only [CH34]
    rw [h1, ← hch12_3, AppendixD3.XZ012_eq]; simp only [map_mul]; rfl
  have hX_CH : Xtop * CH34 = Zc3 * CH34 * Xtop := by
    rw [hch_skip3]; simp only [Xtop, Zc3, ← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
      (by rw [evalMat_mul, hXtop_mat, hch4, blockN_mul])
      (by rw [evalMat_mul, evalMat_mul, hmcZ4, hch4, hXtop_mat, blockN_mul, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rXs.mul rep_matCH)
        ((rep_matMcZAnc1.mul rep_matCH).mul rXs) (by decide)
    · simp [hq]
  have hZc2_skip2 : Zc2 = embSkip2 (k + 5) (by omega) (qMcZ (k + 4) (by omega)) := by
    rw [embSkip2_apply]; exact (eq274 (k + 5) (by omega) hIH).symm
  have hCZ24_skip2 : CZ24 = embSkip2 (k + 5) (by omega) (qCZ (k + 4) (k + 2) (by omega)) := by
    have hcz_top : embTop (k + 5) (by omega) (qCZ (k + 4) (k + 2) (by omega)) =
        qCZ (k + 5) (k + 2) (by omega) := embTop_qCZ (n := k + 5) (i := k + 2) (by omega) (by omega)
    rw [embSkip2_apply, hcz_top]
    change CZ24 = s34 * qCZ (k + 5) (k + 2) (by omega) * s34
    rw [← hs12_3, ← hcz01_3]; simp only [CZ24, ← map_mul]; rfl
  have hX_CZ : Xtop * CZ24 = Zc2 * CZ24 * Xtop := by
    rw [hXtop_skip2, hCZ24_skip2, hZc2_skip2]; simp only [← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
      (by rw [evalMat_mul, hXtop_mat, hcz4, blockN_mul])
      (by rw [evalMat_mul, evalMat_mul, hmcZ4, hcz4, hXtop_mat, blockN_mul, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rXs.mul rep_matCZ)
        ((rep_matMcZAnc1.mul rep_matCZ).mul rXs) (by decide)
    · simp [hq]
  have hZc3_CH : Zc3 * CH34 = CH34 * Zc3 := by
    rw [hch_skip3]; simp only [Zc3, ← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
      (by rw [evalMat_mul, hmcZ4, hch4, blockN_mul])
      (by rw [evalMat_mul, hch4, hmcZ4, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rep_matMcZAnc1.mul rep_matCH)
        (rep_matCH.mul rep_matMcZAnc1) (by decide)
    · simp [hq]
  have hZc3_CZ : Zc3 * CZ24 = CZ24 * Zc3 := by
    have hZc3_eq : Zc3 = s23 * m2 * s23 := by
      dsimp only [Zc3]; rw [embSkip3_apply]
      have h274 : s34 * m2 * s34 = m2 := eq274 (k + 5) (by omega) hIH
      calc s23 * s34 * m2 * (s34 * s23) = s23 * (s34 * m2 * s34) * s23 := by simp only [mul_assoc]
        _ = s23 * m2 * s23 := by rw [h274]
    have hCZ24_eq : CZ24 = s23 * qCZ (k + 5) (k + 3) (by omega) * s23 := by
      rw [← hs01_3, ← hcz12_3]; simp only [CZ24, ← map_mul]; congr 1
      exact (AppendixD3.s01_conj_emb12 q2_CZ).symm
    rw [hZc3_eq, hCZ24_eq]
    have h272 : m2 * qCZ (k + 5) (k + 3) (by omega) = qCZ (k + 5) (k + 3) (by omega) * m2 :=
      eq272 (k + 5) (by omega) hIH
    have hs2 : s23 * s23 = 1 := qSwap_sq (by omega)
    calc s23 * m2 * s23 * (s23 * qCZ (k + 5) (k + 3) (by omega) * s23)
        = s23 * (m2 * qCZ (k + 5) (k + 3) (by omega)) * s23 := by
            calc _ = s23 * m2 * (s23 * s23) * qCZ (k + 5) (k + 3) (by omega) * s23 := by simp only [mul_assoc]
              _ = _ := by rw [hs2, mul_one]; simp only [mul_assoc]
      _ = s23 * (qCZ (k + 5) (k + 3) (by omega) * m2) * s23 := by rw [h272]
      _ = s23 * qCZ (k + 5) (k + 3) (by omega) * (s23 * s23) * m2 * s23 := by rw [hs2, mul_one]; simp only [mul_assoc]
      _ = s23 * qCZ (k + 5) (k + 3) (by omega) * s23 * (s23 * m2 * s23) := by simp only [mul_assoc]
  have hZc2_CH : Zc2 * CH34 = CH34 * Zc2 := (eq280 (k + 5) (by omega) hIH).symm
  have hZc2_CZ : Zc2 * CZ24 = CZ24 * Zc2 := by
    rw [hZc2_skip2, hCZ24_skip2]; simp only [← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
      (by rw [evalMat_mul, hmcZ4, hcz4, blockN_mul])
      (by rw [evalMat_mul, hcz4, hmcZ4, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rep_matMcZAnc1.mul rep_matCZ)
        (rep_matCZ.mul rep_matMcZAnc1) (by decide)
    · simp [hq]
  have hmcZ_sq : qMcZ (k + 4) (by omega) * qMcZ (k + 4) (by omega) = 1 := by
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
      (by rw [evalMat_mul, hmcZ4, blockN_mul])
      (by rw [evalMat_one, ← blockN_one (k + 2) 2])
    intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rep_matMcZAnc1.mul rep_matMcZAnc1) (FunRepresents.one (2 ^ 2)) (by decide)
    · simp [hq]
  have hZc2_sq : Zc2 * Zc2 = 1 := by
    rw [show Zc2 * Zc2 = embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega) * qMcZ (k + 4) (by omega))
      from (map_mul _ _ _).symm, hmcZ_sq, map_one]
  have hZc3_sq : Zc3 * Zc3 = 1 := by
    rw [show Zc3 * Zc3 = embSkip3 (k + 5) (by omega) (qMcZ (k + 4) (by omega) * qMcZ (k + 4) (by omega))
      from (map_mul _ _ _).symm, hmcZ_sq, map_one]
  have hZc2_Zc3 : Zc2 * Zc3 = Zc3 * Zc2 := by
    have hZc3_top : Zc3 = embTop (k + 5) (by omega)
        (qSwap (k + 4) (k + 2) (by omega) * qMcZ (k + 4) (by omega) * qSwap (k + 4) (k + 2) (by omega)) := by
      dsimp only [Zc3]; rw [embSkip3_apply]; simp only [map_mul, hs23_top]
      have h274 : s34 * m2 * s34 = m2 := eq274 (k + 5) (by omega) hIH
      calc s23 * s34 * m2 * (s34 * s23) = s23 * (s34 * m2 * s34) * s23 := by simp only [mul_assoc]
        _ = s23 * m2 * s23 := by rw [h274]
    rw [hZc3_top]; simp only [Zc2, m2, ← map_mul]; congr 1
    apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
      (by rw [evalMat_mul, evalMat_mul, evalMat_mul, hmcZ4, hsw4, blockN_mul, blockN_mul, blockN_mul])
      (by rw [evalMat_mul, evalMat_mul, evalMat_mul, hmcZ4, hsw4, blockN_mul, blockN_mul, blockN_mul])
    intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
    · simp only [hq, ↓reduceIte]
      exact FunRepresents.eq_of_funBeq (rep_matMcZAnc1.mul rGs) (rGs.mul rep_matMcZAnc1) (by decide)
    · simp only [hq, ↓reduceIte, mul_one, one_mul]
  rw [hg3_eq]
  calc Xtop * (CH34 * CZ24 * CH34 * CZ24)
      = (Xtop * CH34) * CZ24 * CH34 * CZ24 := by simp only [mul_assoc]
    _ = Zc3 * CH34 * (Xtop * CZ24) * CH34 * CZ24 := by rw [hX_CH]; simp only [mul_assoc]
    _ = Zc3 * CH34 * Zc2 * CZ24 * (Xtop * CH34) * CZ24 := by rw [hX_CZ]; simp only [mul_assoc]
    _ = Zc3 * CH34 * Zc2 * CZ24 * Zc3 * CH34 * (Xtop * CZ24) := by rw [hX_CH]; simp only [mul_assoc]
    _ = Zc3 * CH34 * Zc2 * CZ24 * Zc3 * CH34 * Zc2 * CZ24 * Xtop := by rw [hX_CZ]; simp only [mul_assoc]
    _ = Zc3 * (CH34 * Zc2) * (CZ24 * Zc3) * (CH34 * Zc2) * CZ24 * Xtop := by simp only [mul_assoc]
    _ = Zc3 * Zc2 * (CH34 * Zc3) * (CZ24 * Zc2) * CH34 * CZ24 * Xtop := by
          rw [← hZc2_CH, ← hZc3_CZ]; simp only [mul_assoc]
    _ = Zc3 * Zc2 * Zc3 * CH34 * Zc2 * CZ24 * CH34 * CZ24 * Xtop := by
          rw [← hZc3_CH, ← hZc2_CZ]; simp only [mul_assoc]
    _ = (Zc3 * Zc2) * Zc3 * (CH34 * Zc2) * CZ24 * CH34 * CZ24 * Xtop := by simp only [mul_assoc]
    _ = Zc2 * (Zc3 * Zc3) * Zc2 * CH34 * CZ24 * CH34 * CZ24 * Xtop := by
          rw [← hZc2_Zc3, ← hZc2_CH]; simp only [mul_assoc]
    _ = (Zc2 * Zc2) * CH34 * CZ24 * CH34 * CZ24 * Xtop := by rw [hZc3_sq, mul_one]
    _ = CH34 * CZ24 * CH34 * CZ24 * Xtop := by rw [hZc2_sq, one_mul]

/-- Alternative unfolding of `qMcZ n` (`n ≥ 4`): `g2 * g1 * g2 * g3 = g2 * g3 * g2 * g1 = qMcZ n`. -/
lemma qMcZ_unfold_alt (n : ℕ) (hn : 4 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    let g1 := embBot3 n (by omega) AppendixD3.ZX012
    let g3 := embBot3 n (by omega) AppendixD3.XZ012
    let sw02 := embBot3 n (by omega) AppendixD3.s02
    let m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
    let g2 := sw02 * m2 * sw02
    g2 * g1 * g2 * g3 = qMcZ n (by omega) := by
  dsimp only
  set g1 := embBot3 n (by omega) AppendixD3.ZX012
  set g3 := embBot3 n (by omega) AppendixD3.XZ012
  set sw02 := embBot3 n (by omega) AppendixD3.s02
  set m2 := embTop n (by omega) (qMcZ (n - 1) (by omega))
  set g2 := sw02 * m2 * sw02
  set CZ23 := qCZ n (n - 3) (by omega)
  have hcz01_3 : embBot3 n (by omega) AppendixD3.CZ01 = CZ23 := embBot3_CZ01 (n := n) (by omega)
  have hcz12_3 : embBot3 n (by omega) AppendixD3.CZ12 = qCZ n (n - 2) (by omega) := embBot3_CZ12 (n := n) (by omega)
  have h124 : g1 = CZ23 * g3 := by
    rw [← hcz01_3]; simp only [g1, g3, ← map_mul]; congr 1; exact AppendixD3.eq124
  have h124' : g3 = CZ23 * g1 := by rw [h124, ← mul_assoc, qCZ_sq, one_mul]
  have hg3_CZ : g3 * CZ23 = CZ23 * g3 := by
    rw [← hcz01_3]; simp only [g3, ← map_mul]; congr 1
    calc AppendixD3.XZ012 * AppendixD3.CZ01
        = AppendixD3.CZ01 * (AppendixD3.CZ01 * AppendixD3.XZ012) * AppendixD3.CZ01 := by
            rw [← mul_assoc, AppendixD3.CZ01_sq, one_mul]
      _ = AppendixD3.CZ01 * (AppendixD3.ZX012 * AppendixD3.CZ01) := by
            rw [← AppendixD3.eq124, mul_assoc]
      _ = AppendixD3.CZ01 * (AppendixD3.CZ01 * AppendixD3.ZX012) := by
            rw [AppendixD3.eq125]
      _ = AppendixD3.CZ01 * AppendixD3.XZ012 := by
            rw [AppendixD3.eq124, ← mul_assoc, AppendixD3.CZ01_sq, one_mul]
  have hg2_CZ : g2 * CZ23 = CZ23 * g2 := by
    have hcz_sw : sw02 * CZ23 * sw02 = qCZ n (n - 2) (by omega) := by
      rw [← hcz01_3, ← hcz12_3]; simp only [sw02, ← map_mul]; congr 1
      rw [AppendixD3.s02_conj_emb01 q2_CZ]; congr 1
      exact eq2_of_rep (hIH 2 (by omega))
        (rep_q2_mul (rep_q2_mul rep_q2_swap rep_q2_CZ) rep_q2_swap) rep_q2_CZ (by decide)
    have hsw_sq : sw02 * sw02 = 1 := by
      simp only [sw02, ← map_mul, AppendixD3.s02_sq, map_one]
    have hcz_eq : CZ23 = sw02 * qCZ n (n - 2) (by omega) * sw02 := by
      rw [← hcz_sw]
      calc CZ23 = (sw02 * sw02) * CZ23 * (sw02 * sw02) := by rw [hsw_sq, one_mul, mul_one]
        _ = sw02 * (sw02 * CZ23 * sw02) * sw02 := by simp only [mul_assoc]
    have h272 : m2 * qCZ n (n - 2) (by omega) = qCZ n (n - 2) (by omega) * m2 :=
      eq272 n hn hIH
    rw [hcz_eq]; dsimp only [g2]
    calc sw02 * m2 * sw02 * (sw02 * qCZ n (n - 2) (by omega) * sw02)
        = sw02 * (m2 * qCZ n (n - 2) (by omega)) * sw02 := by
            calc _ = sw02 * m2 * (sw02 * sw02) * qCZ n (n - 2) (by omega) * sw02 := by simp only [mul_assoc]
              _ = _ := by rw [hsw_sq, mul_one]; simp only [mul_assoc]
      _ = sw02 * (qCZ n (n - 2) (by omega) * m2) * sw02 := by rw [h272]
      _ = sw02 * qCZ n (n - 2) (by omega) * (sw02 * sw02) * m2 * sw02 := by rw [hsw_sq, mul_one]; simp only [mul_assoc]
      _ = sw02 * qCZ n (n - 2) (by omega) * sw02 * (sw02 * m2 * sw02) := by simp only [mul_assoc]
  rw [qMcZ_unfold n hn]
  calc g2 * g1 * g2 * g3
      = g2 * (CZ23 * g3) * g2 * (CZ23 * g1) := by nth_rw 1 [h124]; nth_rw 2 [h124']
    _ = (g2 * CZ23) * g3 * (g2 * CZ23) * g1 := by simp only [mul_assoc]
    _ = CZ23 * g2 * (g3 * CZ23) * g2 * g1 := by rw [hg2_CZ]; simp only [mul_assoc]
    _ = CZ23 * (g2 * CZ23) * g3 * g2 * g1 := by rw [hg3_CZ]; simp only [mul_assoc]
    _ = (CZ23 * CZ23) * g2 * g3 * g2 * g1 := by rw [hg2_CZ]; simp only [mul_assoc]
    _ = g2 * g3 * g2 * g1 := by rw [qCZ_sq, one_mul]

/-- **Equation `(285)_n`** (`n ≥ 4`): `qMcZ n` commutes with `qH n (n - 1)`.
Direct generalization of `AppendixD4.eq155`! -/
theorem eq285 (n : ℕ) (hn : 4 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qMcZ n (by omega) * qH n (n - 1) (by omega) = qH n (n - 1) (by omega) * qMcZ n (by omega) := by
  by_cases h4 : n = 4
  · subst h4
    have hZ : qMcZ 4 (by omega) = AppendixD4.mcZ3 := rfl
    have hH : qH 4 3 (by omega) = AppendixD4.H3 := by
      rw [← embBot3_H2 (n := 4) (by omega)]; unfold embBot3 AppendixD4.H3
      rw [AppendixD4.e23_eq_place]; unfold AppendixD3.H2 AppendixD3.emb12
      rw [placeHom_comp]
    rw [hZ, hH]; exact AppendixD4.eq155 (hIH 2 (by omega)) (hIH 3 (by omega))
  · have hn5 : 5 ≤ n := by omega
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    change qMcZ (k + 5) (by omega) * qH (k + 5) (k + 4) (by omega) =
      qH (k + 5) (k + 4) (by omega) * qMcZ (k + 5) (by omega)
    have h3 : CompleteAt 3 := hIH 3 (by omega)
    set g1 := embBot3 (k + 5) (by omega) AppendixD3.ZX012
    set g3 := embBot3 (k + 5) (by omega) AppendixD3.XZ012
    set sw02 := embBot3 (k + 5) (by omega) AppendixD3.s02
    set s23 := qSwap (k + 5) (k + 2) (by omega)
    set s34 := qSwap (k + 5) (k + 3) (by omega)
    set m2 := embTop (k + 5) (by omega) (qMcZ (k + 4) (by omega))
    set g2 := sw02 * m2 * sw02
    set H4 := qH (k + 5) (k + 4) (by omega)
    have hmcZ4 : (qMcZ (k + 4) (by omega)).evalMat =
        blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then matMcZAnc 1 else 1) :=
      evalMat_qMcZ_blockN (k + 2) 1
    have hs01_3 : embBot3 (k + 5) (by omega) AppendixD3.s01 = s23 := embBot3_s01 (n := k + 5) (by omega)
    have hs12_3 : embBot3 (k + 5) (by omega) AppendixD3.s12 = s34 := embBot3_s12 (n := k + 5) (by omega)
    have hH2_3 : embBot3 (k + 5) (by omega) AppendixD3.H2 = H4 := embBot3_H2 (n := k + 5) (by omega)
    have hH2_4 : embBot3 (k + 4) (by omega) AppendixD3.H2 = qH (k + 4) (k + 3) (by omega) :=
      embBot3_H2 (n := k + 4) (by omega)
    have hs23_top : embTop (k + 5) (by omega) (qSwap (k + 4) (k + 2) (by omega)) = s23 :=
      embTop_qSwap (n := k + 5) (i := k + 2) (by omega) (by omega)
    -- `g2` in `embSkip3`: `g2 = embSkip3 (s_{k+2, k+3} * qMcZ (k + 4) * s_{k+2, k+3})`!
    have hg2_skip3 : g2 = embSkip3 (k + 5) (by omega)
        (qSwap (k + 4) (k + 2) (by omega) * qMcZ (k + 4) (by omega) * qSwap (k + 4) (k + 2) (by omega)) := by
      rw [embSkip3_apply]; simp only [map_mul, hs23_top]
      have hsw : sw02 = s23 * s34 * s23 := by
        rw [show sw02 = embBot3 (k + 5) (by omega) (AppendixD3.s01 * AppendixD3.s12 * AppendixD3.s01) by
          dsimp only [sw02]; rw [← AppendixD3.s02_eq_012]]
        simp only [map_mul, hs01_3, hs12_3]
      change sw02 * m2 * sw02 = s23 * s34 * (s23 * m2 * s23) * (s34 * s23)
      rw [hsw]; simp only [mul_assoc]
    set Xtop_s3 : QCCirc (k + 4) :=
      qSwap (k + 4) (k + 2) (by omega) * embTop (k + 4) (by omega) (qMcXZ (k + 3) (by omega)) *
      qSwap (k + 4) (k + 2) (by omega)
    set Ztop_s3 : QCCirc (k + 4) :=
      qSwap (k + 4) (k + 2) (by omega) * embTop (k + 4) (by omega) (qMcZX (k + 3) (by omega)) *
      qSwap (k + 4) (k + 2) (by omega)
    set Xtop := embSkip3 (k + 5) (by omega) Xtop_s3
    set Ztop := embSkip3 (k + 5) (by omega) Ztop_s3
    have hsw4 : (qSwap (k + 4) (k + 2) (by omega)).evalMat = blockN (k + 2) 2 (fun _ => QMat.matSwap) := by
      have h : qSwap (k + 4) (k + 2) (by omega) = embBot2 (k + 2 + 2) (by omega) q2_swap := by
        unfold qSwap embBot2; rw [sAdj_eq_place]; rfl
      rw [h, evalMat_embBot2_blockN (k + 2) q2_swap]; rfl
    have hH4_bot2 : qH (k + 4) (k + 3) (by omega) = embBot2 (k + 4) (by omega) q2_H1 := by
      rw [← hH2_4]; unfold AppendixD3.H2; exact embBot3_emb12 (by omega) q2_H1
    have hH4_s3 : (qH (k + 4) (k + 3) (by omega)).evalMat =
        blockN (k + 2) 2 (fun _ => QMat.kron (1 : QMat 1) QMat.matH) := by
      rw [hH4_bot2, evalMat_embBot2_blockN (k + 2) q2_H1]; congr 1
    have hXtop_mat : Xtop_s3.evalMat = blockN (k + 2) 2 (fun q =>
        if q.val = 2 ^ (k + 2) - 1 then
          QMat.matSwap * QMat.kron (matMcXZ 0) (1 : QMat 1) * QMat.matSwap
        else 1) := by
      dsimp only [Xtop_s3]; rw [evalMat_mul, evalMat_mul, hsw4]
      have ht := evalMat_embTop_blockN (m := k + 2) (r := 1) (evalMat_qMcXZ_blockN (k + 2) 0)
      rw [QCCirc.cast_rfl] at ht
      rw [ht, blockN_mul, blockN_mul]; congr 1; funext q
      by_cases hq : q.val = 2 ^ (k + 2) - 1
      · simp [hq]
      · simp only [hq, ↓reduceIte, kron_one_one 1 1, mul_one]; exact QMat.matSwap_mul_self
    have hZtop_mat : Ztop_s3.evalMat = blockN (k + 2) 2 (fun q =>
        if q.val = 2 ^ (k + 2) - 1 then
          QMat.matSwap * QMat.kron (matMcZX 0) (1 : QMat 1) * QMat.matSwap
        else 1) := by
      dsimp only [Ztop_s3]; rw [evalMat_mul, evalMat_mul, hsw4]
      have ht := evalMat_embTop_blockN (m := k + 2) (r := 1) (evalMat_qMcZX_blockN (k + 2) 0)
      rw [QCCirc.cast_rfl] at ht
      rw [ht, blockN_mul, blockN_mul]; congr 1; funext q
      by_cases hq : q.val = 2 ^ (k + 2) - 1
      · simp [hq]
      · simp only [hq, ↓reduceIte, kron_one_one 1 1, mul_one]; exact QMat.matSwap_mul_self
    have hH4_skip3 : H4 = embSkip3 (k + 5) (by omega) (qH (k + 4) (k + 3) (by omega)) := by
      have h2' : H4 = embBot2 (k + 5) (by omega) q2_H1 := by
        rw [← hH2_3]; unfold AppendixD3.H2; exact embBot3_emb12 (by omega) q2_H1
      have hsk : embSkip3 (k + 5) (by omega) (embBot2 (k + 4) (by omega) q2_H1) =
          embBot2 (k + 5) (by omega) q2_H1 := embSkip3_embBot2 (n := k + 5) (by omega) q2_H1
      rw [hH4_bot2, h2', hsk]
    have rXs : FunRepresents (kronF 2 idF f1_mcXZ0)
        (QMat.matSwap * QMat.kron (matMcXZ 0) (1 : QMat 1) * QMat.matSwap) :=
      FunRepresents.of_funBeq ((rep_matSwap.mul rep_matMcXZ0_kron).mul rep_matSwap) (by decide)
    have rZs : FunRepresents (kronF 2 idF f1_mcZX0)
        (QMat.matSwap * QMat.kron (matMcZX 0) (1 : QMat 1) * QMat.matSwap) :=
      FunRepresents.of_funBeq ((rep_matSwap.mul rep_matMcZX0_kron).mul rep_matSwap) (by decide)
    have rGs : FunRepresents (kronF 2 idF matZF)
        (QMat.matSwap * matMcZAnc 1 * QMat.matSwap) :=
      FunRepresents.of_funBeq ((rep_matSwap.mul rep_matMcZAnc1).mul rep_matSwap) (by decide)
    have rH1 : FunRepresents f2_H1 (QMat.kron (1 : QMat 1) QMat.matH) := by
      simpa [f2_H1] using FunRepresents.kron (FunRepresents.one (2 ^ 1)) rep_matH
    -- 1. `Xtop * Ztop = 1` and `Ztop * Xtop = 1`:
    have hXZ_inv : Xtop * Ztop = 1 := by
      rw [show Xtop * Ztop = embSkip3 (k + 5) (by omega) (Xtop_s3 * Ztop_s3) from (map_mul _ _ _).symm]
      rw [← map_one (embSkip3 (k + 5) (by omega))]; congr 1
      apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
        (by rw [evalMat_mul, hXtop_mat, hZtop_mat, blockN_mul])
        (by rw [evalMat_one, ← blockN_one (k + 2) 2])
      intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
      · simp only [hq, ↓reduceIte]
        exact FunRepresents.eq_of_funBeq (rXs.mul rZs) (FunRepresents.one (2 ^ 2)) (by decide)
      · simp [hq]
    have hZX_inv : Ztop * Xtop = 1 := by
      rw [show Ztop * Xtop = embSkip3 (k + 5) (by omega) (Ztop_s3 * Xtop_s3) from (map_mul _ _ _).symm]
      rw [← map_one (embSkip3 (k + 5) (by omega))]; congr 1
      apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
        (by rw [evalMat_mul, hZtop_mat, hXtop_mat, blockN_mul])
        (by rw [evalMat_one, ← blockN_one (k + 2) 2])
      intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
      · simp only [hq, ↓reduceIte]
        exact FunRepresents.eq_of_funBeq (rZs.mul rXs) (FunRepresents.one (2 ^ 2)) (by decide)
      · simp [hq]
    -- 2. Generalization of `AppendixD4.eq151`: `Xtop * g3 = g3 * Xtop`!
    have hX_g3 : Xtop * g3 = g3 * Xtop := eq285_X_g3 k hIH
    have hZ_g3 : Ztop * g3 = g3 * Ztop := by
      calc Ztop * g3 = Ztop * g3 * (Xtop * Ztop) := by rw [hXZ_inv, mul_one]
        _ = Ztop * (g3 * Xtop) * Ztop := by simp only [mul_assoc]
        _ = (Ztop * Xtop) * g3 * Ztop := by rw [← hX_g3]; simp only [mul_assoc]
        _ = g3 * Ztop := by rw [hZX_inv, one_mul]
    have hZ_g1 : Ztop * g1 = g1 * Ztop := by
      have h117 : g1 * g3 = 1 := by
        simp only [g1, g3, ← map_mul, AppendixD3.eq117, map_one]
      have h118 : g3 * g1 = 1 := by
        simp only [g1, g3, ← map_mul, AppendixD3.eq118, map_one]
      calc Ztop * g1 = (g1 * g3) * Ztop * g1 := by rw [h117, one_mul]
        _ = g1 * (g3 * Ztop) * g1 := by simp only [mul_assoc]
        _ = g1 * Ztop * (g3 * g1) := by rw [← hZ_g3]; simp only [mul_assoc]
        _ = g1 * Ztop := by rw [h118, mul_one]
    -- 3. 3-qubit `g1 * H4 = H4 * g3` and `g3 * H4 = H4 * g1`:
    have hg1_H : g1 * H4 = H4 * g3 := by
      rw [← hH2_3]; simp only [g1, g3, ← map_mul]; congr 1
      exact AppendixD4.eq3_of_rep h3
        (AppendixD4.rep_q3_mul AppendixD4.rep_q3_ZX (AppendixD4.rep_q3_emb12 rep_q2_H1))
        (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_emb12 rep_q2_H1) AppendixD4.rep_q3_XZ) (by decide)
    have hg3_H : g3 * H4 = H4 * g1 := by
      rw [← hH2_3]; simp only [g1, g3, ← map_mul]; congr 1
      exact AppendixD4.eq3_of_rep h3
        (AppendixD4.rep_q3_mul AppendixD4.rep_q3_XZ (AppendixD4.rep_q3_emb12 rep_q2_H1))
        (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_emb12 rep_q2_H1) AppendixD4.rep_q3_ZX) (by decide)
    -- 4. Relations between `g2`, `H4`, `Xtop`, `Ztop` (all in `embSkip3`, 1 line each by `hIH (k + 4)`!):
    have hg2_mat : (qSwap (k + 4) (k + 2) (by omega) * qMcZ (k + 4) (by omega) *
        qSwap (k + 4) (k + 2) (by omega)).evalMat =
        blockN (k + 2) 2 (fun q => if q.val = 2 ^ (k + 2) - 1 then
          QMat.matSwap * matMcZAnc 1 * QMat.matSwap else 1) := by
      rw [evalMat_mul, evalMat_mul, hsw4, hmcZ4, blockN_mul, blockN_mul]
      congr 1; funext q
      by_cases hq : q.val = 2 ^ (k + 2) - 1
      · simp [hq]
      · simp only [hq, ↓reduceIte, mul_one]; exact QMat.matSwap_mul_self
    have hg2_H1 : g2 * H4 = H4 * g2 * Ztop := by
      rw [hg2_skip3, hH4_skip3]; change _ = _ * embSkip3 (k + 5) (by omega) Ztop_s3
      simp only [← map_mul]; congr 1
      apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
        (by rw [evalMat_mul, hg2_mat, hH4_s3, blockN_mul])
        (by rw [evalMat_mul, evalMat_mul, hH4_s3, hg2_mat, hZtop_mat, blockN_mul, blockN_mul])
      intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
      · simp only [hq, ↓reduceIte]
        exact FunRepresents.eq_of_funBeq (rGs.mul rH1) ((rH1.mul rGs).mul rZs) (by decide)
      · simp [hq]
    have hg2_H2 : g2 * H4 = H4 * Xtop * g2 := by
      rw [hg2_skip3, hH4_skip3]; change _ = _ * embSkip3 (k + 5) (by omega) Xtop_s3 * _
      simp only [← map_mul]; congr 1
      apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
        (by rw [evalMat_mul, hg2_mat, hH4_s3, blockN_mul])
        (by rw [evalMat_mul, evalMat_mul, hH4_s3, hXtop_mat, hg2_mat, blockN_mul, blockN_mul])
      intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
      · simp only [hq, ↓reduceIte]
        exact FunRepresents.eq_of_funBeq (rGs.mul rH1) ((rH1.mul rXs).mul rGs) (by decide)
      · simp [hq]
    have hXg2 : Xtop * g2 = g2 * Ztop := by
      rw [hg2_skip3]; change embSkip3 (k + 5) (by omega) Xtop_s3 * _ = _ * embSkip3 (k + 5) (by omega) Ztop_s3
      simp only [← map_mul]; congr 1
      apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
        (by rw [evalMat_mul, hXtop_mat, hg2_mat, blockN_mul])
        (by rw [evalMat_mul, hg2_mat, hZtop_mat, blockN_mul])
      intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
      · simp only [hq, ↓reduceIte]
        exact FunRepresents.eq_of_funBeq (rXs.mul rGs) (rGs.mul rZs) (by decide)
      · simp [hq]
    have hZg2 : Ztop * g2 = g2 * Xtop := by
      rw [hg2_skip3]; change embSkip3 (k + 5) (by omega) Ztop_s3 * _ = _ * embSkip3 (k + 5) (by omega) Xtop_s3
      simp only [← map_mul]; congr 1
      apply eq_of_blockN hIH (m := k + 2) (r := 2) (by omega)
        (by rw [evalMat_mul, hZtop_mat, hg2_mat, blockN_mul])
        (by rw [evalMat_mul, hg2_mat, hXtop_mat, blockN_mul])
      intro q; by_cases hq : q.val = 2 ^ (k + 2) - 1
      · simp only [hq, ↓reduceIte]
        exact FunRepresents.eq_of_funBeq (rZs.mul rGs) (rGs.mul rXs) (by decide)
      · simp [hq]
    -- 5. `g2 * g1 * g2 * g3 = g2 * g3 * g2 * g1`:
    have hswap : g2 * g1 * g2 * g3 = g2 * g3 * g2 * g1 := by
      have h := qMcZ_unfold_alt (k + 5) (by omega) hIH
      dsimp only at h; rw [qMcZ_unfold (k + 5) (by omega)] at h; exact h
    -- 6. Final 10-line `calc` (identical to `AppendixD4.eq155`)!
    rw [qMcZ_unfold (k + 5) (by omega)]
    calc g2 * g3 * g2 * g1 * H4
        = g2 * g3 * (g2 * H4) * g3 := by rw [mul_assoc, hg1_H]; simp only [mul_assoc]
      _ = g2 * (g3 * H4) * g2 * (Ztop * g3) := by rw [hg2_H1]; simp only [mul_assoc]
      _ = (g2 * H4) * g1 * g2 * g3 * Ztop := by rw [hg3_H, hZ_g3]; simp only [mul_assoc]
      _ = H4 * (Xtop * g2) * g1 * g2 * g3 * Ztop := by rw [hg2_H2]; simp only [mul_assoc]
      _ = H4 * g2 * (Ztop * g1) * g2 * g3 * Ztop := by rw [hXg2]; simp only [mul_assoc]
      _ = H4 * g2 * g1 * (Ztop * g2) * g3 * Ztop := by rw [hZ_g1]; simp only [mul_assoc]
      _ = H4 * g2 * g1 * g2 * (Xtop * g3) * Ztop := by rw [hZg2]; simp only [mul_assoc]
      _ = H4 * g2 * g1 * g2 * g3 * (Xtop * Ztop) := by rw [hX_g3]; simp only [mul_assoc]
      _ = H4 * (g2 * g1 * g2 * g3) := by rw [hXZ_inv, mul_one]; simp only [mul_assoc]
      _ = H4 * (g2 * g3 * g2 * g1) := by rw [hswap]

/-- **Equation `(273)_n`** (`n ≥ 4`): `qMcZ n` commutes with `qCZ n (n - 2)`.
Exact generalization of `AppendixD4.eq159` + `eq275`! -/
theorem eq273 (n : ℕ) (hn : 4 ≤ n) (hIH : ∀ m < n, CompleteAt m) :
    qMcZ n (by omega) * qCZ n (n - 2) (by omega) = qCZ n (n - 2) (by omega) * qMcZ n (by omega) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  change qMcZ (m + 4) (by omega) * qCZ (m + 4) (m + 2) (by omega) =
    qCZ (m + 4) (m + 2) (by omega) * qMcZ (m + 4) (by omega)
  have h3 : CompleteAt 3 := hIH 3 (by omega)
  set g1 := embBot3 (m + 4) (by omega) AppendixD3.ZX012
  set g3 := embBot3 (m + 4) (by omega) AppendixD3.XZ012
  set sw02 := embBot3 (m + 4) (by omega) AppendixD3.s02
  set m2 := embTop (m + 4) (by omega) (qMcZ (m + 3) (by omega))
  set g2 := sw02 * m2 * sw02
  set Zlast := qZ (m + 4) (m + 3) (by omega)
  set CZ_tw := embBot3 (m + 4) (by omega) (AppendixD3.emb02 q2_CZ_tw)
  set CZ02 := embBot3 (m + 4) (by omega) AppendixD3.CZ02
  have hmcZ3 : (qMcZ (m + 3) (by omega)).evalMat =
      blockN (m + 1) 2 (fun q => if q.val = 2 ^ (m + 1) - 1 then matMcZAnc 1 else 1) :=
    evalMat_qMcZ_blockN (m + 1) 1
  have hs01_3 : embBot3 (m + 4) (by omega) AppendixD3.s01 = qSwap (m + 4) (m + 1) (by omega) :=
    embBot3_s01 (n := m + 4) (by omega)
  have hs12_3 : embBot3 (m + 4) (by omega) AppendixD3.s12 = qSwap (m + 4) (m + 2) (by omega) :=
    embBot3_s12 (n := m + 4) (by omega)
  have hcz01_3 : embBot3 (m + 4) (by omega) AppendixD3.CZ01 = qCZ (m + 4) (m + 1) (by omega) :=
    embBot3_CZ01 (n := m + 4) (by omega)
  have hcz12_3 : embBot3 (m + 4) (by omega) AppendixD3.CZ12 = qCZ (m + 4) (m + 2) (by omega) :=
    embBot3_CZ12 (n := m + 4) (by omega)
  have hZ2_3 : embBot3 (m + 4) (by omega) AppendixD3.Z2 = Zlast :=
    embBot3_Z2 (n := m + 4) (by omega)
  have htop_cz : embTop (m + 4) (by omega) (qCZ (m + 3) (m + 1) (by omega)) =
      qCZ (m + 4) (m + 1) (by omega) :=
    embTop_qCZ (n := m + 4) (i := m + 1) (by omega) (by omega)
  have htop_z : embTop (m + 4) (by omega) (qZ (m + 3) (m + 1) (by omega)) =
      qZ (m + 4) (m + 1) (by omega) :=
    embTop_qZ (n := m + 4) (i := m + 1) (by omega) (by omega)
  have htw_g3 : CZ_tw * g3 = g3 * CZ_tw := by
    simp only [CZ_tw, g3, ← map_mul]; congr 1
    rw [AppendixD3.CZW02_eq]; exact Quotient.sound qc_CZ_W02_comm_mcXZ2
  have htw_g1 : CZ_tw * g1 = g1 * CZ_tw := by
    have h117 : g1 * g3 = 1 := by simp only [g1, g3, ← map_mul, AppendixD3.eq117, map_one]
    have h118 : g3 * g1 = 1 := by simp only [g1, g3, ← map_mul, AppendixD3.eq118, map_one]
    calc CZ_tw * g1 = (g1 * g3) * CZ_tw * g1 := by rw [h117, one_mul]
      _ = g1 * (g3 * CZ_tw) * g1 := by simp only [mul_assoc]
      _ = g1 * CZ_tw * (g3 * g1) := by rw [← htw_g3]; simp only [mul_assoc]
      _ = g1 * CZ_tw := by rw [h118, mul_one]
  have htw_g2 : CZ_tw * g2 = g2 * CZ_tw := by
    have hsw_sq : sw02 * sw02 = 1 := by simp only [sw02, ← map_mul, AppendixD3.s02_sq, map_one]
    have hCZ02_eq : CZ02 = qSwap (m + 4) (m + 2) (by omega) * qCZ (m + 4) (m + 1) (by omega) *
        qSwap (m + 4) (m + 2) (by omega) := by
      rw [← hs12_3, ← hcz01_3]; simp only [CZ02, ← map_mul]; rfl
    have hm2_CZ01 : m2 * qCZ (m + 4) (m + 1) (by omega) = qCZ (m + 4) (m + 1) (by omega) * m2 := by
      rw [← htop_cz]; simp only [m2, ← map_mul]; congr 1
      have hq : qCZ (m + 3) (m + 1) (by omega) = embBot2 (m + 1 + 2) (by omega) q2_CZ := rfl
      apply eq_of_blockN hIH (m := m + 1) (r := 2) (by omega)
        (by rw [evalMat_mul, hmcZ3, hq, evalMat_embBot2_blockN (m + 1) q2_CZ, blockN_mul])
        (by rw [evalMat_mul, hq, evalMat_embBot2_blockN (m + 1) q2_CZ, hmcZ3, blockN_mul])
      intro q; by_cases hq' : q.val = 2 ^ (m + 1) - 1
      · simp only [hq', ↓reduceIte]
        exact FunRepresents.eq_of_funBeq (rep_matMcZAnc1.mul rep_q2_CZ) (rep_q2_CZ.mul rep_matMcZAnc1) (by decide)
      · simp [hq']
    have hqZ_bot2 : qZ (m + 3) (m + 1) (by omega) = embBot2 (m + 1 + 2) (by omega) q2_Z0 := by
      unfold qZ embBot2 q2_Z0
      rw [placeHom_of, placeHom_of, of_eq_iff]; unfold place
      have h1 : m + 3 - (m + 1) - 1 = 1 := by omega
      have h2' : m + 1 + 2 - (m + 1 + 2 - 2) - 2 = 0 := by omega
      have h3' : m + 1 + 2 - 2 = m + 1 := by omega
      rw [h1, h2', h3']
      have he : HasType (idN (m + 1)) (m + 1) := hasType_idN (m + 1)
      have h0 : PROPEqv ((m + 1 + 1) + 1) (.par (.par (idN (m + 1)) .Z) (idN 1))
          (.par (.par (idN (m + 1)) .Z) .id1) :=
        .par_cong (n1 := m + 1 + 1) (n2 := 1) (.refl (.par he .Z)) (.empty_left .id1)
      have hA : PROPEqv (m + 3) (.par (.par (idN (m + 1)) .Z) .id1)
          (.par (idN (m + 1)) (.par .Z .id1)) :=
        .par_assoc (n1 := m + 1) (n2 := 1) (n3 := 1) he .Z .id1
      have hB : PROPEqv ((m + 1) + (1 + 1)) (.par (idN (m + 1)) (.par .Z .id1))
          (.par (.par (idN (m + 1)) (.par .Z .id1)) .empty) :=
        .symm (.empty_right (n := (m + 1) + (1 + 1)) (.par he (.par .Z .id1)))
      exact .prop (.trans h0 (.trans hA hB))
    have hm2_Z0 : m2 * qZ (m + 4) (m + 1) (by omega) = qZ (m + 4) (m + 1) (by omega) * m2 := by
      rw [← htop_z]; simp only [m2, ← map_mul]; congr 1
      apply eq_of_blockN hIH (m := m + 1) (r := 2) (by omega)
        (by rw [evalMat_mul, hmcZ3, hqZ_bot2, evalMat_embBot2_blockN (m + 1) q2_Z0, blockN_mul])
        (by rw [evalMat_mul, hqZ_bot2, evalMat_embBot2_blockN (m + 1) q2_Z0, hmcZ3, blockN_mul])
      intro q; by_cases hq' : q.val = 2 ^ (m + 1) - 1
      · simp only [hq', ↓reduceIte]
        exact FunRepresents.eq_of_funBeq (rep_matMcZAnc1.mul rep_q2_Z0) (rep_q2_Z0.mul rep_matMcZAnc1) (by decide)
      · simp [hq']
    have hm2_CZ02 : m2 * CZ02 = CZ02 * m2 := by
      rw [hCZ02_eq]
      have h274 : qSwap (m + 4) (m + 2) (by omega) * m2 * qSwap (m + 4) (m + 2) (by omega) = m2 :=
        eq274 (m + 4) (by omega) hIH
      set s := qSwap (m + 4) (m + 2) (by omega)
      have hs2 : s * s = 1 := qSwap_sq (by omega)
      calc m2 * (s * qCZ (m + 4) (m + 1) (by omega) * s)
          = (s * m2 * s) * (s * qCZ (m + 4) (m + 1) (by omega) * s) := by rw [h274]
        _ = s * (m2 * qCZ (m + 4) (m + 1) (by omega)) * s := by
              calc _ = s * m2 * (s * s) * qCZ (m + 4) (m + 1) (by omega) * s := by simp only [mul_assoc]
                _ = _ := by rw [hs2, mul_one]; simp only [mul_assoc]
        _ = s * (qCZ (m + 4) (m + 1) (by omega) * m2) * s := by rw [hm2_CZ01]
        _ = s * qCZ (m + 4) (m + 1) (by omega) * (s * s) * m2 * s := by rw [hs2, mul_one]; simp only [mul_assoc]
        _ = (s * qCZ (m + 4) (m + 1) (by omega) * s) * (s * m2 * s) := by simp only [mul_assoc]
        _ = (s * qCZ (m + 4) (m + 1) (by omega) * s) * m2 := by rw [h274]
    have hsw_tw : sw02 * CZ_tw * sw02 = qZ (m + 4) (m + 1) (by omega) * CZ02 := by
      have hZ0 : qZ (m + 4) (m + 1) (by omega) = embBot3 (m + 4) (by omega) AppendixD3.Z0 := by
        rw [← htop_z, hqZ_bot2]
        unfold embTop embBot2 embBot3 AppendixD3.Z0 AppendixD3.emb01
        change placeHom (m + 4) 0 (m + 3) (by omega) (placeHom (m + 3) (m + 1) 2 (by omega) q2_Z0) =
          placeHom (m + 4) (m + 1) 3 (by omega) (placeHom 3 0 2 (by omega) q2_Z0)
        rw [placeHom_comp, placeHom_comp]
        exact congrFun (congrArg DFunLike.coe
          (placeHom_congr_k (n := m + 4) (by omega) (by omega) (by omega))) q2_Z0
      rw [hZ0]; simp only [sw02, CZ_tw, CZ02, ← map_mul]; congr 1
      exact AppendixD4.eq3_of_rep h3
        (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_mul rep_q3_s02
          (AppendixD4.rep_q3_emb02 rep_q2_CZ_tw)) rep_q3_s02)
        (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_emb01 rep_q2_Z0)
          (AppendixD4.rep_q3_emb02 rep_q2_CZ)) (by decide)
    have hm2_swtw : (sw02 * CZ_tw * sw02) * m2 = m2 * (sw02 * CZ_tw * sw02) := by
      rw [hsw_tw]; exact Commute.mul_left hm2_Z0.symm hm2_CZ02.symm
    calc CZ_tw * g2 = sw02 * ((sw02 * CZ_tw * sw02) * m2) * sw02 := by
            calc CZ_tw * (sw02 * m2 * sw02) = (sw02 * sw02) * CZ_tw * sw02 * m2 * sw02 := by
                    rw [hsw_sq, one_mul]; simp only [mul_assoc]
              _ = sw02 * ((sw02 * CZ_tw * sw02) * m2) * sw02 := by simp only [mul_assoc]
      _ = sw02 * (m2 * (sw02 * CZ_tw * sw02)) * sw02 := by rw [hm2_swtw]
      _ = g2 * CZ_tw := by
            calc sw02 * (m2 * (sw02 * CZ_tw * sw02)) * sw02
                = sw02 * m2 * sw02 * CZ_tw * (sw02 * sw02) := by simp only [mul_assoc]
              _ = g2 * CZ_tw := by rw [hsw_sq, mul_one]
  have htw_mcZ : qMcZ (m + 4) (by omega) * CZ_tw = CZ_tw * qMcZ (m + 4) (by omega) := by
    rw [qMcZ_unfold (m + 4) (by omega)]
    exact (((Commute.mul_left htw_g2.symm htw_g3.symm).mul_left htw_g2.symm).mul_left htw_g1.symm)
  have hCZ02_from_tw : CZ02 = Zlast * CZ_tw := by
    rw [← hZ2_3]; simp only [CZ02, CZ_tw, ← map_mul]; congr 1
    exact AppendixD4.eq3_of_rep h3 (AppendixD4.rep_q3_emb02 rep_q2_CZ)
      (AppendixD4.rep_q3_mul (AppendixD4.rep_q3_emb12 rep_q2_Z1) (AppendixD4.rep_q3_emb02 rep_q2_CZ_tw)) (by decide)
  have hmcZ_CZ02 : qMcZ (m + 4) (by omega) * CZ02 = CZ02 * qMcZ (m + 4) (by omega) := by
    rw [hCZ02_from_tw]
    exact Commute.mul_right (qMcZ_comm_last_Z (m + 4) (by omega)) htw_mcZ
  -- Conjugate by `s_{m+1, m+2}` using `eq275`!
  set s := qSwap (m + 4) (m + 1) (by omega)
  have hs2 : s * s = 1 := qSwap_sq (by omega)
  have h275 : s * qMcZ (m + 4) (by omega) * s = qMcZ (m + 4) (by omega) := eq275 (m + 4) (by omega) hIH
  have hs_CZ : s * CZ02 * s = qCZ (m + 4) (m + 2) (by omega) := by
    rw [← hs01_3, ← hcz12_3]; simp only [CZ02, ← map_mul]; congr 1
    exact AppendixD3.s01_conj_emb02 q2_CZ
  calc qMcZ (m + 4) (by omega) * qCZ (m + 4) (m + 2) (by omega)
      = (s * qMcZ (m + 4) (by omega) * s) * (s * CZ02 * s) := by rw [h275, hs_CZ]
    _ = s * (qMcZ (m + 4) (by omega) * CZ02) * s := by
          calc _ = s * qMcZ (m + 4) (by omega) * (s * s) * CZ02 * s := by simp only [mul_assoc]
            _ = _ := by rw [hs2, mul_one]; simp only [mul_assoc]
    _ = s * (CZ02 * qMcZ (m + 4) (by omega)) * s := by rw [hmcZ_CZ02]
    _ = s * CZ02 * (s * s) * qMcZ (m + 4) (by omega) * s := by rw [hs2, mul_one]; simp only [mul_assoc]
    _ = (s * CZ02 * s) * (s * qMcZ (m + 4) (by omega) * s) := by simp only [mul_assoc]
    _ = qCZ (m + 4) (m + 2) (by omega) * qMcZ (m + 4) (by omega) := by rw [hs_CZ, h275]

end AppendixDGeneral2

end Circ

end RealCliffordCH

end



