# Appendix Formalization Progress & Continuation Notes

**Repository**: `/home/ccomfort/Documents/git/real_clifford_ch` (Lean `v4.36.0` + Mathlib `v4.36.0`)  
**Paper**: Alexandre Clément, *A Complete Equational Theory for Real-Clifford+CH Quantum Circuits* (LICS 2026 / full 277-page arXiv version `arXiv:2602.06644`, Appendices A–E, Equations `(1)–(361)`).  
**Updated**: 2026-12-01

---

## 1. Completed & Lean-Kernel-Verified Modules (ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, ZERO compiler warnings)

All algebraic appendices of the paper are now **100% proved** with **zero internal algebraic hypotheses remaining** in `CompletenessHypotheses` (reduced from 7 fields → 3 fields: only the externally cited Theorem 4.4 of Fang–Heunen–Kaarsgaard [17] and the two circuit-decoding lemmas `lemma_8_6`, `lemma_8_8`).

### Phase 1 — Algebraic Appendices (100% Complete)

1. **`RealCliffordCH/Algebraic/EquationalG.lean`** + **`RealCliffordCH/Algebraic/AppendixA2.lean`** — **BUILT & VERIFIED (0 errors, 0 warnings)**
   - Complete, unconditional proof of **Appendix A.2 (Lemma A.1 & Proposition 4.8)** in every dimension `N : ℕ`:
     - Disjoint commutation derivations `derives_b2`, `derives_b3`, `derives_b5` without any `b*` axioms.
     - Full symmetric-group permutation invariance `eqv_permWord (σ : Equiv.Perm (Fin N))` on `EqvFig7`.
     - Lifted commutation & phase laws `derives_b1`, `derives_b4`, `derives_b6`, `derives_d1`, plus `derives_d3` (from `d3_star`) and `derives_d4` (from `d4_star`).
     - **`lemma_A_1 : EqvFig6 w1 w2 → EqvFig7 w1 w2`**, **`proposition_4_8_equiv`**, and **`proposition_4_8_complete`**.
   - `AppendixA2.lean` deduplicated into a clean re-export facade preserving `RealCliffordCH.GenG.EqvFig7.AppendixA2`.

2. **`RealCliffordCH/Algebraic/EquationalP.lean`** + **`RealCliffordCH/Algebraic/AppendixE1.lean`** — **BUILT & VERIFIED (0 errors, 0 warnings)**
   - **Appendix A.3 (Reidemeister–Schreier)**: unconditional `rs_complete_P`.
   - **Appendix E.1 (`Σ_{a,b,c,d}`, `Σ'_{a,b,c,d}`)** & **Appendix A.4.1 (`W_1`, `W_2`)**:
     - Explicit, computable, `XX`-only even-length permutation words `canonSigma` and `canonSigma'` (`canonSigma_hasNoHH`, `canonSigma'_hasNoHH`), proved semantically sound for ALL `n ≥ 3`.
     - Explicit `canonW1`, `canonW2 := canonW1` (`canonW1_sound`, `canonW2_sound`).
     - **`canonFig8Macros (n : ℕ) (hn : 3 ≤ n) : Fig8Macros n hn`** — wired directly into `GeneralCompleteness.lean` (eliminating `fig8_macros`).
   - **Appendix A.4.2 foundations (`EqvFig8` strong inductions)**:
     - `negNeg_invol`, `negNeg_comm`, `negNeg_split`, `negX_adj_invol_rev`, `negX_symm_fst`, `negX_symm_snd`, `negNeg_absorb_negX`, `negNeg_comm_negX_adj`, `genH0132_invol`.
     - Full strong induction on `c - a` proving `negX_pair_invol_both_lt`, `negX_sq_lt`, `negX_any_invol_pair`, `negX_any_sq`, `negNeg_negX_flip`, `negX_symm_all`, `XX_symm_snd`.

3. **`RealCliffordCH/Algebraic/AppendixA4.lean`** (2,966 LOC) + **`RealCliffordCH/Algebraic/AppendixA4Complete.lean`** (4,466 LOC) — **BUILT & VERIFIED (0 errors, 0 warnings)** — **Full Appendix A.4.2 / Theorem 4.10**
   - **`AppendixA4.lean`**:
     - Unconditional **`zx_complete`**: Figure 8 (`EqvFig8`) is complete on the entire signed even-permutation subgroup (`HH`-free words in `𝒫_{2^n}^*`).
     - Full `HH` algebra in `EqvFig8`: `H0132_comm_of_eval_comm`, `ZX_conj_H0132`, `HH_symm_distinct`, `HH_sq_distinct`, `exists_even_perm_6`, **`HH_merge_all`** (`[HH a b c d, HH c d e f] ≈ [HH a b e f]` for all `a≠b, c≠d, e≠f`), **`HH_inv_all`**, `HH_comm_HH_disjoint`, `HH_comm_ZX_of_eval_comm`, `HH_comm_negNeg_disjoint`.
   - **`AppendixA4Complete.lean`**:
     - Quotient group `Q hn := Quotient (eqvFig8Setoid hn)` (`Group` instance) with universal conjugation, flip, and disjoint commutation laws.
     - Well-defined involutive group automorphisms **`αZ : Q hn →* Q hn`** (conjugation by `(-1)_[0]`) and **`αH : Q hn →* Q hn`** (conjugation by `H_[0,1]`), verified against all 27 axioms `(20)–(46)` of Figure 8, plus master crossed-product relation **`αH_αZ_comm : αH (αZ q) = c * αZ (αH q) * c⁻¹`**.
     - Explicit index-4 Schreier crossed-product group extension `GExt hn = Q hn × Bool × Bool` (`Group` instance with verified 2-cocycle associativity `coc_assoc` and twisted composition `act_comp`).
     - Monoid homomorphism **`φ : WordG (2^n) → GExt hn`** with `φ_embed`, even-permutation equivariance `φ_conj_permWord`, and **`φ_eqvFig7`** (all 12 Figure 7 axioms, including `(d3*)` from Eq `(45)` and `(d4*)` from Eq `(46)`).
     - **`theorem_4_10_completeness_fig8`**: unconditional reduction of Figure 8 completeness for `𝒫_{2^n}^*` (`n ≥ 3`) directly to external Theorem 4.4 (`GenG.CompletenessFig6 (2 ^ n)`), wired into `GeneralCompleteness.lean` (eliminating `fig8_complete`).

### Phase 2 — Encoding Soundness & 0/1/2-Qubit Completeness (100% Complete)

4. **`RealCliffordCH/Completeness/Encoding.lean`** — **BUILT & VERIFIED (0 errors, 0 warnings)**
   - Fixed duplicate-declaration corruption and verified unconditional **`Enkl_sound`** and **`En_sound : ∀ n, 3 ≤ n → EnSoundAt n`** (exact Gray-code semantic preservation of `En` for all `n ≥ 3`), wired directly into `GeneralCompleteness.lean` (eliminating `en_sound`).

5. **`RealCliffordCH/Circuits/AppendixB.lean`** (1,394 LOC) & **`RealCliffordCH/Completeness/AppendixC2.lean`** (943 LOC) — **BUILT & VERIFIED (0 errors, 0 warnings)**
   - Complete 2-qubit string-diagram calculus (Appendices B.1 & B.2) and unconditional proof of **`AppendixC2.lemma_7_5`** and **`two_qubit_completeness_from_fig6`**, wired directly into `GeneralCompleteness.lean` (eliminating `lemma_7_5`).

6. **`RealCliffordCH/Circuits/AppendixD.lean`** (1,182 LOC) — **BUILT & VERIFIED (0 errors, 0 warnings)**
   - Appendix D.2 (3-qubit derived equations from Eqs `(12)–(18)`, including `qc_yang_baxter_swap`, complete 3-qubit `mcZX2`/`mcXZ2` algebra, and `qc_mcXZ2_conj_id2_Z`).
   - Appendix D.5–D.8 partial laws: unconditional **`qc_mcZ_anc_comm_last_Z`** for ALL `k : ℕ`, base cases `qc_mcZ_anc_invol_{0,1,2}`, `qc_mcH_anc_invol_{0,1}`, `qc_mcZX_mcXZ_inv_{0,1,2}`, `qc_mcZ_anc_swap_ctrl_2`, `qc_mcZ_anc_merge_ctrl_{0,1}`, and general structural reductions `qc_mcZX_mcXZ_inv_of_mcZ_invol`, `qc_mcH_anc_invol_of_mcZ_PP`, `qc_mcZ_anc_swap_ctrl_lift`.

7. **Appendix D.1–D.6 General Multi-Controlled Gate Laws (7 modules, 10,414 LOC)** — **BUILT & VERIFIED (0 errors, 0 warnings, 0 `sorry`)**
   - **`RealCliffordCH/Circuits/WireRouting.lean`** (817 LOC): `QCCirc n` quotient group, `placeHom`, adjacent swaps `sAdj`, braid/commutation algebra, wire routing.
   - **`RealCliffordCH/Circuits/AppendixD3.lean`** (2,057 LOC): full Appendix D.2 3-qubit derived laws (`eq117`–`eq147`, including Yang–Baxter `eq130` for `PP` and `eq146`/`eq147`).
   - **`RealCliffordCH/Circuits/AppendixD4.lean`** (1,214 LOC): 4-qubit laws (`eq246`, `eq150`–`eq171`, `mcZ_anc 3` and `mcH_anc 2` involutions, control symmetries, and merges).
   - **`RealCliffordCH/Circuits/AppendixDGeneral.lean`** (1,385 LOC) + **`AppendixDGeneral2.lean`** (1,810 LOC): `blockN`, `qMcZ_unfold`/`qMcZ_unfold_alt`, `qMcH_unfold`, `eq272`–`eq280`, `eq285`.
   - **`RealCliffordCH/Circuits/AppendixDGeneral3.lean`** (1,724 LOC): `eq293`–`eq298`, `eq306`, full control symmetry **`eq307`** (`qMcZ`) and **`eq313`** (`qMcH`), and full involutions **`eq311`** (`qMcZ n ^ 2 = 1`) and **`eq312`** (`qMcH n ^ 2 = 1`) for all `n`.
   - **`RealCliffordCH/Circuits/AppendixDGeneral4.lean`** (1,414 LOC): **`eq301`**, full positive/negative control merges **`eq309`** (`qMcZ`) and **`eq310`** (`qMcH`), and general ancilla-wire commutation **`eq308_one` / `eq308`** (`qMcZ`) and **`eq314_one` / `eq314`** (`qMcH`) for all `N ≥ n ≥ 2`.

---

## 2. Remaining Work (Appendix D.7–D.9, Decoding Soundness Appendix E, & Cited Theorem 4.4)

Only **2 internal hypotheses** remain in `CompletenessHypotheses` (plus the single external citation `fig6_complete` = Theorem 4.4 of Fang–Heunen–Kaarsgaard [17]):

1. **Appendix D.7–D.9 (Remaining Multi-Controlled Commutation & `ZX`/`XZ` Laws, Eqs `(315)–(317)` & `(333)–(360)`)**:
   - 4-qubit base cases (`eq181`, `eq190`, `eq195`, `eq203`, `eq204`) from `CompleteAt 3`.
   - General commutation laws `(335)–(345)` and `ZX`/`XZ` laws `(333)–(334)`, `(346)–(360)` for all `n`.

2. **Appendices E.2–E.5 (`lemma_8_6` and `lemma_8_8`)**:
   - **Lemma 8.4** (Appendix E.2): Gray-code adjacent-pair telescoping of `DnNegNeg` to `placeMc1 ... (mcZ_anc (n - 1))`.
   - **Lemma 8.5** (Appendix E.3): `DnNegX` on Gray-adjacent `(x0y, x1y)` → `placeMc1 ... (mcXZ/mcZX (n - 1))`.
   - **Lemma 8.6** (Appendix E.4): `QC ⊢ D(E_{k,l}(c)) = id_k ⊗ c ⊗ id_l` by induction on `c` using Lemmas 8.4, 8.5, and `eq309`/`eq310`.
   - **Lemma 8.8** (Appendix E.5): `EqvFig8 w1 w2 → QCEqv n (Dn w1) (Dn w2)` across all 27 Figure 8 equation schemas `(20)–(46)`.

3. **External Cited Result (`fig6_complete`, Theorem 4.4 of Fang–Heunen–Kaarsgaard [17])**:
   - Formalize `∀ N ≥ 2, GenG.CompletenessFig6 N` to make `theorem_8_9_completeness` and `sound_and_complete_iff` completely unconditional.
