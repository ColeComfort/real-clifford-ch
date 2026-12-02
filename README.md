# RealCliffordCH — Lean 4 Formalization of *A Complete Equational Theory for Real-Clifford+CH Quantum Circuits*

Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization and companion Python algebraic/string-diagram parsers for:

> **Alexandre Clément**, *A Complete Equational Theory for Real-Clifford+CH Quantum Circuits*,  
> 41st Annual Symposium on Logic in Computer Science (LICS 2026), Article No. 28, pp. 28:1–28:26 (`DOI: 10.4230/LIPIcs.LICS.2026.28`).  
> Full arXiv version (277 pages, Appendices A–E, Equations `(1)–(361)`): <https://arxiv.org/abs/2602.06644>.

---

## Guarantees & Audit Status

- **Zero `sorry`s**, **zero `admit`s**, **zero `native_decide`**, **zero custom `axiom` declarations**, and **zero compiler warnings** across all **36 Lean 4 modules** (6,494 Lake build jobs).
- Verified by [`RealCliffordCH/Audit.lean`](RealCliffordCH/Audit.lean) (`#print axioms` on **89** main theorems): every theorem depends **only** on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Kernel-checked exact $\mathbb{Q}(\sqrt{2})$ matrix arithmetic via a pure `Int`/`Nat` dyadic representation (`Dyadic2`, `MatL`, `FunMat`) with soundness bridge proofs (`MatRepresents`, `FunRepresents`)—no floating point and no `native_decide`.
- Full honest separation between **unconditionally proved theorems** and **explicitly parameterized hypotheses**: `CompletenessHypotheses` in [`GeneralCompleteness.lean`](RealCliffordCH/Completeness/GeneralCompleteness.lean) now contains only **3 fields**—the external cited Theorem 4.4 of Fang–Heunen–Kaarsgaard [17] (`fig6_complete`) and the two circuit-decoding lemmas (`lemma_8_6`, `lemma_8_8`). All algebraic appendices (A.2, A.3, A.4/Thm 4.10, E.1), 2-qubit completeness (B, C.2), encoding soundness (`En_sound`), Appendix D.1–D.6, and all axiom-reduction / minimality / `Spin(2^n)` independence results are **unconditionally proved** (see [`APPENDIX_PROGRESS.md`](APPENDIX_PROGRESS.md)).

---

## Axiom Reductions, Finite Cancellative Presentation & Minimality (`RealCliffordCH/Minimality/`)

Beyond formalizing Clément (2026), this repository contains new, kernel-verified results reducing and analyzing the minimality of the Figure 4 equational theory, accompanied by a 6-page vector diagram catalog in **[`docs/real_clifford_ch_axioms.pdf`](docs/real_clifford_ch_axioms.pdf)**:

| Presentation | Axioms | Infinite Schema | Extra Rule | Equivalence to Fig 4 | Kernel-Checked Independences |
|---|---|---|---|---|---|
| **Figure 4** (Clément 2026) | `(1)–(18)` (18) | `(19)_k` ($k \ge 4$) | Plain PROP | — | 11 finite + every `(19)_k` ($k \ge 4$) |
| **`P13`** (`PlainPropReduction`) | `(1)–(3),(5)–(8),(10),(11),(14),(15),(17),(18)` (13) | `(19)_k` ($k \ge 4$) | Plain PROP | **Proved** (`qcEqvP13_iff_qcEqv`) | 11 of 13 finite + every `(19)_k` ($k \ge 4$) |
| **`P13'`** (`PlainPropReduction`) | `P13` with 9-gate `(11')` & `P⊗P`-free `(18')` (13) | `(19)_k` ($k \ge 4$) | Plain PROP | **Proved** (`qcEqvP13Prime_iff_qcEqv`) | 10 finite + every `(19)_k` ($k \ge 4$) |
| **`CZ-anc`** (`PlainPropReduction`) | `(1)–(18)` (or `P13`) | `(CZ-anc)_k` ($k \ge 4$) | Plain PROP | **Proved** (`qcEqvCZanc_iff_qcEqv`) | Same `Spin(2^n)` arity obstruction |
| **`S7 + (Canc)`** (`CancellativeS7`) | **`(1),(6),(7),(8),(15),(17),(18)` (7 finite!)** | **None (eliminated!)** | Wire cancellation `(Canc)` | **Proved** (`s7_of_qcEqv`, `QCEqvS7.sound`) | **5 of 7** (`(6),(7),(8),(15),(18)`); `(1),(17)` open |

### Lean Modules in `RealCliffordCH/Minimality/`

1. **[`PlainPropReduction.lean`](RealCliffordCH/Minimality/PlainPropReduction.lean)** *(4,310 LOC, unconditional)*
   - Proves **5 axioms of Figure 4 are redundant** in a plain PROP: `(4)`, `(9)`, `(12)`, `(13)`, and `(16)` (`p13_derives_eq9`, `p13_derives_eq4`, `p13_derives_eq13`, `p13_derives_eq12`, `p13_derives_eq16`), yielding the 13-finite-axiom + `(19)` presentation **`P13`** (`qcEqvP13_iff_qcEqv`).
   - Proves equivalence of **`P13'`** replacing `(11)` with a 9-gate `(11')` and `(18)` with a `P⊗P`-free `(18')` (`qcEqvP13Prime_iff_qcEqv`), and unconditional equivalence of replacing `(19)` with the `CZ`-ancilla schema `(CZ-anc)` (`qcEqvCZanc_iff_qcEqv`).
2. **[`CancellativeS7.lean`](RealCliffordCH/Minimality/CancellativeS7.lean)** *(5,026 LOC, unconditional equivalence; completeness modulo `CompletenessHypotheses`)*
   - Formalizes **`QCEqvS7`**: the **finite 7-axiom** presentation `PROP + (Canc) + {(1), (6), (7), (8), (15), (17), (18)}`, where `(Canc)` is monoidal wire cancellation (`id_1 ⊗ C = id_1 ⊗ D ⇒ C = D`).
   - Gives a cycle-free derivation of all finite Figure 4 axioms `(1)–(18)` (`s7_of_qcEqv_le4`) and eliminates the **entire infinite schema `(19)_k` for all $k \ge 4$** inductively via wire cancellation (`s7_derives_eq19`), establishing `s7_of_qcEqv`, `QCEqvS7.sound`, `s7_sound_and_complete_iff`, and `s7_sound_and_complete_complex_iff`.
3. **[`SeparatingModels.lean`](RealCliffordCH/Minimality/SeparatingModels.lean)** *(2,376 LOC, unconditional)*
   - Constructs kernel-checked separating PROP models proving independence of **5 of the 7** axioms of `S7 + (Canc)` (`(6),(7),(8),(15),(18)` — `all_cancellative_independences_S7`; minimality of `(1)` and `(17)` remains open), **11 of the 13** finite axioms of `P13` / Figure 4 (`all_finite_independences_Fig4`), and **10** directly-separated axioms of `P13'` (`all_finite_independences_P13p`).
4. **[`SpinIndependence.lean`](RealCliffordCH/Minimality/SpinIndependence.lean)** *(3,940 LOC, unconditional)*
   - Constructs a purely algebraic `Spin(2^n)` separating PROP congruence via Mathlib's `CliffordAlgebra` (Householder Cartan–Dieudonné decomposition, `ker(spinProj) = {±1}`, trigonometric-free perfectness of $\mathrm{SO}(M)$ for $M \ge 3$, and canonical proper-subset lifts).
   - Proves that every arity $k \ge 4$ of `(19)` is strictly independent of `(1)–(18)` and all other arities $j \ne k$ (`eq19_not_derivable_from_other_arities`, `eq19_independent_of_fig4_rest`), that **no bounded-arity plain-PROP presentation can be complete for Real-Clifford+CH** (`no_bounded_arity_complete_presentation`), and the analogous arity-by-arity independence for `mcZ_anc` involutions (`mcZ_anc_invol_not_derivable_from_other_arities`).

---

## Paper-to-Lean Correspondence Table

| Paper Reference (Clément 2026) | Lean Module & Declarations | Status |
|---|---|---|
| **Exact ring $\mathbb{Z}[1/\sqrt{2}] \subset \mathbb{Q}(\sqrt{2}) \hookrightarrow \mathbb{C}$** | `RealCliffordCH/Algebraic/QSqrt2.lean`: `QSqrt2`, `toReal`, `toComplex`, `IsZInvSqrt2`, `Dyadic2`, `MatL`, `FunMat`, `MatRepresents`, `FunRepresents` | **Proved** (unconditional) |
| **Def 2.1, Fig 1–2, Remark 1** (Circuit syntax & PROP laws) | `RealCliffordCH/Circuits/Syntax.lean`: `Circ`, `HasType`, `arity?`, `idN`, `sigma`, `chain`, `power`, `place`, `swapAdj`, `moveUp`, `moveDown`, `SeqEqv`, `PROPEqv`, `PROPEqvGen`, `propEqv_iff_propEqvGen` | **Proved** (unconditional) |
| **Def 2.3, Remark 3** (Matrix semantics, orthogonality, $\mathbb{Z}[1/\sqrt{2}]$ entries) | `RealCliffordCH/Circuits/Semantics.lean`: `QMat`, `kron`, `evalMat`, `evalComplex`, `evalComplex_eq_iff`, `PROPEqv.evalMat_eq`, `evalMat_allZInvSqrt2`, `evalMat_orthogonal` | **Proved** (unconditional) |
| **Fig 3, $P \otimes P$, Def 2.4** (Multi-controlled $Z, ZX, XZ, H$ with ancillas) | `RealCliffordCH/Circuits/Shortcuts.lean`: `X`, `CNOT`, `PP`, `ZX`, `XZ`, `mcZ_anc`, `mcZX`, `mcXZ`, `mcH_anc`, `mcSignedZX`, `mcSignedXZ`, `conjCtrl`, **`evalMat_mcZ_anc` ($\forall k : \mathbb{N}$ by induction)** | **Proved** (unconditional) |
| **Fig 4 (Axioms `(1)–(19)`), Proposition 3.1** (Soundness) | `RealCliffordCH/Circuits/EquationalTheory.lean`: `QCEqv`, `evalMat_PP`, `sound_eq1`..`sound_eq19` (incl. inductive `sound_eq19` for all $k$), `QCEqv.sound`, `QCEqv.sound_complex` | **Proved** (unconditional) |
| **Def 4.1, 4.3, Fig 6, Lemma 4.5** ($\mathcal{G}_N^*, \mathcal{P}_N^*$, parity invariance) | `RealCliffordCH/Algebraic/TwoLevel.lean`: `GenG`, `WordG`, `EqvFig6`, `CompletenessFig6`, `EqvFig6.hParity_eq`, `EqvFig6.zxParity_eq`, `GenP`, `WordP`, `GenP.embed` | **Proved** (unconditional; external Thm 4.4 of [17] parameterized as `CompletenessFig6`) |
| **Fig 7, Proposition 4.8, Appendix A.2** (Simplified $\mathcal{G}_N^*$ equations) | `RealCliffordCH/Algebraic/EquationalG.lean`, `AppendixA2.lean`: `EqvFig7`, `EqvFig7.sound`, `lemma_A_1`, `proposition_4_8_sound`, `proposition_4_8_complete` | **Proved** (unconditional reduction to [17]) |
| **Appendix A.3 (Theorem A.3)** (Reidemeister–Schreier Theorem for Monoids) | `RealCliffordCH/Algebraic/ReidemeisterSchreier.lean`: `MonCong`, `RSData`, `rewriteFrom`, `RSData.RSCong`, `RSData.sound_and_complete` | **Proved** (unconditional, general theorem) |
| **Appendix A.3.1, A.4, E.1, Fig 8 (`(20)–(46)`), Theorem 4.10** ($\mathcal{P}_{2^n}^*$ presentation) | `RealCliffordCH/Algebraic/EquationalP.lean`, `AppendixE1.lean`, `AppendixA4.lean`, `AppendixA4Complete.lean`: `rs_complete_P`, `canonFig8Macros`, `zx_complete`, `HH_merge_all`, `HH_inv_all`, `αZ`, `αH`, `αH_αZ_comm`, `φ_eqvFig7`, **`theorem_4_10_completeness_fig8`** | **Proved** (unconditional reduction to [17]) |
| **Section 5, Lemma 5.1, Section 6** (Sequentialized circuits `QC_seq`, `QC`, completeness monotonicity) | `RealCliffordCH/Circuits/SeqCircuits.lean`: `TypedCirc`, `SeqCirc`, `QCCirc`, `SeqCirc.toQC`, `SeqCirc.toQC_surjective`, `CompleteAt`, `lemma_5_1`, `lemma_5_1_pad` | **Proved** (unconditional) |
| **Section 7, Lemma 7.1** (0-qubit & 1-qubit completeness via $D_8$ normal forms) | `RealCliffordCH/Completeness/OneQubit.lean`: `zero_qubit_completeness`, `nf1`, `qceqv_exists_nf1`, `nf1_evalMat_injective`, `one_qubit_completeness`, `one_qubit_completeness_complex` | **Proved** (unconditional) |
| **Section 7, Appendices B & C.2** (2-qubit completeness, Lemmas 7.4–7.6) | `RealCliffordCH/Circuits/AppendixB.lean`, `Completeness/TwoQubit.lean`, `Completeness/AppendixC2.lean`: `E2_sound`, `D2_sound`, `lemma_4_7_two_qubit`, `lemma_7_4`, **`AppendixC2.lemma_7_5`**, **`two_qubit_completeness_from_fig6`**, `lemma_7_6_two_qubit_completeness` | **Proved** (unconditional reduction to [17]) |
| **Appendix D.1–D.6** (Multi-controlled gate laws, Eqs `(117)–(314)`) | `RealCliffordCH/Circuits/WireRouting.lean`, `AppendixD.lean`, `AppendixD3.lean`, `AppendixD4.lean`, `AppendixDGeneral{,2,3,4}.lean`: `eq130`, `eq146`–`eq147`, `eq166`–`eq167`, `eq246`, `eq301`, `eq307`–`eq314` | **Proved** (unconditional; D.7–D.9 in progress) |
| **Section 8, Def 8.1, Footnote 7** (Gray code $G_n$) | `RealCliffordCH/Algebraic/GrayCode.lean`: `grayBits`, `grayInv`, `grayEquiv`, `grayBits_succ_diff`, `binBits` | **Proved** (unconditional) |
| **Section 8, Def 8.2** (General $n$-qubit encoding $E_{k,\ell}, E$) | `RealCliffordCH/Completeness/Encoding.lean`: `binEquiv`, `grayToBin`, `conjGray`, `Enkl`, `En`, `En_seqEqv_eq`, **`Enkl_sound`**, **`En_sound`** ($\forall n \ge 3$); + 12 kernel-verified 3-qubit `En3_sound_*` checks in `Audit.lean` | **Proved** (unconditional for all $n \ge 3$) |
| **Section 8, Def 8.3** (General $n$-qubit decoding $D$) | `RealCliffordCH/Completeness/Decoding.lean`: `placeMc1`, `placeMcH_Hbox`, `placeMcH_boxH`, `mcH_0132`, `grayDiffPos`, `findGrayBox1`, `findGrayBox2`, `DnNegNeg`, `DnNegX`, `DnXX`, `DnHH`, `Dn`, `hasType_Dn`, `Dn_append` | **Defined & typing/homomorphism proved** (3-qubit semantics verified in `tools/test_parsers.py`) |
| **Section 8, Lemmas 8.4–8.8, Theorem 8.9** (Main Completeness Theorem) | `RealCliffordCH/Completeness/GeneralCompleteness.lean`: `Lemma8_4`, `Lemma8_5`, `Lemma8_6`, **`lemma_8_7`**, `Lemma8_8`, `general_n_completeness`, `CompletenessHypotheses`, `theorem_8_9_completeness`, `theorem_8_9_completeness_complex`, `sound_and_complete_iff` | **Proved** unconditionally for $n=0, 1$, modulo [17] for $n=2$, and modulo `{fig6_complete, lemma_8_6, lemma_8_8}` for $n \ge 3$ |

---

## Companion Python Parsers & Verification Suite (`tools/`)

- [`tools/qsqrt2.py`](tools/qsqrt2.py): Exact $\mathbb{Q}(\sqrt{2})$ arithmetic, `Circ` AST, Figure 3 shortcuts, Definition 2.4 multi-controlled gates, and exact semantic verification of all 19 Figure 4 axioms `(1)–(19)`.
- [`tools/parse_algebraic.py`](tools/parse_algebraic.py): Recursive-descent parser for algebraic words in $\mathcal{G}_N^*$ and $\mathcal{P}_N^*$ (Unicode math, pairs, nested powers, symbolic macros), `PyPDF2`-based PDF span reconstructor (`_extract_spans_pypdf2`, `_reconstruct_spans_to_expr`, `extract_equations_from_pdf_page`), and exact $\mathbb{Q}(\sqrt{2})$ semantic verifier.
- [`tools/parse_diagrams.py`](tools/parse_diagrams.py): Two quantum circuit string-diagram front-ends compiling to `qsqrt2.Circ` and Lean 4 `RealCliffordCH.Circ` terms (`circ_to_lean`):
  1. Direct PDF TikZ vector-graphics parser (`extract_pdf_primitives`, `compile_pdf_subdiagram`, `extract_pdf_diagram_equations`) using pure `PyPDF2.generic.ContentStream`.
  2. General 2D ASCII/Unicode string-diagram parser (`parse_ascii_diagram`) supporting black/white controls, swaps, non-adjacent controls, `H`/`Z`/`X`/`⊕`/`P⊗P`/`ZX`/`XZ`/dashed ancilla boxes.
- [`tools/test_parsers.py`](tools/test_parsers.py): 23 unit, property, edge-case, negative-input, Section 8 `Dn 3` semantic, synthetic TikZ-vector, and optional live-PDF tests.

---

## Building & Running Tests

```bash
# Build and kernel-verify all 36 Lean 4 modules (including 89-theorem axiom audit)
lake build

# Run exact Q(sqrt(2)) verification of shortcuts & Axioms (1)-(19)
python3 tools/qsqrt2.py

# Run full Python parser & semantic test suite
python3 tools/test_parsers.py

# Optionally run live PDF extraction against the 277-page arXiv PDF:
python3 tools/parse_algebraic.py /path/to/2602.06644.pdf
python3 tools/parse_diagrams.py  /path/to/2602.06644.pdf
```

---

## Paper Metadata & License Notice

Paper metadata was retrieved using the `literature-search-arxiv` skill (<https://arxiv.org/abs/2602.06644>). Please consult the arXiv API Terms of Use (<https://info.arxiv.org/help/api/index.html>), the paper's arXiv/LIPIcs license restrictions, and [`.licenses/literature_search_arxiv_LICENSE.txt`](.licenses/literature_search_arxiv_LICENSE.txt) before redistributing derived materials.
