# RealCliffordCH — Lean 4 Formalization of *A Complete Equational Theory for Real-Clifford+CH Quantum Circuits*

Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization and companion Python algebraic/string-diagram parsers for:

> **Alexandre Clément**, *A Complete Equational Theory for Real-Clifford+CH Quantum Circuits*,  
> 41st Annual Symposium on Logic in Computer Science (LICS 2026), Article No. 28, pp. 28:1–28:26 (`DOI: 10.4230/LIPIcs.LICS.2026.28`).  
> Full arXiv version (277 pages, Appendices A–E, Equations `(1)–(361)`): <https://arxiv.org/abs/2602.06644>.

---

## Guarantees & Audit Status

- **Zero `sorry`s**, **zero `native_decide`**, and **zero custom `axiom` declarations** across the entire Lean 4 codebase.
- Verified by [`RealCliffordCH/Audit.lean`](RealCliffordCH/Audit.lean) (`#print axioms` on 29 main theorems): every theorem depends **only** on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Kernel-checked exact $\mathbb{Q}(\sqrt{2})$ matrix arithmetic via a pure `Int`/`Nat` dyadic representation (`Dyadic2`, `MatL`, `FunMat`) with soundness bridge proofs (`MatRepresents`, `FunRepresents`)—no floating point and no `native_decide`.
- Full honest separation between **unconditionally proved theorems** and **explicitly parameterized hypotheses** (`CompletenessHypotheses` in `GeneralCompleteness.lean`) for the external cited theorem (Theorem 4.4 of [17]) and the 200+ pages of deep Appendix A.4, C.2, D, and E rewrite lemmas.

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
| **Fig 7, Proposition 4.8, Appendix A.2** (Simplified $\mathcal{G}_N^*$ equations) | `RealCliffordCH/Algebraic/EquationalG.lean`: `EqvFig7`, `sound_d3_star_4`, `sound_d4_star_6`, `EqvFig7.sound`, `derives_e2`, `derives_e1`, `derives_a1`, `derives_c3`, `derives_c2`, `derives_c4`, `proposition_4_8_sound` | **Soundness & key A.2 derivations proved** (full completeness of Fig 7 follows from [17] + A.2) |
| **Appendix A.3 (Theorem A.3)** (Reidemeister–Schreier Theorem for Monoids) | `RealCliffordCH/Algebraic/ReidemeisterSchreier.lean`: `MonCong`, `RSData`, `rewriteFrom`, `RSData.RSCong`, `RSData.sound_and_complete` | **Proved** (unconditional, general theorem) |
| **Appendix A.3.1, Fig 8 (`(20)–(46)`), Theorem 4.10** ($\mathcal{P}_{2^n}^*$ presentation) | `RealCliffordCH/Algebraic/EquationalP.lean`: `rsDataP`, `stepP_law`, `rs_complete_P` (full R–S completeness for $\mathcal{P}_N^*$), `Fig8Macros`, `EqvFig8`, `sound_eq39_8`..`sound_eq46_8`, `EqvFig8.sound`, `CompletenessFig8` | **R–S completeness & Fig 8 soundness proved** (Appendix A.4 simplification parameterized as `CompletenessFig8`) |
| **Section 5, Lemma 5.1, Section 6** (Sequentialized circuits `QC_seq`, `QC`, completeness monotonicity) | `RealCliffordCH/Circuits/SeqCircuits.lean`: `TypedCirc`, `SeqCirc`, `QCCirc`, `SeqCirc.toQC`, `SeqCirc.toQC_surjective`, `CompleteAt`, `lemma_5_1`, `lemma_5_1_pad` | **Proved** (unconditional) |
| **Section 7, Lemma 7.1** (0-qubit & 1-qubit completeness via $D_8$ normal forms) | `RealCliffordCH/Completeness/OneQubit.lean`: `zero_qubit_completeness`, `nf1`, `qceqv_exists_nf1`, `nf1_evalMat_injective`, `one_qubit_completeness`, `one_qubit_completeness_complex` | **Proved** (unconditional) |
| **Section 7, Defs 7.2–7.3, Lemmas 7.4–7.6, Lemma 4.7 ($n=2$)** | `RealCliffordCH/Completeness/TwoQubit.lean`: `E2kl`, `E2`, `E2kl_sound`, `E2_sound`, `D2Gen`, `D2`, `D2Gen_sound`, `D2_sound`, `lemma_4_7_two_qubit`, **`lemma_7_4`**, key `lemma_7_5_*` cases, `lemma_7_6_two_qubit_completeness` | **`E2`/`D2` soundness, Lemma 4.7 ($n=2$), Lemma 7.4, & Lemma 7.6 architecture proved** (full Appendix C.2 `Lemma7_5` parameterized) |
| **Section 8, Def 8.1, Footnote 7** (Gray code $G_n$) | `RealCliffordCH/Algebraic/GrayCode.lean`: `grayBits`, `grayInv`, `grayEquiv`, `grayBits_succ_diff`, `binBits` | **Proved** (unconditional) |
| **Section 8, Def 8.2** (General $n$-qubit encoding $E_{k,\ell}, E$) | `RealCliffordCH/Completeness/Encoding.lean`: `binEquiv`, `grayToBin`, `conjGray`, `Enkl`, `En`, `En_seqEqv_eq`, `EnSeq`, `EnSoundAt`; + 12 kernel-verified 3-qubit `En3_sound_*` theorems in `Audit.lean` | **Defined, `SeqEqv`-invariance proved, all 12 3-qubit gates kernel-verified** (general $n$ `EnSoundAt` parameterized) |
| **Section 8, Def 8.3** (General $n$-qubit decoding $D$) | `RealCliffordCH/Completeness/Decoding.lean`: `placeMc1`, `placeMcH_Hbox`, `placeMcH_boxH`, `mcH_0132`, `grayDiffPos`, `findGrayBox1`, `findGrayBox2`, `DnNegNeg`, `DnNegX`, `DnXX`, `DnHH`, `Dn`, `hasType_Dn`, `Dn_append` | **Defined & typing/homomorphism proved** (3-qubit semantics verified in `tools/test_parsers.py`) |
| **Section 8, Lemmas 8.4–8.8, Theorem 8.9** (Main Completeness Theorem) | `RealCliffordCH/Completeness/GeneralCompleteness.lean`: `Lemma8_4`, `Lemma8_5`, `Lemma8_6`, **`lemma_8_7`**, `Lemma8_8`, `lemma_4_7_general`, `AppendixDMultiControlledLaws`, `general_n_completeness`, `CompletenessHypotheses`, `theorem_8_9_completeness`, `theorem_8_9_completeness_complex`, `sound_and_complete_iff` | **Proved** unconditionally for $n=0, 1$, and conditionally on `CompletenessHypotheses` for $n \ge 2$ |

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
# Build and kernel-verify all 17 Lean 4 modules (including axiom audit)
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
