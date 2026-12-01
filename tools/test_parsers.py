"""Comprehensive unit, property, edge-case, and live-PDF test suite for:
  - tools/qsqrt2.py          (exact Q(sqrt(2)) arithmetic & Real-Clifford+CH circuit semantics)
  - tools/parse_algebraic.py (algebraic word parser for G_N* / P_N* & PDF extractor for Figs 6, 7, 8)
  - tools/parse_diagrams.py  (2D string-diagram parser, Lean 4 AST emitter & PDF TikZ extractor)
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
import os
import sys
import tempfile
from typing import Sequence
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import qsqrt2 as qs
import parse_algebraic as pa
import parse_diagrams as pd

DEFAULT_PDF = (
    "/home/ccomfort/.gemini/antigravity/brain/"
    "5cbd66f7-e930-4ee1-b76a-6c1ce98ea7a9/.user_uploaded/"
    "media_1796043891671_f17c10eb.pdf"
)


class TestQSqrt2Semantics(unittest.TestCase):
    def test_field_identities(self) -> None:
        self.assertEqual(qs.INV_SQRT2 * qs.INV_SQRT2, qs.QSqrt2(Fraction(1, 2), Fraction(0)))
        a = qs.QSqrt2(Fraction(3, 2), Fraction(-5, 4))
        b = qs.QSqrt2(Fraction(3, 2), Fraction(5, 4))
        self.assertEqual(a * b, qs.QSqrt2(Fraction(9, 4) - 2 * Fraction(25, 16), Fraction(0)))
        self.assertEqual(a + (-a), qs.ZERO)

    def test_elementary_gates_orthogonal(self) -> None:
        for name, gate in [
            ("empty", qs.EMPTY),
            ("id1", qs.ID1),
            ("H", qs.H),
            ("Z", qs.Z),
            ("SWAP", qs.SWAP),
            ("CZ", qs.CZ),
            ("CH", qs.CH),
            ("PP", qs.PP),
            ("CNOT", qs.CNOT),
        ]:
            m = gate.sem()
            n = len(m)
            mt = tuple(tuple(m[r][c] for r in range(n)) for c in range(n))
            self.assertEqual(qs.mat_mul(mt, m), qs.mat_id(n), f"{name} is not orthogonal!")

    def test_all_shortcuts_and_axioms_1_to_19(self) -> None:
        qs.verify_all_shortcuts_and_axioms()


class TestAlgebraicParser(unittest.TestCase):
    def test_empty_and_epsilon(self) -> None:
        for s in ("", "   ", "ε", "ϵ", "eps", "  ε  "):
            w = pa.parse_word(s)
            self.assertEqual(w.items, ())
            self.assertEqual(pa.eval_word_matrix(w, 4, {}), qs.mat_id(4))

    def test_unicode_and_pairs_and_powers(self) -> None:
        w = pa.parse_word("((−1)_[𝑎] 𝑋_[𝑎,𝑏])^2")
        self.assertEqual(len(w.expand_to_G()), 4)
        # Round-trip str(w) -> parse_word(str(w)) == w
        self.assertEqual(pa.parse_word(str(w)), w)
        # ((-1)_0 X_{0,1})^2 = (-1)_0 X_{0,1} (-1)_0 X_{0,1} = (-1)_0 (-1)_1!
        m = pa.eval_word_matrix(w, 4, {"a": 0, "b": 1})
        w_exp = pa.parse_word("(-1)_[a] (-1)_[b]")
        self.assertEqual(m, pa.eval_word_matrix(w_exp, 4, {"a": 0, "b": 1}))

    def test_nested_powers_and_macros(self) -> None:
        w = pa.parse_word("(((-1)_[0] X_[0,1])^2)^2")
        self.assertEqual(pa.eval_word_matrix(w, 4, {}), qs.mat_id(4))

        wm = pa.parse_word("Sigma_{a,b,c,d} (H_[0,1] H_[3,2]) Sigma'_{a,b,c,d}")
        self.assertTrue(wm.has_macro())
        self.assertEqual(len(wm.items), 3)

    def test_figure6_and_figure7_equations_exact_semantics(self) -> None:
        eqs = [
            ("(a1)", "(-1)_[a] (-1)_[a]", "ε", {"a": 0}),
            ("(a2)", "X_[a,b] X_[a,b]", "ε", {"a": 0, "b": 1}),
            ("(a3)", "H_[a,b] H_[a,b]", "ε", {"a": 0, "b": 1}),
            ("(b1)", "(-1)_[a] (-1)_[b]", "(-1)_[b] (-1)_[a]", {"a": 0, "b": 1}),
            ("(b6)", "H_[a,b] H_[c,d]", "H_[c,d] H_[a,b]", {"a": 0, "b": 1, "c": 2, "d": 3}),
            ("(c1)", "(-1)_[a] X_[a,b]", "X_[a,b] (-1)_[b]", {"a": 0, "b": 1}),
            ("(c3)", "X_[a,b] X_[b,c]", "X_[b,c] X_[a,c]", {"a": 0, "b": 1, "c": 2}),
            ("(d1)", "(-1)_[a] (-1)_[b] H_[a,b]", "H_[a,b] (-1)_[a] (-1)_[b]", {"a": 0, "b": 1}),
            ("(d2)", "(-1)_[b] H_[a,b]", "H_[a,b] X_[a,b]", {"a": 0, "b": 1}),
            ("(d3*)",
             "H_[a,b] H_[a,c] H_[b,d] H_[a,b] (-1)_[a] (-1)_[b] H_[a,c] H_[b,d]",
             "H_[a,c] H_[b,d] H_[a,b] (-1)_[a] (-1)_[b] H_[a,c] H_[b,d] H_[a,b]",
             {"a": 0, "b": 1, "c": 2, "d": 3}),
            ("(d4*)",
             "H_[a,b] H_[a,c] H_[b,d] H_[a,e] H_[b,f] H_[a,b] (-1)_[a] (-1)_[b] H_[a,e] H_[b,f] H_[a,c] H_[b,d]",
             "H_[a,c] H_[b,d] H_[a,e] H_[b,f] H_[a,b] (-1)_[a] (-1)_[b] H_[a,e] H_[b,f] H_[a,c] H_[b,d] H_[a,b]",
             {"a": 0, "b": 1, "c": 2, "d": 3, "e": 4, "f": 5}),
            ("(e1)", "X_[b,c]", "X_[c,b]", {"b": 0, "c": 1}),
            ("(e2)", "H_[c,b]", "X_[b,c] H_[b,c] X_[b,c]", {"b": 0, "c": 1}),
            ("(e2*)", "H_[c,b] X_[b,c]", "X_[b,c] H_[b,c]", {"b": 0, "c": 1}),
        ]
        for label, lhs_s, rhs_s, env in eqs:
            wl = pa.parse_word(lhs_s)
            wr = pa.parse_word(rhs_s)
            ml = pa.eval_word_matrix(wl, 6, env)
            mr = pa.eval_word_matrix(wr, 6, env)
            self.assertEqual(ml, mr, f"Equation {label} failed exact Q(sqrt(2)) check!")

    def test_figure8_key_equations_at_N8(self) -> None:
        # Equations (20), (23), (24), (25), (27), (38), (41), (42)
        eqs = [
            ("(20)", "((-1)_[a] (-1)_[a])", "ε", {"a": 3}),
            ("(23)", "((-1)_[a] X_[a,a+1])^2", "((-1)_[a] (-1)_[a+1])", {"a": 2}),
            ("(24)", "((-1)_[a] X_[a,a+1]) ((-1)_[a+1] X_[a+1,a+2]) ((-1)_[a] X_[a,a+1])",
             "((-1)_[a+1] X_[a+1,a+2]) ((-1)_[a] X_[a,a+1]) ((-1)_[a+1] X_[a+1,a+2])", {"a": 1}),
            ("(38)", "(H_[0,1] H_[3,2]) ((-1)_[a] X_[a,a+1])",
             "((-1)_[a] X_[a,a+1]) (H_[0,1] H_[3,2])", {"a": 4}),
            ("(41)", "(H_[0,1] H_[3,2]) (H_[0,1] H_[3,2])", "ε", {}),
            ("(42)", "(H_[a,b] H_[e,f]) (H_[e,f] H_[c,d])", "(H_[a,b] H_[c,d])",
             {"a": 0, "b": 1, "c": 1, "d": 2, "e": 3, "f": 4}),
        ]
        for label, lhs_s, rhs_s, env in eqs:
            wl = pa.parse_word(lhs_s)
            wr = pa.parse_word(rhs_s)
            self.assertEqual(
                pa.eval_word_matrix(wl, 8, env),
                pa.eval_word_matrix(wr, 8, env),
                f"Figure 8 equation {label} failed!",
            )

    def test_counterexample_detection(self) -> None:
        wl = pa.parse_word("H_[0,1] X_[0,1]")
        wr = pa.parse_word("X_[0,1] H_[0,1]")
        self.assertNotEqual(pa.eval_word_matrix(wl, 2, {}), pa.eval_word_matrix(wr, 2, {}))

    def test_malformed_inputs_rejected(self) -> None:
        bad_inputs = [
            "X_[0,1",          # unclosed bracket
            "H_[0]",           # missing second index
            "(X_[0,1] H_[0,1]",  # unclosed paren
            "X_[0,1])",        # stray closing paren
            "H^x[0,1]",        # non-numeric exponent
            "T_[0,1]",         # unknown generator
            "(-1)_0",          # missing bracket
        ]
        for bad in bad_inputs:
            with self.assertRaises((ValueError, AssertionError), msg=f"Should reject {bad!r}"):
                pa.parse_word(bad)

        with self.assertRaises(ValueError):
            pa.eval_index("a*2", {"a": 1})


class TestDiagramParser(unittest.TestCase):
    def test_empty_and_identity_diagrams(self) -> None:
        self.assertEqual(pd.parse_ascii_diagram(""), qs.EMPTY)
        self.assertEqual(pd.parse_ascii_diagram("   \n  \n"), qs.EMPTY)
        for n in (1, 2, 3, 4):
            diag = "\n".join(["─────"] * n)
            c = pd.parse_ascii_diagram(diag)
            self.assertEqual(c.arity, n)
            self.assertEqual(c.sem(), qs.mat_id(1 << n))

    def test_single_qubit_gates_and_lean_emission(self) -> None:
        c = pd.parse_ascii_diagram("──H──Z──●──○──X──[ZX]──[XZ]──")
        self.assertEqual(c.arity, 1)
        expected = qs.chain(1, [qs.H, qs.Z, qs.Z, qs.Z_WHITE, qs.X, qs.ZX, qs.XZ])
        self.assertEqual(c.sem(), expected.sem())
        lean_src = pd.circ_to_lean(c)
        self.assertIn(".H", lean_src)
        self.assertIn(".Z", lean_src)
        self.assertIn(".seq", lean_src)

    def test_figure4_axioms_from_2d_string_diagrams(self) -> None:
        # Parse representative 1-, 2-, 3-, and 5-qubit axioms directly from 2D string diagrams!
        pairs: list[tuple[str, str, str]] = [
            ("(1)", "──H──H──", "────────"),
            ("(2)", "──Z──Z──", "────────"),
            ("(4)", "──●──●──\n  │  │  \n──●──●──", "────────\n        \n────────"),
            ("(5)", "──●──●──\n  │  │  \n──H──H──", "────────\n        \n────────"),
            ("(6)", "──●──○──\n  │  │  \n──●──●──", "────────\n        \n───Z────"),
            ("(7)", "──●──○──\n  │  │  \n──H──H──", "────────\n        \n───H────"),
            ("(8)",
             "──×──\n  │  \n──×──",
             "──●──H──●──H──●──H──\n  │     │     │     \n──●──H──●──H──●──H──"),
            ("(9)",
             "──●──×──\n  │  │  \n──●──×──",
             "──×──●──\n  │  │  \n──×──●──"),
            ("(10)",
             "──●──○──\n  │  │  \n──H──●──",
             "──○──●──\n  │  │  \n──●──H──"),
            ("(11)",
             "──●──H──Z──●──H──\n  │        │     \n──H────────H─────",
             "──H──Z──●──H──●──\n        │     │  \n────────H─────H──"),
            ("(12)",
             "──●─────\n  │     \n──●──●──\n     │  \n─────●──",
             "─────●──\n     │  \n──●──●──\n  │     \n──●─────"),
            ("(13)",
             "──●─────\n  │     \n──●──●──\n     │  \n─────H──",
             "─────●──\n     │  \n──●──●──\n  │     \n──H─────"),
            ("(14)",
             "─────●─────●──\n     │     │  \n──●──│──●──│──\n  │  │  │  │  \n──H──●──H──●──",
             "──●─────●─────\n  │     │     \n──│──●──│──●──\n  │  │  │  │  \n──H──●──H──●──"),
            ("(15)",
             "─────●─────●─────●─────●──\n     │     │     │     │  \n──●──│──●──│──●──│──●──│──\n  │  │  │  │  │  │  │  │  \n──H──●──H──●──H──●──H──●──",
             "──●──\n  │  \n──●──\n     \n─────"),
            ("(16)",
             "──○─────●─────\n  │     │     \n──│──●──│──●──\n  │  │  │  │  \n──●──H──●──H──",
             "─────●─────○──\n     │     │  \n──●──│──●──│──\n  │  │  │  │  \n──H──●──H──●──"),
            ("(17)",
             "──○─────●─────\n  │     │     \n──│──●──H──●──\n  │  │     │  \n──●──H─────H──",
             "─────●─────○──\n     │     │  \n──●──H──●──│──\n  │     │  │  \n──H─────H──●──"),
            ("(18)",
             "──●─────\n  │     \n──●──P──\n     │  \n─────P──",
             "─────●──\n     │  \n──P──H──\n  │     \n──P─────"),
            ("(19)_n=5",
             "───────●──\n       │  \n───────●──\n       │  \n───────●──\n       │  \n───────●──\n       │  \n──Z───[ ]─",
             "──●───────\n  │       \n──●───────\n  │       \n──●───────\n  │       \n──●───────\n  │       \n─[ ]───Z──"),
        ]
        for label, lhs_d, rhs_d in pairs:
            cl = pd.parse_ascii_diagram(lhs_d)
            cr = pd.parse_ascii_diagram(rhs_d)
            self.assertEqual(cl.arity, cr.arity, f"Arity mismatch in {label}")
            self.assertEqual(cl.sem(), cr.sem(), f"2D diagram axiom {label} semantic mismatch!")

        # Also verify Figure 4 Axiom (3): (──H──Z──)^8 = ──── via parse_diagram_expr
        lhs3, rhs3 = pd.parse_diagram_expr("(──H──Z──)^8 = ────")
        self.assertEqual(lhs3.arity, 1)
        self.assertEqual(lhs3.sem(), rhs3.sem(), "2D diagram axiom (3) semantic mismatch!")

    def test_multi_controlled_zx_xz_h_and_nonadjacent(self) -> None:
        # 4-qubit multi-controlled H with white control on wire 1 and dashed ancilla on wire 3
        diag = "\n".join([
            "──●──",
            "  │  ",
            "──○──",
            "  │  ",
            "──H──",
            "  │  ",
            "─[ ]─",
        ])
        c = pd.parse_ascii_diagram(diag)
        self.assertEqual(c.arity, 4)
        # Should match (id ⊗ X ⊗ id ⊗ id) ∘ mcH_anc(2) ∘ (id ⊗ X ⊗ id ⊗ id)
        x1 = qs.place(4, 1, qs.X)
        expected = qs.chain(4, [x1, qs.mcH_anc(2), x1])
        self.assertEqual(c.sem(), expected.sem())

        # CNOT and upside-down CNOT
        cnot_d = pd.parse_ascii_diagram("──●──\n  │  \n──⊕──")
        self.assertEqual(cnot_d.sem(), qs.CNOT.sem())
        cnot_up_d = pd.parse_ascii_diagram("──⊕──\n  │  \n──●──")
        self.assertEqual(cnot_up_d.sem(), qs.CNOT_UP.sem())

        # Definition 2.4 base case #1: standalone dashed box `──[ ]──` / `──□──` = mcZ_anc(0) = -I
        for sym in ("──[ ]──", "──□──"):
            c0 = pd.parse_ascii_diagram(sym)
            self.assertEqual(c0.arity, 1)
            self.assertEqual(c0.sem(), qs.mcZ_anc(0).sem())

    def test_adjacent_column_no_connector_stealing(self) -> None:
        # Regression test: adjacent columns with zero separating dashes must NOT steal vertical `│`!
        diag3 = "\n".join([
            "──●H──",
            "  │   ",
            "──●●──",
            "   │  ",
            "───●──",
        ])
        c3 = pd.parse_ascii_diagram(diag3)
        exp3 = qs.chain(3, [qs.place(3, 0, qs.CZ), qs.place(3, 0, qs.H), qs.place(3, 1, qs.CZ)])
        self.assertEqual(c3.sem(), exp3.sem())

        # On 4 wires, stealing would previously silently compile mcH_anc(2) instead of H ⊗ CZ!
        diag4 = "\n".join([
            "──●H──",
            "  │   ",
            "──●●──",
            "   │  ",
            "───●──",
            "      ",
            "──────",
        ])
        c4 = pd.parse_ascii_diagram(diag4)
        exp4 = qs.chain(4, [qs.place(4, 0, qs.CZ), qs.place(4, 0, qs.H), qs.place(4, 1, qs.CZ)])
        self.assertEqual(c4.sem(), exp4.sem())

    def test_parse_diagram_expr_equations_and_powers(self) -> None:
        # Single-line power & Unicode superscript
        c_pow = pd.parse_diagram_expr("(──H──Z──)⁸")
        self.assertEqual(c_pow.sem(), qs.id_n(1).sem())

        # Side-by-side 2D equation
        lhs, rhs = pd.parse_diagram_expr(
            "──●──●──   ─────\n"
            "  │  │   =      \n"
            "──H──H──   ─────"
        )
        self.assertEqual(lhs.arity, 2)
        self.assertEqual(lhs.sem(), rhs.sem())

        # Stacked 2D equation with dedicated `=` separator line
        lhs2, rhs2 = pd.parse_diagram_expr(
            "──○──●──\n  │  │  \n──●──●──\n=\n────────\n──Z─────"
        )
        self.assertEqual(lhs2.arity, 2)
        self.assertEqual(lhs2.sem(), rhs2.sem())

        # Mismatched arity in equation must raise DiagramParseError
        with self.assertRaises(pd.DiagramParseError):
            pd.parse_diagram_expr("──H──\n=\n──●──\n  │  \n──H──")

    def test_pdf_dashed_rect_with_text_not_misclassified_as_anc(self) -> None:
        # Synthetic PdfPagePrimitives: a dashed rectangle containing label "H" should parse as H, not ANC
        prims = pd.PdfPagePrimitives(
            page_num=1, width=100.0, height=100.0,
            segments=[pd.PdfSegment(x0=10.0, y0=50.0, x1=90.0, y1=50.0, dashed=False)],
            rects=[pd.PdfRect(x0=44.0, y0=44.0, x1=56.0, y1=56.0, dashed=True)],
            texts=[pd.PdfText(text="H", x=50.0, y=50.0, size=9.0)],
        )
        reg = pd.compile_pdf_subdiagram(prims, (0.0, 0.0, 100.0, 100.0))
        self.assertIsNotNone(reg.circ)
        self.assertEqual(reg.circ.sem(), qs.H.sem())

        # Standalone empty dashed rectangle on 1 wire -> Definition 2.4 base case mcZ_anc(0) = -I
        prims_anc0 = pd.PdfPagePrimitives(
            page_num=1, width=100.0, height=100.0,
            segments=[pd.PdfSegment(x0=10.0, y0=50.0, x1=90.0, y1=50.0, dashed=False)],
            rects=[pd.PdfRect(x0=44.0, y0=44.0, x1=56.0, y1=56.0, dashed=True)],
            texts=[],
        )
        reg_anc0 = pd.compile_pdf_subdiagram(prims_anc0, (0.0, 0.0, 100.0, 100.0))
        self.assertIsNotNone(reg_anc0.circ)
        self.assertEqual(reg_anc0.circ.sem(), qs.mcZ_anc(0).sem())

    def test_algebraic_parser_edge_cases_and_lean_emitter(self) -> None:
        # Round-trip W_1 -> "W_{1}" -> parse_word("W_{1}")
        w1 = pa.parse_word("W_1")
        self.assertEqual(str(w1), "W_{1}")
        self.assertEqual(pa.parse_word(str(w1)), w1)

        # Unicode ring operator `∘` (U+2218), italic `𝑜` (U+1D45C), Unicode superscripts/subscripts
        w35 = pa.parse_word("Σ'_{a,b,c,d} ∘ (H_[0,1] H_[3,2]) ∘ Σ_{a,b,c,d}")
        self.assertEqual(len(w35.items), 3)
        self.assertEqual(w35.free_vars(), {"a", "b", "c", "d"})
        self.assertEqual(pa.parse_word("(-1)_[𝑜]²"), pa.parse_word("(-1)_[o]^2"))
        self.assertEqual(pa.parse_word("W₁"), pa.parse_word("W_1"))
        # Exponents on macro symbols (`W_1^2`, `W₁²`, `Sigma_{a,b,c,d}^2`) and round-trip
        w1_sq = pa.parse_word("W₁²")
        self.assertEqual(w1_sq, pa.parse_word("W_1^2"))
        self.assertEqual(pa.parse_word(str(w1_sq)), w1_sq)
        self.assertTrue(w1_sq.has_macro())
        sig_sq = pa.parse_word("Sigma_{a,b,c,d}^2")
        self.assertEqual(sig_sq.free_vars(), {"a", "b", "c", "d"})
        self.assertEqual(pa.parse_word(str(sig_sq)), sig_sq)

        # Compound and symbolic indices in Lean emission: parenthesized arithmetic & `_` proof holes
        self.assertEqual(
            pa.word_to_lean(pa.parse_word("(-1)_[a+1] X_[a,a+1]"), "G"),
            "[.neg (a + 1), .X a (a + 1) _]",
        )
        self.assertEqual(
            pa.word_to_lean(pa.parse_word("((-1)_[a] X_[a,a+1])^2"), "P"),
            "[.negX a a (a + 1) _, .negX a a (a + 1) _]",
        )
        self.assertEqual(
            pa.word_to_lean(pa.parse_word("(H_[a,b] H_[c-1,d])"), "P"),
            "[.HH a b (c - 1) d _ _]",
        )

        # parse_equation & word_to_lean
        eq = pa.parse_equation("(-1)_[0] X_[0,1] ≈ X_[0,1] (-1)_[1]", label="(c1)")
        ok, _ = pa.verify_equation_semantics(eq, N=4)
        self.assertTrue(ok)
        self.assertEqual(pa.word_to_lean(eq.lhs, "G"), "[.neg 0, .X 0 1 (by decide)]")
        wp = pa.parse_word("(H_[0,1] H_[2,3]) ((-1)_[0] X_[1,2])")
        self.assertEqual(
            pa.word_to_lean(wp, "P"),
            "[.HH 0 1 2 3 (by decide) (by decide), .negX 0 1 2 (by decide)]",
        )
        # Powers of P_N pairs and mixed power + generator sequences emit valid flat WordP lists
        self.assertEqual(
            pa.word_to_lean(pa.parse_word("(H_[0,1] H_[3,2])^2"), "P"),
            "[.HH 0 1 3 2 (by decide) (by decide), .HH 0 1 3 2 (by decide) (by decide)]",
        )
        self.assertEqual(
            pa.word_to_lean(pa.parse_word("((-1)_[0] X_[0,1])^2 ((-1)_[1] (-1)_[2])"), "P"),
            "[.negX 0 0 1 (by decide), .negX 0 0 1 (by decide), .negNeg 1 2]",
        )
        self.assertEqual(
            pa.word_to_lean(pa.parse_word("((-1)_[0] X_[0,1])^0"), "P"),
            "[]",
        )
        self.assertEqual(
            pa.word_to_lean(pa.parse_word("((H_[0,1] H_[3,2]) ((-1)_[0] X_[1,2]))^2"), "P"),
            "[.HH 0 1 3 2 (by decide) (by decide), .negX 0 1 2 (by decide), "
            ".HH 0 1 3 2 (by decide) (by decide), .negX 0 1 2 (by decide)]",
        )
        for bad_p in ["(-1)_[0] (-1)_[1]", "(X_[0,1] (-1)_[2])^2", "(-1)_[0]^2"]:
            with self.assertRaises(ValueError, msg=f"Should reject non-P_N word {bad_p!r}"):
                pa.word_to_lean(pa.parse_word(bad_p), "P")

        # Malformed / degenerate inputs MUST raise ValueError (never AssertionError, even under -O)
        for bad in [
            "X_[0,1],,,...",
            "(-1)_[]",
            "X_[0,]",
            "X_[0,0]",
            "H_[a,a]",
            "X_[0,1",
            "(-1)^[0]",
            "(X_[0,1]",
            "W_",
        ]:
            with self.assertRaises(ValueError, msg=f"Should reject algebraic word {bad!r} with ValueError"):
                pa.parse_word(bad)

    def test_counterexample_diagram_not_equal(self) -> None:
        c1 = pd.parse_ascii_diagram("──H──Z──")
        c2 = pd.parse_ascii_diagram("──Z──H──")
        self.assertNotEqual(c1.sem(), c2.sem())

    def test_malformed_diagrams_rejected(self) -> None:
        bad_diagrams = [
            "  │  ",                      # no wire rows
            "──[H──",                     # unclosed bracket
            "──Q──",                      # unknown gate character
            "──[foo]──",                  # unknown bracketed gate label
            "──×──\n  │  \n─────",        # unpaired swap endpoint
            "──×──\n  │  \n──×──\n  │  \n──×──",  # 3 swap endpoints
            "──P──\n  │  \n─────",        # unpaired P
            "──□──\n  │  \n──□──",        # two ancilla boxes connected with no controls/target
        ]
        for bad in bad_diagrams:
            with self.assertRaises((pd.DiagramParseError, ValueError), msg=f"Should reject diagram {bad!r}"):
                pd.parse_ascii_diagram(bad)

        # C^2 Z with 3 wires and NO free ancilla wire must raise ValueError
        with self.assertRaises(ValueError):
            pd.parse_ascii_diagram("──●──\n  │  \n──●──\n  │  \n──●──")


class TestSection8EncodingDecoding(unittest.TestCase):
    """Exact ℚ(√2) semantic verification of Section 8 Gray-code Encoding (Def 8.2)
    and Decoding (Def 8.3) for n = 3 (8×8 matrices) matching Encoding.lean & Decoding.lean."""

    @staticmethod
    def gray_bits(n: int, a: int) -> tuple[int, ...]:
        g = a ^ (a >> 1)
        return tuple((g >> (n - 1 - i)) & 1 for i in range(n))

    @staticmethod
    def gray_to_bin(n: int, a: int) -> int:
        return a ^ (a >> 1)

    @classmethod
    def conj_gray(cls, n: int, M: qs.Matrix) -> qs.Matrix:
        N = 1 << n
        perm = [cls.gray_to_bin(n, a) for a in range(N)]
        return tuple(tuple(M[perm[a]][perm[b]] for b in range(N)) for a in range(N))

    @staticmethod
    def conj_ctrl(n: int, bs: list[int], body: qs.Circ) -> qs.Circ:
        xs = [qs.place(n, i, qs.X) for i, b in enumerate(bs) if b == 0]
        return qs.chain(n, xs + [body] + list(reversed(xs)))

    @classmethod
    def place_mc1(cls, n: int, k: int, x: list[int], y: list[int], body: qs.Circ) -> qs.Circ:
        targets = list(range(k)) + list(range(k + 1, n)) + [k]
        return qs.conj_perm(n, targets, cls.conj_ctrl(n, x + y, body))

    @classmethod
    def dn_neg_neg_adj(cls, n: int, a: int) -> qs.Circ:
        ga = cls.gray_bits(n, a)
        ga1 = cls.gray_bits(n, a + 1)
        k = next(j for j in range(n) if ga[j] != ga1[j])
        return cls.place_mc1_lean(n, k, list(ga[:k]), list(ga[k + 1 :]), qs.mcZ_anc(n - 1))

    @classmethod
    def dn_neg_neg(cls, n: int, a: int, b: int) -> qs.Circ:
        if a == b:
            return qs.id_n(n)
        lo, hi = (a, b) if a < b else (b, a)
        # seqProdLeft: f(hi-1) o ... o f(lo)
        gates = [cls.dn_neg_neg_adj(n, k) for k in range(lo, hi)]
        return qs.chain(n, gates)

    @classmethod
    def dn_neg_x_adj(cls, n: int, use_upper: bool, a: int) -> qs.Circ:
        ga = cls.gray_bits(n, a)
        ga1 = cls.gray_bits(n, a + 1)
        k = next(j for j in range(n) if ga[j] != ga1[j])
        beta = ga[k]
        if use_upper:
            body = qs.mcZX(n - 1) if beta == 0 else qs.mcXZ(n - 1)
        else:
            body = qs.mcXZ(n - 1) if beta == 0 else qs.mcZX(n - 1)
        return cls.place_mc1_lean(n, k, list(ga[:k]), list(ga[k + 1 :]), body)

    @classmethod
    def dn_neg_x_core(cls, n: int, use_upper: bool, a: int, b: int) -> qs.Circ:
        if b == a + 1:
            return cls.dn_neg_x_adj(n, use_upper, a)
        if (b - a) % 2 == 1:
            left = cls.dn_neg_x_adj(n, True, a)
            mid = cls.dn_neg_x_core(n, use_upper, a + 1, b)
            right = cls.dn_neg_x_adj(n, False, a)
            # .seq left (.seq mid right) => right first, then mid, then left!
            return qs.chain(n, [right, mid, left])
        else:
            left = cls.dn_neg_x_adj(n, False, b - 1)
            mid = cls.dn_neg_x_core(n, use_upper, a, b - 1)
            right = cls.dn_neg_x_adj(n, True, b - 1)
            return qs.chain(n, [right, mid, left])

    @classmethod
    def dn_neg_x(cls, n: int, c: int, a: int, b: int) -> qs.Circ:
        if a < b:
            base_a = cls.dn_neg_x_core(n, False, a, b)
            base_b = cls.dn_neg_x_core(n, True, a, b)
        else:
            base_a = cls.dn_neg_x_core(n, True, b, a)
            base_b = cls.dn_neg_x_core(n, False, b, a)
        if c == a:
            return base_a
        if c == b:
            return base_b
        return qs.seq(cls.dn_neg_neg(n, c, a), base_a)

    def test_dn3_negneg_all_64_pairs(self) -> None:
        for a in range(8):
            for b in range(8):
                c = self.dn_neg_neg(3, a, b)
                got = self.conj_gray(3, c.sem())
                exp = qs.mat_mul(pa.mat_gen_neg(8, a), pa.mat_gen_neg(8, b))
                self.assertEqual(got, exp, f"Dn3 negNeg({a},{b}) mismatch!")

    def test_dn3_negx_representative_triples(self) -> None:
        # Test adjacent, distance-2 (even), distance-3 (odd), reversed (a>b), and c ∉ {a, b}
        triples = [
            (0, 0, 1), (1, 0, 1), (2, 0, 1),
            (0, 0, 2), (2, 0, 2), (5, 0, 2),
            (0, 0, 3), (3, 0, 3), (7, 0, 3),
            (4, 4, 1), (1, 4, 1), (6, 4, 1),
            (0, 0, 7), (7, 0, 7), (3, 7, 0),
        ]
        for c_idx, a, b in triples:
            circ = self.dn_neg_x(3, c_idx, a, b)
            got = self.conj_gray(3, circ.sem())
            exp = qs.mat_mul(pa.mat_gen_neg(8, c_idx), pa.mat_gen_X(8, a, b))
            self.assertEqual(got, exp, f"Dn3 negX({c_idx}, {a}, {b}) mismatch!")

    def test_dn3_mcH_0132_and_gray_boxes(self) -> None:
        # Verify mcH_0132(3) == H_[0,1] H_[3,2] in Gray basis!
        sw12 = qs.swap_adj(3, 1)
        mch_0132 = self.conj_ctrl(3, [0], qs.chain(3, [sw12, qs.mcH_anc(1), sw12]))
        got = self.conj_gray(3, mch_0132.sem())
        exp = qs.mat_mul(pa.mat_gen_H(8, 0, 1), pa.mat_gen_H(8, 3, 2))
        self.assertEqual(got, exp, "mcH_0132(3) != H_[0,1] H_[3,2] in Gray basis!")

        # Verify Gray-box 1: G_3(0)=000, G_3(7)=100, G_3(1)=001, G_3(6)=101 -> j1=0, j2=2, x=[], y=[0], z=[]
        # H on wire 0, dashed box on wire 2, white control on wire 1
        gb1 = qs.conj_perm(3, [1, 0, 2], self.conj_ctrl(3, [0], qs.mcH_anc(1)))
        got1 = self.conj_gray(3, gb1.sem())
        exp1 = qs.mat_mul(pa.mat_gen_H(8, 0, 7), pa.mat_gen_H(8, 1, 6))
        self.assertEqual(got1, exp1, "Gray-box 1 (j1=0, j2=2) mismatch!")

        # Verify Gray-box 2: G_3(0)=000, G_3(1)=001, G_3(7)=100, G_3(6)=101 -> H on wire 2, dashed box on wire 0
        gb2 = qs.conj_perm(3, [1, 2, 0], self.conj_ctrl(3, [0], qs.mcH_anc(1)))
        got2 = self.conj_gray(3, gb2.sem())
        exp2 = qs.mat_mul(pa.mat_gen_H(8, 0, 1), pa.mat_gen_H(8, 7, 6))
        self.assertEqual(got2, exp2, "Gray-box 2 (j1=0, j2=2) mismatch!")

    @staticmethod
    def gray_inv(n: int, bits: list[int]) -> int:
        g = 0
        for b in bits:
            g = (g << 1) | b
        a = 0
        while g:
            a ^= g
            g >>= 1
        return a

    @classmethod
    def all_bits(cls, m: int) -> list[list[int]]:
        if m == 0:
            return [[]]
        sub = cls.all_bits(m - 1)
        return [[0] + s for s in sub] + [[1] + s for s in sub]

    @staticmethod
    def move_down(n: int, i: int, j: int) -> qs.Circ:
        if j <= i:
            return qs.id_n(n)
        return qs.chain(n, [qs.swap_adj(n, i + d) for d in range(j - i)])

    @staticmethod
    def move_up(n: int, i: int, j: int) -> qs.Circ:
        if j <= i:
            return qs.id_n(n)
        return qs.chain(n, [qs.swap_adj(n, i + d) for d in reversed(range(j - i))])

    @classmethod
    def place_mc1_lean(cls, n: int, k: int, x: list[int], y: list[int], body: qs.Circ) -> qs.Circ:
        return qs.chain(n, [cls.move_down(n, k, n - 1), cls.conj_ctrl(n, x + y, body), cls.move_up(n, k, n - 1)])

    @classmethod
    def place_mcH_Hbox(cls, n: int, j1: int, j2: int, x: list[int], y: list[int], z: list[int]) -> qs.Circ:
        return qs.chain(n, [
            cls.move_down(n, j2, n - 1),
            cls.move_down(n, j1, n - 2),
            cls.conj_ctrl(n, x + y + z, qs.mcH_anc(n - 2)),
            cls.move_up(n, j1, n - 2),
            cls.move_up(n, j2, n - 1),
        ])

    @classmethod
    def place_mcH_boxH(cls, n: int, j1: int, j2: int, x: list[int], y: list[int], z: list[int]) -> qs.Circ:
        return qs.chain(n, [
            cls.move_down(n, j1, n - 1),
            cls.move_down(n, j2 - 1, n - 2),
            cls.conj_ctrl(n, x + y + z, qs.mcH_anc(n - 2)),
            cls.move_up(n, j2 - 1, n - 2),
            cls.move_up(n, j1, n - 1),
        ])

    @classmethod
    def mcH_0132(cls, n: int) -> qs.Circ:
        return cls.conj_ctrl(
            n, [0] * (n - 2),
            qs.chain(n, [qs.swap_adj(n, n - 2), qs.mcH_anc(n - 2), qs.swap_adj(n, n - 2)]),
        )

    @classmethod
    def find_gray_box1(cls, n: int, a: int, b: int, c: int, d: int) -> tuple[int, int] | None:
        ga, gb, gc, gd = cls.gray_bits(n, a), cls.gray_bits(n, b), cls.gray_bits(n, c), cls.gray_bits(n, d)
        for j1 in range(n):
            for j2 in range(j1 + 1, n):
                if (
                    ga[j1] == 0 and ga[j2] == 0 and gb[j1] == 1 and gb[j2] == 0
                    and gc[j1] == 0 and gc[j2] == 1 and gd[j1] == 1 and gd[j2] == 1
                    and all(gb[i] == ga[i] and gc[i] == ga[i] and gd[i] == ga[i] for i in range(n) if i not in (j1, j2))
                ):
                    return (j1, j2)
        return None

    @classmethod
    def find_gray_box2(cls, n: int, a: int, b: int, c: int, d: int) -> tuple[int, int] | None:
        ga, gb, gc, gd = cls.gray_bits(n, a), cls.gray_bits(n, b), cls.gray_bits(n, c), cls.gray_bits(n, d)
        for j1 in range(n):
            for j2 in range(j1 + 1, n):
                if (
                    ga[j1] == 0 and ga[j2] == 0 and gb[j1] == 0 and gb[j2] == 1
                    and gc[j1] == 1 and gc[j2] == 0 and gd[j1] == 1 and gd[j2] == 1
                    and all(gb[i] == ga[i] and gc[i] == ga[i] and gd[i] == ga[i] for i in range(n) if i not in (j1, j2))
                ):
                    return (j1, j2)
        return None

    @staticmethod
    def even_transp4(a: int, b: int, c: int, d: int) -> list[tuple[int, int]]:
        def swap_apply(u: int, v: int, x: int) -> int:
            return v if x == u else (u if x == v else x)

        def opt(u: int, v: int) -> list[tuple[int, int]]:
            return [] if u == v else [(u, v)]

        t0 = opt(0, a)
        def p0(x: int) -> int:
            return swap_apply(0, a, x)
        t1 = opt(p0(1), b)
        def p1(x: int) -> int:
            return swap_apply(p0(1), b, p0(x))
        t2 = opt(p1(3), c)
        def p2(x: int) -> int:
            return swap_apply(p1(3), c, p1(x))
        t3 = opt(p2(2), d)
        raw = t3 + t2 + t1 + t0
        if len(raw) % 2 == 1:
            raw = raw + [(4, 5)]
        return raw

    @classmethod
    def dn_gen(cls, n: int, g: tuple) -> qs.Circ:
        tag = g[0]
        if tag == "negNeg":
            return cls.dn_neg_neg(n, g[1], g[2])
        if tag == "negX":
            return cls.dn_neg_x(n, g[1], g[2], g[3])
        if tag == "XX":
            return qs.seq(cls.dn_neg_x(n, g[1], g[1], g[2]), cls.dn_neg_x(n, g[2], g[3], g[4]))
        if tag == "HH":
            a, b, c, d = g[1], g[2], g[3], g[4]
            if len({a, b, c, d}) == 4:
                ga = cls.gray_bits(n, a)
                gb1 = cls.find_gray_box1(n, a, b, c, d)
                if gb1 is not None:
                    j1, j2 = gb1
                    return cls.place_mcH_Hbox(n, j1, j2, list(ga[:j1]), list(ga[j1 + 1 : j2]), list(ga[j2 + 1 :]))
                gb2 = cls.find_gray_box2(n, a, b, c, d)
                if gb2 is not None:
                    j1, j2 = gb2
                    return cls.place_mcH_boxH(n, j1, j2, list(ga[:j1]), list(ga[j1 + 1 : j2]), list(ga[j2 + 1 :]))
                ts = cls.even_transp4(a, b, c, d)
                sig = [("XX", ts[i][0], ts[i][1], ts[i + 1][0], ts[i + 1][1]) for i in range(0, len(ts), 2)]
                rts = list(reversed(ts))
                sigp = [("XX", rts[i][0], rts[i][1], rts[i + 1][0], rts[i + 1][1]) for i in range(0, len(rts), 2)]
                return qs.seq(cls.dn_word(n, sig), qs.seq(cls.mcH_0132(n), cls.dn_word(n, sigp)))
            avail = [x for x in range(1 << n) if x not in (a, b, c, d)]
            e, f = avail[0], avail[1]
            return qs.seq(cls.dn_gen(n, ("HH", a, b, e, f)), cls.dn_gen(n, ("HH", e, f, c, d)))
        raise ValueError(f"Unknown GenP tuple: {g}")

    @classmethod
    def canon_sigma_word(cls, a: int, b: int, c: int, d: int) -> tuple[list[tuple], list[tuple]]:
        ts = cls.even_transp4(a, b, c, d)
        sig = [("XX", ts[i][0], ts[i][1], ts[i + 1][0], ts[i + 1][1]) for i in range(0, len(ts), 2)]
        rts = list(reversed(ts))
        sigp = [("XX", rts[i][0], rts[i][1], rts[i + 1][0], rts[i + 1][1]) for i in range(0, len(rts), 2)]
        return sig, sigp

    @classmethod
    def dn_word(cls, n: int, w: list[tuple]) -> qs.Circ:
        acc = qs.id_n(n)
        for g in reversed(w):
            acc = qs.seq(cls.dn_gen(n, g), acc)
        return acc

    @classmethod
    @lru_cache(maxsize=None)
    def _dn_gen_sem(cls, n: int, g: tuple) -> qs.Matrix:
        tag = g[0]
        if tag == "negNeg":
            return cls.dn_neg_neg(n, g[1], g[2]).sem()
        if tag == "negX":
            return cls.dn_neg_x(n, g[1], g[2], g[3]).sem()
        if tag == "XX":
            return qs.mat_mul(
                cls._dn_gen_sem(n, ("negX", g[1], g[1], g[2])),
                cls._dn_gen_sem(n, ("negX", g[2], g[3], g[4])),
            )
        if tag == "HH":
            a, b, c, d = g[1], g[2], g[3], g[4]
            if len({a, b, c, d}) == 4:
                ga = cls.gray_bits(n, a)
                gb1 = cls.find_gray_box1(n, a, b, c, d)
                if gb1 is not None:
                    j1, j2 = gb1
                    return cls.place_mcH_Hbox(n, j1, j2, list(ga[:j1]), list(ga[j1 + 1 : j2]), list(ga[j2 + 1 :])).sem()
                gb2 = cls.find_gray_box2(n, a, b, c, d)
                if gb2 is not None:
                    j1, j2 = gb2
                    return cls.place_mcH_boxH(n, j1, j2, list(ga[:j1]), list(ga[j1 + 1 : j2]), list(ga[j2 + 1 :])).sem()
                sig, sigp = cls.canon_sigma_word(a, b, c, d)
                return qs.mat_mul(
                    cls._dn_word_sem(n, tuple(sig)),
                    qs.mat_mul(cls._mcH_0132_sem(n), cls._dn_word_sem(n, tuple(sigp))),
                )
            avail = [x for x in range(1 << n) if x not in (a, b, c, d)]
            e, f = avail[0], avail[1]
            return qs.mat_mul(
                cls._dn_gen_sem(n, ("HH", a, b, e, f)),
                cls._dn_gen_sem(n, ("HH", e, f, c, d)),
            )
        raise ValueError(f"Unknown GenP tuple: {g}")

    @classmethod
    @lru_cache(maxsize=None)
    def _mcH_0132_sem(cls, n: int) -> qs.Matrix:
        return cls.mcH_0132(n).sem()

    @classmethod
    def _dn_word_sem(cls, n: int, w: Sequence[tuple]) -> qs.Matrix:
        acc = qs.mat_id(1 << n)
        for g in w:
            acc = qs.mat_mul(acc, cls._dn_gen_sem(n, g))
        return acc

    def test_appendix_d_multi_controlled_laws(self) -> None:
        # Exact Q(sqrt(2)) verification of PP^2 = id2 and all 5 fields of AppendixDMultiControlledLaws
        self.assertEqual(qs.seq(qs.PP, qs.PP).sem(), qs.id_n(2).sem(), "PP^2 != id2")
        for k in range(4):
            mz = qs.mcZ_anc(k)
            self.assertEqual(qs.seq(mz, mz).sem(), qs.id_n(k + 1).sem(), f"mcZ_anc_invol({k}) failed")
            self.assertEqual(qs.seq(qs.mcZX(k), qs.mcXZ(k)).sem(), qs.id_n(k + 1).sem(), f"mcZX_mcXZ_inv({k}) failed")
            for i in range(max(0, k - 1)):
                sw = qs.swap_adj(k + 1, i)
                self.assertEqual(qs.chain(k + 1, [sw, mz, sw]).sem(), mz.sem(), f"mcZ_anc_swap_ctrl({k},{i}) failed")
            flip = qs.place(k + 2, k, qs.X)
            mz1 = qs.mcZ_anc(k + 1)
            self.assertEqual(
                qs.seq(qs.chain(k + 2, [flip, mz1, flip]), mz1).sem(),
                qs.par(mz, qs.ID1).sem(),
                f"mcZ_anc_merge_ctrl({k}) failed",
            )
        for k in range(3):
            mh = qs.mcH_anc(k)
            self.assertEqual(qs.seq(mh, mh).sem(), qs.id_n(k + 2).sem(), f"mcH_anc_invol({k}) failed")

    def test_lemma_8_4_and_8_5_all_n3(self) -> None:
        for k in range(3):
            rem = 2 - k
            for x in self.all_bits(k):
                for y in self.all_bits(rem):
                    a = self.gray_inv(3, x + [0] + y)
                    b = self.gray_inv(3, x + [1] + y)
                    # Confirm Lean's moveDown/moveUp placeMc1 agrees with conj_perm placement
                    self.assertEqual(
                        self.place_mc1_lean(3, k, x, y, qs.mcZ_anc(2)).sem(),
                        self.place_mc1(3, k, x, y, qs.mcZ_anc(2)).sem(),
                    )
                    self.assertEqual(
                        self.dn_neg_neg(3, a, b).sem(),
                        self.place_mc1_lean(3, k, x, y, qs.mcZ_anc(2)).sem(),
                    )
                    self.assertEqual(
                        self.dn_neg_x(3, a, a, b).sem(),
                        self.place_mc1_lean(3, k, x, y, qs.mcXZ(2)).sem(),
                    )
                    self.assertEqual(
                        self.dn_neg_x(3, b, a, b).sem(),
                        self.place_mc1_lean(3, k, x, y, qs.mcZX(2)).sem(),
                    )

    @classmethod
    def _encode_gate(cls, n: int, k: int, rem: int, kind: str, paper_l0: bool = False) -> list[tuple]:
        """Encode elementary gate at (k, rem).
        `paper_l0=False` matches `Encoding.lean:218-297` (`x ++ [0/1, ...]`);
        `paper_l0=True` matches Clément (2026) Def 8.2 p. 11 (`[0/1] ++ x ++ [...]`)."""
        if kind == "Z":
            if rem >= 1:
                return [("negNeg", cls.gray_inv(n, x + [1, 0] + y), cls.gray_inv(n, x + [1, 1] + y))
                        for x in cls.all_bits(k) for y in cls.all_bits(rem - 1)]
            if paper_l0:
                return [("negNeg", cls.gray_inv(n, [0] + x + [1]), cls.gray_inv(n, [1] + x + [1]))
                        for x in cls.all_bits(k - 1)]
            return [("negNeg", cls.gray_inv(n, x + [0, 1]), cls.gray_inv(n, x + [1, 1]))
                    for x in cls.all_bits(k - 1)]
        if kind == "CZ":
            if rem >= 1:
                return [("negNeg", cls.gray_inv(n, x + [1, 1, 0] + y), cls.gray_inv(n, x + [1, 1, 1] + y))
                        for x in cls.all_bits(k) for y in cls.all_bits(rem - 1)]
            if paper_l0:
                return [("negNeg", cls.gray_inv(n, [0] + x + [1, 1]), cls.gray_inv(n, [1] + x + [1, 1]))
                        for x in cls.all_bits(k - 1)]
            return [("negNeg", cls.gray_inv(n, x + [0, 1, 1]), cls.gray_inv(n, x + [1, 1, 1]))
                    for x in cls.all_bits(k - 1)]
        if kind == "H":
            if rem >= 1:
                return [("HH", cls.gray_inv(n, x + [0, 0] + y), cls.gray_inv(n, x + [1, 0] + y),
                         cls.gray_inv(n, x + [0, 1] + y), cls.gray_inv(n, x + [1, 1] + y))
                        for x in cls.all_bits(k) for y in cls.all_bits(rem - 1)]
            if paper_l0:
                return [("HH", cls.gray_inv(n, [0] + x + [0]), cls.gray_inv(n, [0] + x + [1]),
                         cls.gray_inv(n, [1] + x + [0]), cls.gray_inv(n, [1] + x + [1]))
                        for x in cls.all_bits(k - 1)]
            return [("HH", cls.gray_inv(n, x + [0, 0]), cls.gray_inv(n, x + [0, 1]),
                     cls.gray_inv(n, x + [1, 0]), cls.gray_inv(n, x + [1, 1]))
                    for x in cls.all_bits(k - 1)]
        if kind == "CH":
            if rem >= 1:
                return [("HH", cls.gray_inv(n, x + [1, 0, 0] + y), cls.gray_inv(n, x + [1, 1, 0] + y),
                         cls.gray_inv(n, x + [1, 0, 1] + y), cls.gray_inv(n, x + [1, 1, 1] + y))
                        for x in cls.all_bits(k) for y in cls.all_bits(rem - 1)]
            if paper_l0:
                return [("HH", cls.gray_inv(n, [0] + x + [1, 0]), cls.gray_inv(n, [0] + x + [1, 1]),
                         cls.gray_inv(n, [1] + x + [1, 0]), cls.gray_inv(n, [1] + x + [1, 1]))
                        for x in cls.all_bits(k - 1)]
            return [("HH", cls.gray_inv(n, x + [0, 1, 0]), cls.gray_inv(n, x + [0, 1, 1]),
                     cls.gray_inv(n, x + [1, 1, 0]), cls.gray_inv(n, x + [1, 1, 1]))
                    for x in cls.all_bits(k - 1)]
        if kind == "SWAP":
            pa_w = [("negX", cls.gray_inv(n, x + [1, 1] + y), cls.gray_inv(n, x + [1, 0] + y),
                     cls.gray_inv(n, x + [1, 1] + y))
                    for x in cls.all_bits(k) for y in cls.all_bits(rem)]
            pb_w = [("negX", cls.gray_inv(n, x + [0, 1] + y), cls.gray_inv(n, x + [0, 1] + y),
                     cls.gray_inv(n, x + [1, 1] + y))
                    for x in cls.all_bits(k) for y in cls.all_bits(rem)]
            return cls._encode_gate(n, k, rem, "CZ", paper_l0=paper_l0) + pa_w + pb_w + pa_w
        raise ValueError(f"Unknown gate kind {kind!r}")

    def test_lemma_8_6_all_12_placements_n3(self) -> None:
        # Check both Encoding.lean's E_{k,0} and Clément (2026) Def 8.2 p. 11 E_{k,0}
        gate_map = {"Z": qs.Z, "H": qs.H, "CZ": qs.CZ, "CH": qs.CH, "SWAP": qs.SWAP}
        for paper_l0 in (False, True):
            placements = [
                (0, "Z", 2), (1, "Z", 1), (2, "Z", 0),
                (0, "H", 2), (1, "H", 1), (2, "H", 0),
                (0, "CZ", 1), (1, "CZ", 0),
                (0, "CH", 1), (1, "CH", 0),
                (0, "SWAP", 1), (1, "SWAP", 0),
            ]
            for k, kind, rem in placements:
                word = self._encode_gate(3, k, rem, kind, paper_l0=paper_l0)
                self.assertEqual(
                    self._dn_word_sem(3, word),
                    qs.place(3, k, gate_map[kind]).sem(),
                    f"Lemma 8.6 n=3 mismatch for {kind} at ({k},{rem}), paper_l0={paper_l0}",
                )
        # Document & verify the syntactic difference between Encoding.lean and Def 8.2 p. 11 at l=0
        self.assertNotEqual(
            self._encode_gate(3, 2, 0, "Z", paper_l0=False),
            self._encode_gate(3, 2, 0, "Z", paper_l0=True),
        )
        self.assertNotEqual(
            self._encode_gate(3, 2, 0, "H", paper_l0=False),
            self._encode_gate(3, 2, 0, "H", paper_l0=True),
        )

    def test_dn3_exhaustive_negx_hh_and_all_27_fig8_equations(self) -> None:
        # 1. Exhaustive DnNegX check over ALL 448 triples (c, a, b) with a != b at n=3
        for c in range(8):
            for a in range(8):
                for b in range(8):
                    if a == b:
                        continue
                    got = self.conj_gray(3, self._dn_gen_sem(3, ("negX", c, a, b)))
                    exp = qs.mat_mul(pa.mat_gen_neg(8, c), pa.mat_gen_X(8, a, b))
                    self.assertEqual(got, exp, f"Dn3 negX({c},{a},{b}) mismatch!")

        # 2. Exhaustive DnHH check over ALL 3136 quadruples (a, b, c, d) with a != b, c != d at n=3
        gb1_tuples: list[tuple[int, int, int, int]] = []
        gb2_tuples: list[tuple[int, int, int, int]] = []
        for a in range(8):
            for b in range(8):
                if a == b:
                    continue
                for c in range(8):
                    for d in range(8):
                        if c == d:
                            continue
                        if self.find_gray_box1(3, a, b, c, d) is not None:
                            gb1_tuples.append((a, b, c, d))
                        if self.find_gray_box2(3, a, b, c, d) is not None:
                            gb2_tuples.append((a, b, c, d))
                        got = self.conj_gray(3, self._dn_gen_sem(3, ("HH", a, b, c, d)))
                        exp = qs.mat_mul(pa.mat_gen_H(8, a, b), pa.mat_gen_H(8, c, d))
                        self.assertEqual(got, exp, f"DnHH({a},{b},{c},{d}) semantic mismatch!")
        self.assertEqual(len(gb1_tuples), 6)
        self.assertEqual(len(gb2_tuples), 6)

        # 3. Verify Lemma 8.8 semantic preservation for ALL 27 Figure 8 equations (20)-(46) at n=3!
        sig35, sigp35 = self.canon_sigma_word(0, 2, 1, 5)
        eqs: list[tuple[str, list[tuple], list[tuple]]] = [
            ("eq20", [("negNeg", 3, 3)], []),
            ("eq21", [("negNeg", 2, 5)], [("negNeg", 5, 2)]),
            ("eq22", [("negNeg", 1, 4), ("negNeg", 4, 7)], [("negNeg", 1, 7)]),
            ("eq23", [("negNeg", 2, 3)], [("negX", 2, 2, 3), ("negX", 2, 2, 3)]),
            ("eq24", [("negX", 1, 1, 2), ("negX", 2, 2, 3), ("negX", 1, 1, 2)],
             [("negX", 2, 2, 3), ("negX", 1, 1, 2), ("negX", 2, 2, 3)]),
            ("eq25", [("negX", 1, 1, 4)], [("negX", 2, 1, 2), ("negX", 2, 2, 4), ("negX", 1, 1, 2)]),
            ("eq26", [("negX", 4, 1, 4)], [("negX", 2, 1, 2), ("negX", 4, 2, 4), ("negX", 1, 1, 2)]),
            ("eq27", [("negX", 1, 1, 5)], [("negX", 4, 4, 5), ("negX", 1, 1, 4), ("negX", 5, 4, 5)]),
            ("eq28", [("negX", 5, 1, 5)], [("negX", 4, 4, 5), ("negX", 4, 1, 4), ("negX", 5, 4, 5)]),
            ("eq29", [("negX", 3, 3, 4), ("negX", 4, 3, 4)], []),
            ("eq30", [("negX", 6, 1, 4)], [("negNeg", 6, 1), ("negX", 1, 1, 4)]),
            ("eq31", [("negNeg", 3, 6), ("negX", 2, 2, 3)], [("negX", 2, 2, 3), ("negNeg", 2, 6)]),
            ("eq32", [("negX", 1, 1, 2), ("negX", 4, 4, 5)], [("negX", 4, 4, 5), ("negX", 1, 1, 2)]),
            ("eq33", [("negX", 5, 2, 5)], [("negX", 5, 5, 2)]),
            ("eq34", [("XX", 0, 3, 5, 7)], [("negX", 0, 0, 3), ("negX", 3, 5, 7)]),
            ("eq35", [("HH", 0, 2, 1, 5)], sig35 + [("HH", 0, 1, 3, 2)] + sigp35),
            ("eq39", [("negNeg", 0, 1), ("HH", 0, 1, 3, 2)], [("HH", 0, 1, 3, 2), ("negNeg", 0, 1)]),
            ("eq40", [("negNeg", 3, 4), ("HH", 0, 1, 3, 2)], [("HH", 0, 1, 3, 2), ("negNeg", 3, 4), ("negX", 2, 2, 3)]),
            ("eq41", [("HH", 0, 1, 3, 2), ("HH", 0, 1, 3, 2)], []),
            ("eq42_overlap", [("HH", 0, 1, 3, 4), ("HH", 3, 4, 1, 2)], [("HH", 0, 1, 1, 2)]),
            ("eq42_same", [("HH", 0, 1, 2, 3), ("HH", 2, 3, 0, 1)], [("HH", 0, 1, 0, 1)]),
            ("eq43", [("HH", 0, 1, 3, 2), ("HH", 3, 2, 4, 5)],
             [("XX", 0, 3, 1, 2), ("HH", 3, 2, 4, 5), ("XX", 0, 3, 1, 2)]),
            ("eq44", [("XX", 0, 3, 1, 2), ("HH", 0, 1, 3, 2)], [("HH", 0, 1, 3, 2), ("XX", 0, 3, 1, 2)]),
            ("eq45", [("HH", 0, 1, 7, 6), ("HH", 0, 3, 1, 2), ("HH", 0, 1, 7, 6), ("negNeg", 0, 1), ("HH", 0, 3, 1, 2)],
             [("HH", 0, 3, 1, 2), ("negNeg", 0, 1), ("HH", 0, 1, 7, 6), ("HH", 0, 3, 1, 2), ("HH", 0, 1, 7, 6)]),
            ("eq46", [("HH", 0, 1, 7, 6), ("HH", 0, 3, 1, 2), ("HH", 3, 4, 2, 5), ("HH", 3, 2, 4, 5),
                      ("HH", 7, 6, 4, 5), ("negNeg", 2, 3), ("HH", 3, 4, 2, 5), ("HH", 0, 3, 1, 2)],
             [("HH", 0, 3, 1, 2), ("HH", 3, 4, 2, 5), ("negNeg", 2, 3), ("HH", 7, 6, 4, 5),
              ("HH", 3, 2, 4, 5), ("HH", 3, 4, 2, 5), ("HH", 0, 3, 1, 2), ("HH", 0, 1, 7, 6)]),
        ]
        # Add ALL Gray-box 1 (eq36), ALL Gray-box 2 (eq37) under canonW1/canonW2, and ALL eq38 (a=4,5,6)
        for a, b, c, d in gb1_tuples:
            sig, sigp = self.canon_sigma_word(a, b, c, d)
            eqs.append((f"eq36({a},{b},{c},{d})", [("HH", a, b, c, d)], sig + [("HH", 0, 1, 3, 2)] + sigp))
        for a, b, c, d in gb2_tuples:
            sig, sigp = self.canon_sigma_word(a, b, c, d)
            eqs.append((f"eq37({a},{b},{c},{d})", [("HH", a, b, c, d)], sig + [("HH", 0, 1, 3, 2)] + sigp))
        for a in range(4, 7):
            eqs.append((f"eq38(a={a})", [("negX", a, a, a + 1), ("HH", 0, 1, 3, 2)],
                        [("HH", 0, 1, 3, 2), ("negX", a, a, a + 1)]))

        for label, lhs, rhs in eqs:
            self.assertEqual(
                self._dn_word_sem(3, lhs),
                self._dn_word_sem(3, rhs),
                f"Lemma 8.8 n=3 {label} mismatch",
            )

    def test_dn4_placements_and_lemma_8_6_8_8(self) -> None:
        self.assertEqual(
            self.conj_gray(4, self.mcH_0132(4).sem()),
            qs.mat_mul(pa.mat_gen_H(16, 0, 1), pa.mat_gen_H(16, 3, 2)),
        )
        for j1 in range(4):
            for j2 in range(j1 + 1, 4):
                x = [(i + 1) % 2 for i in range(j1)]
                y = [i % 2 for i in range(j2 - j1 - 1)]
                z = [(i + 1) % 2 for i in range(3 - j2)]
                a = self.gray_inv(4, x + [0] + y + [0] + z)
                b1 = self.gray_inv(4, x + [1] + y + [0] + z)
                c1 = self.gray_inv(4, x + [0] + y + [1] + z)
                d = self.gray_inv(4, x + [1] + y + [1] + z)
                self.assertEqual(
                    self.conj_gray(4, self.place_mcH_Hbox(4, j1, j2, x, y, z).sem()),
                    qs.mat_mul(pa.mat_gen_H(16, a, b1), pa.mat_gen_H(16, c1, d)),
                )
                self.assertEqual(
                    self.conj_gray(4, self.place_mcH_boxH(4, j1, j2, x, y, z).sem()),
                    qs.mat_mul(pa.mat_gen_H(16, a, c1), pa.mat_gen_H(16, b1, d)),
                )
        for k in range(4):
            x = [(i + 1) % 2 for i in range(k)]
            y = [i % 2 for i in range(3 - k)]
            a = self.gray_inv(4, x + [0] + y)
            b = self.gray_inv(4, x + [1] + y)
            self.assertEqual(
                self.conj_gray(4, self.place_mc1_lean(4, k, x, y, qs.mcZ_anc(3)).sem()),
                qs.mat_mul(pa.mat_gen_neg(16, a), pa.mat_gen_neg(16, b)),
            )
            self.assertEqual(
                self.conj_gray(4, self.place_mc1_lean(4, k, x, y, qs.mcXZ(3)).sem()),
                qs.mat_mul(pa.mat_gen_neg(16, a), pa.mat_gen_X(16, a, b)),
            )
            self.assertEqual(
                self.conj_gray(4, self.place_mc1_lean(4, k, x, y, qs.mcZX(3)).sem()),
                qs.mat_mul(pa.mat_gen_neg(16, b), pa.mat_gen_X(16, a, b)),
            )
        # Verify Lemma 8.6 at n=4 for l=0 (both Encoding.lean and paper Def 8.2) on Z, H, CZ, CH
        for paper_l0 in (False, True):
            for kind, k, gate in [("Z", 3, qs.Z), ("H", 3, qs.H), ("CZ", 2, qs.CZ), ("CH", 2, qs.CH)]:
                w = self._encode_gate(4, k, 0, kind, paper_l0=paper_l0)
                self.assertEqual(
                    self._dn_word_sem(4, w),
                    qs.place(4, k, gate).sem(),
                    f"Lemma 8.6 n=4 mismatch for {kind} at l=0, paper_l0={paper_l0}",
                )
        # Verify Lemma 8.8 Equations (38)-(41), (45), (46) at n=4
        eqs4 = [
            ("eq38(a=4)", [("negX", 4, 4, 5), ("HH", 0, 1, 3, 2)], [("HH", 0, 1, 3, 2), ("negX", 4, 4, 5)]),
            ("eq39", [("negNeg", 0, 1), ("HH", 0, 1, 3, 2)], [("HH", 0, 1, 3, 2), ("negNeg", 0, 1)]),
            ("eq40", [("negNeg", 3, 4), ("HH", 0, 1, 3, 2)], [("HH", 0, 1, 3, 2), ("negNeg", 3, 4), ("negX", 2, 2, 3)]),
            ("eq41", [("HH", 0, 1, 3, 2), ("HH", 0, 1, 3, 2)], []),
            ("eq45", [("HH", 0, 1, 7, 6), ("HH", 0, 3, 1, 2), ("HH", 0, 1, 7, 6), ("negNeg", 0, 1), ("HH", 0, 3, 1, 2)],
             [("HH", 0, 3, 1, 2), ("negNeg", 0, 1), ("HH", 0, 1, 7, 6), ("HH", 0, 3, 1, 2), ("HH", 0, 1, 7, 6)]),
            ("eq46", [("HH", 0, 1, 7, 6), ("HH", 0, 3, 1, 2), ("HH", 3, 4, 2, 5), ("HH", 3, 2, 4, 5),
                      ("HH", 7, 6, 4, 5), ("negNeg", 2, 3), ("HH", 3, 4, 2, 5), ("HH", 0, 3, 1, 2)],
             [("HH", 0, 3, 1, 2), ("HH", 3, 4, 2, 5), ("negNeg", 2, 3), ("HH", 7, 6, 4, 5),
              ("HH", 3, 2, 4, 5), ("HH", 3, 4, 2, 5), ("HH", 0, 3, 1, 2), ("HH", 0, 1, 7, 6)]),
        ]
        for label, lhs, rhs in eqs4:
            self.assertEqual(self._dn_word_sem(4, lhs), self._dn_word_sem(4, rhs), f"Lemma 8.8 n=4 {label} mismatch")


class TestPdfPipelineSynthetic(unittest.TestCase):
    """Directly exercises the PDF span reconstructor (parse_algebraic) and TikZ vector-primitive
    compiler (parse_diagrams) without requiring external PDF files outside the repository."""

    def test_reconstruct_spans_superscripts_and_subscripts(self) -> None:
        # Simulate PDF spans for `((-1)_[a] X_[a,a+1])^2` with baseline y=100, superscript y=95, subscript y=104
        spans = [
            {"text": "((−1)", "bbox": (10.0, 96.0, 30.0, 104.0), "size": 10.0},
            {"text": "[𝑎]", "bbox": (30.5, 101.0, 40.0, 107.0), "size": 7.0},
            {"text": "𝑋", "bbox": (42.0, 96.0, 50.0, 104.0), "size": 10.0},
            {"text": "[𝑎,𝑎+1]", "bbox": (50.5, 101.0, 72.0, 107.0), "size": 7.0},
            {"text": ")", "bbox": (72.5, 96.0, 76.0, 104.0), "size": 10.0},
            {"text": "2", "bbox": (76.5, 92.0, 81.0, 98.0), "size": 7.0},
        ]
        expr = pa._reconstruct_spans_to_expr(spans)
        w = pa.parse_word(expr)
        m = pa.eval_word_matrix(w, 4, {"a": 1})
        expected = pa.eval_word_matrix(pa.parse_word("(-1)_[1] (-1)_[2]"), 4, {})
        self.assertEqual(m, expected)

    def test_compile_pdf_subdiagram_tikz_primitives(self) -> None:
        # Build TikZ-like primitives for 2-qubit Axiom (10) LHS: CH followed by CZ_TOP_WHITE
        # Wires at y = 100.0 (wire 0) and y = 120.0 (wire 1), x in [20, 90]
        prims = pd.PdfPagePrimitives(
            page_num=4,
            width=600.0,
            height=800.0,
            segments=[
                pd.PdfSegment(20.0, 100.0, 90.0, 100.0),  # wire 0
                pd.PdfSegment(20.0, 120.0, 90.0, 120.0),  # wire 1
                pd.PdfSegment(40.0, 100.0, 40.0, 114.0),  # vertical connector at x=40 (CH)
                pd.PdfSegment(70.0, 100.0, 70.0, 120.0),  # vertical connector at x=70 (CZ_TOP_WHITE)
            ],
            circles=[
                pd.PdfCircle(40.0, 100.0, 1.8, filled=True, stroked=True, fill_gray=0.0),   # black dot
                pd.PdfCircle(70.0, 100.0, 1.8, filled=True, stroked=True, fill_gray=1.0),   # white dot
                pd.PdfCircle(70.0, 120.0, 1.8, filled=True, stroked=True, fill_gray=0.0),   # black dot
            ],
            rects=[
                pd.PdfRect(35.0, 114.0, 45.0, 126.0, dashed=False),  # H box on wire 1 at x=40
            ],
            texts=[
                pd.PdfText("H", 40.0, 120.0, 9.0),
            ],
        )
        reg = pd.compile_pdf_subdiagram(prims, (15.0, 90.0, 95.0, 130.0))
        self.assertIsNotNone(reg.circ)
        self.assertEqual(reg.circ.arity, 2)
        self.assertEqual(reg.circ.sem(), qs.chain(2, [qs.CH, qs.CZ_TOP_WHITE]).sem())

        # Build TikZ-like primitives for 3-qubit mcZ_anc(2) (controls on wires 0,1 + dashed box on wire 2)
        prims_mc = pd.PdfPagePrimitives(
            page_num=4,
            width=600.0,
            height=800.0,
            segments=[
                pd.PdfSegment(10.0, 50.0, 70.0, 50.0),
                pd.PdfSegment(10.0, 70.0, 70.0, 70.0),
                pd.PdfSegment(10.0, 90.0, 70.0, 90.0),
                pd.PdfSegment(40.0, 50.0, 40.0, 84.0),
            ],
            circles=[
                pd.PdfCircle(40.0, 50.0, 1.8, filled=True, stroked=True, fill_gray=0.0),
                pd.PdfCircle(40.0, 70.0, 1.8, filled=True, stroked=True, fill_gray=0.0),
            ],
            rects=[
                pd.PdfRect(34.0, 84.0, 46.0, 96.0, dashed=True),
            ],
            texts=[],
        )
        reg_mc = pd.compile_pdf_subdiagram(prims_mc, (5.0, 40.0, 75.0, 105.0))
        self.assertIsNotNone(reg_mc.circ)
        self.assertEqual(reg_mc.circ.sem(), qs.mcZ_anc(2).sem())

        # Build TikZ-like primitives for SWAP crossing diagonals on 2 wires
        prims_sw = pd.PdfPagePrimitives(
            page_num=4,
            width=600.0,
            height=800.0,
            segments=[
                pd.PdfSegment(10.0, 50.0, 30.0, 50.0),
                pd.PdfSegment(10.0, 70.0, 30.0, 70.0),
                pd.PdfSegment(50.0, 50.0, 70.0, 50.0),
                pd.PdfSegment(50.0, 70.0, 70.0, 70.0),
                pd.PdfSegment(30.0, 50.0, 50.0, 70.0),  # diagonal 1
                pd.PdfSegment(30.0, 70.0, 50.0, 50.0),  # diagonal 2
            ],
        )
        reg_sw = pd.compile_pdf_subdiagram(prims_sw, (5.0, 40.0, 75.0, 80.0))
        self.assertIsNotNone(reg_sw.circ)
        self.assertEqual(reg_sw.circ.sem(), qs.SWAP.sem())

    def test_parser_bugfix_regressions(self) -> None:
        # 1. Underscore + bracket + superscript span reconstruction (`X_` + `[a,b]` + `2`)
        spans_x2 = [
            {"text": "X_", "bbox": (10.0, 96.0, 20.0, 104.0), "size": 10.0},
            {"text": "[a,b]", "bbox": (20.5, 101.0, 35.0, 107.0), "size": 7.0},
            {"text": "2", "bbox": (35.5, 92.0, 40.0, 98.0), "size": 7.0},
        ]
        expr_x2 = pa._reconstruct_spans_to_expr(spans_x2)
        self.assertEqual(pa.parse_word(expr_x2), pa.parse_word("X_[a,b]^2"))

        # 2. verify_equation_semantics with negative offsets (`c-1`) and multi-var offset spacing
        eq_neg_off = pa.parse_equation("(-1)_[c-1] (-1)_[c] ≈ (-1)_[c] (-1)_[c-1]", label="(test_off)")
        ok, _ = pa.verify_equation_semantics(eq_neg_off, N=8)
        self.assertTrue(ok)
        eq_auto_space = pa.parse_equation(
            "((-1)_[a] X_[a,a+1]) ((-1)_[b] X_[b,b+1]) ≈ ((-1)_[b] X_[b,b+1]) ((-1)_[a] X_[a,a+1])",
            label="(unlabeled_32)",
        )
        ok2, _ = pa.verify_equation_semantics(eq_auto_space, N=8)
        self.assertTrue(ok2)

        # 3. Sequential powers and Lemma 7.1 normal form in parse_diagram_expr
        c_seq_pow = pd.parse_diagram_expr("(──H──)^2 (──Z──)^2")
        self.assertEqual(c_seq_pow.sem(), qs.ID1.sem())
        lhs_nf, rhs_nf = pd.parse_diagram_expr("──H── (──H──Z──)^8 = ──H──")
        self.assertEqual(lhs_nf.sem(), rhs_nf.sem())
        c_nf3 = pd.parse_diagram_expr("──H── (──H──Z──)^3")
        exp_nf3 = qs.chain(1, [qs.H, qs.power(1, qs.chain(1, [qs.H, qs.Z]), 3)])
        self.assertEqual(c_nf3.sem(), exp_nf3.sem())
        for bad_expr in ("(──H──", "──H──)", "(──H──)^x"):
            with self.assertRaises(pd.DiagramParseError):
                pd.parse_diagram_expr(bad_expr)

        # 4. Dashed vertical connector `┆` between P boxes in ASCII string diagrams
        c_pp_dashed = pd.parse_ascii_diagram("──P──\n  ┆  \n──P──")
        self.assertEqual(c_pp_dashed.sem(), qs.PP.sem())

        # 5. Parallel PP ⊗ PP (4 P boxes in one PDF column, connected by dashed vertical segments)
        prims_pp2 = pd.PdfPagePrimitives(
            page_num=1, width=200.0, height=200.0,
            segments=[
                pd.PdfSegment(10.0, 20.0, 90.0, 20.0),
                pd.PdfSegment(10.0, 40.0, 90.0, 40.0),
                pd.PdfSegment(10.0, 60.0, 90.0, 60.0),
                pd.PdfSegment(10.0, 80.0, 90.0, 80.0),
                pd.PdfSegment(50.0, 25.0, 50.0, 35.0, dashed=True),
                pd.PdfSegment(50.0, 65.0, 50.0, 75.0, dashed=True),
            ],
            rects=[
                pd.PdfRect(45.0, 15.0, 55.0, 25.0, dashed=False),
                pd.PdfRect(45.0, 35.0, 55.0, 45.0, dashed=False),
                pd.PdfRect(45.0, 55.0, 55.0, 65.0, dashed=False),
                pd.PdfRect(45.0, 75.0, 55.0, 85.0, dashed=False),
            ],
            texts=[
                pd.PdfText("𝑃", 50.0, 20.0, 8.0),
                pd.PdfText("𝑃", 50.0, 40.0, 8.0),
                pd.PdfText("P", 50.0, 60.0, 8.0),
                pd.PdfText("P", 50.0, 80.0, 8.0),
            ],
        )
        reg_pp2 = pd.compile_pdf_subdiagram(prims_pp2, (5.0, 5.0, 95.0, 95.0))
        self.assertIsNotNone(reg_pp2.circ)
        self.assertEqual(reg_pp2.circ.sem(), qs.par(qs.PP, qs.PP).sem())

        # 6. Box labels: `−ZX` compiles as `XZ` (=-ZX), while symbolic `(-1)^a ZX` is NOT silently compiled as `Z`
        prims_neg_zx = pd.PdfPagePrimitives(
            page_num=1, width=200.0, height=100.0,
            segments=[pd.PdfSegment(10.0, 20.0, 90.0, 20.0)],
            rects=[pd.PdfRect(40.0, 14.0, 60.0, 26.0, dashed=False)],
            texts=[pd.PdfText("−ZX", 50.0, 20.0, 8.0)],
        )
        reg_neg_zx = pd.compile_pdf_subdiagram(prims_neg_zx, (5.0, 5.0, 95.0, 40.0))
        self.assertIsNotNone(reg_neg_zx.circ)
        self.assertEqual(reg_neg_zx.circ.sem(), qs.XZ.sem())

        prims_sym_zx = pd.PdfPagePrimitives(
            page_num=1, width=200.0, height=100.0,
            segments=[pd.PdfSegment(10.0, 20.0, 90.0, 20.0)],
            rects=[pd.PdfRect(35.0, 14.0, 65.0, 26.0, dashed=False)],
            texts=[pd.PdfText("(-1)^a ZX", 50.0, 20.0, 8.0)],
        )
        reg_sym_zx = pd.compile_pdf_subdiagram(prims_sym_zx, (5.0, 5.0, 95.0, 40.0))
        self.assertIsNone(reg_sym_zx.circ)
        self.assertIn("Unsupported", reg_sym_zx.parse_note)

    def test_pypdf2_end_to_end_generated_pdf_extraction(self) -> None:
        """End-to-end test of PyPDF2 extractors (`extract_equations_from_pdf_page`,
        `extract_pdf_primitives` including thin vertical `re`, and `extract_pdf_diagram_equations`)
        against freshly generated in-sandbox PDFs (never skipped)."""
        from PyPDF2 import PdfWriter
        from PyPDF2.generic import DecodedStreamObject, DictionaryObject, NameObject

        def _make_pdf(stream_bytes: bytes, with_approx_cmap: bool = False) -> str:
            writer = PdfWriter()
            page = writer.add_blank_page(width=600, height=800)
            font = DictionaryObject({
                NameObject("/Type"): NameObject("/Font"),
                NameObject("/Subtype"): NameObject("/Type1"),
                NameObject("/BaseFont"): NameObject("/Helvetica"),
            })
            if with_approx_cmap:
                cmap = DecodedStreamObject()
                cmap.set_data(
                    b"/CIDInit /ProcSet findresource begin 12 dict begin begincmap\n"
                    b"1 begincodespacerange <00> <FF> endcodespacerange\n"
                    b"1 beginbfchar <7E> <2248> endbfchar\n"
                    b"endcmap CMapName currentdict /CMap defineresource pop end end\n"
                )
                font[NameObject("/ToUnicode")] = writer._add_object(cmap)
            font_ref = writer._add_object(font)
            page[NameObject("/Resources")] = DictionaryObject({
                NameObject("/Font"): DictionaryObject({NameObject("/F1"): font_ref}),
            })
            content = DecodedStreamObject()
            content.set_data(stream_bytes)
            page[NameObject("/Contents")] = writer._add_object(content)
            fd, path = tempfile.mkstemp(suffix=".pdf")
            os.close(fd)
            with open(path, "wb") as fh:
                writer.write(fh)
            return path

        # Part A: Algebraic PDF equation extraction (`extract_equations_from_pdf_page`, using `~` -> `≈` CMap)
        alg_stream = (
            b"BT /F1 10 Tf 1 0 0 1 60 700 Tm (\\(-1\\)_[a] X_[a,b]) Tj ET\n"
            b"BT /F1 10 Tf 1 0 0 1 155 700 Tm (~) Tj ET\n"
            b"BT /F1 10 Tf 1 0 0 1 170 700 Tm (X_[a,b] \\(-1\\)_[b]) Tj ET\n"
            b"BT /F1 10 Tf 1 0 0 1 255 700 Tm (\\(c1\\)) Tj ET\n"
        )
        pdf_alg = _make_pdf(alg_stream, with_approx_cmap=True)
        try:
            eqs = pa.extract_equations_from_pdf_page(pdf_alg, 1)
            self.assertEqual(len(eqs), 1)
            self.assertEqual(eqs[0].label, "(c1)")
            ok, msg = pa.verify_equation_semantics(eqs[0], N=4)
            self.assertTrue(ok, msg)
        finally:
            os.unlink(pdf_alg)

        # Part B: Vector primitives with thin vertical `re` rectangle + Bezier circles -> CZ
        def _circle_ops(cx: float, cy: float, r: float) -> bytes:
            k = 0.5523 * r
            return (
                f"{cx + r:.2f} {cy:.2f} m "
                f"{cx + r:.2f} {cy + k:.2f} {cx + k:.2f} {cy + r:.2f} {cx:.2f} {cy + r:.2f} c "
                f"{cx - k:.2f} {cy + r:.2f} {cx - r:.2f} {cy + k:.2f} {cx - r:.2f} {cy:.2f} c "
                f"{cx - r:.2f} {cy - k:.2f} {cx - k:.2f} {cy - r:.2f} {cx:.2f} {cy - r:.2f} c "
                f"{cx + k:.2f} {cy - r:.2f} {cx + r:.2f} {cy - k:.2f} {cx + r:.2f} {cy:.2f} c f\n"
            ).encode("ascii")

        vec_stream = (
            b"0 g\n"
            b"20 700 m 90 700 l S\n"          # wire 0 (top-down y=100)
            b"20 680 m 90 680 l S\n"          # wire 1 (top-down y=120)
            b"49.8 680 0.4 20 re f\n"         # thin VERTICAL rectangle connecting y=100..120 at x=50!
            + _circle_ops(50.0, 700.0, 1.8)
            + _circle_ops(50.0, 680.0, 1.8)
        )
        pdf_vec = _make_pdf(vec_stream)
        try:
            prims = pd.extract_pdf_primitives(pdf_vec, 1)
            vert_segs = [s for s in prims.segments if abs(s.x1 - s.x0) < 1.0 and abs(s.y1 - s.y0) > 10.0]
            self.assertEqual(len(vert_segs), 1, "Thin vertical PDF `re` must emit a vertical PdfSegment!")
            reg = pd.compile_pdf_subdiagram(prims, (10.0, 85.0, 100.0, 135.0))
            self.assertIsNotNone(reg.circ)
            self.assertEqual(reg.circ.sem(), qs.CZ.sem())
        finally:
            os.unlink(pdf_vec)

        # Part C: End-to-end `extract_pdf_diagram_equations` for Axiom (1): H H = id1
        diag_eq_stream = (
            b"0 g\n"
            b"80 700 m 160 700 l S\n"
            b"95 694 12 12 re S\n"
            b"125 694 12 12 re S\n"
            b"BT /F1 9 Tf 1 0 0 1 99 697 Tm (H) Tj ET\n"
            b"BT /F1 9 Tf 1 0 0 1 129 697 Tm (H) Tj ET\n"
            b"BT /F1 9 Tf 1 0 0 1 175 697 Tm (=) Tj ET\n"
            b"195 700 m 245 700 l S\n"
            b"BT /F1 9 Tf 1 0 0 1 265 697 Tm (\\(1\\)) Tj ET\n"
        )
        pdf_deq = _make_pdf(diag_eq_stream)
        try:
            res = pd.extract_pdf_diagram_equations(pdf_deq, 1)
            self.assertEqual(len(res), 1)
            self.assertEqual(res[0]["label"], "(1)")
            self.assertTrue(res[0]["semantic_equal"])
            self.assertEqual(res[0]["lhs_gates"], ["H(0)", "H(0)"])
            self.assertEqual(res[0]["rhs_gates"], ["id"])
        finally:
            os.unlink(pdf_deq)


class TestLivePdfExtraction(unittest.TestCase):
    @unittest.skipUnless(os.path.exists(DEFAULT_PDF), "Full 277-page PDF not present on disk")
    def test_pdf_vector_primitives_pages_3_and_4(self) -> None:
        for pg in (3, 4):
            prims = pd.extract_pdf_primitives(DEFAULT_PDF, pg)
            self.assertGreater(len(prims.segments), 50, f"Expected TikZ wire segments on p.{pg}")
            self.assertGreater(len(prims.circles), 10, f"Expected TikZ control circles on p.{pg}")
            self.assertGreater(len(prims.rects), 5, f"Expected TikZ gate rectangles on p.{pg}")
            self.assertGreater(len(prims.texts), 20, f"Expected text labels on p.{pg}")

    @unittest.skipUnless(os.path.exists(DEFAULT_PDF), "Full 277-page PDF not present on disk")
    def test_pdf_algebraic_pages_6_and_9_extract_spans(self) -> None:
        for pg in (6, 9):
            spans = pa._extract_spans_pypdf2(DEFAULT_PDF, pg)
            self.assertGreater(len(spans), 50, f"Expected positioned spans on p.{pg}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
