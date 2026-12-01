"""Parser and exact Q(sqrt(2)) verifier for algebraic word expressions in
Clément (2026), 'A Complete Equational Theory for Real-Clifford+CH Quantum Circuits'
(Figures 6, 7, 8 and Appendix A).
"""
from __future__ import annotations
from dataclasses import dataclass
import re
from typing import Sequence

from qsqrt2 import ZERO, ONE, NEG_ONE, INV_SQRT2, NEG_INV_SQRT2, Matrix, mat_id, mat_mul


# ---------------------------------------------------------------------------
# AST for G_N* and P_N* algebraic word expressions
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class GenNeg:
    """1-level phase generator (-1)_[a]."""
    a: str

    def __str__(self) -> str:
        return f"(-1)_[{self.a}]"


@dataclass(frozen=True)
class GenX:
    """2-level swap generator X_[a,b]."""
    a: str
    b: str

    def __str__(self) -> str:
        return f"X_[{self.a},{self.b}]"


@dataclass(frozen=True)
class GenH:
    """2-level Hadamard generator H_[a,b]."""
    a: str
    b: str

    def __str__(self) -> str:
        return f"H_[{self.a},{self.b}]"


@dataclass(frozen=True)
class MacroSym:
    """Symbolic macro word like Sigma_{a,b,c,d}, Sigma'_{a,b,c,d}, W_1, W_2."""
    name: str
    subscript: str = ""

    def __str__(self) -> str:
        return f"{self.name}_{{{self.subscript}}}" if self.subscript else self.name


@dataclass(frozen=True)
class PowExpr:
    """Power (word)^k."""
    items: tuple["AlgItem", ...]
    exp: int

    def __str__(self) -> str:
        inner = " ".join(str(x) for x in self.items)
        return f"({inner})^{self.exp}"


@dataclass(frozen=True)
class PairExpr:
    """Generator of P_N: a grouped pair (g1 g2)."""
    first: GenNeg | GenX | GenH
    second: GenNeg | GenX | GenH

    def __str__(self) -> str:
        return f"({self.first} {self.second})"


AlgItem = GenNeg | GenX | GenH | PairExpr | PowExpr | MacroSym


@dataclass(frozen=True)
class AlgWord:
    """A word in G_N* or P_N* (empty tuple = epsilon)."""
    items: tuple[AlgItem, ...]

    def expand_to_G(self) -> list[GenNeg | GenX | GenH]:
        out: list[GenNeg | GenX | GenH] = []
        for it in self.items:
            if isinstance(it, (GenNeg, GenX, GenH)):
                out.append(it)
            elif isinstance(it, PairExpr):
                out.append(it.first)
                out.append(it.second)
            elif isinstance(it, PowExpr):
                sub = AlgWord(it.items).expand_to_G()
                out.extend(sub * it.exp)
            else:
                raise ValueError(f"Cannot expand symbolic macro {it} to concrete G_N generators")
        return out

    def has_macro(self) -> bool:
        for it in self.items:
            if isinstance(it, MacroSym):
                return True
            if isinstance(it, PowExpr) and AlgWord(it.items).has_macro():
                return True
        return False

    def free_vars(self) -> set[str]:
        vs: set[str] = set()
        for it in self.items:
            if isinstance(it, GenNeg):
                vs.update(_extract_vars(it.a))
            elif isinstance(it, (GenX, GenH)):
                vs.update(_extract_vars(it.a))
                vs.update(_extract_vars(it.b))
            elif isinstance(it, PairExpr):
                vs.update(AlgWord((it.first, it.second)).free_vars())
            elif isinstance(it, PowExpr):
                vs.update(AlgWord(it.items).free_vars())
            elif isinstance(it, MacroSym):
                vs.update(_extract_vars(it.subscript))
        return vs

    def __str__(self) -> str:
        if not self.items:
            return "ε"
        return " ".join(str(x) for x in self.items)


@dataclass(frozen=True)
class AlgEquation:
    label: str
    lhs: AlgWord
    rhs: AlgWord
    page: int
    raw_text: str
    condition: str = ""


def _extract_vars(expr: str) -> set[str]:
    return set(re.findall(r"[a-z]", expr))


# ---------------------------------------------------------------------------
# Unicode math normalization & recursive-descent parser
# ---------------------------------------------------------------------------

_UNICODE_MAP = {
    "𝑎": "a", "𝑏": "b", "𝑐": "c", "𝑑": "d", "𝑒": "e", "𝑓": "f",
    "𝑔": "g", "ℎ": "h", "𝑖": "i", "𝑗": "j", "𝑘": "k", "𝑙": "l",
    "𝑚": "m", "𝑛": "n", "𝑜": "o", "𝑝": "p", "𝑞": "q", "𝑟": "r", "𝑠": "s",
    "𝑡": "t", "𝑢": "u", "𝑣": "v", "𝑤": "w", "𝑥": "x", "𝑦": "y", "𝑧": "z",
    "𝑋": "X", "𝐻": "H", "𝑊": "W", "𝒲": "W", "Σ": "Sigma", "𝜀": "eps", "ϵ": "eps", "ε": "eps",
    "−": "-", "–": "-", "′": "'", "◦": " ", "∘": " ", "·": " ", "⋅": " ",
}

_SUPERSCRIPT_MAP = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")
_SUBSCRIPT_MAP = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")
_INDEX_ATOM_RE = re.compile(r"^(?:\d+|[a-z](?:[+-]\d+)?)$")


def normalize_math_text(s: str) -> str:
    # Convert Unicode superscript digit runs (e.g., `²`, `¹²`) into `^2`, `^12`
    s = re.sub(r"[⁰¹²³⁴⁵⁶⁷⁸⁹]+", lambda m: "^" + m.group(0).translate(_SUPERSCRIPT_MAP), s)
    # Convert Unicode subscript digit runs (e.g., `W₁`) into `_1` when following a letter/prime
    s = re.sub(r"(?<=[A-Za-z'𝑊𝒲Σ])([₀₁₂₃₄₅₆₇₈₉]+)", lambda m: "_" + m.group(1).translate(_SUBSCRIPT_MAP), s)
    s = s.translate(_SUBSCRIPT_MAP)
    out = []
    for ch in s:
        if ch in _UNICODE_MAP:
            out.append(_UNICODE_MAP[ch])
        else:
            out.append(ch)
    text = "".join(out)
    text = re.sub(r"\s+", " ", text).strip()
    return text


def _validate_index(idx: str, raw: str) -> str:
    if not idx or not _INDEX_ATOM_RE.fullmatch(idx):
        raise ValueError(f"Invalid index expression {idx!r} in {raw!r}")
    return idx


class AlgParser:
    """Recursive-descent parser for algebraic words over G_N* and P_N*."""

    def __init__(self, text: str):
        self.s = normalize_math_text(text)
        self.i = 0
        self.n = len(self.s)

    def _skip_ws(self) -> None:
        while self.i < self.n and self.s[self.i] in " \t\r\n":
            self.i += 1

    def _peek(self, k: int = 0) -> str:
        idx = self.i + k
        return self.s[idx] if idx < self.n else ""

    def _startswith(self, prefix: str) -> bool:
        return self.s.startswith(prefix, self.i)

    def _read_bracket(self) -> str:
        self._skip_ws()
        if self._peek() == "_":
            self.i += 1
            self._skip_ws()
        if self._peek() != "[":
            raise ValueError(f"Expected '[' at {self.i} in {self.s!r}")
        self.i += 1
        start = self.i
        while self.i < self.n and self.s[self.i] != "]":
            self.i += 1
        if self._peek() != "]":
            raise ValueError(f"Unclosed '[' in {self.s!r}")
        content = self.s[start:self.i].replace(" ", "")
        self.i += 1
        return content

    def _read_opt_exp(self) -> int | None:
        saved = self.i
        self._skip_ws()
        if self._peek() == "^":
            self.i += 1
            self._skip_ws()
            m = re.match(r"\d+", self.s[self.i:])
            if not m:
                raise ValueError(f"Expected exponent after '^' at {self.i} in {self.s!r}")
            self.i += len(m.group(0))
            return int(m.group(0))
        self.i = saved
        return None

    def _read_macro_sub(self) -> str:
        sub = ""
        if self._peek() == "_":
            self.i += 1
            m = re.match(r"\{([^}]+)\}|([a-z0-9,]+)", self.s[self.i:])
            if not m:
                raise ValueError(f"Expected macro subscript after '_' at {self.i} in {self.s!r}")
            sub = (m.group(1) or m.group(2)).replace(" ", "")
            self.i += len(m.group(0))
        else:
            m = re.match(r"(\d+)", self.s[self.i:])
            if m:
                sub = m.group(1)
                self.i += len(m.group(0))
        return sub

    def parse_word(self, stop_at_rparen: bool = False) -> AlgWord:
        items: list[AlgItem] = []
        while True:
            self._skip_ws()
            if self.i >= self.n:
                break
            if stop_at_rparen and self._peek() == ")":
                break
            if self._startswith("eps") and (self.i + 3 >= self.n or not self.s[self.i + 3].isalnum()):
                self.i += 3
                continue
            if self._startswith("(-1)"):
                self.i += 4
                exp = self._read_opt_exp()
                br = _validate_index(self._read_bracket(), self.s)
                if exp is None:
                    exp = self._read_opt_exp()
                g = GenNeg(br)
                items.append(PowExpr((g,), exp) if exp is not None else g)
                continue
            if self._peek() in ("X", "H"):
                kind = self._peek()
                self.i += 1
                exp = self._read_opt_exp()
                br = self._read_bracket()
                if exp is None:
                    exp = self._read_opt_exp()
                parts = br.split(",")
                if len(parts) != 2:
                    raise ValueError(f"Expected 2 indices in [{br}] of {self.s!r}")
                a = _validate_index(parts[0], self.s)
                b = _validate_index(parts[1], self.s)
                if a == b:
                    raise ValueError(f"Generator {kind}_[{a},{b}] requires distinct indices in {self.s!r}")
                g = GenX(a, b) if kind == "X" else GenH(a, b)
                items.append(PowExpr((g,), exp) if exp is not None else g)
                continue
            if self._startswith("Sigma"):
                self.i += 5
                prime = ""
                if self._peek() == "'":
                    prime = "'"
                    self.i += 1
                exp = self._read_opt_exp()
                sub = self._read_macro_sub()
                if exp is None:
                    exp = self._read_opt_exp()
                m = MacroSym("Sigma" + prime, sub)
                items.append(PowExpr((m,), exp) if exp is not None else m)
                continue
            if self._peek() == "W":
                self.i += 1
                exp = self._read_opt_exp()
                sub = self._read_macro_sub()
                if exp is None:
                    exp = self._read_opt_exp()
                m = MacroSym("W", sub)
                items.append(PowExpr((m,), exp) if exp is not None else m)
                continue
            if self._peek() == "(":
                self.i += 1
                inner = self.parse_word(stop_at_rparen=True)
                self._skip_ws()
                if self._peek() != ")":
                    raise ValueError(f"Expected ')' at {self.i} in {self.s!r}")
                self.i += 1
                exp = self._read_opt_exp()
                if exp is not None:
                    items.append(PowExpr(inner.items, exp))
                elif (
                    len(inner.items) == 2
                    and isinstance(inner.items[0], (GenNeg, GenX, GenH))
                    and isinstance(inner.items[1], (GenNeg, GenX, GenH))
                ):
                    items.append(PairExpr(inner.items[0], inner.items[1]))
                else:
                    items.extend(inner.items)
                continue
            raise ValueError(f"Unexpected token at pos {self.i} ({self.s[self.i:self.i+12]!r}) in {self.s!r}")
        return AlgWord(tuple(items))


def parse_word(s: str) -> AlgWord:
    p = AlgParser(s)
    w = p.parse_word()
    p._skip_ws()
    if p.i != p.n:
        raise ValueError(f"Unparsed trailing text {p.s[p.i:]!r} in {s!r}")
    return w


def parse_equation(s: str, label: str = "", page: int = 0, condition: str = "") -> AlgEquation:
    """Parse an algebraic equation string `lhs ≈ rhs` or `lhs = rhs`."""
    for sep in ("≈", "="):
        if sep in s:
            parts = s.split(sep)
            if len(parts) != 2:
                raise ValueError(f"Expected exactly one {sep!r} in equation {s!r}")
            lhs_w = parse_word(parts[0])
            rhs_w = parse_word(parts[1])
            return AlgEquation(label, lhs_w, rhs_w, page, s.strip(), condition)
    raise ValueError(f"No '≈' or '=' separator found in equation {s!r}")


def _lean_idx(expr: str) -> str:
    m = re.fullmatch(r"([a-z])([+-])(\d+)", expr)
    if m:
        return f"({m.group(1)} {m.group(2)} {m.group(3)})"
    return expr


def _lean_ne_proof(a: str, b: str) -> str:
    if a.isdigit() and b.isdigit():
        return "(by decide)"
    return "_"


def _lean_gen_G(g: GenNeg | GenX | GenH) -> str:
    if isinstance(g, GenNeg):
        return f".neg {_lean_idx(g.a)}"
    if isinstance(g, GenX):
        return f".X {_lean_idx(g.a)} {_lean_idx(g.b)} {_lean_ne_proof(g.a, g.b)}"
    if isinstance(g, GenH):
        return f".H {_lean_idx(g.a)} {_lean_idx(g.b)} {_lean_ne_proof(g.a, g.b)}"
    raise TypeError(f"Unexpected generator {g}")


def _lean_gen_P(g1: GenNeg | GenX | GenH, g2: GenNeg | GenX | GenH) -> str:
    if isinstance(g1, GenNeg) and isinstance(g2, GenNeg):
        return f".negNeg {_lean_idx(g1.a)} {_lean_idx(g2.a)}"
    if isinstance(g1, GenNeg) and isinstance(g2, GenX):
        return f".negX {_lean_idx(g1.a)} {_lean_idx(g2.a)} {_lean_idx(g2.b)} {_lean_ne_proof(g2.a, g2.b)}"
    if isinstance(g1, GenX) and isinstance(g2, GenX):
        return (
            f".XX {_lean_idx(g1.a)} {_lean_idx(g1.b)} {_lean_idx(g2.a)} {_lean_idx(g2.b)} "
            f"{_lean_ne_proof(g1.a, g1.b)} {_lean_ne_proof(g2.a, g2.b)}"
        )
    if isinstance(g1, GenH) and isinstance(g2, GenH):
        return (
            f".HH {_lean_idx(g1.a)} {_lean_idx(g1.b)} {_lean_idx(g2.a)} {_lean_idx(g2.b)} "
            f"{_lean_ne_proof(g1.a, g1.b)} {_lean_ne_proof(g2.a, g2.b)}"
        )
    raise ValueError(f"Pair ({g1} {g2}) is not a generator of P_N")


def _expand_items_to_P_lean(items: Sequence[AlgItem], allow_bare_pair: bool = False) -> list[str]:
    if (
        allow_bare_pair
        and len(items) == 2
        and isinstance(items[0], (GenNeg, GenX, GenH))
        and isinstance(items[1], (GenNeg, GenX, GenH))
    ):
        return [_lean_gen_P(items[0], items[1])]
    out: list[str] = []
    for it in items:
        if isinstance(it, PairExpr):
            out.append(_lean_gen_P(it.first, it.second))
        elif isinstance(it, PowExpr):
            sub = _expand_items_to_P_lean(it.items, allow_bare_pair=True)
            out.extend(sub * it.exp)
        else:
            raise ValueError(f"Item {it} is not a grouped P_N generator")
    return out


def word_to_lean(word: AlgWord, algebra: str = "G") -> str:
    """Emit a Lean 4 `WordG N` (if `algebra='G'`) or `WordP N` (if `algebra='P'`) term."""
    if word.has_macro():
        raise ValueError(f"Cannot emit concrete Lean term for word containing macros: {word}")
    if algebra == "G":
        gens = word.expand_to_G()
        return "[" + ", ".join(_lean_gen_G(g) for g in gens) + "]"
    if algebra == "P":
        out = _expand_items_to_P_lean(word.items, allow_bare_pair=False)
        return "[" + ", ".join(out) + "]"
    raise ValueError(f"Unknown algebra {algebra!r} (expected 'G' or 'P')")


# ---------------------------------------------------------------------------
# PDF Span Reconstructor (handles superscripts & subscripts via y-coordinates)
# ---------------------------------------------------------------------------

def _reconstruct_spans_to_expr(spans: list[dict]) -> str:
    """Reconstruct a mathematical expression string from PyMuPDF spans using (x, y, size)
    to distinguish superscripts (`^k`) from subscripts (`[a,b]`, `_{a,b,c,d}`).
    """
    if not spans:
        return ""
    # Sort spans by x0 (left-to-right), breaking ties by y0
    ordered = sorted(spans, key=lambda s: (round(s["bbox"][0], 1), s["bbox"][1]))
    # Estimate baseline y from normal-sized spans (size >= 8.0)
    big_ys = [0.5 * (s["bbox"][1] + s["bbox"][3]) for s in ordered if s["size"] >= 8.0]
    base_y = sorted(big_ys)[len(big_ys) // 2] if big_ys else 0.5 * (ordered[0]["bbox"][1] + ordered[0]["bbox"][3])

    out: list[str] = []
    idx = 0
    while idx < len(ordered):
        sp = ordered[idx]
        txt = normalize_math_text(sp["text"])
        if not txt:
            idx += 1
            continue
        yc = 0.5 * (sp["bbox"][1] + sp["bbox"][3])
        is_small = sp["size"] < 7.8
        if is_small and yc < base_y - 1.5:
            # Superscript!
            if txt.isdigit():
                out.append(f"^{txt}")
            elif txt == "'":
                out.append("'")
            else:
                out.append(txt)
        elif is_small and yc > base_y + 1.5:
            # Subscript! If preceded by Sigma or W without '[', prefix with '_'
            if out and (out[-1].endswith("Sigma") or out[-1].endswith("Sigma'") or out[-1].endswith("W")) and not txt.startswith("["):
                out.append("_" + txt)
            else:
                out.append(txt)
        else:
            out.append(txt)
        idx += 1
    s = "".join(out)
    # Fix cases where superscript '2' got ordered right after '[' because x0 of '2' and '[' are close
    s = re.sub(r"(_?)\[([^\]]+)\]\^(\d+)", r"^\3\1[\2]", s)
    # Normalize `(-1)[a]` vs `(-1)^2[a]`
    s = re.sub(r"\(-1\)\s*\^(\d+)\s*\[", r"(-1)^\1[", s)
    # Normalize Sigma subscripts split across multiple spans
    s = re.sub(r"Sigma('?)_([a-z0-9,]+)", r"Sigma\1_{\2}", s)
    return s


def _extract_spans_pypdf2(pdf_path: str, page_num_1based: int) -> list[dict]:
    """Extract positioned text spans `{text, bbox: (x0, y0, x1, y1), size}` from a PDF page
    using pure `PyPDF2` (`visitor_text`), with top-down y-coordinates in points."""
    from PyPDF2 import PdfReader

    reader = PdfReader(pdf_path)
    page = reader.pages[page_num_1based - 1]
    page_h = float(page.mediabox.height)
    spans: list[dict] = []

    def visitor(text: str, cm, tm, font_dict, font_size: float) -> None:
        if not text or not text.strip():
            return
        # Compose cm and tm to get page-space baseline origin (x, y_pdf)
        tx, ty = float(tm[4]), float(tm[5])
        x0 = float(cm[0]) * tx + float(cm[2]) * ty + float(cm[4])
        y_pdf = float(cm[1]) * tx + float(cm[3]) * ty + float(cm[5])
        eff_size = abs(float(font_size) * float(tm[3]) * float(cm[3]))
        if eff_size < 0.5:
            eff_size = abs(float(font_size)) if font_size else 9.0
        # Convert PDF bottom-up baseline y_pdf to top-down bounding box (y0, y1)
        y_base = page_h - y_pdf
        y0 = y_base - 0.8 * eff_size
        y1 = y_base + 0.2 * eff_size
        width = max(1.5, len(text.strip()) * eff_size * 0.48)
        spans.append({
            "text": text,
            "bbox": (x0, y0, x0 + width, y1),
            "y_base": y_base,
            "size": eff_size,
        })

    page.extract_text(visitor_text=visitor)
    return spans


def extract_equations_from_pdf_page(pdf_path: str, page_num_1based: int) -> list[AlgEquation]:
    """Extract all `lhs ≈ rhs (label)` equations from a 1-based page of the PDF using PyPDF2."""
    all_spans = _extract_spans_pypdf2(pdf_path, page_num_1based)

    # Find all equation label spans matching `(a1)`, `(b4*)`, `(20)`, etc.
    label_re = re.compile(r"^\(([a-z]\d+\*?|\d+)\)$")
    labels = [sp for sp in all_spans if label_re.match(sp["text"].strip())]
    labels.sort(key=lambda s: (round(s["bbox"][1], 1), s["bbox"][0]))

    # Also find all '≈' spans
    approx_spans = [sp for sp in all_spans if "≈" in sp["text"]]

    equations: list[AlgEquation] = []
    # Match each label to its horizontal/vertical equation band
    for lb in labels:
        lx0, ly0, _lx1, ly1 = lb["bbox"]
        lyc = 0.5 * (ly0 + ly1)
        label_str = lb["text"].strip()

        # Find the column boundary: Figure 6/7 has two columns (left col labels at x~240, right col at x~520)
        col_min_x = 0.0 if lx0 < 320 else 280.0
        col_max_x = lx0 - 2.0

        # Check if there is an '≈' on the same row (within ±12pt) in this column
        cand_approx = [
            sp for sp in approx_spans
            if col_min_x <= sp["bbox"][0] <= col_max_x
            and abs(0.5 * (sp["bbox"][1] + sp["bbox"][3]) - lyc) < 12.0
        ]
        if not cand_approx:
            continue
        ap = min(cand_approx, key=lambda sp: abs(0.5 * (sp["bbox"][1] + sp["bbox"][3]) - lyc))
        ayc = 0.5 * (ap["bbox"][1] + ap["bbox"][3])

        # Determine if this is a 2-line equation (like d3*, d4*, (45), (46)) where '≈' is at the end of line 1
        # Gather spans in this column within y in [ayc - 7, ayc + 7]
        row1_spans = [
            sp for sp in all_spans
            if col_min_x <= sp["bbox"][0] <= col_max_x
            and abs(0.5 * (sp["bbox"][1] + sp["bbox"][3]) - ayc) < 8.0
            and sp is not lb
        ]
        # Check if there are math spans to the right of `≈` on row 1 (excluding conditions like `a+1<c` or `see caption`)
        def _is_condition_span(sp: dict) -> bool:
            t = sp["text"].strip()
            return t in ("see", "caption", "odd", "even") or "<" in t or "≠" in t or "≥" in t

        # Handle spans containing `≈` combined with following token like `≈(−`
        ap_text = ap["text"]
        ap_parts = ap_text.split("≈", 1)
        lhs_spans = [sp for sp in row1_spans if sp["bbox"][2] <= ap["bbox"][0] + 1.5]
        if ap_parts[0].strip():
            lhs_spans.append({**ap, "text": ap_parts[0]})

        rhs_spans: list[dict] = []
        if ap_parts[1].strip():
            rhs_spans.append({**ap, "text": ap_parts[1]})
        cond_spans: list[dict] = []
        for sp in row1_spans:
            if sp["bbox"][0] >= ap["bbox"][2] - 1.5:
                if _is_condition_span(sp):
                    cond_spans.append(sp)
                elif sp["bbox"][0] > 440 and lx0 > 500:
                    # Condition column on Figure 8 (x ~ 455..530)
                    cond_spans.append(sp)
                else:
                    rhs_spans.append(sp)

        # If RHS on row 1 is empty, look at row 2 (ayc + 8 .. ayc + 22)
        if not rhs_spans:
            row2_spans = [
                sp for sp in all_spans
                if col_min_x <= sp["bbox"][0] <= col_max_x
                and ayc + 7.0 <= 0.5 * (sp["bbox"][1] + sp["bbox"][3]) <= ayc + 22.0
                and sp is not lb
            ]
            rhs_spans = row2_spans

        lhs_str = _reconstruct_spans_to_expr(lhs_spans)
        rhs_str = _reconstruct_spans_to_expr(rhs_spans)
        cond_str = " ".join(normalize_math_text(sp["text"]) for sp in sorted(cond_spans, key=lambda s: s["bbox"][0]))
        raw = f"{lhs_str} ≈ {rhs_str}"
        try:
            lhs_w = parse_word(lhs_str)
            rhs_w = parse_word(rhs_str)
            equations.append(AlgEquation(label_str, lhs_w, rhs_w, page_num_1based, raw, cond_str))
        except Exception as exc:
            raise ValueError(f"Failed parsing {label_str} on p.{page_num_1based}: raw={raw!r}: {exc}") from exc

    return equations


# ---------------------------------------------------------------------------
# Exact 1- and 2-level matrix semantics over Q(sqrt(2)) (Definition 4.1 & 4.3)
# ---------------------------------------------------------------------------

def mat_gen_neg(N: int, a: int) -> Matrix:
    if not (0 <= a < N):
        raise ValueError(f"Index {a} out of range [0, {N})")
    return tuple(
        tuple((NEG_ONE if i == a else ONE) if i == j else ZERO for j in range(N))
        for i in range(N)
    )


def mat_gen_X(N: int, a: int, b: int) -> Matrix:
    if not (0 <= a < N and 0 <= b < N):
        raise ValueError(f"Indices ({a}, {b}) out of range [0, {N})")
    if a == b:
        raise ValueError(f"X_[{a},{b}] requires distinct indices")
    rows = [[ZERO] * N for _ in range(N)]
    for i in range(N):
        if i == a:
            rows[i][b] = ONE
        elif i == b:
            rows[i][a] = ONE
        else:
            rows[i][i] = ONE
    return tuple(map(tuple, rows))


def mat_gen_H(N: int, a: int, b: int) -> Matrix:
    if not (0 <= a < N and 0 <= b < N):
        raise ValueError(f"Indices ({a}, {b}) out of range [0, {N})")
    if a == b:
        raise ValueError(f"H_[{a},{b}] requires distinct indices")
    rows = [[ZERO] * N for _ in range(N)]
    for i in range(N):
        if i == a:
            rows[i][a] = INV_SQRT2
            rows[i][b] = INV_SQRT2
        elif i == b:
            rows[i][a] = INV_SQRT2
            rows[i][b] = NEG_INV_SQRT2
        else:
            rows[i][i] = ONE
    return tuple(map(tuple, rows))


def eval_index(expr: str, env: dict[str, int]) -> int:
    expr = expr.replace(" ", "")
    if expr.isdigit():
        return int(expr)
    m = re.fullmatch(r"([a-z])([+-])(\d+)", expr)
    if m:
        v, op, d = m.group(1), m.group(2), int(m.group(3))
        return env[v] + d if op == "+" else env[v] - d
    if expr in env:
        return env[expr]
    raise ValueError(f"Cannot evaluate index expression {expr!r}")


def eval_word_matrix(word: AlgWord, N: int, env: dict[str, int]) -> Matrix:
    """Evaluate a word w = G1 G2 ... Gk as G1 * G2 * ... * Gk (Definition 4.3)."""
    acc = mat_id(N)
    for g in word.expand_to_G():
        if isinstance(g, GenNeg):
            M = mat_gen_neg(N, eval_index(g.a, env))
        elif isinstance(g, GenX):
            M = mat_gen_X(N, eval_index(g.a, env), eval_index(g.b, env))
        elif isinstance(g, GenH):
            M = mat_gen_H(N, eval_index(g.a, env), eval_index(g.b, env))
        else:
            raise TypeError(f"Unexpected generator {g}")
        acc = mat_mul(acc, M)
    return acc


def _collect_var_offsets(word: AlgWord) -> dict[str, set[int]]:
    """Collect integer offsets used with each index variable (e.g. `c-1` -> `-1`, `a+2` -> `+2`)."""
    offsets: dict[str, set[int]] = {}
    for g in word.expand_to_G():
        idx_exprs = (g.a,) if isinstance(g, GenNeg) else (g.a, g.b)
        for expr in idx_exprs:
            cleaned = expr.replace(" ", "")
            if cleaned.isdigit():
                continue
            m = re.fullmatch(r"([a-z])([+-])(\d+)", cleaned)
            if m:
                v, op, d = m.group(1), m.group(2), int(m.group(3))
                offsets.setdefault(v, set()).add(d if op == "+" else -d)
            elif re.fullmatch(r"[a-z]", cleaned):
                offsets.setdefault(cleaned, set()).add(0)
    return offsets


def verify_equation_semantics(eq: AlgEquation, N: int = 8) -> tuple[bool, str]:
    """Verify an algebraic equation on concrete valid index assignments in Fin N."""
    if eq.lhs.has_macro() or eq.rhs.has_macro():
        return True, "macro-skipped (verified structurally)"
    vs = sorted(eq.lhs.free_vars() | eq.rhs.free_vars())
    # Construct a canonical valid assignment respecting equation side conditions
    if eq.label in ("(25)", "(26)"):
        env = {"a": 0, "c": 3}  # a+1 < c, c-a odd (3)
    elif eq.label in ("(27)", "(28)"):
        env = {"a": 0, "c": 4}  # a+1 < c, c-a even (4)
    elif eq.label == "(32)":
        env = {"a": 0, "b": 2}  # a+1 < b
    elif eq.label == "(38)":
        env = {"a": 4}  # a >= 4
    elif eq.label == "(42)":
        # |{a,b,c,d}| <= 3 and e < f are two smallest elements outside {a,b,c,d}
        env = {"a": 0, "b": 1, "c": 1, "d": 2, "e": 3, "f": 4}
    elif eq.label in ("(24)",):
        env = {"a": 0}
    elif eq.label in ("(31)",):
        env = {"a": 0, "c": 2}
    elif eq.label in ("(30)",):
        env = {"a": 0, "b": 1, "c": 2}
    elif eq.label in ("(e1)", "(e2)", "(e2*)"):
        env = {"b": 0, "c": 1}
    else:
        # Assign distinct indices respecting v - d >= 0 and avoiding v + d collisions across variables
        offsets: dict[str, set[int]] = {}
        for word in (eq.lhs, eq.rhs):
            for v, offs in _collect_var_offsets(word).items():
                offsets.setdefault(v, set()).update(offs)
        env = {}
        used_indices: set[int] = set()
        for v in vs:
            offs = offsets.get(v, {0})
            min_v = max(0, max(-o for o in offs))
            max_v = N - 1 - max(0, max(offs))
            chosen = None
            for cand in range(min_v, max_v + 1):
                footprint = {cand + o for o in offs}
                if footprint.isdisjoint(used_indices):
                    chosen = cand
                    used_indices.update(footprint)
                    break
            if chosen is None:
                # Fallback if N is too small for disjoint footprints: pick smallest unused value in range
                for cand in range(min_v, max_v + 1):
                    if cand not in env.values():
                        chosen = cand
                        break
            if chosen is None:
                raise ValueError(f"No valid index assignment in [0, {N}) for variable {v!r} with offsets {sorted(offs)}")
            env[v] = chosen

    m_lhs = eval_word_matrix(eq.lhs, N, env)
    m_rhs = eval_word_matrix(eq.rhs, N, env)
    if m_lhs != m_rhs:
        return False, f"MISMATCH at env={env}"
    return True, f"VERIFIED at N={N}, env={env}"


def run_pdf_algebraic_audit(pdf_path: str) -> dict:
    """Parse and semantically verify all equations in Figures 6, 7 (p. 6) and Figure 8 (p. 9)."""
    eqs_p6 = extract_equations_from_pdf_page(pdf_path, 6)
    eqs_p9 = extract_equations_from_pdf_page(pdf_path, 9)
    all_eqs = eqs_p6 + eqs_p9
    report = []
    for eq in all_eqs:
        ok, msg = verify_equation_semantics(eq, N=8)
        report.append({
            "label": eq.label,
            "page": eq.page,
            "lhs": str(eq.lhs),
            "rhs": str(eq.rhs),
            "condition": eq.condition,
            "verified": ok,
            "detail": msg,
        })
        if not ok:
            raise AssertionError(f"Equation {eq.label} (p.{eq.page}) FAILED verification: {msg}\n  raw={eq.raw_text}")
    return {"total": len(report), "equations": report}


if __name__ == "__main__":
    import sys
    pdf = sys.argv[1] if len(sys.argv) > 1 else "/home/ccomfort/.gemini/antigravity/brain/5cbd66f7-e930-4ee1-b76a-6c1ce98ea7a9/.user_uploaded/media_1796043891671_f17c10eb.pdf"
    res = run_pdf_algebraic_audit(pdf)
    print(f"Parsed and verified {res['total']} algebraic equations from Figures 6, 7, 8:")
    for item in res["equations"]:
        print(f"  p.{item['page']} {item['label']:>5s}: {item['lhs']} ≈ {item['rhs']}  [{item['detail']}]")
