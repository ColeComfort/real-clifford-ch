"""String-diagram parser for quantum circuits in Clément (2026),
'A Complete Equational Theory for Real-Clifford+CH Quantum Circuits'.

Provides two complementary front-ends compiling to exact `qsqrt2.Circ` ASTs and Lean 4 terms:
  1. Direct PDF vector-graphics parser (`extract_pdf_diagrams`) built on pure
     `PyPDF2.generic.ContentStream`, extracting TikZ wires, black/white control dots,
     crossing swap segments, gate rectangles (`H`, `Z`, `P`, `ZX`, `XZ`, dashed ancilla
     boxes), and equation labels directly from Figures 3, 4, and Appendices B–E.
  2. General 2D ASCII/Unicode string-diagram parser (`parse_ascii_diagram`) supporting
     arbitrary wire counts, black (`●`/`•`) and white (`○`/`o`) controls, CNOT targets
     (`⊕`/`+`), swaps (`×`), gate boxes (`[H]`, `[Z]`, `[X]`, `[P]`, `[ZX]`, `[XZ]`),
     dashed ancilla boxes (`[ ]`), non-adjacent multi-controlled gates, and exact
     ℚ(√2) matrix verification + Lean 4 `Circ` code emission.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import math
import re
from typing import Any, Sequence

from qsqrt2 import (
    CH,
    CNOT,
    CZ,
    EMPTY,
    H,
    PP,
    SWAP,
    X,
    XZ,
    Z,
    Z_WHITE,
    ZX,
    Circ,
    chain,
    conj_perm,
    id_n,
    mcH_anc,
    mcXZ,
    mcZ_anc,
    mcZX,
    place,
    power,
)


# ---------------------------------------------------------------------------
# Lean 4 AST emitter (Circ -> Lean 4 `RealCliffordCH.Circ` term)
# ---------------------------------------------------------------------------

def circ_to_lean(c: Circ) -> str:
    """Emit a Lean 4 `RealCliffordCH.Circ` expression for a parsed circuit AST."""
    if c.op == "empty":
        return ".empty"
    if c.op == "id1":
        return ".id1"
    if c.op == "H":
        return ".H"
    if c.op == "Z":
        return ".Z"
    if c.op == "swap":
        return ".swap"
    if c.op == "CZ":
        return ".CZ"
    if c.op == "CH":
        return ".CH"
    if c.op == "seq":
        c2, c1 = c.args
        return f"(.seq {circ_to_lean(c2)} {circ_to_lean(c1)})"
    if c.op == "par":
        c1, c2 = c.args
        return f"(.par {circ_to_lean(c1)} {circ_to_lean(c2)})"
    raise ValueError(f"Unknown Circ op: {c.op}")


# ---------------------------------------------------------------------------
# Controlled-gate compilation helper (wires + polarities + target -> Circ)
# ---------------------------------------------------------------------------

def build_controlled_gate(
    n_wires: int,
    controls: Sequence[tuple[int, bool]],
    target_kind: str,
    target_wires: Sequence[int],
) -> Circ:
    """Compile a general (possibly multi-controlled, mixed black/white) gate into `Circ`.

    Parameters
    ----------
    n_wires : int
        Total number of qubits (wires numbered `0` top to `n_wires - 1` bottom).
    controls : sequence of `(wire_idx, is_black)`
        `is_black=True` for black control (`|1⟩`), `False` for white control (`|0⟩`).
    target_kind : str
        One of `"Z"`, `"H"`, `"X"`, `"ZX"`, `"XZ"`, `"ancZ"`, `"ancH"`, `"PP"`.
    target_wires : sequence of int
        Target wire indices (1 wire for `"Z"`, `"H"`, `"X"`, `"ZX"`, `"XZ"`, `"ancZ"`;
        2 wires `[target, anc]` for `"ancH"` or `[w0, w1]` for `"PP"`).
    """
    if n_wires < 0:
        raise ValueError(f"Negative wire count: {n_wires}")
    ctrl_wires = [w for w, _ in controls]
    all_used = ctrl_wires + list(target_wires)
    if len(set(all_used)) != len(all_used):
        raise ValueError(f"Overlapping control/target wires: controls={controls}, targets={target_wires}")
    for w in all_used:
        if not (0 <= w < n_wires):
            raise ValueError(f"Wire index {w} out of range [0, {n_wires})")

    # Wrap white controls by conjugating with X on those wires
    white_wires = [w for w, is_black in controls if not is_black]
    pre_post: list[Circ] = [place(n_wires, w, X) for w in white_wires]

    k = len(controls)
    if target_kind == "PP":
        if k != 0 or len(target_wires) != 2:
            raise ValueError("PP gate expects 0 controls and 2 target wires")
        core = conj_perm(n_wires, list(target_wires), PP)
    elif target_kind == "Z":
        if len(target_wires) != 1:
            raise ValueError("Z target expects 1 wire")
        tw = target_wires[0]
        if k == 0:
            core = place(n_wires, tw, Z)
        elif k == 1:
            core = conj_perm(n_wires, [ctrl_wires[0], tw], CZ)
        else:
            # Multi-controlled Z with k >= 2 controls needs an ancilla wire (any unused wire)
            unused = [w for w in range(n_wires) if w not in all_used]
            if not unused:
                raise ValueError(f"Multi-controlled Z with {k} controls requires an ancilla wire (none free in {n_wires} wires)")
            core = conj_perm(n_wires, ctrl_wires + [tw, unused[0]], mcZ_anc(k + 1))
    elif target_kind == "ancZ":
        if len(target_wires) != 1:
            raise ValueError("ancZ (dashed box) expects 1 ancilla wire")
        core = conj_perm(n_wires, ctrl_wires + [target_wires[0]], mcZ_anc(k))
    elif target_kind == "H":
        if len(target_wires) != 1:
            raise ValueError("H target expects 1 wire")
        tw = target_wires[0]
        if k == 0:
            core = place(n_wires, tw, H)
        elif k == 1:
            core = conj_perm(n_wires, [ctrl_wires[0], tw], CH)
        else:
            unused = [w for w in range(n_wires) if w not in all_used]
            if not unused:
                raise ValueError(f"Multi-controlled H with {k} controls requires an ancilla wire (none free in {n_wires} wires)")
            core = conj_perm(n_wires, ctrl_wires + [tw, unused[0]], mcH_anc(k))
    elif target_kind == "ancH":
        if len(target_wires) != 2:
            raise ValueError("ancH expects [target_wire, ancilla_wire]")
        core = conj_perm(n_wires, ctrl_wires + list(target_wires), mcH_anc(k))
    elif target_kind == "X":
        if len(target_wires) != 1:
            raise ValueError("X/CNOT target expects 1 wire")
        tw = target_wires[0]
        if k == 0:
            core = place(n_wires, tw, X)
        elif k == 1:
            core = conj_perm(n_wires, [ctrl_wires[0], tw], CNOT)
        else:
            # Toffoli / C^k X = H_t o C^k Z o H_t (requires an ancilla wire if k >= 2)
            unused = [w for w in range(n_wires) if w not in all_used]
            if not unused:
                raise ValueError(f"C^{k}X requires an ancilla wire in this fragment")
            ht = place(n_wires, tw, H)
            cz_k = conj_perm(n_wires, ctrl_wires + [tw, unused[0]], mcZ_anc(k + 1))
            core = chain(n_wires, [ht, cz_k, ht])
    elif target_kind == "ZX":
        if len(target_wires) != 1:
            raise ValueError("ZX target expects 1 wire")
        core = conj_perm(n_wires, ctrl_wires + [target_wires[0]], mcZX(k))
    elif target_kind == "XZ":
        if len(target_wires) != 1:
            raise ValueError("XZ target expects 1 wire")
        core = conj_perm(n_wires, ctrl_wires + [target_wires[0]], mcXZ(k))
    else:
        raise ValueError(f"Unknown target kind: {target_kind!r}")

    if not pre_post:
        return core
    return chain(n_wires, pre_post + [core] + list(reversed(pre_post)))


# ---------------------------------------------------------------------------
# 2D ASCII / Unicode Quantum String-Diagram Parser
# ---------------------------------------------------------------------------

class DiagramParseError(ValueError):
    """Raised when a string diagram cannot be parsed into a valid `Circ`."""


def _normalize_ascii_lines(diagram: str) -> list[str]:
    raw_lines = [line.rstrip() for line in diagram.splitlines()]
    # Strip leading and trailing blank lines
    while raw_lines and not raw_lines[0].strip():
        raw_lines.pop(0)
    while raw_lines and not raw_lines[-1].strip():
        raw_lines.pop()
    if not raw_lines:
        return []
    width = max(len(line) for line in raw_lines)
    return [line.ljust(width) for line in raw_lines]


def _is_wire_row(line: str) -> bool:
    """Identify qubit wire rows (containing `-`, `─`, or gate tokens) vs vertical-connector rows."""
    stripped = line.strip()
    if not stripped:
        return False
    # Rows consisting solely of vertical connectors `|`, `│`, `┆`, `┊`, `:`, `/`, `\`, spaces are inter-wire rows
    if all(ch in " |│┆┊:/\\" for ch in stripped):
        return False
    return True


def parse_ascii_diagram(diagram: str) -> Circ:
    """Parse a 2D ASCII/Unicode quantum circuit string diagram into an exact `qsqrt2.Circ`.

    Conventions:
      - Empty/whitespace string → 0-qubit empty circuit `EMPTY`.
      - Wire rows carry `-` or `─` horizontal wires and gate tokens:
          * `H`, `Z`, `X`, `P`, `[H]`, `[Z]`, `[X]`, `[ZX]`, `[XZ]`, `[P]`
          * `●` or `•` : black control dot (or single-qubit `Z` if unconnected!)
          * `○` or `o` : white control dot (or single-qubit `Z_WHITE` if unconnected!)
          * `⊕` or `+` : CNOT / X target
          * `□` or `[]` or `[ ]` : dashed ancilla box (`mcZ_anc` / `mcH_anc`)
          * `×` or `x` : swap endpoint (must appear in pairs connected vertically in the column)
      - Rows between wire rows may carry `|` or `│` connecting wires vertically in the same column.
      - Optional trailing repetition `^k` on a single-line diagram isn't mixed with 2D grids;
        use `parse_diagram_expr` for `(...)^k` powers and `=` equations.
    """
    lines = _normalize_ascii_lines(diagram)
    if not lines:
        return EMPTY

    wire_row_indices = [idx for idx, line in enumerate(lines) if _is_wire_row(line)]
    n = len(wire_row_indices)
    if n == 0:
        raise DiagramParseError("Diagram contains connector characters but no qubit wire rows")

    width = len(lines[0])

    # Tokenize each wire row into (start_col, end_col, token_str)
    # Multi-character bracketed tokens like [ZX], [XZ], [H], [ ], [P] are kept intact.
    row_tokens: list[list[tuple[int, int, str]]] = []
    bracket_re = re.compile(r"\[[^\]]*\]")

    for r_idx in wire_row_indices:
        line = lines[r_idx]
        tokens: list[tuple[int, int, str]] = []
        i = 0
        while i < width:
            ch = line[i]
            if ch in " -─═":
                i += 1
                continue
            if ch == "[":
                m = bracket_re.match(line, i)
                if not m:
                    raise DiagramParseError(f"Unclosed '[' on wire row {r_idx} col {i}: {line!r}")
                inner = m.group(0)[1:-1].strip()
                tok = "ANC" if inner == "" else inner
                tokens.append((i, m.end(), tok))
                i = m.end()
                continue
            if ch in ("●", "•"):
                tokens.append((i, i + 1, "BCTRL"))
                i += 1
                continue
            if ch in ("○", "o"):
                tokens.append((i, i + 1, "WCTRL"))
                i += 1
                continue
            if ch in ("⊕", "+"):
                tokens.append((i, i + 1, "PLUS"))
                i += 1
                continue
            if ch == "□":
                tokens.append((i, i + 1, "ANC"))
                i += 1
                continue
            if ch in ("×", "x"):
                tokens.append((i, i + 1, "SWAP"))
                i += 1
                continue
            if ch in ("|", "│", "┆", "┊", ":"):
                # Vertical wire passing straight through this qubit without interacting!
                i += 1
                continue
            if ch in ("H", "Z", "X", "P"):
                # Check for two-letter ZX / XZ
                if ch in ("Z", "X") and i + 1 < width and line[i + 1] in ("X", "Z") and line[i + 1] != ch:
                    tokens.append((i, i + 2, line[i : i + 2]))
                    i += 2
                else:
                    tokens.append((i, i + 1, ch))
                    i += 1
                continue
            raise DiagramParseError(f"Unexpected character {ch!r} on wire row {r_idx} col {i}: {line!r}")
        row_tokens.append(tokens)

    # Group tokens into horizontal time-slice columns by overlapping [start, end) intervals
    all_toks: list[tuple[int, int, int, str]] = []  # (start, end, wire_idx, kind)
    for w, toks in enumerate(row_tokens):
        for s, e, kind in toks:
            all_toks.append((s, e, w, kind))

    if not all_toks:
        return id_n(n)

    all_toks.sort(key=lambda t: (t[0], t[2]))
    columns: list[list[tuple[int, int, int, str]]] = []
    cur_col: list[tuple[int, int, int, str]] = [all_toks[0]]
    cur_end = all_toks[0][1]
    for tok in all_toks[1:]:
        s, e, _, _ = tok
        if s < cur_end:
            cur_col.append(tok)
            cur_end = max(cur_end, e)
        else:
            columns.append(cur_col)
            cur_col = [tok]
            cur_end = e
    columns.append(cur_col)

    def _has_vertical_link(col_s: int, col_e: int, w1: int, w2: int) -> bool:
        """Check whether there is a vertical connector (`|`, `│`, or continuous column)
        between wire w1 and wire w2 strictly within character columns [col_s, col_e)."""
        lo, hi = min(wire_row_indices[w1], wire_row_indices[w2]), max(wire_row_indices[w1], wire_row_indices[w2])
        if hi == lo + 1:
            # Adjacent rows with no explicit spacer row: treat as connected if aligned in same column!
            return True
        for r in range(lo + 1, hi):
            seg = lines[r][col_s:col_e]
            if not any(ch in "|│┆┊:●•○o⊕+×x[]□" for ch in seg):
                return False
        return True

    gates: list[Circ] = []
    for col in columns:
        col_s = min(t[0] for t in col)
        col_e = max(t[1] for t in col)
        # Partition tokens in this column into vertically-connected gate components
        col_sorted = sorted(col, key=lambda t: t[2])
        # Check duplicate wire in same column
        wires_seen = [t[2] for t in col_sorted]
        if len(set(wires_seen)) != len(wires_seen):
            raise DiagramParseError(f"Duplicate gate token on same wire in column {col_s}..{col_e}: {col_sorted}")

        components: list[list[tuple[int, int, int, str]]] = []
        # Build connectivity using vertical links between consecutive wires in the column
        for tok in col_sorted:
            if not components:
                components.append([tok])
                continue
            prev_comp = components[-1]
            prev_tok = prev_comp[-1]
            # Two single-qubit non-control, non-swap boxes (like H on wire 0 and H on wire 1)
            # are only connected if an explicit vertical connector exists between them!
            both_boxes = (
                prev_tok[3] in ("H", "Z", "X", "ZX", "XZ")
                and tok[3] in ("H", "Z", "X", "ZX", "XZ")
            )
            has_spacer = (wire_row_indices[tok[2]] - wire_row_indices[prev_tok[2]]) > 1
            if both_boxes and not has_spacer:
                # Parallel 1-qubit gates (e.g. H ⊗ H) on adjacent lines with no spacer row
                components.append([tok])
            elif _has_vertical_link(col_s, col_e, prev_tok[2], tok[2]):
                prev_comp.append(tok)
            else:
                components.append([tok])

        # Compile each component in this column and compose sequentially (disjoint wires commute!)
        for comp in components:
            kinds = [(w, k) for _, _, w, k in comp]
            if len(kinds) == 1:
                w, k = kinds[0]
                if k == "H":
                    gates.append(place(n, w, H))
                elif k in ("Z", "BCTRL"):
                    gates.append(place(n, w, Z))
                elif k == "WCTRL":
                    gates.append(place(n, w, Z_WHITE))
                elif k in ("X", "PLUS"):
                    gates.append(place(n, w, X))
                elif k == "ZX":
                    gates.append(place(n, w, ZX))
                elif k == "XZ":
                    gates.append(place(n, w, XZ))
                elif k == "ANC":
                    # Definition 2.4 base case #1: 0-controlled (-I) with dashed box on 1 wire
                    gates.append(place(n, w, mcZ_anc(0)))
                else:
                    raise DiagramParseError(f"Standalone token {k!r} on wire {w} cannot form a 1-qubit gate")
            else:
                # Multi-wire gate component!
                swap_ws = [w for w, k in kinds if k == "SWAP"]
                if swap_ws:
                    if len(swap_ws) != 2 or len(kinds) != 2:
                        raise DiagramParseError(f"SWAP component must have exactly 2 '×' endpoints, got {kinds}")
                    gates.append(conj_perm(n, swap_ws, SWAP))
                    continue

                p_ws = [w for w, k in kinds if k == "P"]
                if p_ws:
                    if len(p_ws) != 2 or len(kinds) != 2:
                        raise DiagramParseError(f"P⊗P component must have exactly 2 'P' boxes, got {kinds}")
                    gates.append(conj_perm(n, p_ws, PP))
                    continue

                # Separate controls (BCTRL/WCTRL) from non-control targets
                ctrls: list[tuple[int, bool]] = []
                targets: list[tuple[int, str]] = []
                for w, k in kinds:
                    if k == "BCTRL":
                        ctrls.append((w, True))
                    elif k == "WCTRL":
                        ctrls.append((w, False))
                    else:
                        targets.append((w, k))

                if not targets:
                    # All control dots! (e.g. CZ, CZ_TOP_WHITE, CZ_BOT_WHITE, CZ_BOTH_WHITE, C^k Z)
                    # Convention: last dot acts as target Z (with white dot conjugated by X!)
                    *lead_ctrls, (tw, t_is_black) = ctrls
                    g = build_controlled_gate(n, lead_ctrls, "Z", [tw])
                    if not t_is_black:
                        xw = place(n, tw, X)
                        g = chain(n, [xw, g, xw])
                    gates.append(g)
                elif len(targets) == 1:
                    tw, tk = targets[0]
                    if tk == "ANC":
                        gates.append(build_controlled_gate(n, ctrls, "ancZ", [tw]))
                    elif tk == "PLUS":
                        gates.append(build_controlled_gate(n, ctrls, "X", [tw]))
                    elif tk in ("H", "Z", "X", "ZX", "XZ"):
                        gates.append(build_controlled_gate(n, ctrls, tk, [tw]))
                    else:
                        raise DiagramParseError(f"Unsupported controlled target {tk!r} in {kinds}")
                elif len(targets) == 2:
                    # Check for multi-controlled H with dashed ancilla box: one H and one ANC
                    t_map = {tk: tw for tw, tk in targets}
                    if set(t_map.keys()) == {"H", "ANC"}:
                        gates.append(build_controlled_gate(n, ctrls, "ancH", [t_map["H"], t_map["ANC"]]))
                    else:
                        raise DiagramParseError(f"Unsupported multi-target component: {kinds}")
                else:
                    raise DiagramParseError(f"Too many target boxes in component: {kinds}")

    return chain(n, gates)


def _split_diagram_equation(expr: str) -> tuple[str, str] | None:
    """Split a single-line or multi-line diagram equation `LHS = RHS` into `(lhs, rhs)` if an
    equality sign separates two diagrams; otherwise return `None`."""
    raw_lines = [ln.rstrip() for ln in expr.splitlines() if ln.strip()]
    if not raw_lines:
        return None
    if len(raw_lines) == 1:
        line = raw_lines[0]
        if "=" in line:
            parts = line.split("=")
            if len(parts) != 2:
                raise DiagramParseError(f"Expected a single '=' in diagram equation: {expr!r}")
            return parts[0].strip(), parts[1].strip()
        return None

    # Multi-line case 1: a dedicated separator line containing only `=`
    sep_rows = [idx for idx, ln in enumerate(raw_lines) if ln.strip() == "="]
    if len(sep_rows) == 1:
        s = sep_rows[0]
        return "\n".join(raw_lines[:s]), "\n".join(raw_lines[s + 1:])
    if len(sep_rows) > 1:
        raise DiagramParseError("Multiple '=' separator lines in diagram equation")

    # Multi-line case 2: side-by-side diagrams separated by a column containing `=` and spaces
    eq_positions = [(r, ln.index("=")) for r, ln in enumerate(raw_lines) if "=" in ln]
    if not eq_positions:
        return None
    if any(ln.count("=") > 1 for ln in raw_lines):
        raise DiagramParseError("Multiple '=' signs on the same row in diagram equation")
    eq_cols = {c for _, c in eq_positions}
    if len(eq_cols) != 1:
        raise DiagramParseError(f"Misaligned '=' columns in diagram equation: {eq_positions}")
    eq_col = next(iter(eq_cols))
    # Verify every other row has whitespace at eq_col
    for r, ln in enumerate(raw_lines):
        if eq_col < len(ln) and ln[eq_col] not in ("=", " "):
            raise DiagramParseError(
                f"Cannot split side-by-side diagram equation at col {eq_col}: row {r} has {ln[eq_col]!r}"
            )
    lhs = "\n".join(ln[:eq_col] for ln in raw_lines)
    rhs = "\n".join(ln[eq_col + 1:] for ln in raw_lines)
    return lhs, rhs


def _find_matching_rparen(s: str, open_idx: int) -> int:
    """Find the index of the ')' matching '(' at `open_idx`, or raise `DiagramParseError`."""
    depth = 0
    for idx in range(open_idx, len(s)):
        if s[idx] == "(":
            depth += 1
        elif s[idx] == ")":
            depth -= 1
            if depth == 0:
                return idx
    raise DiagramParseError(f"Unclosed '(' in diagram expression: {s!r}")


def _parse_single_diagram_expr(expr: str) -> Circ:
    """Parse a single diagram expression supporting `(...)^k` powers and sequential composition
    of single-line `(...)^k` factors (as well as multi-line `(<diagram>)^k` blocks)."""
    stripped = expr.strip()
    if not stripped:
        return EMPTY

    # Support parenthesized power `(<diagram>)^k` (including Unicode superscript exponents)
    sup_map = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")
    norm_sup = re.sub(r"[⁰¹²³⁴⁵⁶⁷⁸⁹]+", lambda m: "^" + m.group(0).translate(sup_map), stripped)

    # Case 1: entire expression is a single balanced `(...)` or `(...)^k` (single-line or multi-line)
    if norm_sup.startswith("("):
        close_idx = _find_matching_rparen(norm_sup, 0)
        rest = norm_sup[close_idx + 1:].strip()
        if rest == "":
            return _parse_single_diagram_expr(norm_sup[1:close_idx])
        m_exp = re.fullmatch(r"\^\s*(\d+)", rest)
        if m_exp:
            inner_circ = _parse_single_diagram_expr(norm_sup[1:close_idx])
            return power(inner_circ.arity, inner_circ, int(m_exp.group(1)))

    # Case 2: single-line sequential composition containing parenthesized / powered factors,
    # e.g. `(──H──)^2 (──Z──)^2` or Lemma 7.1 normal form `──H── (──H──Z──)^3`
    if "\n" not in norm_sup and ("(" in norm_sup or ")" in norm_sup):
        factors: list[Circ] = []
        pos = 0
        n_len = len(norm_sup)
        while pos < n_len:
            while pos < n_len and norm_sup[pos].isspace():
                pos += 1
            if pos >= n_len:
                break
            if norm_sup[pos] == ")":
                raise DiagramParseError(f"Unmatched ')' at pos {pos} in diagram expression: {norm_sup!r}")
            if norm_sup[pos] == "(":
                close_idx = _find_matching_rparen(norm_sup, pos)
                inner_circ = _parse_single_diagram_expr(norm_sup[pos + 1 : close_idx])
                pos = close_idx + 1
                m_exp = re.match(r"\s*\^\s*(\d+)", norm_sup[pos:])
                if m_exp:
                    factors.append(power(inner_circ.arity, inner_circ, int(m_exp.group(1))))
                    pos += m_exp.end()
                elif re.match(r"\s*\^", norm_sup[pos:]):
                    raise DiagramParseError(f"Expected integer exponent after '^' in diagram expression: {norm_sup!r}")
                else:
                    factors.append(inner_circ)
            else:
                start = pos
                while pos < n_len and norm_sup[pos] not in "()":
                    pos += 1
                seg = norm_sup[start:pos].strip()
                if seg:
                    factors.append(parse_ascii_diagram(seg))
        if not factors:
            return EMPTY
        arity = factors[0].arity
        for f in factors[1:]:
            if f.arity != arity:
                raise DiagramParseError(
                    f"Arity mismatch in sequential diagram expression: {arity} vs {f.arity}"
                )
        return chain(arity, factors)

    return parse_ascii_diagram(stripped)


def parse_diagram_expr(expr: str) -> Circ | tuple[Circ, Circ]:
    """Parse a 2D ASCII/Unicode diagram expression supporting `(...)^k` powers and `=` equations.

    - If `expr` represents a circuit equation `LHS = RHS` (single-line, side-by-side, or stacked
      with a `=` separator line), returns `(lhs_circ, rhs_circ)` and verifies they have equal arity.
    - Otherwise returns a single `Circ` (supporting `(<diagram>)^k` repetition powers).
    """
    split = _split_diagram_equation(expr)
    if split is not None:
        lhs_s, rhs_s = split
        lhs_c = _parse_single_diagram_expr(lhs_s)
        rhs_c = _parse_single_diagram_expr(rhs_s)
        if lhs_c.arity != rhs_c.arity:
            raise DiagramParseError(
                f"Arity mismatch in diagram equation: LHS has {lhs_c.arity} qubits, RHS has {rhs_c.arity} qubits"
            )
        return lhs_c, rhs_c
    return _parse_single_diagram_expr(expr)


# ---------------------------------------------------------------------------
# Direct PDF Vector-Graphics String-Diagram Parser (pure PyPDF2)
# ---------------------------------------------------------------------------

@dataclass
class PdfSegment:
    x0: float
    y0: float
    x1: float
    y1: float
    dashed: bool = False


@dataclass
class PdfCircle:
    cx: float
    cy: float
    r: float
    filled: bool
    stroked: bool
    fill_gray: float  # 0.0 = black, 1.0 = white


@dataclass
class PdfRect:
    x0: float
    y0: float
    x1: float
    y1: float
    dashed: bool


@dataclass
class PdfText:
    text: str
    x: float
    y: float
    size: float


@dataclass
class PdfPagePrimitives:
    page_num: int
    width: float
    height: float
    segments: list[PdfSegment] = field(default_factory=list)
    circles: list[PdfCircle] = field(default_factory=list)
    rects: list[PdfRect] = field(default_factory=list)
    texts: list[PdfText] = field(default_factory=list)


def _mat_mul_2d(m1: tuple[float, ...], m2: tuple[float, ...]) -> tuple[float, ...]:
    """Multiply two PDF 2D affine matrices [a, b, c, d, e, f] (row-vector convention)."""
    a1, b1, c1, d1, e1, f1 = m1
    a2, b2, c2, d2, e2, f2 = m2
    return (
        a1 * a2 + b1 * c2,
        a1 * b2 + b1 * d2,
        c1 * a2 + d1 * c2,
        c1 * b2 + d1 * d2,
        e1 * a2 + f1 * c2 + e2,
        e1 * b2 + f1 * d2 + f2,
    )


def _apply_ctm(ctm: tuple[float, ...], x: float, y: float) -> tuple[float, float]:
    a, b, c, d, e, f = ctm
    return (a * x + c * y + e, b * x + d * y + f)


def extract_pdf_primitives(pdf_path: str, page_num_1based: int) -> PdfPagePrimitives:
    """Extract low-level PDF vector primitives (lines, circles, boxes, text) from a page
    using pure `PyPDF2.generic.ContentStream` (zero external dependencies beyond PyPDF2)."""
    from PyPDF2 import PdfReader
    from PyPDF2.generic import ContentStream

    reader = PdfReader(pdf_path)
    page = reader.pages[page_num_1based - 1]
    page_w = float(page.mediabox.width)
    page_h = float(page.mediabox.height)

    prims = PdfPagePrimitives(page_num=page_num_1based, width=page_w, height=page_h)

    # 1. Extract positioned text via PyPDF2's visitor_text (handles ToUnicode CMaps accurately!)
    def text_visitor(text: str, cm, tm, font_dict, font_size: float) -> None:
        if not text or not text.strip():
            return
        tx, ty = float(tm[4]), float(tm[5])
        px = float(cm[0]) * tx + float(cm[2]) * ty + float(cm[4])
        py = float(cm[1]) * tx + float(cm[3]) * ty + float(cm[5])
        eff = abs(float(font_size) * float(tm[3]) * float(cm[3])) if font_size else 9.0
        prims.texts.append(PdfText(text=text.strip(), x=px, y=page_h - py, size=eff))

    page.extract_text(visitor_text=text_visitor)

    # 2. Walk the raw PDF vector ContentStream (and nested Form XObjects) for lines, rects, Bezier circles
    ctm: tuple[float, ...] = (1.0, 0.0, 0.0, 1.0, 0.0, 0.0)
    fill_gray: float = 0.0
    dashed: bool = False
    stack: list[tuple[tuple[float, ...], float, bool]] = []

    cur_path: list[tuple[str, tuple[float, ...]]] = []
    cur_pt: tuple[float, float] = (0.0, 0.0)
    start_pt: tuple[float, float] = (0.0, 0.0)

    def _to_topdown(px: float, py: float) -> tuple[float, float]:
        return (px, page_h - py)

    def _flush_path(do_stroke: bool, do_fill: bool) -> None:
        nonlocal cur_path
        if not cur_path or (not do_stroke and not do_fill):
            cur_path = []
            return

        # Detect TikZ circle (4 cubic Bezier segments forming a closed loop)
        beziers = [op for op in cur_path if op[0] == "c"]
        moves = [op for op in cur_path if op[0] == "m"]
        lines = [op for op in cur_path if op[0] == "l"]
        rects = [op for op in cur_path if op[0] == "re"]

        if len(beziers) == 4 and not lines and not rects:
            pts: list[tuple[float, float]] = []
            if moves:
                pts.append((moves[0][1][0], moves[0][1][1]))
            for _, coords in beziers:
                pts.append((coords[4], coords[5]))
            xs = [p[0] for p in pts]
            ys = [p[1] for p in pts]
            rx = 0.5 * (max(xs) - min(xs))
            ry = 0.5 * (max(ys) - min(ys))
            if rx > 0.3 and ry > 0.3 and abs(rx - ry) <= max(1.0, 0.35 * max(rx, ry)):
                cx = 0.5 * (min(xs) + max(xs))
                cy = 0.5 * (min(ys) + max(ys))
                prims.circles.append(
                    PdfCircle(
                        cx=cx,
                        cy=cy,
                        r=0.5 * (rx + ry),
                        filled=do_fill,
                        stroked=do_stroke,
                        fill_gray=fill_gray,
                    )
                )
                cur_path = []
                return

        # Explicit PDF rectangles (`re`)
        for _, (rx0, ry0, rx1, ry1) in rects:
            x0, x1 = min(rx0, rx1), max(rx0, rx1)
            y0, y1 = min(ry0, ry1), max(ry0, ry1)
            w, h = x1 - x0, y1 - y0
            if w > 3.0 and h > 3.0:
                prims.rects.append(PdfRect(x0=x0, y0=y0, x1=x1, y1=y1, dashed=dashed))
            elif w > 0.5 or h > 0.5:
                if h > w:
                    xm = 0.5 * (x0 + x1)
                    prims.segments.append(PdfSegment(x0=xm, y0=y0, x1=xm, y1=y1, dashed=dashed))
                else:
                    ym = 0.5 * (y0 + y1)
                    prims.segments.append(PdfSegment(x0=x0, y0=ym, x1=x1, y1=ym, dashed=dashed))

        # Check for 4-segment closed axis-aligned rectangle drawn with `m l l l h`
        if not rects and not beziers and len(lines) in (3, 4) and len(moves) == 1:
            pts = [(moves[0][1][0], moves[0][1][1])] + [(op[1][2], op[1][3]) for op in lines]
            xs = sorted(set(round(p[0], 1) for p in pts))
            ys = sorted(set(round(p[1], 1) for p in pts))
            if len(xs) == 2 and len(ys) == 2:
                w = xs[1] - xs[0]
                h = ys[1] - ys[0]
                if w > 3.0 and h > 3.0:
                    prims.rects.append(PdfRect(x0=xs[0], y0=ys[0], x1=xs[1], y1=ys[1], dashed=dashed))
                    cur_path = []
                    return

        # Otherwise emit individual line segments
        for _, (sx0, sy0, sx1, sy1) in lines:
            if math.hypot(sx1 - sx0, sy1 - sy0) > 0.3:
                prims.segments.append(PdfSegment(x0=sx0, y0=sy0, x1=sx1, y1=sy1, dashed=dashed))

        cur_path = []

    def _walk_stream(stream_obj, resources, depth: int = 0) -> None:
        nonlocal ctm, fill_gray, dashed, cur_path, cur_pt, start_pt
        if depth > 8 or stream_obj is None:
            return
        cs = ContentStream(stream_obj, reader)
        for operands, operator in cs.operations:
            op = operator.decode("latin1") if isinstance(operator, bytes) else str(operator)
            if op == "q":
                stack.append((ctm, fill_gray, dashed))
            elif op == "Q":
                if stack:
                    ctm, fill_gray, dashed = stack.pop()
            elif op == "cm" and len(operands) == 6:
                m = tuple(float(v) for v in operands)
                ctm = _mat_mul_2d(m, ctm)
            elif op == "d" and len(operands) >= 1:
                arr = operands[0]
                dashed = len(arr) > 0 if hasattr(arr, "__len__") else False
            elif op == "g" and len(operands) == 1:
                fill_gray = float(operands[0])
            elif op == "rg" and len(operands) == 3:
                r_c, g_c, b_c = (float(v) for v in operands)
                fill_gray = 0.299 * r_c + 0.587 * g_c + 0.114 * b_c
            elif op == "m" and len(operands) == 2:
                px, py = _apply_ctm(ctm, float(operands[0]), float(operands[1]))
                cur_pt = _to_topdown(px, py)
                start_pt = cur_pt
                cur_path.append(("m", cur_pt))
            elif op == "l" and len(operands) == 2:
                px, py = _apply_ctm(ctm, float(operands[0]), float(operands[1]))
                nxt = _to_topdown(px, py)
                cur_path.append(("l", (cur_pt[0], cur_pt[1], nxt[0], nxt[1])))
                cur_pt = nxt
            elif op == "c" and len(operands) == 6:
                p1 = _to_topdown(*_apply_ctm(ctm, float(operands[0]), float(operands[1])))
                p2 = _to_topdown(*_apply_ctm(ctm, float(operands[2]), float(operands[3])))
                p3 = _to_topdown(*_apply_ctm(ctm, float(operands[4]), float(operands[5])))
                cur_path.append(("c", (p1[0], p1[1], p2[0], p2[1], p3[0], p3[1])))
                cur_pt = p3
            elif op == "v" and len(operands) == 4:
                p2 = _to_topdown(*_apply_ctm(ctm, float(operands[0]), float(operands[1])))
                p3 = _to_topdown(*_apply_ctm(ctm, float(operands[2]), float(operands[3])))
                cur_path.append(("c", (cur_pt[0], cur_pt[1], p2[0], p2[1], p3[0], p3[1])))
                cur_pt = p3
            elif op == "y" and len(operands) == 4:
                p1 = _to_topdown(*_apply_ctm(ctm, float(operands[0]), float(operands[1])))
                p3 = _to_topdown(*_apply_ctm(ctm, float(operands[2]), float(operands[3])))
                cur_path.append(("c", (p1[0], p1[1], p3[0], p3[1], p3[0], p3[1])))
                cur_pt = p3
            elif op == "re" and len(operands) == 4:
                x, y, w, h = (float(v) for v in operands)
                p0 = _to_topdown(*_apply_ctm(ctm, x, y))
                p1 = _to_topdown(*_apply_ctm(ctm, x + w, y + h))
                cur_path.append(("re", (p0[0], p0[1], p1[0], p1[1])))
            elif op == "h":
                if math.hypot(start_pt[0] - cur_pt[0], start_pt[1] - cur_pt[1]) > 0.3:
                    cur_path.append(("l", (cur_pt[0], cur_pt[1], start_pt[0], start_pt[1])))
                cur_pt = start_pt
            elif op in ("S", "s"):
                _flush_path(do_stroke=True, do_fill=False)
            elif op in ("f", "F", "f*"):
                _flush_path(do_stroke=False, do_fill=True)
            elif op in ("B", "B*", "b", "b*"):
                _flush_path(do_stroke=True, do_fill=True)
            elif op == "n":
                cur_path = []
            elif op == "Do" and len(operands) == 1 and resources is not None:
                xobjs = resources.get("/XObject")
                if xobjs is not None:
                    if hasattr(xobjs, "get_object"):
                        xobjs = xobjs.get_object()
                    name = str(operands[0])
                    if name in xobjs:
                        xobj = xobjs[name].get_object()
                        if xobj.get("/Subtype") == "/Form":
                            stack.append((ctm, fill_gray, dashed))
                            if "/Matrix" in xobj:
                                fm = tuple(float(v) for v in xobj["/Matrix"])
                                if len(fm) == 6:
                                    ctm = _mat_mul_2d(fm, ctm)
                            sub_res = xobj.get("/Resources", resources)
                            if hasattr(sub_res, "get_object"):
                                sub_res = sub_res.get_object()
                            _walk_stream(xobj, sub_res, depth + 1)
                            ctm, fill_gray, dashed = stack.pop()

    page_res = page.get("/Resources")
    if hasattr(page_res, "get_object"):
        page_res = page_res.get_object()
    _walk_stream(page.get_contents(), page_res, depth=0)

    return prims


@dataclass
class PdfDiagramRegion:
    """A single circuit diagram region reconstructed from PDF vector primitives."""
    bbox: tuple[float, float, float, float]
    wire_ys: list[float]
    gates_summary: list[str]
    circ: Circ | None = None
    parse_note: str = ""


def _cluster_1d(vals: Sequence[float], tol: float) -> list[float]:
    if not vals:
        return []
    sv = sorted(vals)
    clusters: list[list[float]] = [[sv[0]]]
    for v in sv[1:]:
        if v - clusters[-1][-1] <= tol:
            clusters[-1].append(v)
        else:
            clusters.append([v])
    return [sum(c) / len(c) for c in clusters]


def compile_pdf_subdiagram(
    prims: PdfPagePrimitives,
    bbox: tuple[float, float, float, float],
) -> PdfDiagramRegion:
    """Compile the vector primitives inside `bbox = (x0, y0, x1, y1)` into a `Circ`."""
    bx0, by0, bx1, by1 = bbox
    pad = 2.0

    def _in_box(x: float, y: float) -> bool:
        return (bx0 - pad) <= x <= (bx1 + pad) and (by0 - pad) <= y <= (by1 + pad)

    segs = [
        s for s in prims.segments
        if _in_box(0.5 * (s.x0 + s.x1), 0.5 * (s.y0 + s.y1))
    ]
    circs = [c for c in prims.circles if _in_box(c.cx, c.cy)]
    rects = [
        r for r in prims.rects
        if _in_box(0.5 * (r.x0 + r.x1), 0.5 * (r.y0 + r.y1))
        and (r.x1 - r.x0) < 0.7 * (bx1 - bx0 + 1.0)  # ignore figure outer frame!
    ]
    texts = [t for t in prims.texts if _in_box(t.x, t.y)]

    # 1. Identify horizontal wire segments (|dy| < 1.0, dx > 3.0)
    h_segs = [s for s in segs if abs(s.y1 - s.y0) < 1.0 and abs(s.x1 - s.x0) > 3.0 and not s.dashed]
    wire_ys = _cluster_1d([0.5 * (s.y0 + s.y1) for s in h_segs], tol=2.5)
    # Filter out spurious horizontal borders that coincide with box edges
    n = len(wire_ys)
    if n == 0:
        return PdfDiagramRegion(bbox=bbox, wire_ys=[], gates_summary=[], circ=EMPTY, parse_note="no wires")

    def _nearest_wire(y: float) -> int:
        return min(range(n), key=lambda i: abs(wire_ys[i] - y))

    # 2. Identify diagonal crossing segments (SWAP gates: |dx| > 2 and |dy| > 3)
    diag_segs = [
        s for s in segs
        if abs(s.x1 - s.x0) > 2.0 and abs(s.y1 - s.y0) > 3.0 and not s.dashed
    ]

    # 3. Identify vertical control-connector lines (|dx| < 1.0, |dy| > 3.0)
    # Solid connectors join controlled gates; dashed vertical connectors also join P⊗P box pairs.
    all_vsegs = [
        s for s in segs
        if abs(s.x1 - s.x0) < 1.0 and abs(s.y1 - s.y0) > 3.0
    ]
    v_segs = [s for s in all_vsegs if not s.dashed]

    # 4. Collect atomic gate features as (x_center, wire_idx, kind, y_top, y_bot)
    features: list[tuple[float, int, str, float, float]] = []
    box_norm_map = str.maketrans({"𝐻": "H", "𝑍": "Z", "𝑋": "X", "𝑃": "P", "−": "-", "–": "-"})

    # Boxes -> check label text inside each rectangle (before classifying empty dashed rects as ANC)
    for r in rects:
        cx = 0.5 * (r.x0 + r.x1)
        cy = 0.5 * (r.y0 + r.y1)
        w = _nearest_wire(cy)
        inside = [
            t.text for t in texts
            if (r.x0 - 3.0) <= t.x <= (r.x1 + 3.0) and (r.y0 - 3.0) <= t.y <= (r.y1 + 3.0)
        ]
        lbl = "".join(inside).replace(" ", "")
        if r.dashed and lbl == "":
            features.append((cx, w, "ANC", r.y0, r.y1))
            continue
        norm_lbl = lbl.translate(box_norm_map)
        if norm_lbl in ("H", "Z", "X", "P", "ZX", "XZ"):
            features.append((cx, w, norm_lbl, r.y0, r.y1))
        elif norm_lbl == "-ZX":
            features.append((cx, w, "XZ", r.y0, r.y1))
        elif norm_lbl == "-XZ":
            features.append((cx, w, "ZX", r.y0, r.y1))
        else:
            features.append((cx, w, f"BOX({lbl})", r.y0, r.y1))

    # Circles -> black dot, white dot, or CNOT target (larger open circle)
    for c in circs:
        w = _nearest_wire(c.cy)
        if abs(wire_ys[w] - c.cy) > 5.0:
            continue
        if c.r <= 3.2:
            if c.filled and c.fill_gray < 0.5:
                features.append((c.cx, w, "BCTRL", c.cy - c.r, c.cy + c.r))
            else:
                features.append((c.cx, w, "WCTRL", c.cy - c.r, c.cy + c.r))
        else:
            # Larger circle = ⊕ target
            features.append((c.cx, w, "PLUS", c.cy - c.r, c.cy + c.r))

    # Diagonal crossings -> pair intersecting / X-crossing diagonals into SWAP(w1, w2)
    used_diag: set[int] = set()
    for i, s1 in enumerate(diag_segs):
        if i in used_diag:
            continue
        cx1 = 0.5 * (s1.x0 + s1.x1)
        cy1 = 0.5 * (s1.y0 + s1.y1)
        for j in range(i + 1, len(diag_segs)):
            if j in used_diag:
                continue
            s2 = diag_segs[j]
            cx2 = 0.5 * (s2.x0 + s2.x1)
            cy2 = 0.5 * (s2.y0 + s2.y1)
            if abs(cx1 - cx2) < 4.0 and abs(cy1 - cy2) < 4.0:
                used_diag.add(i)
                used_diag.add(j)
                y_lo_d = min(s1.y0, s1.y1, s2.y0, s2.y1)
                y_hi_d = max(s1.y0, s1.y1, s2.y0, s2.y1)
                w_top = _nearest_wire(y_lo_d)
                w_bot = _nearest_wire(y_hi_d)
                if w_top != w_bot:
                    features.append((0.5 * (cx1 + cx2), w_top, f"SWAP:{w_bot}", y_lo_d, y_hi_d))
                break

    if not features:
        return PdfDiagramRegion(bbox=bbox, wire_ys=wire_ys, gates_summary=["id"], circ=id_n(n), parse_note="wire-only")

    # 5. Cluster features into x-columns (tolerance 5.5pt)
    features.sort(key=lambda f: (f[0], f[1]))
    cols: list[list[tuple[float, int, str, float, float]]] = [[features[0]]]
    for feat in features[1:]:
        if feat[0] - cols[-1][0][0] <= 5.5:
            cols[-1].append(feat)
        else:
            cols.append([feat])

    gates: list[Circ] = []
    summary: list[str] = []
    try:
        for col in cols:
            col_x = sum(f[0] for f in col) / len(col)
            # Check for SWAP token
            swap_feats = [f for f in col if f[2].startswith("SWAP:")]
            other_feats = [f for f in col if not f[2].startswith("SWAP:")]
            for _, w1, sk, _, _ in swap_feats:
                w2 = int(sk.split(":")[1])
                gates.append(conj_perm(n, [w1, w2], SWAP))
                summary.append(f"SWAP({w1},{w2})")
            if not other_feats:
                continue

            # Partition `other_feats` by vertical line connectors near `col_x`
            col_vsegs = [v for v in v_segs if abs(0.5 * (v.x0 + v.x1) - col_x) <= 5.0]
            col_all_vsegs = [v for v in all_vsegs if abs(0.5 * (v.x0 + v.x1) - col_x) <= 5.0]
            other_feats.sort(key=lambda f: f[1])

            # Union-find wires connected by a vertical segment (using each feature's actual vertical box bounds!)
            parent = {i: i for i in range(len(other_feats))}

            def find(i: int) -> int:
                while parent[i] != i:
                    parent[i] = parent[parent[i]]
                    i = parent[i]
                return i

            p_indices = [idx for idx, f in enumerate(other_feats) if f[2] == "P"]
            p_linked_by_seg = False
            for i in range(len(other_feats)):
                for j in range(i + 1, len(other_feats)):
                    # Feature i is above feature j (`other_feats` sorted by wire index)
                    upper_bot = other_feats[i][4]
                    lower_top = other_feats[j][3]
                    both_p = other_feats[i][2] == "P" and other_feats[j][2] == "P"
                    cand_vsegs = col_all_vsegs if both_p else col_vsegs
                    for v in cand_vsegs:
                        vy0, vy1 = min(v.y0, v.y1), max(v.y0, v.y1)
                        if vy0 <= upper_bot + 2.5 and vy1 >= lower_top - 2.5:
                            parent[find(j)] = find(i)
                            if both_p:
                                p_linked_by_seg = True
                            break
            # Fallback for a single column with exactly 2 P boxes whose connector line wasn't extracted
            if len(p_indices) == 2 and not p_linked_by_seg:
                parent[find(p_indices[1])] = find(p_indices[0])

            groups: dict[int, list[tuple[int, str]]] = {}
            for idx, (_, w, k, _, _) in enumerate(other_feats):
                groups.setdefault(find(idx), []).append((w, k))

            for grp in groups.values():
                if len(grp) == 1:
                    w, k = grp[0]
                    if k == "H":
                        gates.append(place(n, w, H))
                        summary.append(f"H({w})")
                    elif k in ("Z", "BCTRL"):
                        gates.append(place(n, w, Z))
                        summary.append(f"Z({w})")
                    elif k == "WCTRL":
                        gates.append(place(n, w, Z_WHITE))
                        summary.append(f"Zw({w})")
                    elif k in ("X", "PLUS"):
                        gates.append(place(n, w, X))
                        summary.append(f"X({w})")
                    elif k == "ZX":
                        gates.append(place(n, w, ZX))
                        summary.append(f"ZX({w})")
                    elif k == "XZ":
                        gates.append(place(n, w, XZ))
                        summary.append(f"XZ({w})")
                    elif k == "ANC":
                        gates.append(place(n, w, mcZ_anc(0)))
                        summary.append(f"mcZ_anc(0->{w})")
                    else:
                        raise DiagramParseError(f"Unsupported single-wire PDF feature: {k}")
                else:
                    p_ws = [w for w, k in grp if k == "P"]
                    if len(p_ws) == 2 and len(grp) == 2:
                        gates.append(conj_perm(n, p_ws, PP))
                        summary.append(f"PP({p_ws[0]},{p_ws[1]})")
                        continue
                    ctrls = [(w, k == "BCTRL") for w, k in grp if k in ("BCTRL", "WCTRL")]
                    targets = [(w, k) for w, k in grp if k not in ("BCTRL", "WCTRL")]
                    if not targets:
                        *lead, (tw, tb) = ctrls
                        g = build_controlled_gate(n, lead, "Z", [tw])
                        if not tb:
                            xw = place(n, tw, X)
                            g = chain(n, [xw, g, xw])
                        gates.append(g)
                        summary.append(f"CZ({ctrls})")
                    elif len(targets) == 1:
                        tw, tk = targets[0]
                        if tk == "ANC":
                            gates.append(build_controlled_gate(n, ctrls, "ancZ", [tw]))
                            summary.append(f"mcZ_anc({ctrls}->{tw})")
                        elif tk == "PLUS":
                            gates.append(build_controlled_gate(n, ctrls, "X", [tw]))
                            summary.append(f"CX({ctrls}->{tw})")
                        else:
                            gates.append(build_controlled_gate(n, ctrls, tk, [tw]))
                            summary.append(f"C-{tk}({ctrls}->{tw})")
                    elif len(targets) == 2 and {k for _, k in targets} == {"H", "ANC"}:
                        t_map = {k: w for w, k in targets}
                        gates.append(build_controlled_gate(n, ctrls, "ancH", [t_map["H"], t_map["ANC"]]))
                        summary.append(f"mcH_anc({ctrls}->{t_map})")
                    else:
                        raise DiagramParseError(f"Unsupported multi-wire PDF group: {grp}")
        return PdfDiagramRegion(
            bbox=bbox,
            wire_ys=wire_ys,
            gates_summary=summary,
            circ=chain(n, gates),
            parse_note="ok",
        )
    except Exception as exc:
        return PdfDiagramRegion(
            bbox=bbox,
            wire_ys=wire_ys,
            gates_summary=summary,
            circ=None,
            parse_note=f"uncompiled: {exc}",
        )


def extract_pdf_diagram_equations(pdf_path: str, page_num_1based: int) -> list[dict[str, Any]]:
    """Extract and semantically verify `LHS = RHS (label)` string-diagram equations from a PDF page."""
    prims = extract_pdf_primitives(pdf_path, page_num_1based)
    label_re = re.compile(r"^\((\d+)\)$")
    labels = sorted(
        [t for t in prims.texts if label_re.match(t.text)],
        key=lambda t: (round(t.y, 1), t.x),
    )
    eq_signs = [t for t in prims.texts if t.text == "="]

    results: list[dict[str, Any]] = []
    for lb in labels:
        # Find nearest `=` on the same horizontal band (±18pt) to the right of the label (or left)
        # In Figure 4, equation labels `(1)`..`(19)` appear to the LEFT or RIGHT of the diagram row.
        same_row_eqs = [
            e for e in eq_signs
            if abs(e.y - lb.y) < 18.0 and abs(e.x - lb.x) < 220.0
        ]
        if not same_row_eqs:
            continue
        eq = min(same_row_eqs, key=lambda e: abs(e.x - lb.x))

        # Estimate vertical band for this diagram equation
        y_lo = eq.y - 24.0
        y_hi = eq.y + 24.0
        # Determine horizontal spans left and right of `=`
        if lb.x < eq.x:
            lhs_x0 = lb.x + 12.0
            rhs_x1 = min(prims.width - 20.0, eq.x + 150.0)
        else:
            lhs_x0 = max(20.0, eq.x - 150.0)
            rhs_x1 = lb.x - 10.0

        lhs_reg = compile_pdf_subdiagram(prims, (lhs_x0, y_lo, eq.x - 4.0, y_hi))
        rhs_reg = compile_pdf_subdiagram(prims, (eq.x + 4.0, y_lo, rhs_x1, y_hi))
        sem_ok: bool | None = None
        if lhs_reg.circ is not None and rhs_reg.circ is not None and lhs_reg.circ.arity == rhs_reg.circ.arity:
            sem_ok = lhs_reg.circ.sem() == rhs_reg.circ.sem()

        results.append({
            "label": lb.text,
            "page": page_num_1based,
            "lhs_arity": lhs_reg.circ.arity if lhs_reg.circ is not None else None,
            "rhs_arity": rhs_reg.circ.arity if rhs_reg.circ is not None else None,
            "lhs_gates": lhs_reg.gates_summary,
            "rhs_gates": rhs_reg.gates_summary,
            "lhs_note": lhs_reg.parse_note,
            "rhs_note": rhs_reg.parse_note,
            "semantic_equal": sem_ok,
        })
    return results


if __name__ == "__main__":
    import sys

    # Quick smoke check of ASCII string-diagram parser on Figure 4 axioms
    sample_ax10_lhs = "\n".join([
        "──●──○──",
        "  │  │  ",
        "──H──●──",
    ])
    sample_ax10_rhs = "\n".join([
        "──○──●──",
        "  │  │  ",
        "──●──H──",
    ])
    c_l = parse_ascii_diagram(sample_ax10_lhs)
    c_r = parse_ascii_diagram(sample_ax10_rhs)
    assert c_l.sem() == c_r.sem(), "Axiom (10) ASCII diagram mismatch!"
    print(f"ASCII Axiom (10) parsed & verified (arity={c_l.arity}):")
    print(f"  LHS Lean: {circ_to_lean(c_l)}")

    if len(sys.argv) > 1:
        pdf = sys.argv[1]
        for pg in (3, 4):
            prims = extract_pdf_primitives(pdf, pg)
            print(
                f"PDF p.{pg}: {len(prims.segments)} segs, {len(prims.circles)} circles, "
                f"{len(prims.rects)} rects, {len(prims.texts)} texts"
            )
            eqs = extract_pdf_diagram_equations(pdf, pg)
            for item in eqs:
                print(
                    f"  {item['label']:>4s}: arity=({item['lhs_arity']},{item['rhs_arity']}) "
                    f"sem={item['semantic_equal']} | {item['lhs_gates']} = {item['rhs_gates']}"
                )
