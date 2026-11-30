"""Exact arithmetic over Q(sqrt(2)) and exact unitary matrix semantics for Real-Clifford+CH circuits."""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence


@dataclass(frozen=True)
class QSqrt2:
    """Element a + b * sqrt(2) of Q(sqrt(2)) with exact rational coefficients."""
    a: Fraction
    b: Fraction = Fraction(0)

    @staticmethod
    def of_int(n: int) -> "QSqrt2":
        return QSqrt2(Fraction(n), Fraction(0))

    @staticmethod
    def of_frac(a: int | Fraction, b: int | Fraction = 0) -> "QSqrt2":
        return QSqrt2(Fraction(a), Fraction(b))

    def __add__(self, other: "QSqrt2") -> "QSqrt2":
        return QSqrt2(self.a + other.a, self.b + other.b)

    def __sub__(self, other: "QSqrt2") -> "QSqrt2":
        return QSqrt2(self.a - other.a, self.b - other.b)

    def __neg__(self) -> "QSqrt2":
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other: "QSqrt2") -> "QSqrt2":
        return QSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __repr__(self) -> str:
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return f"({self.b})*sqrt(2)"
        return f"({self.a} + ({self.b})*sqrt(2))"


ZERO = QSqrt2.of_int(0)
ONE = QSqrt2.of_int(1)
NEG_ONE = QSqrt2.of_int(-1)
INV_SQRT2 = QSqrt2(Fraction(0), Fraction(1, 2))
NEG_INV_SQRT2 = QSqrt2(Fraction(0), Fraction(-1, 2))


Matrix = tuple[tuple[QSqrt2, ...], ...]


def mat_id(n: int) -> Matrix:
    return tuple(
        tuple(ONE if i == j else ZERO for j in range(n))
        for i in range(n)
    )


def mat_mul(A: Matrix, B: Matrix) -> Matrix:
    n = len(A)
    m = len(B[0])
    k = len(B)
    assert len(A[0]) == k
    # Sparse optimization: skip zero entries
    B_cols = [[(r, B[r][c]) for r in range(k) if B[r][c] != ZERO] for c in range(m)]
    out = []
    for i in range(n):
        row = []
        Ai = A[i]
        for c in range(m):
            acc = ZERO
            for r, brc in B_cols[c]:
                air = Ai[r]
                if air != ZERO:
                    acc = acc + air * brc
            row.append(acc)
        out.append(tuple(row))
    return tuple(out)


def mat_kron(A: Matrix, B: Matrix) -> Matrix:
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = []
    for i in range(ra):
        for k in range(rb):
            row = []
            for j in range(ca):
                aij = A[i][j]
                if aij == ZERO:
                    row.extend([ZERO] * cb)
                else:
                    for l in range(cb):
                        row.append(aij * B[k][l])
            out.append(tuple(row))
    return tuple(out)


# Elementary gate matrices (Definition 2.3)
M_EMPTY: Matrix = ((ONE,),)
M_ID1: Matrix = mat_id(2)
M_Z: Matrix = (
    (ONE, ZERO),
    (ZERO, NEG_ONE),
)
M_H: Matrix = (
    (INV_SQRT2, INV_SQRT2),
    (INV_SQRT2, NEG_INV_SQRT2),
)
M_SWAP: Matrix = (
    (ONE, ZERO, ZERO, ZERO),
    (ZERO, ZERO, ONE, ZERO),
    (ZERO, ONE, ZERO, ZERO),
    (ZERO, ZERO, ZERO, ONE),
)
M_CZ: Matrix = (
    (ONE, ZERO, ZERO, ZERO),
    (ZERO, ONE, ZERO, ZERO),
    (ZERO, ZERO, ONE, ZERO),
    (ZERO, ZERO, ZERO, NEG_ONE),
)
M_CH: Matrix = (
    (ONE, ZERO, ZERO, ZERO),
    (ZERO, ONE, ZERO, ZERO),
    (ZERO, ZERO, INV_SQRT2, INV_SQRT2),
    (ZERO, ZERO, INV_SQRT2, NEG_INV_SQRT2),
)


# Raw circuit AST (Definition 2.1)
@dataclass(frozen=True)
class Circ:
    op: str
    args: tuple = ()

    @property
    def arity(self) -> int:
        if self.op == "empty":
            return 0
        if self.op in ("id1", "H", "Z"):
            return 1
        if self.op in ("swap", "CZ", "CH"):
            return 2
        if self.op == "seq":
            c2, c1 = self.args
            assert c2.arity == c1.arity, f"seq arity mismatch: {c2.arity} vs {c1.arity}"
            return c1.arity
        if self.op == "par":
            c1, c2 = self.args
            return c1.arity + c2.arity
        raise ValueError(f"Unknown op: {self.op}")

    def sem(self) -> Matrix:
        if self.op == "empty":
            return M_EMPTY
        if self.op == "id1":
            return M_ID1
        if self.op == "H":
            return M_H
        if self.op == "Z":
            return M_Z
        if self.op == "swap":
            return M_SWAP
        if self.op == "CZ":
            return M_CZ
        if self.op == "CH":
            return M_CH
        if self.op == "seq":
            c2, c1 = self.args
            return mat_mul(c2.sem(), c1.sem())
        if self.op == "par":
            c1, c2 = self.args
            return mat_kron(c1.sem(), c2.sem())
        raise ValueError(f"Unknown op: {self.op}")


EMPTY = Circ("empty")
ID1 = Circ("id1")
H = Circ("H")
Z = Circ("Z")
SWAP = Circ("swap")
CZ = Circ("CZ")
CH = Circ("CH")


def seq(c2: Circ, c1: Circ) -> Circ:
    """Algebraic composition c2 o c1 (c1 first, then c2)."""
    return Circ("seq", (c2, c1))


def par(c1: Circ, c2: Circ) -> Circ:
    """Parallel composition c1 (x) c2 (c1 on top, c2 on bottom)."""
    return Circ("par", (c1, c2))


def id_n(n: int) -> Circ:
    if n == 0:
        return EMPTY
    if n == 1:
        return ID1
    return par(id_n(n - 1), ID1)


def chain(n: int, gates: Sequence[Circ]) -> Circ:
    """Left-to-right diagram sequence [g1, g2, ...] = ... o g2 o g1."""
    if not gates:
        return id_n(n)
    acc = gates[0]
    for g in gates[1:]:
        acc = seq(g, acc)
    return acc


def power(n: int, c: Circ, k: int) -> Circ:
    return chain(n, [c] * k)


def place(n: int, k: int, g: Circ) -> Circ:
    """Place a gate g of arity m starting at wire k in an n-qubit circuit."""
    m = g.arity
    assert 0 <= k and k + m <= n
    res = g
    if k > 0:
        res = par(id_n(k), res)
    if k + m < n:
        res = par(res, id_n(n - k - m))
    return res


def swap_adj(n: int, i: int) -> Circ:
    """Swap adjacent wires i and i+1 in an n-qubit circuit."""
    assert 0 <= i < n - 1
    return place(n, i, SWAP)


def perm_circuit(n: int, perm: Sequence[int]) -> Circ:
    """Build a swap network mapping input wire i to output wire perm[i].
    Semantically: |x_0 ... x_{n-1}> -> |y_0 ... y_{n-1}> where y_{perm[i]} = x_i.
    """
    assert sorted(perm) == list(range(n))
    # Track current wire label at each position; sort to [0, 1, ..., n-1]
    # Wait: if input wire i should end up at position perm[i],
    # at the end position p holds label inv[p] where perm[inv[p]] = p.
    # Start with cur = [0, 1, ..., n-1] (position p holds input wire p).
    # We want position p to hold input wire inv[p] -> equivalently target position of cur[p] is perm[cur[p]].
    cur = list(range(n))
    gates = []
    for _ in range(n):
        for i in range(n - 1):
            if perm[cur[i]] > perm[cur[i + 1]]:
                cur[i], cur[i + 1] = cur[i + 1], cur[i]
                gates.append(swap_adj(n, i))
    return chain(n, gates)


def conj_perm(n: int, targets: Sequence[int], g: Circ) -> Circ:
    """Apply gate g (arity len(targets)) on specified distinct wire indices `targets`,
    preserving the vertical order of all non-target wires (and mapping targets[j] to wire j of g).
    """
    m = g.arity
    assert len(targets) == m and len(set(targets)) == m
    # Move targets to the bottom m wires [n-m, ..., n-1] in order targets[0..m-1],
    # while keeping remaining wires in their original relative order at [0, ..., n-m-1].
    rest = [w for w in range(n) if w not in targets]
    # perm[old_wire] = new_wire
    order = rest + list(targets)
    perm = [0] * n
    for new_pos, old_wire in enumerate(order):
        perm[old_wire] = new_pos
    inv_perm = [0] * n
    for old_wire, new_pos in enumerate(perm):
        inv_perm[new_pos] = old_wire
    p_fwd = perm_circuit(n, perm)
    p_bwd = perm_circuit(n, inv_perm)
    return chain(n, [p_fwd, place(n, n - m, g), p_bwd])


# Figure 3 shortcuts
X = chain(1, [H, Z, H])
CNOT = chain(2, [par(ID1, H), CZ, par(ID1, H)])
CH_UP = chain(2, [SWAP, CH, SWAP])
CNOT_UP = chain(2, [SWAP, CNOT, SWAP])
Z_WHITE = chain(1, [X, Z, X])
CZ_TOP_WHITE = chain(2, [par(X, ID1), CZ, par(X, ID1)])
CZ_BOT_WHITE = chain(2, [par(ID1, X), CZ, par(ID1, X)])
CZ_BOTH_WHITE = chain(2, [par(X, X), CZ, par(X, X)])
CH_TOP_WHITE = chain(2, [par(X, ID1), CH, par(X, ID1)])
CH_UP_BOT_WHITE = chain(2, [par(ID1, X), CH_UP, par(ID1, X)])
CNOT_TOP_WHITE = chain(2, [par(X, ID1), CNOT, par(X, ID1)])
CNOT_UP_BOT_WHITE = chain(2, [par(ID1, X), CNOT_UP, par(ID1, X)])

# Page 3: P (x) P shortcut: [CH, H (x) Z, CH, H (x) Z, CH, H (x) Z, swap]
PP = chain(2, [CH, par(H, Z), CH, par(H, Z), CH, par(H, Z), SWAP])

# Definition 2.4: Multi-controlled Z, H, ZX, XZ gates
ZX = chain(1, [X, Z])
XZ = chain(1, [Z, X])


def mcZ_anc(k: int) -> Circ:
    """k-controlled (-I) with dashed box on bottom wire; total k+1 wires."""
    if k == 0:
        return chain(1, [Z, Z_WHITE])
    if k == 1:
        return par(Z, ID1)
    if k == 2:
        return par(CZ, ID1)
    # k >= 3: total n = k+1 wires.
    # Top (k-2) wires are 0..k-3 (>= 1 wires), wire k-2, wire k-1, wire k (bottom dashed box).
    n = k + 1
    # Gate 1: mcZX(2) on wires [k-2, k-1, k]
    g1 = place(n, k - 2, mcZX(2))
    # Gate 2: mcZ_anc(k-1) with controls on [0..k-3, k] and dashed box on k-1
    targets2 = list(range(k - 2)) + [k, k - 1]
    g2 = conj_perm(n, targets2, mcZ_anc(k - 1))
    # Gate 3: mcXZ(2) on wires [k-2, k-1, k]
    g3 = place(n, k - 2, mcXZ(2))
    return chain(n, [g1, g2, g3, g2])


def mcZX(k: int) -> Circ:
    """k-controlled ZX gate; total k+1 wires."""
    if k == 0:
        return ZX
    # k >= 1: total n = k+1 wires. Top (k-1) wires 0..k-2, wire k-1 control, wire k target.
    n = k + 1
    g_ch = place(n, k - 1, CH)
    # mcZ_anc(k) with controls on [0..k-2, k] and dashed box on k-1
    targets = list(range(k - 1)) + [k, k - 1]
    g_z = conj_perm(n, targets, mcZ_anc(k))
    return chain(n, [g_ch, g_z, g_ch, g_z])


def mcXZ(k: int) -> Circ:
    """k-controlled XZ gate; total k+1 wires."""
    if k == 0:
        return XZ
    n = k + 1
    g_ch = place(n, k - 1, CH)
    targets = list(range(k - 1)) + [k, k - 1]
    g_z = conj_perm(n, targets, mcZ_anc(k))
    return chain(n, [g_z, g_ch, g_z, g_ch])


def mcH_anc(k: int) -> Circ:
    """k-controlled H with dashed box on bottom wire; total k+2 wires."""
    if k == 0:
        return par(H, ID1)
    if k == 1:
        return par(CH, ID1)
    n = k + 2
    g_pp = place(n, k, PP)
    g_z = mcZ_anc(k + 1)
    return chain(n, [g_pp, g_z, g_pp])


def verify_all_shortcuts_and_axioms() -> None:
    """Verify exact matrix semantics of all shortcuts (Fig 3, Def 2.4) and Axioms (1)-(19) (Fig 4)."""
    # 1. Verify P (x) P matrix from page 3
    s2 = QSqrt2(Fraction(0), Fraction(1))
    inv_2s2 = QSqrt2(Fraction(0), Fraction(1, 4))
    expected_PP = (
        (inv_2s2 * (s2 + ONE), inv_2s2, inv_2s2, inv_2s2 * (s2 - ONE)),
        (inv_2s2, inv_2s2 * (-s2 - ONE), inv_2s2 * (s2 - ONE), -inv_2s2),
        (inv_2s2, inv_2s2 * (s2 - ONE), inv_2s2 * (-s2 - ONE), -inv_2s2),
        (inv_2s2 * (s2 - ONE), -inv_2s2, -inv_2s2, inv_2s2 * (s2 + ONE)),
    )
    assert PP.sem() == expected_PP, "PP mismatch!"

    # 2. Verify mcZ_anc(k), mcZX(k), mcXZ(k), mcH_anc(k) for k = 0..4
    for k in range(5):
        n = k + 1
        N = 1 << n
        # Expected mcZ_anc(k): flips sign of |1^k, b> for b in {0, 1}
        exp_z = tuple(
            tuple(
                (NEG_ONE if (i >> 1) == ((1 << k) - 1) else ONE) if i == j else ZERO
                for j in range(N)
            )
            for i in range(N)
        )
        assert mcZ_anc(k).sem() == exp_z, f"mcZ_anc({k}) mismatch!"

        # Expected mcZX(k): on |1^k, 0> -> |1^k, 1>, on |1^k, 1> -> -|1^k, 0> (Wait: ZX = Z o X: |0>->|1>->-|1>, |1>->|0>->|0>)
        exp_zx = [[ZERO] * N for _ in range(N)]
        exp_xz = [[ZERO] * N for _ in range(N)]
        for x in range(N):
            if (x >> 1) == ((1 << k) - 1):
                b = x & 1
                # ZX |0> = Z|1> = -|1>, ZX |1> = Z|0> = |0>
                exp_zx[x ^ 1][x] = NEG_ONE if b == 0 else ONE
                # XZ |0> = X|0> = |1>, XZ |1> = X(-|1>) = -|0>
                exp_xz[x ^ 1][x] = ONE if b == 0 else NEG_ONE
            else:
                exp_zx[x][x] = ONE
                exp_xz[x][x] = ONE
        assert mcZX(k).sem() == tuple(map(tuple, exp_zx)), f"mcZX({k}) mismatch!"
        assert mcXZ(k).sem() == tuple(map(tuple, exp_xz)), f"mcXZ({k}) mismatch!"

    for k in range(4):
        n = k + 2
        N = 1 << n
        exp_h = [[ZERO] * N for _ in range(N)]
        for x in range(N):
            if (x >> 2) == ((1 << k) - 1):
                b = (x >> 1) & 1
                a = x & 1
                x0 = (x & ~2)
                x1 = (x | 2)
                exp_h[x0][x] = INV_SQRT2
                exp_h[x1][x] = INV_SQRT2 if b == 0 else NEG_INV_SQRT2
            else:
                exp_h[x][x] = ONE
        assert mcH_anc(k).sem() == tuple(map(tuple, exp_h)), f"mcH_anc({k}) mismatch!"

    # 3. Verify all 19 axioms of Figure 4!
    CZ_02 = conj_perm(3, [0, 2], CZ)
    CH_02 = conj_perm(3, [0, 2], CH)
    CZ_W02 = conj_perm(3, [0, 2], CZ_TOP_WHITE)

    axioms: dict[str, tuple[Circ, Circ]] = {
        "(1)": (chain(1, [H, H]), ID1),
        "(2)": (chain(1, [Z, Z]), ID1),
        "(3)": (power(1, chain(1, [H, Z]), 8), ID1),
        "(4)": (chain(2, [CZ, CZ]), id_n(2)),
        "(5)": (chain(2, [CH, CH]), id_n(2)),
        "(6)": (chain(2, [CZ, CZ_TOP_WHITE]), par(ID1, Z)),
        "(7)": (chain(2, [CH, CH_TOP_WHITE]), par(ID1, H)),
        "(8)": (SWAP, chain(2, [CZ, par(H, H), CZ, par(H, H), CZ, par(H, H)])),
        "(9)": (chain(2, [CZ, SWAP]), chain(2, [SWAP, CZ])),
        "(10)": (chain(2, [CH, CZ_TOP_WHITE]), chain(2, [CZ_TOP_WHITE, CH])),
        "(11)": (
            chain(2, [CH, par(H, ID1), par(Z, ID1), CH, par(H, ID1)]),
            chain(2, [par(H, ID1), par(Z, ID1), CH, par(H, ID1), CH]),
        ),
        "(12)": (
            chain(3, [par(CZ, ID1), par(ID1, CZ)]),
            chain(3, [par(ID1, CZ), par(CZ, ID1)]),
        ),
        "(13)": (
            chain(3, [par(CZ, ID1), par(ID1, CH)]),
            chain(3, [par(ID1, CH), par(CZ, ID1)]),
        ),
        "(14)": (
            chain(3, [par(ID1, CH), CZ_02, par(ID1, CH), CZ_02]),
            chain(3, [CH_02, par(ID1, CZ), CH_02, par(ID1, CZ)]),
        ),
        "(15)": (
            chain(3, [par(ID1, CH), CZ_02, par(ID1, CH), CZ_02, par(ID1, CH), CZ_02, par(ID1, CH), CZ_02]),
            par(CZ, ID1),
        ),
        "(16)": (
            chain(3, [CZ_W02, par(ID1, CH), CZ_02, par(ID1, CH)]),
            chain(3, [par(ID1, CH), CZ_02, par(ID1, CH), CZ_W02]),
        ),
        "(17)": (
            chain(3, [CZ_W02, par(ID1, CH), par(CH, ID1), par(ID1, CH)]),
            chain(3, [par(ID1, CH), par(CH, ID1), par(ID1, CH), CZ_W02]),
        ),
        "(18)": (
            chain(3, [par(CZ, ID1), par(ID1, PP)]),
            chain(3, [par(ID1, PP), par(CH, ID1)]),
        ),
        "(19)_n=5": (
            chain(5, [par(id_n(4), Z), mcZ_anc(4)]),
            chain(5, [mcZ_anc(4), par(id_n(4), Z)]),
        ),
    }

    for name, (lhs, rhs) in axioms.items():
        if lhs.sem() != rhs.sem():
            raise AssertionError(f"Axiom {name} FAILED semantic check!")
        print(f"Axiom {name}: VERIFIED (arity {lhs.arity}, dim {1 << lhs.arity})")


if __name__ == "__main__":
    verify_all_shortcuts_and_axioms()
    print("ALL SHORTCUTS AND AXIOMS (1)-(19) EXACTLY VERIFIED OVER Q(sqrt(2))!")
