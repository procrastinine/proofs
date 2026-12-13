#!/usr/bin/env python3
"""Exact computations for the flows H, E and F_4 of the permutation chain.

This script supports Lemma "Overlap matrix of three flows" (lem:flow-overlap-matrix)
of su3-kpz.tex. It uses only the Python standard library and exact integer
arithmetic: coefficients are Gaussian integers a + b i, stored as pairs (a, b) of
Python integers, and traces are Laurent polynomials in d with Gaussian-integer
coefficients. A result therefore holds for every local dimension d >= 2 at once.

Operators are linear combinations of monomials q_{z_1} ... q_{z_k} P_pi, where pi
is a permutation of finitely many sites of Z, P_pi permutes the tensor factors
(P_pi q_z P_pi^{-1} = q_{pi(z)}, P_pi P_rho = P_{pi o rho}), and q_z is a traceless
Hermitian one-site operator q at site z. For one or two insertions of q,

    tau(P_pi)           = d^{-r(pi)},
    tau(q_a q_b P_pi)   = chi d^{-r(pi)}  if a and b lie in the same cycle of pi
                                         (a fixed point is a cycle of length one),
                        = 0               otherwise,

where tau is the normalized trace, chi = tau(q^2) and r(pi) = sum over the cycles
of pi of (length - 1). This is the cycle formula Tr(A_1 x ... x A_n P_pi) =
prod over cycles of Tr(product of the A's along the cycle), with Tr(q) = 0.

The script checks, and stops with an error if a check fails:
  1. the densities: h_4 = -4 P01 + 2 P02 + 2 [P23, [P01, P12]] and
     E_0 = i [P01, P12] (lem:F4 and def:flow);
  2. the continuity equation sum_y i[S^y n, q_0] = J_{-1} - J_0 for the current
     J_0 = sum_{y=2-l}^{0} i [S^y n, q_1 + ... + q_{y+l-1}] of each density n
     of range l (lem:flow-ring);
  3. the class sums of lem:ring-commute for the pairs (P01, E_0), (P01, h_4) and
     (E_0, h_4): every translation class of permutations in
     c = sum_y [a, S^y b] has total coefficient zero;
  4. the overlap matrix B_{MN} = tau(Q M J^N) per site in units of chi/d, for
     M, N in {H, E, F_4}, computed on the window given by lem:flow-overlap-matrix
     and again on a larger window, with the expected values
         B = [[0, -4, 0], [4, 0, -48], [0, 48, 0]].

Run with:  python3 flow_overlaps.py
"""

from collections import defaultdict
from itertools import product

# ---------------------------------------------------------------- Gaussian integers

ZERO = (0, 0)
ONE = (1, 0)
I = (0, 1)


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gint(n):
    return (n, 0)


# ---------------------------------------------------------------- permutations
# A permutation is a tuple of pairs (x, pi(x)) over its moved sites, sorted by x.

IDENTITY = ()


def perm_from_dict(m):
    return tuple(sorted((x, y) for x, y in m.items() if x != y))


def perm_apply(p, x):
    for a, b in p:
        if a == x:
            return b
    return x


def perm_compose(p, r):
    """Return p o r (first r, then p)."""
    sites = {a for a, _ in p} | {a for a, _ in r}
    return perm_from_dict({x: perm_apply(p, perm_apply(r, x)) for x in sites})


def transposition(a, b):
    return perm_from_dict({a: b, b: a})


def perm_shift(p, t):
    return tuple((a + t, b + t) for a, b in p)


def perm_cycles(p):
    seen, cycles = set(), []
    for a, _ in p:
        if a in seen:
            continue
        cyc, x = [], a
        while x not in seen:
            seen.add(x)
            cyc.append(x)
            x = perm_apply(p, x)
        cycles.append(cyc)
    return cycles


def perm_r(p):
    return sum(len(c) - 1 for c in perm_cycles(p))


def same_cycle(p, a, b):
    if a == b:
        return True
    for c in perm_cycles(p):
        if a in c:
            return b in c
    return False


# ---------------------------------------------------------------- operators
# An operator is a dict mapping (qs, perm) to a Gaussian integer, where qs is the
# sorted tuple of sites carrying an insertion of q (with repetition).


def op_add(*ops):
    out = defaultdict(lambda: ZERO)
    for op in ops:
        for k, v in op.items():
            out[k] = gadd(out[k], v)
    return {k: v for k, v in out.items() if v != ZERO}


def op_scale(c, op):
    return {k: gmul(c, v) for k, v in op.items() if gmul(c, v) != ZERO}


def op_mul(x, y):
    out = defaultdict(lambda: ZERO)
    for (qs1, p1), c1 in x.items():
        for (qs2, p2), c2 in y.items():
            qs = tuple(sorted(qs1 + tuple(perm_apply(p1, z) for z in qs2)))
            out[(qs, perm_compose(p1, p2))] = gadd(out[(qs, perm_compose(p1, p2))], gmul(c1, c2))
    return {k: v for k, v in out.items() if v != ZERO}


def op_comm(x, y):
    return op_add(op_mul(x, y), op_scale(gint(-1), op_mul(y, x)))


def op_shift(x, t):
    return {(tuple(z + t for z in qs), perm_shift(p, t)): c for (qs, p), c in x.items()}


def P(*cycle_pairs):
    """Operator of one permutation given as a product of transpositions (left to right)."""
    p = IDENTITY
    for a, b in cycle_pairs:
        p = perm_compose(p, transposition(a, b))
    return {((), p): ONE}


def q(z):
    return {((z,), IDENTITY): ONE}


def op_sites(x):
    s = set()
    for (qs, p), _ in x.items():
        s |= set(qs) | {a for a, _ in p}
    return s


def tau(x):
    """Normalized trace of an operator with at most two q insertions per monomial.

    Returns a dict (number of q's, exponent e) -> Gaussian integer, meaning
    sum of coefficient * chi^{[number of q's = 2]} * d^e.
    """
    out = defaultdict(lambda: ZERO)
    for (qs, p), c in x.items():
        if len(qs) == 0:
            out[(0, -perm_r(p))] = gadd(out[(0, -perm_r(p))], c)
        elif len(qs) == 1:
            continue  # tau(q) = 0 splits off
        elif len(qs) == 2:
            if same_cycle(p, qs[0], qs[1]):
                out[(2, -perm_r(p))] = gadd(out[(2, -perm_r(p))], c)
        else:
            raise ValueError("more than two insertions of q")
    return {k: v for k, v in out.items() if v != ZERO}


# ---------------------------------------------------------------- densities

def density_H():
    return P((0, 1))


def density_E():
    # E_0 = i [P01, P12]
    return op_scale(I, op_comm(P((0, 1)), P((1, 2))))


def density_F4():
    # h_4 = -4 P01 + 2 P02 + 2 [P23, [P01, P12]]
    X = op_comm(P((2, 3)), op_comm(P((0, 1)), P((1, 2))))
    return op_add(op_scale(gint(-4), P((0, 1))), op_scale(gint(2), P((0, 2))), op_scale(gint(2), X))


DENSITIES = {"H": (density_H(), 2), "E": (density_E(), 3), "F4": (density_F4(), 4)}


def current(n, l):
    """J_0 = sum_{y=2-l}^{0} i [S^y n, q_1 + ... + q_{y+l-1}]."""
    terms = []
    for y in range(2 - l, 1):
        qsum = op_add(*[q(z) for z in range(1, y + l)])
        terms.append(op_scale(I, op_comm(op_shift(n, y), qsum)))
    return op_add(*terms)


# ---------------------------------------------------------------- checks

def check_densities():
    # The four products s2 s0 s1, s2 s1 s0, s0 s1 s2, s1 s0 s2 (s_i = P_{i,i+1})
    # with signs +, -, -, + form [s2, [s0, s1]] (proof of lem:F4).
    s = [P((i, i + 1)) for i in range(3)]
    X = op_add(op_mul(op_mul(s[2], s[0]), s[1]), op_scale(gint(-1), op_mul(op_mul(s[2], s[1]), s[0])),
               op_scale(gint(-1), op_mul(op_mul(s[0], s[1]), s[2])), op_mul(op_mul(s[1], s[0]), s[2]))
    X2 = op_comm(P((2, 3)), op_comm(P((0, 1)), P((1, 2))))
    assert op_add(X, op_scale(gint(-1), X2)) == {}, "X is not the stated combination of 4-cycles"
    assert len(X) == 4, "X should be a combination of four permutations"
    # [s0, [s2, s1]] = [s2, [s0, s1]] (Jacobi identity with [s0, s2] = 0): used for reflection parity.
    Y = op_comm(s[0], op_comm(s[2], s[1]))
    assert op_add(Y, op_scale(gint(-1), X2)) == {}
    # tau(h_4) = -2/d, tau(E_0) = 0, tau(P01) = 1/d.
    assert tau(DENSITIES["F4"][0]) == {(0, -1): gint(-2)}
    assert tau(DENSITIES["E"][0]) == {}
    assert tau(DENSITIES["H"][0]) == {(0, -1): ONE}
    print("densities: ok")


def check_continuity():
    for name, (n, l) in DENSITIES.items():
        J0 = current(n, l)
        Jm1 = op_shift(J0, -1)
        lhs = op_add(*[op_scale(I, op_comm(op_shift(n, y), q(0))) for y in range(1 - l, 1)])
        rhs = op_add(Jm1, op_scale(gint(-1), J0))
        assert op_add(lhs, op_scale(gint(-1), rhs)) == {}, f"continuity fails for {name}"
        assert tau(J0) == {}, f"tau(J_0) != 0 for {name}"
        lo, hi = min(op_sites(J0)), max(op_sites(J0))
        print(f"continuity for {name}: ok (J_0 acts on sites {lo}..{hi}, {len(J0)} monomials)")


def class_key(p):
    """Representative of the translation class of a permutation: shift so that min moved site = 0."""
    if not p:
        return p
    m = min(a for a, _ in p)
    return perm_shift(p, -m)


def check_class_sums(name_a, name_b):
    a, la = DENSITIES[name_a]
    b, lb = DENSITIES[name_b]
    c = op_add(*[op_comm(a, op_shift(b, y)) for y in range(-lb + 1, la)])
    sums = defaultdict(lambda: ZERO)
    for (qs, p), coeff in c.items():
        assert qs == ()
        sums[class_key(p)] = gadd(sums[class_key(p)], coeff)
    bad = {k: v for k, v in sums.items() if v != ZERO}
    sites = op_sites(c)
    w = (max(sites) - min(sites) + 1) if sites else 0
    assert not bad, f"class sums do not vanish for ({name_a}, {name_b}): {bad}"
    print(f"class sums for ({name_a}, {name_b}): all {len(sums)} classes vanish "
          f"(window w = {w}, l_a + l_b = {la + lb})")


def overlap(name_m, name_n, extra=0):
    """tau(Q M J^N_0) summed over the window of lem:flow-overlap-matrix, enlarged by `extra` sites."""
    m, lm = DENSITIES[name_m]
    n, ln = DENSITIES[name_n]
    J0 = current(n, ln)
    sJ = op_sites(J0)
    jlo, jhi = min(sJ), max(sJ)
    total = defaultdict(lambda: ZERO)
    # translates S^y m whose interval [y, y + lm - 1] meets [jlo, jhi]
    for y in range(jlo - lm + 1 - extra, jhi + 1 + extra):
        my = op_shift(m, y)
        lo = min(jlo, y) - extra
        hi = max(jhi, y + lm - 1) + extra
        for z in range(lo, hi + 1):
            for k, v in tau(op_mul(op_mul(q(z), my), J0)).items():
                total[k] = gadd(total[k], v)
    return {k: v for k, v in total.items() if v != ZERO}, (jlo - lm + 1, jhi + lm - 1)


def check_overlaps():
    names = ["H", "E", "F4"]
    expected = {("H", "H"): 0, ("H", "E"): -4, ("H", "F4"): 0,
                ("E", "H"): 4, ("E", "E"): 0, ("E", "F4"): -48,
                ("F4", "H"): 0, ("F4", "E"): 48, ("F4", "F4"): 0}
    print("overlap matrix B (rows M, columns N), in units of chi/d:")
    lo, hi = 0, 0
    for M in names:
        row = []
        for N in names:
            val, window = overlap(M, N)
            lo, hi = min(lo, window[0]), max(hi, window[1])
            val2, _ = overlap(M, N, extra=2)
            assert val == val2, f"window reduction fails for ({M}, {N})"
            # the result must be (chi/d) times a real integer
            for (nq, e), coeff in val.items():
                assert nq == 2 and e == -1 and coeff[1] == 0, f"unexpected term for ({M}, {N}): {val}"
            b = val.get((2, -1), ZERO)[0]
            assert b == expected[(M, N)], f"B[{M},{N}] = {b}, expected {expected[(M, N)]}"
            row.append(b)
        print(f"  {M:>2}: {row}")
    print(f"overlap matrix: ok (all terms of the window reduction act on sites {lo}..{hi})")


if __name__ == "__main__":
    check_densities()
    check_continuity()
    for pair in [("H", "E"), ("H", "F4"), ("E", "F4")]:
        check_class_sums(*pair)
    check_overlaps()
    print("all checks passed")
