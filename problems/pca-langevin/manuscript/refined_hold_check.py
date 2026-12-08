#!/usr/bin/env python3
"""refined_hold_check.py -- computer-assisted steps for the refined hold (manuscript: tq:sec:refined-hold to tq:sec:refined-limits).

A  the half-hexagons and the contagion rule (exact, finite windows; consistency checks of tq:lem:half-hexagons,
   tq:lem:eroder(i), tq:lem:five-of-six, tq:lem:static-closure, whose proofs are in the text)
B  validated integration: one held input per reader is not enough at kappa = 1/4 (tq:thm:one-held)

Run from this folder:  python3 -I -B refined_hold_check.py   (Python 3.10+, standard library only).  Names tq:... are
LaTeX labels of the manuscript.  The script imports target_hold_check.py (which imports readers_check.py and check_sharp.py).
Before importing, it asserts the full SHA-256 of all three files, computed from their bytes on disk.
"""
import atexit
import hashlib
import os
import shutil
import sys
import tempfile
from fractions import Fraction as Fr

if sys.flags.optimize:
    raise SystemExit("refined_hold_check.py: the checks are asserts; do not run under -O")
_PYC = tempfile.mkdtemp()
atexit.register(shutil.rmtree, _PYC, True)
sys.pycache_prefix = _PYC
here = os.path.dirname(os.path.abspath(__file__))
IMPORTED = {  # full SHA-256 of the imported files
    "target_hold_check.py": "dc63822108ff7a27d118e47400366f246abfbe824bec0259c76c16dfaadc4138",
    "readers_check.py": "cbe24cb200874098f3fbc29b99b2d9e86ec00010035ae094ccb9b01d3be67073",
    "check_sharp.py": "0f52d5b1c005dfa41c4321a246757bf37d5d0d53e6ccc419c4a7a4a443c65bc1",
}
for _name, _sha in IMPORTED.items():            # hashed from their bytes BEFORE anything is imported
    with open(os.path.join(here, _name), "rb") as _fh:
        assert hashlib.sha256(_fh.read()).hexdigest() == _sha, "%s does not have the recorded SHA-256" % _name
with open(os.path.abspath(__file__), "rb") as _fh:
    OWN = hashlib.sha256(_fh.read()).hexdigest()
sys.path.insert(0, here)
import target_hold_check as TH                  # noqa: E402
assert os.path.dirname(os.path.abspath(TH.__file__)) == here
RC = TH.RC
XS = TH.XS

# ---------------------------------------------------------------- A: half-hexagons and the contagion rule
S1 = ((0, 0), (1, 0), (0, 1))                  # N(x) = x + S1


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


SIX = frozenset(sub(m, n) for m in S1 for n in S1) - {(0, 0)}       # Delta_0 \ {0}
READERS = {n: [sub(m, n) for m in S1 if m != n] for n in S1}        # other inputs (relative to y) of the reader y - n
HA = frozenset(z for z in SIX if z[1] <= 0)
HB = frozenset(z for z in SIX if z[0] <= 0)
HC = frozenset(z for z in SIX if z[0] + z[1] >= 0)
HALF = (HA, HB, HC)


def hexnorm(z):
    return max(abs(z[0]), abs(z[1]), abs(z[0] + z[1]))


def window(K):
    return [(i, j) for i in range(-K, K + 1) for j in range(-K, K + 1)]


def bootstrap(Bset, r, K, rule):
    """F_r(B) on the sites where it is determined by B on [-K, K]^2 (shrinking windows); rule(y, F) -> bool"""
    dom = set(window(K))
    F = {y for y in dom if y in Bset}
    for _ in range(r):
        dom2 = {y for y in dom if all(add(y, z) in dom for z in SIX)}
        F = {y for y in dom2 if y in F or rule(y, F)}
        dom = dom2
    return F, dom


def rule_half(y, F):                            # y is lost iff each half-hexagon of y meets F
    return all(any(add(y, z) in F for z in H) for H in HALF)


def rule_two(y, F):                             # the five-of-six hold: y is lost iff two of its six neighbours are in F
    return sum(add(y, z) in F for z in SIX) >= 2


def nec(F, x):
    return sum(add(x, n) in F for n in S1) >= 2


def secA():
    print("A (half-hexagons and the contagion rule; exact consistency checks, proofs in the text)")
    # tq:lem:half-hexagons: geometry
    assert SIX == frozenset({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)})
    assert set().union(*[set(v) for v in READERS.values()]) == SIX and all(len(v) == 2 for v in READERS.values())
    for H in HALF:
        assert len(H) == 4 and sorted(sum(z in H for z in READERS[n]) for n in S1) == [1, 1, 2]
    comps = [SIX - H for H in HALF]
    assert all(len(c) == 2 for c in comps) and frozenset().union(*comps) == SIX
    assert all(not (comps[i] & comps[j]) for i in range(3) for j in range(i))
    for z in SIX:                                # every single neighbour is avoided by a half-hexagon
        assert any(z not in H for H in HALF)
    print("  the six other inputs of the readers of y are y + Delta_0 \\ {0}; each half-hexagon H_a, H_b, H_c gives the"
          " pattern (2,1,1); their complements are the pairs %s, %s, %s"
          % tuple(sorted(c) for c in comps))
    # tq:lem:eroder(i): closure of the three half-planes, r = 1..4
    planes = (lambda z: z[1] >= 1, lambda z: z[0] >= 1, lambda z: z[0] + z[1] <= 0)
    for r in range(1, 5):
        K = r + 4
        for P in planes:
            Bset = {y for y in window(K) if P(y)}
            F, dom = bootstrap(Bset, r, K, rule_half)
            assert all((y in F) == P(y) for y in dom)                     # F_r(H) = H where determined
            assert all(add((0, 0), n) in dom for n in S1) and not nec(F, (0, 0))
    print("  F_r(H) = H and NEC(F_r(H))(0) = 0 for H = {z2 >= 1}, {z1 >= 1}, {z1 + z2 <= 0}, r = 1..4")
    # tq:lem:five-of-six: the five-of-six rule is not an eroder: B_R inside Psi_r(B_R)
    for r in range(1, 5):
        for R in range(1, 4):
            K = R + r + 4
            BR = {y for y in window(K) if hexnorm(y) <= R}
            F, dom = bootstrap(BR, r, K, rule_two)
            img = {x for x in dom if all(add(x, n) in dom for n in S1) and nec(F, x)}
            assert BR <= img
    print("  five-of-six rule: B_R is contained in NEC(F_r(B_R)) for R = 1..3, r = 1..4 (B_R = hexagon of radius R)")
    # tq:lem:static-closure: the static closure has unbounded range
    for k in range(1, 8):
        seg = {(j, 0) for j in range(k + 1)}
        K = k + 3

        def closure(Bset):
            F = set(Bset)
            dom = window(K)
            while True:
                new = {y for y in dom if y not in F and rule_half(y, F)}
                if not new:
                    return F
                F |= new
        assert (0, k) in closure(seg) and (0, k) not in closure(seg - {(k, 0)})
        assert hexnorm(sub((0, k), (k, 0))) == k
    print("  static closure: (0, k) is in F_inf({0, e1, ..., k e1}) but not in F_inf({0, e1, ..., (k-1) e1}), k = 1..7")


# ---------------------------------------------------------------- B: one held input per reader (validated)
def integrate_const(kappa, gamma, b, c, tend, z0, p=24, h0=Fr(1, 64), hmin=Fr(1, 1 << 26)):
    """target_hold_check.integrate with the constant control (b, c) on [0, tend] for all three readers"""
    S = TH.System(kappa, gamma)
    d, s = S.control(b, c)
    Y = [TH.D.of(x) for x in z0]
    t, h = Fr(0), h0
    best, qhull = None, None
    n, n0 = 0, 0
    while t < tend:
        h = min(h, tend - t)
        r = TH.step(S, Y, d, s, h, p)
        if r is None or (r[2] == 0 and h > hmin):
            h = h / 2
            assert h >= hmin / 2, "step size underflow at t = %s" % t
            continue
        Y, B, piece = r
        t += h
        n += 1
        n0 += piece == 0
        qhull = B[0] if qhull is None else qhull.hull(B[0])
        if best is None or Y[0].hi < best[1].hi:
            best = (t, Y[0], [y.width() for y in Y])
        h = min(2 * h, h0)
    return best, qhull, n, n0


CASES = [  # (b, c), bound asserted, label of the bound, stated (q(t*) upper, t*, q-range lo, hi, steps, order-0, width)
    ((XS, -XS), Fr(5239, 10000), "0.5239 (every N_0, gbar)",
     (Fr(405856, 10 ** 6), Fr(123731967, 1 << 26), Fr(4057, 10 ** 4), Fr(10001, 10 ** 4), 340, 1, Fr(1, 10 ** 11))),
    ((XS, Fr(-1)), Fr(5239, 10000), "0.5239 (every N_0, gbar)",
     (Fr(470483, 10 ** 6), Fr(112197631, 1 << 26), Fr(4703, 10 ** 4), Fr(10001, 10 ** 4), 340, 1, Fr(1, 10 ** 11))),
    ((Fr(1), -XS), Fr(5404, 10000), "0.5404 (published N_0, gbar)",
     (Fr(528386, 10 ** 6), Fr(101711871, 1 << 26), Fr(5282, 10 ** 4), Fr(10001, 10 ** 4), 340, 1, Fr(1, 10 ** 11))),
]


def secB(record):
    print("B (one held input per reader, tq:thm:one-held; validated integration)")
    AQ = Fr(201, 200)                            # a_q >= 201/200 for all N_0, gbar >= 0 (gamma_3 = 4 sqrt 2)
    PFL = RC.C0 / (4 * RC.SQ2) + Fr(1, 200)      # P_flat <= P_S' for all N_0, gbar >= 0 (tq:prop:target-obstruction)
    assert PFL.lo >= Fr(27716, 10 ** 5)
    kappa, gamma, tend = Fr(1, 4), Fr(1), Fr(5)
    z0 = (Fr(1), Fr(-27, 100), Fr(-1), Fr(-27, 100))
    assert z0[0] == 1 and z0[0] <= AQ and -z0[1] <= PFL.lo and -z0[2] <= AQ and -z0[3] <= PFL.lo
    for (b, c), bound, label, stated in CASES:
        assert -XS <= c <= XS and Fr(1) <= b <= XS                        # b held for every beta' <= 1
        best, qh, n, n0 = integrate_const(kappa, gamma, b, c, tend, z0)
        tb, qb, widths = best
        assert qb.hi_fr() < bound and tb < 15
        assert 0 <= qh.lo and qh.hi <= TH.QMAX
        q_st, t_st, hlo, hhi, n_st, n0_st, w_st = stated
        if not record:
            assert qb.hi_fr() <= q_st and tb == t_st and qh.lo_fr() >= hlo and qh.hi_fr() <= hhi
            assert n == n_st and n0 == n0_st and max(widths) <= w_st
        print("  kappa = 1/4, (b, c) = (%s, %s) for all three readers on [0, 5]: q(t*) <= %s < %s at t* = %s = %s...;"
              " %s <= q <= %s on [0, 5]; %d steps (%d of order 0), widths at t* <= %s"
              % (b, c, RC.hi_s(qb.hi_fr(), 6), label, tb, RC.lo_s(tb, 5), RC.lo_s(qh.lo_fr(), 4),
                 RC.hi_s(qh.hi_fr(), 4), n, n0, TH.sci_up(max(widths))))
        if record:
            print("    record:", tb.numerator, tb.denominator, n, n0)
    print("    initial data (1, -27/100, -1, -27/100) in G_0 x P_0 for every g_1 <= 1 and all N_0 > 0, gbar >= 0"
          " (as in tq:prop:target-obstruction; P_flat >= %s); t* < 5 < 15 < tau_M (tq:cor:target-route(b))"
          % RC.lo_s(PFL.lo, 5))


def main():
    print("refined_hold_check.py, Python %s, sha256 %s" % (sys.version.split()[0], OWN))
    for _name, _sha in IMPORTED.items():
        print("  imported %s, sha256 %s (as recorded)" % (_name, _sha))
    secA()
    secB(record="--record" in sys.argv)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
