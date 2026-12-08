#!/usr/bin/env python3
"""small_friction_feedback_check.py -- the constants (K1)-(K9) of the manuscript's section sl:sec:sf-feedback.

Synchronized mode of the inertial Toom array under the time-independent field
    g(q, p) = c s(q) clip(p, -2, 2),   c = (3/2) gamma,   s = clip(2q, -1, 1) - theta kappa(q):
    Q' = P,   P' = -gamma P - V'(Q) + g(Q, P),
    V(q) = q^4/4 - q^2/2 - Phi(q),  Phi' = chi,  chi(q) = max(-1, min(1, 10 q)).
Along it, dE/dt = (c s(Q) - gamma) P^2 while |P| <= 2, with E = P^2/2 + V(Q).

All checks are exact and independent of gamma in (0, 1/30]; the text reduces every
gamma-dependent step to them.  They are:
  K1  V >= -1387/1000 on [1/10, 3], so |P| < 2 whenever E <= e0 = 1/10;
  K2  the a priori bound 2 gamma A+ < e0  (A+ = int (3/2 sigma - 1)_+ sqrt(2(e0 - V)));
  K3  no return: A+ < B0  (B0 = int_0^{198/100} (1 + 3/2 sigma) sqrt(-2V));
  K4  gain per cycle: G1 = A1 - 2 L > 0;
  K5  V(1/3) - L/30 > -6/5;
  K6  robust passage after a turn near 0: 2 (A2 - L2) > 11/32 + (51/50) R sqrt(2(e0 + 11 R^2/2));
  K7  (11/32 + L2)/30 < 1/40;
  K8  r = sqrt(gamma)/4 <= R = 46/1000 < 1/10, and (3/2)(R/4) <= 1/50;
  K9  V(1) = -6/5, V(13/10) < -6/5, V(159/100) < -6/5, V(198/100) < -1/40, V(2011/1000) > e0.
Here sigma(q) = clip(2q, -1, 1).  The weights W_APLUS, W_B, W_L, W_A2, W_L2 hard-code
the factor 3/2 = c/gamma and the bump allowance 1/50 as literal coefficients; the
constant K = 3/2 enters only the check K8.

Integrals of w(q) sqrt(2(e - V(q))) are bounded by Riemann sums over cells: on each
cell the range of V is enclosed exactly (monotonicity test on the derivative enclosure,
else bisection and the mean-value form), the weight w is affine on the cell, square
roots are enclosed by exact integer square roots at scale 2^-80, and every partial sum
is rounded outward to a multiple of 2^-80.  Upper bounds use max(w) sqrt(2 max(0, e - Vlo));
lower bounds use min(w) sqrt(2 max(0, e - Vhi)) with min(w) >= 0 asserted.
Exact rationals throughout (fractions.Fraction); floats only to print.  Standard
library only; no file is imported; nothing is cached.
"""
from fractions import Fraction as Fr
from math import isqrt
import sys

PREC = 80
SC = 1 << PREC


def dn(x):
    return Fr((x.numerator * SC) // x.denominator, SC)


def up(x):
    return Fr(-((-x.numerator * SC) // x.denominator), SC)


def sqrt_dn(x):
    assert x >= 0
    return Fr(isqrt((x.numerator * SC * SC) // x.denominator), SC)


def sqrt_up(x):
    assert x >= 0
    n = -((-x.numerator * SC * SC) // x.denominator)
    r = isqrt(n)
    if r * r < n:
        r += 1
    return Fr(r, SC)


# ---------------------------------------------------------------- polynomials
def pev(p, x):
    r = Fr(0)
    for a in reversed(p):
        r = r * x + a
    return r


def pder(p):
    return [i * p[i] for i in range(1, len(p))]


def pnaive(p, a, b):
    lo, hi = Fr(0), Fr(0)
    for c in reversed(p):
        cands = (lo * a, lo * b, hi * a, hi * b)
        lo, hi = min(cands) + c, max(cands) + c
    return lo, hi


def prange(p, a, b, depth=0):
    """enclosure (lo, hi) of p on [a, b]"""
    if a == b:
        v = pev(p, a)
        return v, v
    dlo, dhi = pnaive(pder(p), a, b)
    if dlo > 0 or dhi < 0:
        pa, pb = pev(p, a), pev(p, b)
        return min(pa, pb), max(pa, pb)
    if depth < 6:
        m = (a + b) / 2
        l1, h1 = prange(p, a, m, depth + 1)
        l2, h2 = prange(p, m, b, depth + 1)
        return min(l1, l2), max(h1, h2)
    m = (a + b) / 2
    pm = pev(p, m)
    r = (b - a) / 2 * max(abs(dlo), abs(dhi))
    return pm - r, pm + r


def neg_on(p, a, b, depth=0, maxdepth=40):
    lo, hi = prange(p, a, b)
    if hi < 0:
        return True
    if depth >= maxdepth:
        return False
    m = (a + b) / 2
    return neg_on(p, a, m, depth + 1, maxdepth) and neg_on(p, m, b, depth + 1, maxdepth)


def pos_on(p, a, b):
    return neg_on([-c for c in p], a, b)


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


# ---------------------------------------------------------------- the effective potential on q >= 0
CCHI = Fr(1, 10)
QUART = [Fr(0), Fr(0), Fr(-1, 2), Fr(0), Fr(1, 4)]
VE_mid = padd(QUART, [Fr(0), Fr(0), Fr(-5)])            # 0 <= q <= 1/10:  q^4/4 - 11 q^2/2
VE_out = padd(QUART, [Fr(1, 20), Fr(-1)])               # q >= 1/10:       q^4/4 - q^2/2 - q + 1/20


def V(x):
    assert x >= 0
    return pev(VE_mid if x <= CCHI else VE_out, x)


def V_range(a, b):
    assert 0 <= a <= b
    if b <= CCHI:
        return prange(VE_mid, a, b)
    assert a >= CCHI
    return prange(VE_out, a, b)


# ---------------------------------------------------------------- parameters
K = Fr(3, 2)              # c = K gamma
E0 = Fr(1, 10)            # a priori energy bound before the crossing
GMAX = Fr(1, 30)          # largest friction treated
DE = Fr(1, 40)            # energy floor in the robust passage
RBAR = Fr(46, 1000)       # upper bound for r = sqrt(gamma)/4
ZLO = Fr(198, 100)        # V < 0 on (0, ZLO]  (small_friction_check.py, check A)
W0BAR = Fr(2011, 1000)    # beyond the turning point at energy e0
W1LO = Fr(159, 100)       # below the turning point at energy -6/5


def integral(e, wpieces, lo, hi, kind, cells_per_unit=2400):
    """Bound of int_lo^hi w(q) sqrt(2 (e - V(q))) dq, with w affine on each piece
    (a, b, c0, c1): w = c0 + c1 q on [a, b].  kind = 'up' or 'lo'."""
    total = Fr(0)
    for (a, b, c0, c1) in wpieces:
        a, b = max(a, lo), min(b, hi)
        if a >= b:
            continue
        cuts = [a, b] + ([CCHI] if a < CCHI < b else [])
        cuts.sort()
        for s0, s1 in zip(cuts, cuts[1:]):
            n = max(1, int((s1 - s0) * cells_per_unit) + 1)
            h = (s1 - s0) / n
            for i in range(n):
                x0, x1 = s0 + i * h, s0 + (i + 1) * h
                vlo, vhi = V_range(x0, x1)
                w0, w1 = c0 + c1 * x0, c0 + c1 * x1
                wlo, whi = min(w0, w1), max(w0, w1)
                if kind == "up":
                    assert whi >= 0
                    total = up(total + h * whi * sqrt_up(2 * max(Fr(0), e - vlo)))
                else:
                    assert wlo >= 0
                    total = dn(total + h * wlo * sqrt_dn(2 * max(Fr(0), e - vhi)))
    return total


INF = Fr(10)
W_APLUS = [(Fr(1, 3), Fr(1, 2), Fr(-1), Fr(3)), (Fr(1, 2), INF, Fr(1, 2), Fr(0))]   # (3/2 sigma - 1)_+
W_B = [(Fr(0), Fr(1, 2), Fr(1), Fr(3)), (Fr(1, 2), INF, Fr(5, 2), Fr(0))]           # 1 + 3/2 sigma
W_ONE = [(Fr(0), INF, Fr(1), Fr(0))]
W_L = [(Fr(0), Fr(1, 3), Fr(1), Fr(-3))]                                             # 1 - 3/2 sigma
W_A2 = [(Fr(1, 3), Fr(1, 2), Fr(-1), Fr(3)), (Fr(1, 2), INF, Fr(1, 2), Fr(0))]      # 3/2 sigma - 1
W_L2 = [(Fr(0), Fr(1, 3), Fr(1) + Fr(1, 50), Fr(-3))]                                # 1 - 3/2 sigma + 1/50


def main():
    if len(sys.argv) > 1:
        raise SystemExit("no arguments")
    out = []
    # K9: point values of V
    assert V(Fr(1)) == Fr(-6, 5)
    assert V(Fr(13, 10)) < Fr(-6, 5)
    assert V(W1LO) < Fr(-6, 5)
    assert V(ZLO) < -DE
    assert V(W0BAR) > E0
    out.append(("V(13/10), V(159/100), V(198/100), V(2011/1000)",
                (V(Fr(13, 10)), V(W1LO), V(ZLO), V(W0BAR))))
    # K1: V >= -1387/1000 on [1/10, 3]; |P| < 2 when E <= e0
    VMIN = Fr(-1387, 1000)
    assert pos_on(padd(VE_out, [-VMIN]), CCHI, Fr(3))
    assert V(CCHI) > VMIN and V(Fr(3)) > VMIN
    assert 2 * (E0 - VMIN) < 4
    # K8: r, theta_max
    assert 16 * RBAR ** 2 >= GMAX and RBAR < CCHI and K * RBAR / 4 <= Fr(1, 50)
    # integrals
    Aplus = integral(E0, W_APLUS, Fr(0), W0BAR, "up")
    B0 = integral(Fr(0), W_B, Fr(0), ZLO, "lo")
    A1 = integral(Fr(-6, 5), W_ONE, Fr(1), W1LO, "lo")
    L = integral(E0, W_L, Fr(0), Fr(1, 3), "up")
    A2 = integral(-DE, W_A2, Fr(1, 3), ZLO, "lo")
    L2 = integral(E0, W_L2, Fr(0), Fr(1, 3), "up")
    out.append(("A+ (upper), B0 (lower)", (Aplus, B0)))
    out.append(("A1 (lower), L (upper), G1 = A1 - 2L", (A1, L, A1 - 2 * L)))
    out.append(("A2 (lower), L2 (upper), A2 - L2", (A2, L2, A2 - L2)))
    # K2: a priori bound
    assert 2 * GMAX * Aplus < E0
    out.append(("2 gamma_max A+ (< e0 = 1/10)", 2 * GMAX * Aplus))
    # K3: no return
    assert Aplus < B0
    # K4: gain per cycle
    G1 = A1 - 2 * L
    assert G1 > 0
    # K5
    assert V(Fr(1, 3)) - GMAX * L > Fr(-6, 5)
    out.append(("V(1/3)", V(Fr(1, 3))))
    # K6: robust passage
    passneed = Fr(11, 32) + Fr(51, 50) * RBAR * sqrt_up(2 * (E0 + Fr(11, 2) * RBAR ** 2))
    assert 2 * (A2 - L2) > passneed
    out.append(("2(A2 - L2), needed", (2 * (A2 - L2), passneed)))
    # K7
    assert GMAX * (Fr(11, 32) + L2) < DE
    out.append(("(11/32 + L2)/30 (< 1/40)", GMAX * (Fr(11, 32) + L2)))
    for k, val in out:
        if isinstance(val, tuple):
            print("  %s: %s" % (k, ", ".join("%.6f" % float(x) for x in val)))
        else:
            print("  %s: %.6f" % (k, float(val)))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
