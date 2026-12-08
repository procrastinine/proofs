#!/usr/bin/env python3
"""Rigorous checks for the readers in the hold step of the published protocol (manuscript: tq:sec:joint, tq:lem:qsup).

    python3 -B readers_check.py     # standard library only; ends with ALL CHECKS PASSED

What is checked (names tq:... are LaTeX labels of the manuscript majority-vote-memory.tex in this folder):
  Readers at kappa = 1/4.  tq:lem:reader-triangle: the two identities (multilinear in a, b, c: checked on {0,1,2}^3
          for three values of X).  A reader polygon at kappa = 1/4, as in tq:lem:reader-quarter (published frictions,
          chi_A, theta = 1, N_0 = gbar = 1/400): strict convexity, winding one, the initial
          parallelogram P_0 strictly inside, and the edge inequalities at both end points of every
          edge; the bounds |rho| <= 1.34663, |v| <= 1.56887, |v - rho| <= 0.97888.  Times after which a
          reader has the sign of its target (function wrong_sign_time; the manuscript does not use them).
  The published schedule at kappa_0 = 4/25 (published frictions 4/5, 4/5, 4 sqrt 2; chi_A; theta = 1;
          N_0 = 1/500, gbar = 1/625).  check_sharp.evaluate (the verified checker of
          tq:thm:capped and tq:thm:quartic, imported from the directory of this file; its path and a SHA-256 prefix
          are printed) on the rows R3c (capped pin, tangent parabola, Q_c = 2) and R3q (quartic pin)
          with the hold interval [107/200, 293/200]: every condition except the three Lyapunov-hold
          conditions (H1')-(H3'), which the reader bound and the polygon below replace; q_G >= 89/100, a_q <= 101/100,
          P_S' <= 29/100.  tq:lem:reader-time, tq:lem:qsup: alpha < 0 < beta, Q_sup < Q_r and 3 kappa Dbar Q_sup <= F_A^u
          = 74547/10^5 at kappa = 4/25; Q_sup <= 133077/10^5 at kappa = 1/4.  A polygon
          (dyadic vertices, denominator 2^24) satisfying the hypotheses (E1)-(E4) of tq:lem:polygon
          at friction 4/5, noise 1/500 and |f| <= F_A^u chi_A' + 1/625: strict convexity,
          winding one, 0 < q < 2, the box [0.89,1.01]x[-0.29,0.29] strictly inside, m_e < 0 on every
          edge (centred form with bisection); polygon inside {5362/10^4 <= q <= 12962/10^4,
          -885/10^3 <= u <= 1058/10^3}, hence q(polygon) inside [107/200, 293/200].
  What the hold must deliver.  check_sharp.evaluate at kappa = 1/4 with the hold interval [3/5, 7/5], capped and quartic
          pin: every condition except (H1')-(H3') holds.  No proof uses this; it shows the hold
          interval that a reader hold at kappa = 1/4 must deliver.

Arithmetic: the interval class of friction_schedule_check.py (rational endpoints rounded outward to
multiples of 2^-80; sqrt by integer square roots; exp by a series with explicit remainder).  A strict
inequality is accepted only if it holds for the whole intervals.  Floats are used only to construct
candidate polygon vertices (then rounded to dyadic rationals with denominator 2^20 for the reader
polygon and 2^24 for the polygon at friction 4/5; the rounded vertices are the certificate, identified
by a printed SHA-256 prefix of the vertex list) and to print.  Printed bounds are rounded outward
(lower bounds down, upper bounds up, at the digits shown).  Nothing is cached.
"""
import hashlib
import math
import os
import sys
import time
from fractions import Fraction as Fr
from math import isqrt


def _fmt(n, d):
    return "%s%d.%0*d" % ("-" if n < 0 else "", abs(n) // 10 ** d, d, abs(n) % 10 ** d)


def lo_s(x, d):
    """a printed lower bound: x rounded down to d decimals"""
    return _fmt(math.floor(Fr(x) * 10 ** d), d)


def hi_s(x, d):
    """a printed upper bound: x rounded up to d decimals"""
    return _fmt(math.ceil(Fr(x) * 10 ** d), d)


def vhash(V):
    return hashlib.sha256(repr([(str(a), str(b)) for a, b in V]).encode()).hexdigest()[:16]

PREC = 80
SC = 1 << PREC


def _dn(x):
    return Fr((x.numerator * SC) // x.denominator, SC)


def _up(x):
    return Fr(-((-x.numerator * SC) // x.denominator), SC)


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if isinstance(lo, float) or isinstance(hi, float):
            raise TypeError("no floats in interval arithmetic")
        self.lo = Fr(lo)
        self.hi = Fr(lo if hi is None else hi)
        assert self.lo <= self.hi

    @staticmethod
    def of(x):
        return x if isinstance(x, I) else I(x)

    def __add__(a, b):
        b = I.of(b)
        return I(_dn(a.lo + b.lo), _up(a.hi + b.hi))

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-I.of(b))

    def __rsub__(a, b):
        return I.of(b) - a

    def __mul__(a, b):
        b = I.of(b)
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return I(_dn(min(p)), _up(max(p)))

    __rmul__ = __mul__

    def inv(a):
        assert a.lo > 0 or a.hi < 0, "division by an interval containing 0"
        return I(_dn(1 / a.hi), _up(1 / a.lo))

    def __truediv__(a, b):
        return a * I.of(b).inv()

    def __rtruediv__(a, b):
        return I.of(b) * a.inv()

    def __pow__(a, n):
        r = I(1)
        for _ in range(n):
            r = r * a
        if n % 2 == 0 and a.lo < 0 < a.hi:
            r = I(0, r.hi)
        return r

    def absv(a):
        if a.lo >= 0:
            return a
        if a.hi <= 0:
            return -a
        return I(0, max(-a.lo, a.hi))

    def __repr__(a):
        return "[%.10g, %.10g]" % (float(a.lo), float(a.hi))


def hull(a, b):
    return I(min(a.lo, b.lo), max(a.hi, b.hi))


def lt(a, b):
    return I.of(a).hi < I.of(b).lo


def isqrt_iv(a):
    a = I.of(a)
    assert a.lo >= 0
    def fl(x):
        return Fr(isqrt((x.numerator * SC * SC) // x.denominator), SC)
    return I(fl(a.lo), fl(a.hi) + Fr(1, SC))


def sqrt_up(x):
    return isqrt_iv(I(max(Fr(x), Fr(0)))).hi


def sqrt_dn(x):
    return isqrt_iv(I(max(Fr(x), Fr(0)))).lo


def iexp(x):
    x = I.of(x)
    def e1(y):
        m = 0
        while abs(y) / (1 << m) > Fr(1, 2):
            m += 1
        z = y / (1 << m)
        s, t, k = Fr(1), Fr(1), 0
        while True:
            k += 1
            t = t * z / k
            s += t
            if abs(t) < Fr(1, 1 << (PREC + 10)):
                break
        rem = 2 * abs(t) * abs(z)
        lo, hi = I(_dn(s - rem)), I(_up(s + rem))
        lo = I(max(lo.lo, Fr(0)))
        for _ in range(m):
            lo, hi = lo * lo, hi * hi
        return lo.lo, hi.hi
    return I(e1(x.lo)[0], e1(x.hi)[1])



# ---------------------------------------------------------------- constants (chi_A, theta = 1)
XS = Fr(9, 8)
DLO, DHI = (1 - XS * XS) / 2, (1 + XS * XS) / 2          # -17/128, 145/128
CX = (XS + 1 / XS) / 2
MBAR = (XS + XS ** 3) / 2                                # 1305/1024
SQ2, SQ3 = isqrt_iv(I(2)), isqrt_iv(I(3))
C0 = I(8) / (3 * SQ3)


def Mf(a, b, c):
    return (a + b + c - a * b * c) / 2


def triangle_identities():
    """tq:lem:reader-triangle.  Both sides are polynomials of degree <= 1 in each of a, b, c, so agreement on
    {0,1,2}^3 is equality."""
    for Xv in (XS, Fr(1), Fr(7, 5)):
        cx = (Xv + 1 / Xv) / 2
        for a in (Fr(0), Fr(1), Fr(2)):
            for b in (Fr(0), Fr(1), Fr(2)):
                for c in (Fr(0), Fr(1), Fr(2)):
                    d, T = (1 - b * c) / 2, Mf(a, b, c)
                    assert T - (d * (a + 1 / Xv) - cx) == (Xv + b) * (Xv + c) / (2 * Xv)
                    assert (d * (a - 1 / Xv) + cx) - T == (Xv - b) * (Xv - c) / (2 * Xv)
    assert DHI == XS * CX and DHI - (-DLO) == 1 and (DHI + (-DLO)) / 2 == XS * XS / 2
    # the remark after tq:lem:reader-triangle: d > 1/2 with a negative target
    a, b, c = Fr(11, 20), -XS, Fr(1, 5)
    assert (1 - b * c) / 2 > Fr(1, 2) and Mf(a, b, c) == Fr(-201, 1600)


def published_consts(kappa, sk):
    """a_q, P_S' of tq:sec:constants for the published frictions (gamma_3 = 4 sqrt 2),
    N_0 = sqrt(kappa)/200, gbar = kappa/100 (as in friction_schedule_check.published_consts)."""
    kappa, sk = Fr(kappa), I.of(sk)
    N0, gb = sk / 200, I(kappa) / 100
    g3, nu3 = 4 * SQ2, 2 * SQ2
    aq = 1 + (gb + nu3 * N0) / 8 + N0 / nu3 + Fr(1, 200)
    Vaq = 4 * aq * (aq * aq - 1)
    c0p = I(max(C0.lo, Vaq.lo), max(C0.hi, Vaq.hi))
    PSp = (c0p + gb) / g3 + Fr(1, 200) + N0
    return dict(N0=N0, gb=gb, aq=aq, PSp=PSp)


# ---------------------------------------------------------------- the reader polygon (tq:lem:reader-scaling, tq:lem:reader-quarter)
def region_candidates(lam, N0, gb, aq, PSp, K=2400, tmax=40.0, nt=4000):
    """float construction (certificate candidates only): support points of the inflated reachable
    set of the cascade rho' = lam(v - rho) + eta, v' = lam(T - v) + eta + g/lam from P_0."""
    lam, N0, gb, aq, PSp = float(lam), float(N0), float(gb), float(aq), float(PSp)
    P0 = [(1.001 * r, 1.001 * v) for r, v in
          ((aq, aq + PSp / lam), (aq, aq - PSp / lam), (-aq, -aq - PSp / lam), (-aq, -aq + PSp / lam))]
    dt = tmax / nt
    Hs = []
    for k in range(K):
        th = 2 * math.pi * k / K
        n1, n2 = math.cos(th), math.sin(th)
        best, integ = -1e9, 0.0
        for i in range(nt + 1):
            t = i * dt
            e = math.exp(-lam * t)
            m1, m2 = e * n1, e * (lam * t * n1 + n2)
            h0 = max(r * m1 + v * m2 for r, v in P0)
            if h0 + integ > best:
                best = h0 + integ
            integ += (abs(m1 + m2) * 2 * N0 + abs(m2) * (1.003 * lam * float(MBAR) + 2 * gb / lam)) * dt
        Hs.append(best)
    dth = 2 * math.pi / K
    V = []
    for k in range(K):
        th = 2 * math.pi * k / K
        hp = (Hs[(k + 1) % K] - Hs[k - 1]) / (2 * dth)
        V.append((Hs[k] * math.cos(th) - hp * math.sin(th), Hs[k] * math.sin(th) + hp * math.cos(th)))
    V.reverse()                                             # clockwise
    D = 1 << 20
    Vx = [(Fr(round(r * D), D), Fr(round(v * D), D)) for r, v in V]
    changed = True
    while changed:
        changed = False
        n = len(Vx)
        for i in range(n):
            a, b, c = Vx[i - 1], Vx[i], Vx[(i + 1) % n]
            if (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0]) >= 0:
                del Vx[i]
                changed = True
                break
    return Vx


def check_reader_polygon(Vx, lam, N0, gb, aq, PSp):
    """Hypotheses of tq:lem:reader-scaling, exactly: strict right turns, winding one, P_0 strictly inside every edge line, and
    nu.(lam(v-rho), -lam v) + |nu_r + nu_v| N0 + |nu_v| (lam Mbar + gb/lam) < 0 at both end points of
    every edge (the left side is affine along an edge)."""
    n = len(Vx)
    lam = I.of(lam)
    D = [(Vx[(i + 1) % n][0] - Vx[i][0], Vx[(i + 1) % n][1] - Vx[i][1]) for i in range(n)]
    def upper(d):
        return d[1] > 0 or (d[1] == 0 and d[0] < 0)
    ups = 0
    for i in range(n):
        d1, d2 = D[i], D[(i + 1) % n]
        assert d1[0] * d2[1] - d1[1] * d2[0] < 0, "not a strict right turn"
        if upper(d1) and not upper(d2):
            ups += 1
    assert ups == 1, "winding number is not one"
    P0 = [(aq, aq + PSp / lam), (aq, aq - PSp / lam), (-aq, -aq - PSp / lam), (-aq, -aq + PSp / lam)]
    for i in range(n):
        (ra, va), (dr, dv) = Vx[i], D[i]
        nr, nv = -dv, dr                                     # outward normal (clockwise order)
        pert = abs(nr + nv) * N0 + abs(nv) * (lam * MBAR + gb / lam)
        for (r, v) in (Vx[i], Vx[(i + 1) % n]):
            val = nr * lam * (v - r) + nv * (-(lam * v)) + pert
            assert val.hi < 0, "edge test fails at edge %d" % i
        for (r, v) in P0:
            assert (nr * (r - ra) + nv * (v - va)).hi < 0, "P_0 not inside"
    rmax = max(abs(r) for r, v in Vx)
    vmax = max(abs(v) for r, v in Vx)
    dmax = max(abs(v - r) for r, v in Vx)
    return rmax, vmax, dmax


def wrong_sign_time(Vx, lam, N0, gb, dstar, astar, tau):
    """Wrong-sign time (no proof uses it): T* = d*(a* + 1/X) - c_X > 0, A = T* - (N0 + gb/lam)/lam, B = A - N0/lam > 0, and for
    every vertex (rho0, v0): e^{-lam tau}(al + be tau) < B with al = (B - rho0)_+, be = lam (A - v0)_+;
    tau >= 1/lam makes s -> e^{-lam s}(al + be s) nonincreasing on [tau, oo)."""
    lam = I.of(lam)
    Ts = I(dstar) * (I(astar) + 1 / XS) - CX
    assert Ts.lo > 0
    A = Ts - (N0 + gb / lam) / lam
    B = A - N0 / lam
    assert B.lo > 0
    assert (1 / lam).hi <= tau
    e = iexp(-(lam * Fr(tau)))
    for r0, v0 in Vx:
        al = max((B - r0).hi, Fr(0))
        be = max((lam * (A - v0)).hi, Fr(0))
        assert (e * (al + be * Fr(tau))).hi < B.lo
    return Ts, B


def sec2():
    print("Readers at kappa = 1/4")
    t0 = time.time()
    triangle_identities()
    print("  tq:lem:reader-triangle: triangle identities; d_hi = X c_X, d_hi - |d_lo| = 1, (d_hi + |d_lo|)/2 = X^2/2;"
          " remark after it: M(11/20, -9/8, 1/5) = -201/1600 with d = 49/80")
    kappa, lam = Fr(1, 4), Fr(1, 2)
    C = published_consts(kappa, lam)
    Vx = region_candidates(lam, C["N0"].hi, C["gb"].hi, C["aq"].hi, C["PSp"].hi)
    rmax, vmax, dmax = check_reader_polygon(Vx, lam, C["N0"], C["gb"], C["aq"], C["PSp"])
    assert rmax <= Fr(134663, 100000) and vmax <= Fr(156887, 100000) and dmax <= Fr(97888, 100000)
    rd = lam * Fr(97888, 100000) + C["N0"]
    assert rd.hi <= Fr(49195, 100000)
    print("  reader polygon (tq:lem:reader-scaling) with %d vertices (a_q <= %s, P_S' <= %s); asserted: |rho| <= 1.34663,"
          " |v| <= 1.56887, |v - rho| <= 0.97888, |rho'| <= 0.49195 (maxima <= %s, %s, %s)"
          % (len(Vx), hi_s(C["aq"].hi, 5), hi_s(C["PSp"].hi, 5), hi_s(rmax, 6), hi_s(vmax, 6), hi_s(dmax, 6)))
    print("    vertex list sha256: %s" % vhash(Vx))
    table = [(DHI, Fr(11, 20), Fr(489, 100)), (DHI, Fr(3, 5), Fr(470, 100)),
             (Fr(1), Fr(11, 20), Fr(569, 100)), (Fr(1), Fr(3, 5), Fr(544, 100)),
             (Fr(9, 10), Fr(11, 20), Fr(664, 100)), (Fr(9, 10), Fr(3, 5), Fr(629, 100)),
             (Fr(4, 5), Fr(11, 20), Fr(840, 100)), (Fr(4, 5), Fr(3, 5), Fr(775, 100))]
    for ds, as_, tau in table:
        Ts, B = wrong_sign_time(Vx, lam, C["N0"], C["gb"], ds, as_, tau)
        print("  wrong-sign time: d* = %.4f, a* = %.2f: T* = %.4f, B = %.4f, rho > 0 from time %.2f on"
              % (float(ds), float(as_), float(Ts.lo), float(B.lo), float(tau)))
    print("  time %.1f s" % (time.time() - t0))
    return Vx




# ---------------------------------------------------------------- shaped polygons (copied from friction_schedule_check.py)
def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else I(0)) + (q[i] if i < len(q) else I(0)) for i in range(n)]


def pmul(p, q):
    r = [I(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] = r[i + j] + a * b
    return r


def pscal(c, p):
    return [I.of(c) * a for a in p]


def pshift(p, m):
    c = list(p)
    n = len(c)
    m = I.of(m)
    for i in range(n):
        for j in range(n - 2, i - 1, -1):
            c[j] = c[j] + m * c[j + 1]
    return c


def prange(p, lo, hi):
    """enclosure of the polynomial p on [lo, hi] by the centred (Taylor) form"""
    lo, hi = Fr(lo), Fr(hi)
    m, r = (lo + hi) / 2, (hi - lo) / 2
    c = pshift(p, m)
    rad, rp = I(0), Fr(1)
    for j in range(1, len(c)):
        rp *= r
        rad = rad + c[j].absv() * rp
    return I(c[0].lo - rad.hi, c[0].hi + rad.hi)


def max_below(p, lo, hi, target, depth=0, maxdepth=40):
    """True iff verified: p < target on [lo, hi] (centred form with bisection)"""
    if prange(p, lo, hi).hi < I.of(target).lo:
        return True
    if depth >= maxdepth:
        return False
    mid = (Fr(lo) + Fr(hi)) / 2
    return max_below(p, lo, mid, target, depth + 1, maxdepth) and max_below(p, mid, hi, target, depth + 1, maxdepth)


def chid_f(q):
    a = abs(q)
    return 1.0 if a <= 1 else (1 - 4 * (a - 1) if a <= 1.25 else 0.0)


def _cycle(g, N, FA, gb, shaped, ds=1e-3, ncyc=40):
    """float: the extremal closed orbit (construction only)"""
    def vel(q, u):
        F = FA * (chid_f(q) if shaped else 1.0) + gb
        for eta in (-N, N):
            for s in (-1, 1):
                vq, vu = u + eta, -g * u + 4 * q - 4 * q ** 3 + s * F
                if ((s == 1) == (vq > 0)) and ((eta == -N) == (vu > 0)):
                    return vq, vu
        eta = -N if (-g * u + 4 * q - 4 * q ** 3 + F) > 0 else N
        s = 1 if u + eta > 0 else -1
        return u + eta, -g * u + 4 * q - 4 * q ** 3 + s * F
    q, u, cr, pts, t = 1.0, 0.3, 0, [], 0.0
    while cr < ncyc:
        k1 = vel(q, u); k2 = vel(q + ds / 2 * k1[0], u + ds / 2 * k1[1])
        k3 = vel(q + ds / 2 * k2[0], u + ds / 2 * k2[1]); k4 = vel(q + ds * k3[0], u + ds * k3[1])
        qn = q + ds / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        un = u + ds / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        if q < 1.0 <= qn and un > 0:
            cr += 1
        if cr == ncyc - 1:
            pts.append((qn, un))
        q, u, t = qn, un, t + ds
        assert q > 0 and t < 20000, "inflated cycle does not exist"
    return pts


def build_polygon(g, N, FA, gb, shaped, nv, bits=24):
    """float construction of candidate vertices (dyadic, denominator 2^24); certificate only"""
    pts = _cycle(g, N, FA, gb, shaped, ncyc=int(40 + 12 / g))
    pts.append(pts[0])
    L = [0.0]
    for i in range(1, len(pts)):
        L.append(L[-1] + math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]))
    iq = [max(range(len(pts)), key=lambda i: pts[i][0]), min(range(len(pts)), key=lambda i: pts[i][0])]
    out, j = [], 0
    for s in sorted([L[-1] * k / nv for k in range(nv)] + [L[i] for i in iq]):
        while L[j + 1] < s:
            j += 1
        a = (s - L[j]) / (L[j + 1] - L[j]) if L[j + 1] > L[j] else 0.0
        q = pts[j][0] + a * (pts[j + 1][0] - pts[j][0])
        u = pts[j][1] + a * (pts[j + 1][1] - pts[j][1])
        out.append((Fr(round(q * (1 << bits)), 1 << bits), Fr(round(u * (1 << bits)), 1 << bits)))
    changed = True
    while changed:
        changed = False
        n = len(out)
        for i in range(n):
            a, b, c = out[i - 1], out[i], out[(i + 1) % n]
            if (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0]) >= 0:
                del out[i]
                changed = True
                break
    return out


def check_polygon(Vx, gams, N, FA, gb, shaped, box):
    """The hypotheses (E1)-(E4) of tq:lem:polygon, exactly: strict convexity (clockwise, winding one), 0 < q < 2, the box
    strictly inside, and m_e < 0 on every edge for each gamma in gams, |eta| <= N and
    |f| <= FA chi_A'(q) + gb (shaped) resp. |f| <= FA + gb."""
    n = len(Vx)
    D = [(Vx[(i + 1) % n][0] - Vx[i][0], Vx[(i + 1) % n][1] - Vx[i][1]) for i in range(n)]
    ups = 0
    def upper(d):
        return d[1] > 0 or (d[1] == 0 and d[0] < 0)
    for i in range(n):
        d1, d2 = D[i], D[(i + 1) % n]
        assert d1[0] * d2[1] - d1[1] * d2[0] < 0, "not a strict right turn"
        if upper(d1) and not upper(d2):
            ups += 1
    assert ups == 1, "winding number is not one"
    assert all(0 < q < 2 for q, u in Vx)
    N, FA, gb = Fr(N), Fr(FA), Fr(gb)
    for i in range(n):
        (qa, ua), (dq, du) = Vx[i], D[i]
        nq, nu = -du, dq
        for bq, bu in box:
            assert nq * (bq - qa) + nu * (bu - ua) < 0, "box not inside"
        qs, us = [I(qa), I(dq)], [I(ua), I(du)]
        cuts = [Fr(0), Fr(1)]
        if shaped and dq != 0:
            for qb in (Fr(1), Fr(5, 4)):
                s = (qb - qa) / dq
                if 0 < s < 1:
                    cuts.append(s)
        cuts.sort()
        Vp = padd(pscal(4, pmul(qs, pmul(qs, qs))), pscal(-4, qs))
        for g in gams:
            base = padd(pscal(nq, us), [I(abs(nq) * N + abs(nu) * gb)])
            base = padd(base, pscal(nu, padd(pscal(-Fr(g), us), pscal(-1, Vp))))
            for k in range(len(cuts) - 1):
                s0, s1 = cuts[k], cuts[k + 1]
                qm = qa + dq * (s0 + s1) / 2
                if not shaped or qm <= 1:
                    fpoly = [I(abs(nu) * FA)]
                elif qm <= Fr(5, 4):
                    fpoly = pscal(abs(nu) * FA, padd([I(5)], pscal(-4, qs)))
                else:
                    fpoly = [I(0)]
                assert max_below(padd(base, fpoly), s0, s1, 0), "edge %d fails at gamma=%s" % (i, g)
    return (min(q for q, u in Vx), max(q for q, u in Vx), min(u for q, u in Vx), max(u for q, u in Vx))


BOX = [(Fr(89, 100), Fr(-29, 100)), (Fr(89, 100), Fr(29, 100)), (Fr(101, 100), Fr(-29, 100)), (Fr(101, 100), Fr(29, 100))]


# ---------------------------------------------------------------- the published schedule at kappa_0 = 4/25
def qsup_bound(lam, C):
    """tq:lem:reader-time: for a reader started with |rho| <= a_q, |w| <= P_S',
    |rho(t)| <= Q_inf + e^{-lam t}(alpha + beta t) <= Q_inf + (beta/lam) e^{-1 + lam alpha/beta}."""
    lam = I.of(lam)
    kappa = lam * lam
    N0, gb, aq, PSp = C["N0"], C["gb"], C["aq"], C["PSp"]
    Mp = MBAR + gb / kappa
    Qinf = Mp + 2 * N0 / lam
    al = aq - Mp - 2 * N0 / lam
    be = PSp - N0 - lam * (Mp - aq)
    assert al.hi < 0 and be.lo > 0
    Qs = Qinf + (be / lam) * iexp(-1 + lam * al / be)
    return Qinf, Qs, al, be


def sharp_row(CS, name, kappa, sk, A, cw, g0, lamB, quartic, tauR, sB):
    row = dict(name=name, kappa=kappa, theta=Fr(1), chi=CS.ChiPoly(Fr(1, 4)), g1=2 * sk, g2=2 * sk,
               g3=CS.SQ32, critical=True, N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa, nuL=Fr(3, 4),
               lamB=lamB, hold=("lyap", A), g1_barrier=Fr(9, 10), cw=cw, qrel=Fr(3, 2), g0=g0)
    if quartic:
        row.update(pin="quartic", lc=3, pcat_lb="43/100000", tauM=Fr(52), tauR=Fr(tauR),
                   split=[Fr(13), Fr(3), Fr(5, 4), Fr(sB)])
    else:
        row.update(Qc=Fr(2), tauM=Fr(30), tauR=Fr(tauR), split=[Fr(60), Fr(3), Fr(5, 4), Fr(sB)])
    Cs, chk = CS.evaluate(row)
    skipped = [lab for lab, ok in chk if lab.startswith(("(H1')", "(H2')", "(H3')"))]
    bad = [lab for lab, ok in chk if not ok and lab not in skipped]
    assert len(skipped) == 3 and not bad, bad
    assert Cs["qmh"].lo <= 1 - A <= Cs["qmh"].hi and Cs["qph"].lo <= 1 + A <= Cs["qph"].hi
    return Cs, len(chk) - 3


_CS_REPORTED = []


def import_check_sharp():
    """check_sharp.py from the directory of this file (no override); path and SHA-256 prefix printed once"""
    here = os.path.dirname(os.path.abspath(__file__))
    if sys.path[0] != here:
        sys.path.insert(0, here)
    import check_sharp as CS
    path = os.path.abspath(CS.__file__)
    assert os.path.dirname(path) == here, "check_sharp imported from %s" % path
    if not _CS_REPORTED:
        with open(path, "rb") as fh:
            print("  check_sharp: %s, sha256 %s" % (os.path.basename(path), hashlib.sha256(fh.read()).hexdigest()[:16]))
        _CS_REPORTED.append(path)
    return CS


def sec4():
    """The published schedule at kappa_0 = 4/25: tq:lem:reader-time (time-resolved reader bound), a polygon for the
    held memory oscillator, and the other hypotheses of tq:thm:fs-425 via check_sharp.evaluate."""
    print("The published schedule at kappa_0 = 4/25")
    t0 = time.time()
    C4 = published_consts(Fr(1, 4), Fr(1, 2))                 # tq:lem:qsup(ii): tq:lem:reader-time at kappa = 1/4
    Qi4, Qs4, _, _ = qsup_bound(Fr(1, 2), C4)
    assert Qs4.hi <= Fr(133077, 100000)
    print("  tq:lem:qsup(ii), kappa = 1/4: Q_inf <= %s, Q_sup <= %s" % (hi_s(Qi4.hi, 5), hi_s(Qs4.hi, 5)))
    lam = Fr(2, 5)
    kappa, gam = lam * lam, 2 * lam
    N, gbar = lam / 200, kappa / 100                          # N_0 = 1/500, gbar = 1/625, exact
    CS = import_check_sharp()
    rows = {}
    for quartic in (False, True):                             # tq:thm:fs-425 at kappa = 4/25: all hypotheses but the hold
        rows[quartic] = sharp_row(CS, "R3q" if quartic else "R3c", kappa, lam, Fr(93, 200), Fr(3, 200),
                                  Fr(1, 100), Fr(1, 4), quartic, 260, 30)
    # tq:lem:reader-time with a, P = upper ends of check_sharp's enclosures of a_q, P_S' (any a >= a_q, P >= P_S' will do)
    aU = max(rows[q][0]["aq"].hi for q in rows)
    PU = max(rows[q][0]["PSp"].hi for q in rows)
    qGL = min(rows[q][0]["qG"].lo for q in rows)
    assert qGL >= Fr(89, 100) and aU <= Fr(101, 100) and PU <= Fr(29, 100)    # G_0 inside the box
    C = dict(N0=I(N), gb=I(gbar), aq=I(aU), PSp=I(PU))
    Qinf, Qs, al, be = qsup_bound(lam, C)
    Qr = min(rows[q][0]["Qr"].lo for q in rows)
    assert Qs.hi < Qr
    FA = 3 * kappa * DHI * Qs
    FAu = Fr(math.ceil(FA.hi * 10 ** 6), 10 ** 6)
    assert FA.hi <= FAu and FAu == Fr(74547, 100000)
    print("  tq:lem:qsup(i), kappa_0 = 4/25: a_q <= %s, P_S' <= %s, alpha <= %s, beta >= %s,"
          " Q_inf <= %s, Q_sup <= %s (tq:lem:reader: Q_r >= %s);"
          " F_A = 3 kappa Dbar Q_sup <= F_A^u = %s"
          % (hi_s(aU, 5), hi_s(PU, 5), hi_s(al.hi, 5), lo_s(be.lo, 5), hi_s(Qinf.hi, 5), hi_s(Qs.hi, 5),
             lo_s(Qr, 5), FAu))
    P = build_polygon(float(gam) * (1 - 0.003), float(N) + 0.0018, float(FAu) * 1.004 + 0.0015,
                      float(gbar) + 0.002, True, 3000)
    r = check_polygon(P, (gam,), N, FAu, gbar, True, BOX)
    assert r[0] >= Fr(5362, 10000) and r[1] <= Fr(12962, 10000) and r[2] >= Fr(-885, 1000) and r[3] <= Fr(1058, 1000)
    assert Fr(5362, 10000) >= Fr(107, 200) and Fr(12962, 10000) <= Fr(293, 200)
    print("  polygon (tq:lem:polygon) with %d vertices at gamma_1 = %s, N = %s, |f| <= %s chi_A' + %s:"
          " asserted q in [0.5362, 1.2962], u in [-0.885, 1.058] (extremes %s, %s, %s, %s);"
          " box [0.89,1.01]x[-0.29,0.29] inside"
          % (len(P), gam, N, FAu, gbar, lo_s(r[0], 7), hi_s(r[1], 7), lo_s(r[2], 7), hi_s(r[3], 7)))
    print("    vertex list sha256: %s" % vhash(P))
    print("  G_0 inside the box: asserted q_G >= 89/100, a_q <= 101/100, P_S' <= 29/100"
          " (in fact q_G >= %s, a_q <= %s, P_S' <= %s)" % (lo_s(qGL, 5), hi_s(aU, 5), hi_s(PU, 5)))
    for quartic in (False, True):
        Cs, n = rows[quartic]
        print("  tq:thm:fs-425 at kappa = 4/25, %s pin: %d conditions verified by check_sharp.evaluate ((H1')-(H3') replaced by"
              " the reader bound and the polygon); hold interval [107/200, 293/200], T_min >= %s, c_w = 3/200 <= %s,"
              " tau_M = %d, tau_R = 260" % ("quartic" if quartic else "capped", n, lo_s(Cs["Tmin"].lo, 4),
                                           lo_s(Cs["cw_max"].lo, 5), 52 if quartic else 30))
    print("  time %.1f s" % (time.time() - t0))


# ---------------------------------------------------------------- what the hold must deliver at kappa = 1/4
def sec5():
    """check_sharp.evaluate with the hold interval [1-A, 1+A]: every condition except the three
    conditions (H1')-(H3') of the Lyapunov hold (tq:lem:anyfriction), which are dropped by
    label.  No proof uses this: it shows which hold interval a reader hold has to deliver."""
    print("The other hypotheses of tq:thm:capped and tq:thm:quartic for a given hold interval")
    t0 = time.time()
    CS = import_check_sharp()
    rows = [("K4c", Fr(1, 4), Fr(2, 5), False, 30, 200, [60, 3, Fr(5, 4), 20]),
            ("K4q", Fr(1, 4), Fr(2, 5), True, 52, 200, [13, 3, Fr(5, 4), Fr(19, 2)]),
]
    for name, kappa, A, quartic, tM, tR, split in rows:
        sk = CS.isq(kappa)
        row = dict(name=name, kappa=kappa, theta=Fr(1), chi=CS.ChiPoly(Fr(1, 4)), g1=2 * sk, g2=2 * sk,
                   g3=CS.SQ32, critical=True, N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa, nuL=Fr(3, 4),
                   lamB=Fr(1, 2), hold=("lyap", A), g1_barrier=Fr(9, 10), cw=Fr(3, 100), qrel=Fr(3, 2),
                   g0=Fr(1, 50), tauM=Fr(tM), tauR=Fr(tR), split=[Fr(x) for x in split])
        if quartic:
            row.update(pin="quartic", lc=3, pcat_lb="43/100000")
        else:
            row.update(Qc=Fr(2))
        Cs, chk = CS.evaluate(row)
        skipped = [lab for lab, ok in chk if lab.startswith(("(H1')", "(H2')", "(H3')"))]
        bad = [lab for lab, ok in chk if not ok and lab not in skipped]
        assert len(skipped) == 3 and not bad, bad
        assert Cs["qmh"].lo <= 1 - A <= Cs["qmh"].hi and Cs["qph"].lo <= 1 + A <= Cs["qph"].hi
        print("  %s: kappa = %s, %s pin, hold interval [%s, %s]: %d conditions verified, (H1')-(H3') dropped;"
              " T_min >= %s, c_w <= %s allowed, tau_M = %d, tau_R = %d"
              % (name, kappa, "quartic" if quartic else "capped", 1 - A, 1 + A, len(chk) - 3,
                 lo_s(Cs["Tmin"].lo, 4), lo_s(Cs["cw_max"].lo, 4), tM, tR))
    print("  time %.1f s" % (time.time() - t0))


def main():
    t0 = time.time()
    sec2()
    sec4()
    sec5()
    print("ALL CHECKS PASSED (%.0f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
