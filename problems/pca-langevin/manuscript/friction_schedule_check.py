#!/usr/bin/env python3
"""Rigorous checks for the friction schedule of the simulations (manuscript: tq:sec:fs, tq:sec:polygons-fs, tq:sec:limit-quarter).

    python3 friction_schedule_check.py            # about 95 s; ends with ALL CHECKS PASSED
    python3 friction_schedule_check.py numerics   # float RK4 estimates for item 2 of sec:open-tq (used in no proof)

Keep this file in the same folder as check_sharp.py; the last part of the run imports
check_sharp.evaluate to verify the hypotheses of tq:thm:capped and tq:thm:quartic other than the hold.

What is checked (names tq:..., sec:... are LaTeX labels of the manuscript majority-vote-memory.tex in this folder):
  tq:lem:force-quarter:  the lower bound F >= 1.1718 > 117/100 on the back-action amplitude at kappa = 1/4 (chi_A,
          theta = 1, published frictions, every N_0 > 0, gbar >= 0); 3 kappa Dbar Mbar > 27/25; every
          tau_M with (M1) exceeds 15; M(-X, b, b) < 0 for -X <= b <= 11/25.
  tq:sec:limit-quarter:  swing certificates at gamma = 1 (the bounds of tq:lem:onestep, marched cell by cell): the force
          (117/100) chi_A'(q) switched at the turning points drives (1, 0) to q = 0 by time 9.17
          (tq:prop:expel); the force (27/25) chi_A'(q) drives (1, 0) to q = 11/25 by time 7.12
          (tq:prop:dip).
  tq:lem:poly-one:  the polygons Pi_c, Pi_A at gamma = 1.
  tq:lem:fs-polygons:  eight polygons for the published schedule, 0.089 <= gamma_1 <= 0.708, and the
          constants of tq:lem:fs-constants.  tq:tab:fs (rows P5, QP5): (A0), (A2), (A4), (A5) and (Q0), (Q2), (Q4),
          (Q5) at kappa = 1/8 by check_sharp.evaluate.

Arithmetic: intervals with rational endpoints (fractions.Fraction), rounded outward to multiples of
2^-80 after every operation (the class of critical_check.py); sqrt by integer square roots, exp by series
with explicit remainder.  A strict inequality a < b is accepted only if a.hi < b.lo.  Floats are used
only to construct the polygon vertices (then converted exactly to dyadic rationals) and to print.
Nothing is cached.
"""
import math
import os
import sys
import time
from fractions import Fraction as Fr
from math import isqrt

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


# ---------------------------------------------------------------- polynomials (lists of I)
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


# ---------------------------------------------------------------- piecewise polynomials, pin, chi_A
class PW:
    """piecewise polynomial with exact rational coefficients; pieces (a, b, coeffs), None = -inf/+inf"""

    def __init__(self, pieces):
        self.p = pieces

    def deriv(self):
        return PW([(a, b, [k * c for k, c in enumerate(cs)][1:] or [Fr(0)]) for a, b, cs in self.p])

    def refl(self):
        """x -> W(-x)"""
        return PW([(None if b is None else -b, None if a is None else -a,
                    [c * (-1) ** k for k, c in enumerate(cs)]) for a, b, cs in reversed(self.p)])

    def comb(self, other, s):
        out = []
        for (a, b, c1), (a2, b2, c2) in zip(self.p, other.p):
            assert a == a2 and b == b2
            n = max(len(c1), len(c2))
            out.append((a, b, [(c1[i] if i < len(c1) else 0) + s * (c2[i] if i < len(c2) else 0) for i in range(n)]))
        return PW(out)

    def val(self, x):
        x = Fr(x)
        for a, b, cs in self.p:
            if (a is None or a <= x) and (b is None or x <= b):
                r = Fr(0)
                for c in reversed(cs):
                    r = r * x + c
                return r
        raise ValueError

    def rng(self, lo, hi):
        lo, hi = Fr(lo), Fr(hi)
        if lo > hi:
            lo, hi = hi, lo
        res = None
        for a, b, cs in self.p:
            l2 = lo if a is None else max(lo, a)
            h2 = hi if b is None else min(hi, b)
            if l2 <= h2:
                e = prange([I(c) for c in cs], l2, h2)
                res = e if res is None else hull(res, e)
        return res

    def kink_inside(self, a, b):
        return any(x is not None and a < x < b for lo, hi, cs in self.p for x in (lo, hi))


BRK = [None, Fr(-5, 4), Fr(-1), Fr(1), Fr(5, 4), None]
VPIN = PW([(BRK[i], BRK[i + 1], [Fr(1), Fr(0), Fr(-2), Fr(0), Fr(1)]) for i in range(5)])   # (q^2-1)^2
CHI_A = PW([(None, Fr(-5, 4), [Fr(-9, 8)]), (Fr(-5, 4), Fr(-1), [Fr(2), Fr(5), Fr(2)]),
            (Fr(-1), Fr(1), [Fr(0), Fr(1)]), (Fr(1), Fr(5, 4), [Fr(-2), Fr(5), Fr(-2)]), (Fr(5, 4), None, [Fr(9, 8)])])


def potentials(Fc):
    """U_L = V + Fc chi_A (force -Fc chi_A'(q)), U_R = V - Fc chi_A (force +Fc chi_A'(q))"""
    sc = PW([(a, b, [Fr(Fc) * c for c in cs]) for a, b, cs in CHI_A.p])
    return VPIN.comb(sc, 1), VPIN.comb(sc, -1)


# ---------------------------------------------------------------- swings (tq:sec:limit-quarter)
TWO3 = Fr(2, 3)


def march(W, Wd, Wdd, pts, gam, Y0, lower, c1, M1):
    """tq:lem:onestep: lower (lower=True) or upper bounds for Y = p^2/2 at the grid points of a right swing
    x' = p > 0, p' = -gam p - W'(x).  Y0 = 0 means a start from rest at pts[0]."""
    n = len(pts) - 1
    Y = [None] * (n + 1)
    Bl = [None] * n
    Y[0] = Fr(Y0)
    i0 = 0
    if Y0 == 0:
        h = pts[1] - pts[0]
        dW = W.val(pts[0]) - W.val(pts[1])
        hh = I(h) * isqrt_iv(I(h))
        if lower:
            Y[1] = _dn(dW - (gam * TWO3 * isqrt_iv(I(2 * M1)) * hh).hi)
        else:
            Y[1] = _up(dW - (gam * TWO3 * isqrt_iv(I(2 * c1)) * hh).lo)
        Bl[0] = Fr(0)
        i0 = 1
    for i in range(i0, n):
        a, b = pts[i], pts[i + 1]
        h = b - a
        y = Y[i]
        Wa = W.val(a)
        dW = Wa - W.val(b)
        Wc = W.rng(a, b)
        Bhi = _up(y + max(Fr(0), Wa - Wc.lo))
        Blo = _dn(y - max(Fr(0), Wc.hi - Wa) - (gam * h * isqrt_iv(I(2 * max(Bhi, Fr(0))))).hi)
        Bl[i] = Blo
        second = (Blo > 0) and not W.kink_inside(a, b)
        if second:
            gmin = isqrt_iv(I(2 * Blo)).lo
            Wdr, Wddr = Wd.rng(a, b), Wdd.rng(a, b)
            Gm = max(abs(Wdr.lo), abs(Wdr.hi)) + gam * isqrt_iv(I(2 * Bhi)).hi
            Wddm = max(abs(Wddr.lo), abs(Wddr.hi))
            M2 = _up((Wddm + gam * Gm / gmin) / gmin + Gm * Gm / gmin ** 3)    # bound on |g''|, g = sqrt(2y)
        if lower:
            if y <= 0 or Blo <= 0:
                return Y[:i + 1], Bl[:i + 1], i
            IU = (I(h) * isqrt_iv(I(2 * Bhi))).hi
            if second:
                ynu = _up(y + dW - gam * h * gmin)
                if ynu > 0:
                    IU = min(IU, _up(h * (sqrt_up(2 * y) + sqrt_up(2 * ynu)) / 2 + h ** 3 * M2 / 12))
            Y[i + 1] = _dn(y + dW - gam * IU)
        else:
            IL = Fr(0)
            if Blo > 0:
                IL = (I(h) * isqrt_iv(I(2 * Blo))).lo
                if second:
                    ynl = _dn(y + dW - gam * h * isqrt_iv(I(2 * Bhi)).hi)
                    IL = max(IL, _dn(h * (sqrt_dn(2 * y) + sqrt_dn(2 * ynl)) / 2 - h ** 3 * M2 / 12))
            Y[i + 1] = _up(y + dW - gam * IL)
            if Y[i + 1] < 0:
                return Y[:i + 2], Bl[:i + 1], i + 1
    return Y, Bl, n


def swing(W, w_lo, w_hi, end, gam, ncell=1500, mode="turn"):
    """tq:lem:onestep for every right swing from rest at some w in [w_lo, w_hi].
    mode 'turn': returns the turning interval and a time bound; mode 'reach': certifies reaching 'end'."""
    gam = Fr(gam)
    w_lo, w_hi, end = Fr(w_lo), Fr(w_hi), Fr(end)
    Wd = W.deriv()
    Wdd = Wd.deriv()
    assert w_lo <= w_hi < end
    t0, U0 = Fr(0), Fr(0)
    if w_hi > w_lo:
        d = w_hi - w_lo
        r = Wd.rng(w_lo, w_hi)
        assert r.hi < 0, "W' not negative on the start interval"
        c0 = I(-r.hi) - gam * TWO3 * isqrt_iv(I(2 * (-r.lo) * d))
        assert c0.lo > 0
        t0 = sqrt_up(_up(2 * d / c0.lo))
        U0 = _up(W.val(w_lo) - W.val(w_hi))
    h = (end - w_hi) / ncell
    pts = [w_hi + i * h for i in range(ncell + 1)]
    r = Wd.rng(pts[0], pts[1])
    assert r.hi < 0, "first cell"
    m1, M1 = -r.hi, -r.lo
    c1 = I(m1) - gam * TWO3 * isqrt_iv(I(2 * M1 * h))
    assert c1.lo > 0, "first cell"
    t1 = sqrt_up(_up(2 * h / c1.lo))
    YL, BL, last = march(W, Wd, Wdd, pts, gam, 0, True, c1.lo, M1)
    pre = [Fr(0)] * (last + 1)
    for i in range(1, last):
        pre[i + 1] = _up(pre[i] + h / isqrt_iv(I(2 * BL[i])).lo)
    if mode == "reach":
        assert last == ncell and YL[ncell] > 0, "reach not certified"
        return dict(time=_up(t0 + t1 + pre[ncell]))
    k_last = last
    while k_last >= 1 and not (YL[k_last] is not None and YL[k_last] > 0):
        k_last -= 1
    YU, BU, jst = march(W, Wd, Wdd, pts, gam, U0, False, c1.lo, M1)
    assert YU[jst] < 0, "upper bound did not close"
    best = None
    k = k_last
    while k >= 2:
        rr = Wd.rng(pts[k], pts[jst])
        if rr.lo <= 0:
            break
        tk = _up(pre[k] + sqrt_up(2 * YU[k]) / rr.lo)
        if best is None or tk < best:
            best = tk
        k -= 1
    assert best is not None, "W' not positive on the stopping region"
    return dict(turn=(pts[k_last], pts[jst]), time=_up(t0 + t1 + best))


def protocol(Fc, plan, gam=1, ncell=1500, name=""):
    """Start from rest at q = 1; phases L (force -Fc chi_A'), R (force +Fc chi_A'), switched at the
    turning points; the last phase is a 'reach' phase.  Returns the time bound."""
    UL, UR = potentials(Fc)
    a = b = Fr(1)
    T = Fr(0)
    log = []
    for dirn, endq, mode in plan:
        if dirn == "L":
            res = swing(UL.refl(), -b, -a, -Fr(endq), gam, ncell, mode)
            if mode == "turn":
                a, b = -res["turn"][1], -res["turn"][0]
                assert a > 0
        else:
            res = swing(UR, a, b, Fr(endq), gam, ncell, mode)
            if mode == "turn":
                a, b = res["turn"]
                assert b < 2
        T = _up(T + res["time"])
        log.append("%s:%s" % (dirn, ("[%.5f,%.5f]" % (float(a), float(b))) if mode == "turn" else "reach " + endq)
                   + " t<=%.4f" % float(res["time"]))
    print("  %s: %s; total time <= %.4f" % (name, "  ".join(log), float(T)))
    return T


# ---------------------------------------------------------------- polygons (tq:lem:poly-one, tq:lem:fs-polygons)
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


# ---------------------------------------------------------------- constants of tq:sec:constants
DBAR, MBAR, XSAT = Fr(145, 128), Fr(1305, 1024), Fr(9, 8)
SQ2, SQ3, SQ6, EUL = isqrt_iv(I(2)), isqrt_iv(I(3)), isqrt_iv(I(6)), iexp(Fr(1))
C0 = I(8) / (3 * SQ3)
BOX = [(Fr(89, 100), Fr(-29, 100)), (Fr(89, 100), Fr(29, 100)), (Fr(101, 100), Fr(-29, 100)), (Fr(101, 100), Fr(29, 100))]


def published_consts(kappa, sk=None):
    """a_q, P_S', Q_r, F_A = 3 kappa Dbar Q_r at coupling kappa: published frictions, gamma_3 = 4 sqrt 2,
    N_0 = sqrt(kappa)/200, gbar = kappa/100, chi_A, theta = 1."""
    kappa = Fr(kappa)
    sk = isqrt_iv(I(kappa)) if sk is None else I(sk)
    N0, gb = sk / 200, I(kappa) / 100
    g3, nu3 = 4 * SQ2, 2 * SQ2
    aq = 1 + (gb + nu3 * N0) / 8 + N0 / nu3 + Fr(1, 200)
    Vaq = 4 * aq * (aq * aq - 1)
    c0p = I(max(C0.lo, Vaq.lo), max(C0.hi, Vaq.hi))
    PSp = (c0p + gb) / g3 + Fr(1, 200) + N0
    Mp = MBAR + Fr(1, 100)
    assert lt(aq, Mp)
    inner = PSp - sk * (Mp - aq)
    assert inner.lo > 0
    Qr = Mp + inner / (EUL * sk) + Fr(1, 100)
    return dict(N0=N0, gb=gb, aq=aq, PSp=PSp, Qr=Qr, FA=3 * kappa * DBAR * Qr)


def check_piece(ga, gbnd, kb, nv, sk=None, infl=(0.004, 0.006, 0.0025, 0.003)):
    ga, gbnd, kb = Fr(ga), Fr(gbnd), Fr(kb)
    C = published_consts(kb, sk)
    FAu = _up(C["FA"].hi)
    N = max(gbnd / 400, C["N0"].hi)
    gbar = max(gbnd * gbnd / 400, C["gb"].hi)
    P = build_polygon(float(ga) * (1 - infl[0]), float(N) + infl[2], float(FAu) * (1 + infl[1]) + 0.002,
                      float(gbar) + infl[3], True, nv)
    r = check_polygon(P, (ga, gbnd), N, FAu, gbar, True, BOX)
    return len(P), FAu, N, gbar, r


def sig(x, k=5, up=True):
    x = float(x)
    e = 10 ** (math.floor(math.log10(abs(x))) - k + 1)
    return (math.ceil(x / e) if up else math.floor(x / e)) * e


# ---------------------------------------------------------------- numerics (item 2 of sec:open-tq; no proof uses them)
def numerics():
    def run(F0, shaped, T=150, ds=2e-3):
        def acc(q, u, s):
            return -u + 4 * q - 4 * q ** 3 + s * F0 * (chid_f(q) if shaped else 1.0)
        q, u, t, qmin = 1.0, 0.0, 0.0, 9.0
        while t < T:
            s = 1 if u > 0 else -1
            k1 = (u, acc(q, u, s)); k2 = (u + ds / 2 * k1[1], acc(q + ds / 2 * k1[0], u + ds / 2 * k1[1], s))
            k3 = (u + ds / 2 * k2[1], acc(q + ds / 2 * k2[0], u + ds / 2 * k2[1], s))
            k4 = (u + ds * k3[1], acc(q + ds * k3[0], u + ds * k3[1], s))
            q += ds / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]); u += ds / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
            t += ds
            if q < 0:
                return None
            if t > T - 20:
                qmin = min(qmin, q)
        return qmin
    target = (math.sqrt(145) - 8) / 9
    for shaped, lo, hi, crit in ((False, 0.8, 1.2, 0.0), (True, 0.9, 1.2, 0.0), (True, 1.0, 1.08, target)):
        for _ in range(14):
            m = (lo + hi) / 2
            r = run(m, shaped)
            if r is None or r < max(crit, 1e-9):
                hi = m
            else:
                lo = m
        print("  %s force, cycle %s: threshold in [%.4f, %.4f]" % ("shaped" if shaped else "constant",
              "dips below (sqrt145-8)/9" if crit else "escapes", lo, hi))


# ---------------------------------------------------------------- main
def main():
    t_start = time.time()
    kap = Fr(1, 4)
    # ---- tq:lem:force-quarter: the back-action amplitude at kappa = 1/4 and the move-step length
    print("tq:lem:force-quarter (kappa = 1/4, published frictions, chi_A, theta = 1)")
    PS0 = 2 / (3 * SQ6) + Fr(1, 200)          # c_0/gamma_3 + 1/200
    aq0 = Fr(201, 200)
    Mp0 = MBAR
    Qinf = Mp0 + (2 / EUL) * (PS0 - (Mp0 - aq0) / 2)
    Finf = 3 * kap * DBAR * Qinf
    assert lt(C0 / (4 * SQ2), PS0) and lt(Fr(117, 100), Finf)
    floorM = I(3 * kap * DBAR * MBAR)
    assert lt(Fr(27, 25), floorM)
    C = published_consts(kap, Fr(1, 2))
    Ftab = 3 * kap * DBAR * C["Qr"] + C["gb"]
    print("  Q_r >= %.5f, F >= 3 kappa Dbar Q_r >= %.5f > 117/100; 3 kappa Dbar Mbar = %.5f > 27/25;"
          " at N_0 = 1/400, gbar = 1/400: F = %.4f" % (sig(Qinf.lo, up=False), sig(Finf.lo, up=False),
                                                        sig(floorM.lo, up=False), float(Ftab.hi)))
    th15 = (1 + Fr(15, 2)) * iexp(Fr(-15, 2))
    assert lt(Fr(1, 100), th15 * (aq0 + MBAR + 2 * PS0))
    print("  (M1): theta(15) (a_q + Mbar + P_S'/lambda_-) >= %.5f > 1/100, so tau_M > 15" % sig((th15 * (aq0 + MBAR + 2 * PS0)).lo, up=False))
    for b in (-XSAT, Fr(11, 25)):
        assert (-XSAT + 2 * b + XSAT * b * b) / 2 < 0
    print("  M(-X,b,b) < 0 at b = -9/8 and b = 11/25 (convex in b)")
    C8 = published_consts(Fr(1, 8))
    assert C8["aq"].hi < Fr(10065, 10000) and C8["PSp"].hi < Fr(2792, 10000)
    print("  tq:lem:fs-constants: a_q(1/8) < 1.0065, P_S'(1/8) < 0.2792")
    # ---- tq:prop:expel, tq:prop:dip: swing certificates
    print("tq:prop:expel, tq:prop:dip (swings at gamma = 1)")
    T1 = protocol(Fr(117, 100), [("L", "0.62", "turn"), ("R", "1.32", "turn"), ("L", "0.36", "turn"),
                                 ("R", "1.38", "turn"), ("L", "0", "reach")], name="tq:prop:expel, Fc = 117/100")
    assert T1 <= Fr(917, 100) and T1 < 15
    T2 = protocol(Fr(27, 25), [("L", "0.66", "turn"), ("R", "1.30", "turn"), ("L", "0.45", "turn"),
                               ("R", "1.36", "turn"), ("L", "0.44", "reach")], name="tq:prop:dip, Fc = 27/25")
    assert T2 <= Fr(712, 100) and T2 < 15
    # ---- tq:lem:poly-one: polygons at gamma = 1
    print("tq:lem:poly-one (polygons at gamma = 1, |eta| <= 1/400)")
    Pc = build_polygon(0.995, 0.007, 0.88, 0.0, False, 3600)
    rc = check_polygon(Pc, (1,), Fr(1, 400), Fr(87, 100), 0, False, BOX)
    print("  Pi_c: %d vertices, |f| <= 87/100: q in [%.4f, %.4f], u in [%.4f, %.4f]" % ((len(Pc),) + tuple(float(x) for x in rc)))
    PA = build_polygon(0.998, 0.005, 1.066, 0.006, True, 3200)
    rA = check_polygon(PA, (1,), Fr(1, 400), Fr(53, 50), Fr(1, 400), True, BOX)
    print("  Pi_A: %d vertices, |f| <= (53/50) chi_A'(q) + 1/400: q in [%.4f, %.4f], u in [%.4f, %.4f]" % ((len(PA),) + tuple(float(x) for x in rA)))
    # ---- tq:lem:fs-polygons: the published schedule for kappa <= 1/8
    print("tq:lem:fs-polygons (published schedule, polygons for 0.089 <= gamma_1 <= 0.708)")
    d0 = MBAR + Fr(1, 100) - aq0
    assert (PS0 / (2 * d0)).lo ** 2 > Fr(1, 8)                 # tq:lem:fs-constants: s P - s^2 d increasing
    assert lt(Fr(1, 2) * SQ2 / 2 * d0, PS0)                    # P_S' - sqrt(kappa) d > 0 for kappa <= 1/8
    print("  tq:lem:fs-constants: P^0/(2 d^0) = %.4f > 8^(-1/2)" % float((PS0 / (2 * d0)).lo))
    PIECES = [("0.686", "0.708", "1/8", 3000), ("0.648", "0.686", None, 3000), ("0.582", "0.648", None, 3000),
              ("0.48", "0.582", None, 3000), ("0.344", "0.48", None, 6000), ("0.202", "0.344", None, 6000),
              ("0.094", "0.202", None, 6000), ("0.089", "0.094", None, 3000)]
    assert Fr("0.708") ** 2 >= 4 * Fr(1, 8) and Fr("0.089") ** 2 <= 4 * Fr(1, 500)
    for j in range(len(PIECES) - 1):
        assert PIECES[j][0] == PIECES[j + 1][1]
    for ga, gbs, kb, nv in PIECES:
        gbF = Fr(gbs)
        if kb is None:
            n, FAu, N, gbar, r = check_piece(ga, gbs, gbF * gbF / 4, nv, sk=gbF / 2)
        else:
            n, FAu, N, gbar, r = check_piece(ga, gbs, kb, nv)
        assert r[0] >= Fr(54, 100) and r[1] <= Fr(146, 100)
        print("  gamma_1 in [%s, %s]: %d vertices, F_A <= %.5f, N <= %.6f, gbar <= %.6f; q in [%.4f, %.4f], u in [%.3f, %.3f]"
              % (ga, gbs, n, float(FAu), float(N), float(gbar), *[float(x) for x in r]))
    # ---- tq:tab:fs: the other hypotheses at kappa = 1/8 (check_sharp.py)
    print("tq:tab:fs (hypotheses other than the hold at kappa = 1/8, by check_sharp.evaluate)")
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.environ.get("CHECK_SHARP_DIR", here))
    import check_sharp as CS
    kappa = Fr(1, 8)
    sk = CS.isq(kappa)
    for quartic, tM, tR, split in ((False, 26, 140, [23, 3, Fr(5, 4), Fr(19, 2)]), (True, 52, 175, [13, 3, Fr(5, 4), Fr(19, 2)])):
        row = dict(name="P5" if not quartic else "QP5", kappa=kappa, theta=Fr(1), chi=CS.ChiPoly(Fr(1, 4)), g1=2 * sk,
                   g2=2 * sk, g3=CS.SQ32, critical=True, N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa, nuL=Fr(3, 4),
                   lamB=Fr(1, 2), hold=("lyap", Fr(23, 50)), g1_barrier=Fr(9, 10), cw=Fr(3, 100), qrel=Fr(7, 5),
                   g0=Fr(1, 50), tauM=Fr(tM), tauR=Fr(tR), split=[Fr(x) for x in split])
        if quartic:
            row.update(pin="quartic", lc=3, pcat_lb="43/100000")
        else:
            row.update(Qc=Fr(2))
        Cs, chk = CS.evaluate(row)
        skipped = [lab for lab, ok in chk if lab.startswith(("(H1')", "(H2')", "(H3')"))]
        bad = [lab for lab, ok in chk if not ok and lab not in skipped]
        assert len(skipped) == 3 and not bad, bad
        assert Cs["F"].hi < Fr(632, 1000)
        assert Cs["qmh"].lo <= Fr(27, 50) <= Cs["qmh"].hi and Cs["qph"].lo <= Fr(73, 50) <= Cs["qph"].hi
        print("  %s: %d conditions verified (the three (H') conditions of tq:lem:anyfriction replaced by tq:lem:fs-polygons);"
              " F = %.5f, T_min = %.5f, tau_M = %d, tau_R = %d" % (row["name"], len(chk) - 3, float(Cs["F"].hi),
                                                                    float(Cs["Tmin"].lo), tM, tR))
    print("ALL CHECKS PASSED (%.0f s)" % (time.time() - t_start))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "numerics":
        numerics()
    else:
        main()
