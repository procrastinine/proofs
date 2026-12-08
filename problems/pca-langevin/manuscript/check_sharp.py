#!/usr/bin/env python3
"""Checks for the manuscript's theorems tq:thm:capped and tq:thm:quartic (tq:..., sec:... are LaTeX labels of majority-vote-memory.tex).

  python3 check_sharp.py          verify the hypotheses of tq:thm:capped for the rows of tq:tab:capped, tq:tab:published
                                  and the hypotheses of tq:thm:quartic (exact quartic pin) for the rows
                                  of tq:tab:quartic; both for the rows of tq:tab:flat (interpolations chi_5,
                                  chi_7 that are flat at the wells); all with exact rational
                                  interval arithmetic (outward rounding); print the constants
  python3 check_sharp.py sanity   floating-point sanity tests of the identities and lemmas
                                  (random sampling and RK4 runs; these are not used in any proof)

Interval arithmetic: every number is an interval [lo, hi] with rational endpoints
(fractions.Fraction); after each operation the endpoints are rounded outward to multiples of
2^-96.  sqrt, exp, log, sin, cos and pi are enclosed by series with explicit remainder bounds.
An inequality a < b is accepted only if a.hi < b.lo.  No floating-point number enters a check;
floats are used only to print.
"""
import sys, math
from fractions import Fraction as Fr
from math import isqrt

P = 96
SC = 1 << P


def _dn(x):
    return Fr((x.numerator * SC) // x.denominator, SC)


def _up(x):
    return Fr(-((-x.numerator * SC) // x.denominator), SC)


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if isinstance(lo, float) or isinstance(hi, float):
            raise TypeError("no floats in interval arithmetic")
        self.lo = Fr(lo)
        self.hi = Fr(lo if hi is None else hi)
        assert self.lo <= self.hi

    @staticmethod
    def of(x):
        return x if isinstance(x, Iv) else Iv(x)

    def __add__(a, b):
        b = Iv.of(b)
        return Iv(_dn(a.lo + b.lo), _up(a.hi + b.hi))

    __radd__ = __add__

    def __neg__(a):
        return Iv(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-Iv.of(b))

    def __rsub__(a, b):
        return Iv.of(b) + (-a)

    def __mul__(a, b):
        b = Iv.of(b)
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return Iv(_dn(min(p)), _up(max(p)))

    __rmul__ = __mul__

    def inv(a):
        assert a.lo > 0 or a.hi < 0, "division by an interval containing 0"
        return Iv(_dn(1 / a.hi), _up(1 / a.lo))

    def __truediv__(a, b):
        return a * Iv.of(b).inv()

    def __rtruediv__(a, b):
        return Iv.of(b) * a.inv()

    def __pow__(a, n):
        assert isinstance(n, int) and n >= 0
        r = Iv(1)
        for _ in range(n):
            r = r * a
        return r

    def __float__(a):
        return float((a.lo + a.hi) / 2)

    def width(a):
        return float(a.hi - a.lo)


def lt(a, b):
    return Iv.of(a).hi < Iv.of(b).lo


def le(a, b):
    return Iv.of(a).hi <= Iv.of(b).lo


def imax(*xs):
    xs = [Iv.of(x) for x in xs]
    return Iv(max(x.lo for x in xs), max(x.hi for x in xs))


def imin(*xs):
    xs = [Iv.of(x) for x in xs]
    return Iv(min(x.lo for x in xs), min(x.hi for x in xs))


def pos(x):
    return imax(x, 0)


def isq(a):
    a = Iv.of(a)
    assert a.lo >= 0
    lo = Fr(isqrt((a.lo.numerator * SC * SC) // a.lo.denominator), SC)
    hi = Fr(isqrt(-((-a.hi.numerator * SC * SC) // a.hi.denominator)) + 1, SC)
    return Iv(lo, hi)


def _exp_pt(r):
    k = 0
    while abs(r) > Fr(1, 2) * (1 << k):
        k += 1
    x = Iv(r / (1 << k))
    s = Iv(1)
    t = Iv(1)
    N = 28
    for n in range(1, N + 1):
        t = t * x / n
        s = s + t
    ax = abs(r) / (1 << k)
    rem = 2 * ax ** (N + 1) / math.factorial(N + 1)
    s = s + Iv(-rem, rem)
    for _ in range(k):
        s = s * s
    return s


def iexp(a):
    a = Iv.of(a)
    return Iv(_exp_pt(a.lo).lo, _exp_pt(a.hi).hi)


def _atanh_pt(z):
    zi = Iv(z)
    z2 = zi * zi
    s = Iv(0)
    t = zi
    J = 45
    for j in range(J + 1):
        s = s + t / (2 * j + 1)
        t = t * z2
    rem = abs(z) ** (2 * J + 3) / ((2 * J + 3) * (1 - z * z))
    return s + Iv(-rem, rem)


_LOG2 = None


def _log_pt(r):
    global _LOG2
    if _LOG2 is None:
        _LOG2 = 2 * _atanh_pt(Fr(1, 3))
    assert r > 0
    e = 0
    m = r
    while m > Fr(3, 2):
        m /= 2
        e += 1
    while m < Fr(3, 4):
        m *= 2
        e -= 1
    return 2 * _atanh_pt((m - 1) / (m + 1)) + _LOG2 * e


def ilog(a):
    a = Iv.of(a)
    return Iv(_log_pt(a.lo).lo, _log_pt(a.hi).hi)


def ipow(a, p):
    return iexp(ilog(a) * p)


def _atan_inv(n):
    s = Iv(0)
    J = 60
    for j in range(J + 1):
        s = s + Iv(Fr((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)))
    rem = Fr(1, (2 * J + 3) * n ** (2 * J + 3))
    return s + Iv(-rem, rem)


PI = 16 * _atan_inv(5) - 4 * _atan_inv(239)
E1 = iexp(1)


def _sincos(x, which):
    x = Iv.of(x)
    assert x.lo >= 0 and x.hi <= 2
    s = Iv(0)
    N = 40
    t = Iv(1)
    for n in range(N + 1):
        if n > 0:
            t = t * x / n
        if which == "sin" and n % 2 == 1:
            s = s + (t if n % 4 == 1 else -t)
        if which == "cos" and n % 2 == 0:
            s = s + (t if n % 4 == 0 else -t)
    rem = Fr(2) ** (N + 1) / math.factorial(N + 1)
    return s + Iv(-rem, rem)


# ---------------------------------------------------------------- interpolations
class ChiPoly:
    """chi(q)=q on [-1,1], q-(q-1)^2/(2 eps) on [1,1+eps], 1+eps/2 beyond (odd). chi_A: eps=1/4."""

    def __init__(self, eps):
        self.eps = Fr(eps)
        self.X = Iv(1 + self.eps / 2)
        self.L = Iv(1)
        self.name = "chi_A" if self.eps == Fr(1, 4) else "chi_eps(%s)" % self.eps

    def _pt(self, q):
        a = abs(q)
        if a <= 1:
            v = a
        elif a <= 1 + self.eps:
            v = a - (a - 1) ** 2 / (2 * self.eps)
        else:
            v = 1 + self.eps / 2
        return v if q >= 0 else -v

    def val(self, q):  # chi is nondecreasing
        q = Iv.of(q)
        return Iv(self._pt(q.lo), self._pt(q.hi))

    def dsup(self, qlo, qhi):  # sup of chi' on [qlo,qhi], 0<qlo; chi' is nonincreasing on q>0
        a = Iv.of(qlo).lo
        assert a > 0
        if a <= 1:
            return Iv(1)
        if a <= 1 + self.eps:
            return Iv(1 - (a - 1) / self.eps)
        return Iv(0)


class ChiSin:
    """chi(q)=sin(pi q/2) on [-1,1], sgn q beyond (odd)."""

    def __init__(self):
        self.X = Iv(1)
        self.L = PI / 2
        self.name = "chi_S"

    def val(self, q):
        q = Iv.of(q)
        assert q.lo >= 0

        def pt(a):
            if a >= 1:
                return Iv(1)
            return _sincos(PI * a / 2, "sin")

        return Iv(imax(pt(q.lo), 0).lo, imin(pt(q.hi), 1).hi)

    def dsup(self, qlo, qhi):  # chi'=(pi/2)cos(pi q/2) is decreasing on [0,1], 0 beyond
        a = Iv.of(qlo).lo
        assert a > 0
        if a >= 1:
            return Iv(0)
        return imax(PI / 2 * _sincos(PI * a / 2, "cos"), 0)


class ChiFlat:
    """Interpolations that are flat at the wells (odd; sgn q for |q|>=1):
    n=5: chi_5(q)=(15q-10q^3+3q^5)/8,          chi_5'=(15/8)(1-q^2)^2,  L=15/8,  X=1
    n=7: chi_7(q)=(35q-35q^3+21q^5-5q^7)/16,   chi_7'=(35/16)(1-q^2)^3, L=35/16, X=1
    chi is nondecreasing and chi' is nonincreasing on q>0; all evaluations are exact rationals."""

    def __init__(self, n):
        assert n in (5, 7)
        self.n = n
        self.X = Iv(1)
        self.L = Iv(Fr(15, 8) if n == 5 else Fr(35, 16))
        self.name = "chi_%d" % n

    def _pt(self, q):
        a = min(abs(Fr(q)), Fr(1))
        if self.n == 5:
            v = (15 * a - 10 * a ** 3 + 3 * a ** 5) / 8
        else:
            v = (35 * a - 35 * a ** 3 + 21 * a ** 5 - 5 * a ** 7) / 16
        return v if q >= 0 else -v

    def val(self, q):  # chi is nondecreasing
        q = Iv.of(q)
        return Iv(self._pt(q.lo), self._pt(q.hi))

    def dsup(self, qlo, qhi):  # sup of chi' on [qlo,qhi], 0<qlo; chi' is nonincreasing on q>0
        a = Iv.of(qlo).lo
        assert a > 0
        if a >= 1:
            return Iv(0)
        return Iv((Fr(15, 8) if self.n == 5 else Fr(35, 16)) * (1 - a * a) ** (2 if self.n == 5 else 3))


def Vp(q):
    return 4 * q * (q * q - 1)


def theta_fn(lam, tau):
    return (1 + lam * tau) * iexp(-(lam * tau))


# ---------------------------------------------------------------- constants and hypotheses
def evaluate(row):
    """Returns (constants dict, list of (label, bool)) for one parameter set.  All checks are
    interval-certain."""
    C = {}
    chk = []

    def need(label, cond):
        chk.append((label, bool(cond)))

    kappa = Iv(row["kappa"])
    theta = Iv(row["theta"])
    chi = row["chi"]
    g1, g2, g3 = row["g1"], row["g2"], row["g3"]
    quartic = row.get("pin") == "quartic"   # the exact quartic pin (tq:thm:quartic); otherwise the capped pin
    Qc = None if quartic else Iv(row["Qc"])
    N0 = Iv.of(row["N0"])
    gbar = Iv.of(row["gbar"])
    nuL = Iv(row["nuL"])
    lamB = Iv(row["lamB"])
    X, L = chi.X, chi.L
    Mbar = (X + X ** 3) / 2
    Dbar = (1 + X * X) / 2
    crit = row.get("critical", False)
    if crit:
        lam_m = lam_p = isq(kappa)
    else:
        disc = isq(g2 * g2 - 4 * kappa)
        lam_m = (g2 - disc) / 2
        lam_p = (g2 + disc) / 2
    rho = g2 * N0 / kappa
    need("(1.1) kappa<=1/4, gamma_2>=2 sqrt kappa", le(kappa, Fr(1, 4)) and (crit or le(4 * kappa, g2 * g2)))
    need("(N) rho_N<=1/80, N_0<=1/80, gbar<=kappa/40",
         le(rho, Fr(1, 80)) and le(N0, Fr(1, 80)) and le(gbar, kappa / 40))
    if quartic:
        # ---- constants of tq:sec:quartic-statements for the quartic pin, with the present N_0, gbar
        lc = row["lc"]
        assert isinstance(lc, int) and lc >= 1
        lamP = imin(g1, g3, 1) / 8
        Psi = 4096

        def CP(g, N, F):
            return lamP * (4 + lamP * g) ** 2 / 8 + 216 * N ** 4 / lamP ** 3 \
                + Fr(3, 4) * ipow(4 * N + lamP * F, Fr(4, 3)) / ipow(2 * lamP, Fr(1, 3)) \
                + 2 * F * F / g + 2 * lamP ** 2 * N * N / g

        Cg3 = CP(g3, N0, gbar)
        Gs = Fr(20, 19) * (Fr(1205, 1000) + 11 * N0 * N0 + Fr(1155, 1000) * Cg3 / lamP)

        def qP(G):
            return isq(isq(2 * G + Fr(208, 100)))

        def pP(G):
            return lamP * qP(G) + isq(lamP ** 2 * qP(G) ** 2 + 2 * G)

        Qsh = qP(Psi * Gs) + pP(Psi * Gs) / g2 + Mbar + Fr(3, 80)
        Fsh = 3 * kappa * Dbar * L * (Qsh + Mbar) + gbar
        BX = Fr(3, 4) * (Mbar / 2 + Fr(1, 8)) ** 2 + (Mbar + Fr(1, 20)) ** 4
        Cg1 = CP(g1, N0, Fsh)
        Gc = Psi ** (lc - 1) * Gs
        Sc = 1 + qP(Gc) + pP(Gc) / lam_m
        vs = imin(Fr(1, 80), 1 / (10 * lam_p))
    else:
        # ---- cited constants (tangent parabola beyond Q_c: k_-=k_+=4(Q_c^2-1))
        k = 4 * (Qc * Qc - 1)
        K = imax(4, k)
        ck = k / 2 + k * k / 16
        lamc = imin(imin(g1, g3) / 8, k / (4 * imax(g1, g3)))
        mu = Fr(16, 17) * lamc * k / K

        def Cc(g, N, F):
            return lamc * (4 + k) ** 2 / 16 + 2 * K * K * N * N / (lamc * k) + 2 * F * F * (1 / g + lamc / k) + 2 * lamc ** 2 * N * N / g

        Cg3 = Cc(g3, N0, gbar)
        Gs = Fr(20, 19) * (Fr(11, 10) + ck / 10 + 11 * N0 * N0 + Fr(1155, 1000) * Cg3 / mu)

        def qc(G):
            return 2 * isq((G + ck) / k)

        def pc(G):
            return lamc * qc(G) + isq(lamc ** 2 * qc(G) ** 2 + 2 * G)

        Qsh = qc(64 * Gs) + pc(64 * Gs) / g2 + Mbar + Fr(3, 80)
        Fsh = 3 * kappa * Dbar * L * (Qsh + Mbar) + gbar
        Xsh = qc(64 * Gs) + pc(64 * Gs) / lam_m
        Bc = Fr(3, 2) * (Mbar / 2 + Fr(1, 40)) ** 2 + Fr(17, 16) * K * (Mbar + Fr(3, 80)) ** 2
        Cg1 = Cc(g1, N0, Fsh)
    # ---- relax stage
    nu3 = g3 / 2
    qm = isq((4 + nu3 * nu3) / 12)
    aw = 8 * qm ** 3 / (nu3 * nu3)
    kL = nuL * (g3 - nuL)
    varpi = (gbar + nuL * N0) ** 2 / (2 * g3) + 27 * N0 ** 4 / nuL ** 3 \
        + Fr(3, 4) * ipow((4 + kL) * N0, Fr(4, 3)) / ipow(4 * nuL, Fr(1, 3))
    eL = varpi / nuL + Fr(1, 100)
    if quartic:
        Lcap = None
        need("(L1q) nu_L<=gamma_3/4", le(4 * nuL, g3))
    else:
        Lcap = Qc ** 4 - (2 + kL / 2) * Qc ** 2
        need("(L1) nu_L<=gamma_3/4, kappa_L<=k_-, kappa_L<4(Q_c^2-1)", le(4 * nuL, g3) and le(kL, k) and lt(kL, 4 * (Qc * Qc - 1)))
        need("(L2) e_L<L_cap", lt(eL, Lcap))
        need("(L3) (K+kappa_L)N_0 Q_c<=nu_L L_cap and (K+kappa_L)N_0<=nu_L Q_c(4Q_c^2-4-kappa_L)",
             le((K + kL) * N0 * Qc, nuL * Lcap) and le((K + kL) * N0, nuL * Qc * (4 * Qc * Qc - 4 - kL)))
    hk = 2 + kL / 2
    q2 = isq((hk + isq(hk * hk + 4 * eL)) / 2)
    w2 = isq(2 * eL + hk * hk / 2)
    need("(L4) q_2<=2 q_m", le(q2, 2 * qm))
    u2 = w2 + nuL * q2
    c2 = (w2 + (nu3 - nuL) * q2) / nu3
    abar = aw + (gbar + nu3 * N0) / (nu3 * nu3)
    aq = abar + N0 / nu3 + Fr(1, 200)
    c0 = 8 / (3 * isq(3))
    c0p = imax(c0, Vp(aq))
    PS = (c0p + gbar) / g3 + Fr(1, 200)
    PSp = PS + N0
    need("(L5) a_q<=5/4, P_S'<=1, a_q>=1/sqrt3", le(aq, Fr(5, 4)) and le(PSp, 1) and le(3, 3 * aq * aq * 3))
    # ---- reader
    if crit:
        bstar = 1 / (E1 * lam_m)
    elif row.get("bstar_simple", False):
        bstar = 1 / g2
    else:
        bstar = iexp(ilog(lam_m / lam_p) * (lam_p / (lam_p - lam_m))) / lam_m
    Mp = Mbar + gbar / kappa
    dpos = pos(Mp - aq)
    Qr0 = imax(aq, Mp) + bstar * PSp + rho
    Qr = imax(aq, Mp) + bstar * pos(PSp - lam_m * dpos) + rho
    if row.get("unrefined", False):
        Qr = Qr0
    R = Qr + (1 - theta) * Mbar
    # ---- hold
    mode = row["hold"][0]
    gG_ = Iv(row["g1_barrier"])
    qG = gG_ - N0 / nu3
    if mode == "par":
        qmn, qpl = Iv(row["hold"][1]), Iv(row["hold"][2])
        nu1 = g1 / 2
        k1 = nu1 * nu1
        qmh = qmn - N0 / nu1
        qph = qpl + N0 / nu1
    else:
        A = Iv(row["hold"][1])
        qmh = 1 - A
        qph = 1 + A
    LH = imin(chi.dsup(qmh, qph), L)
    F = 3 * kappa * Dbar * LH * R + gbar
    if quartic:
        need("hold interval: 0 < q^_- < 1 < q^_+", lt(0, qmh) and lt(qmh, 1) and lt(1, qph))
    else:
        need("hold interval: 0 < q^_- < 1 < q^_+ <= Q_c (strictly below Q_c for (Hb))",
             lt(0, qmh) and lt(qmh, 1) and lt(1, qph) and le(qph, Qc) and (mode == "par" or lt(qph, Qc)))
    if mode == "par":
        Fp = F + nu1 * N0
        qk = isq((4 + k1) / 12)

        def h1(q):
            return -Vp(q) + k1 * (q - qmn)

        need("(H1) h_1(q^_-)>F+nu_1 N_0", lt(Fp, h1(qmh)))
        need("(H2) h_1(q^_+)>F+nu_1 N_0", lt(Fp, h1(qph)))
        need("(H3) k_1 q_+-8 q_k^3>F+nu_1 N_0", lt(Fp, k1 * qpl - 8 * qk ** 3))
        need("(H4) q_G>=q_-+P_S'/nu_1 and q_+>=a_q+P_S'/nu_1", le(qmn + PSp / nu1, qG) and le(aq + PSp / nu1, qpl))
        C["hold_margin"] = imin(h1(qmh), h1(qph), k1 * qpl - 8 * qk ** 3) - Fp
    else:
        mA = (2 - A) ** 2 - g1 * g1 / 8
        xG = imax(1 - qG, aq - 1)
        lG = (PSp + g1 * xG / 2) ** 2 / 2 + (2 + xG) ** 2 * xG ** 2
        lhs = (F + g1 * N0 / 2) / isq(2) + 2 * (1 + A) * (2 + A) * N0 / isq(mA)
        rhs = g1 / 2 * isq(mA) * A * (1 - 2 * A / mA)
        need("(H1') A<=1/2, m_A>0", le(A, Fr(1, 2)) and lt(0, mA))
        need("(H2') x_G<=A, l_G<=m_A A^2", le(xG, A) and le(lG, mA * A * A))
        need("(H3') small-friction tolerance", lt(lhs, rhs))
        C["hold_margin"] = rhs - lhs
        C.update(hb_lhs=lhs, hb_rhs=rhs, lG=lG, mAA2=mA * A * A)
    # ---- target
    bm = chi.val(qmh)
    bp = chi.val(qph)

    def Mf(a, b, c):
        return (a + b + c - a * b * c) / 2

    Tmin = imin(*[Mf(a, b, c) for a in (-X, X) for b in (bm, bp) for c in (bm, bp)])
    # ---- write
    qw = Tmin - Fr(1, 100) - rho - gbar / kappa
    uw = Fr(1, 100) + N0 + (kappa * (Mbar - Tmin) + 2 * gbar) / g2
    qwp = Mp + rho + Fr(1, 100)
    cw = Iv(row["cw"])
    qrel = Iv(row["qrel"])
    g0 = Iv(row["g0"])
    need("(W1) 0<c_w<=q_w-u_w/nu_3, q_rel>=q_w^+ + u_w/nu_3", lt(N0 / nu3, cw) and le(cw, qw - uw / nu3) and le(qwp + uw / nu3, qrel))

    def h3(q, c):
        return -Vp(q) + nu3 * nu3 * (q - c)

    pert3 = gbar + nu3 * N0
    need("(W2) relax parallelogram of the written oscillator",
         lt(pert3, h3(cw - N0 / nu3, cw)) and lt(pert3, h3(qrel + N0 / nu3, cw))
         and lt(pert3, nu3 * nu3 * qrel - 8 * qm ** 3) and (quartic or le(qrel + N0 / nu3, Qc)))
    need("(B0) 0<g_0<=(c_w-2N_0/nu_3)/(1+lambda_B/nu_3), g_0<g_1<=q_m",
         lt(0, g0) and le(g0 * (1 + lamB / nu3), cw - 2 * N0 / nu3) and lt(g0, gG_) and le(gG_, qm) and le(gG_, 1))
    slack = 4 - lamB * g3 - lamB * lamB

    def psi(q):
        return q + 4 * q * (1 - q * q) / (nu3 * nu3)

    need("(B1) psi>=psi(g_1) on [g_1,a_q]", (le(aq, qm) and le(gG_, aq)) or le(psi(gG_), psi(aq)))
    need("(B2) barrier slack", lt(0, slack) and le(2 * nu3 * N0 + gbar, slack * imin(g0 * (1 - g0 * g0), gG_ * (1 - gG_ * gG_))))
    qtop = aq + PS / nu3
    need("(B3) persistence parallelogram",
         lt(pert3, h3(gG_ - N0 / nu3, gG_)) and lt(pert3, h3(qtop + N0 / nu3, gG_))
         and lt(pert3, nu3 * nu3 * qtop - 8 * qm ** 3) and (quartic or le(qtop + N0 / nu3, Qc)) and lt(0, qG))
    # ---- durations
    tM, tR = Iv(row["tauM"]), Iv(row["tauR"])
    t1, s2, r3, sB = (Iv(x) for x in row["split"])
    thM = theta_fn(lam_m, tM)
    need("(M1) theta(tau_M)(a_q+Mbar+P_S'/lambda_-)<=min(1/100,1/(100 lambda_+))",
         le(thM * (aq + Mbar + PSp / lam_m), imin(Fr(1, 100), 1 / (100 * lam_p))))
    if quartic:
        def Vq(q):
            return (q * q - 1) ** 2

        GK = 1 + Cg1 / lamP + Psi * Gs          # Gamma_Q
        LamK = imax((pP(GK) + nuL * qP(GK)) ** 2 / 2 + Vq(qP(GK)),
                    (uw + nuL * qwp) ** 2 / 2 + imax(1, Vq(qwp)))   # Lambda_Q
        need("(P D1) theta(tau_M) S_c<=varsigma", le(thM * Sc, vs))
        need("(P D3)", le(iexp(-(lamP * tR)) * imax(Cg1, lamP * BX), Cg3 / 20))
        need("(P D4)", le(Fr(11, 10) * Psi * iexp(-(lamP * (tM + tR))), Fr(1, 20)))
        need("(R2q) exp(-2 nu_L t_1)(Lambda_Q-1)<=1/100", le(iexp(-(2 * nuL * t1)) * (LamK - 1), Fr(1, 100)))
    else:
        GK = 1 + Cg1 / mu + 64 * Gs
        LamK = imax((pc(GK) + nuL * qc(GK)) ** 2 / 2 + 1 + K / 2 * qc(GK) ** 2,
                    (uw + nuL * qwp) ** 2 / 2 + 1 + K / 2 * qwp ** 2)
        need("(D5c)", le(Fr(11, 10) * thM ** 2 * Xsh ** 2 * (Fr(3, 2) * lam_p ** 2 + Fr(17, 16) * K), Gs / 20))
        need("(D3c)", le(iexp(-(mu * tR)) * imax(Cg1, mu * Bc), Cg3 / 20))
        need("(D4c)", le(Fr(11, 10) * 64 * iexp(-(mu * (tM + tR))), Fr(1, 20)))
        need("(R2) exp(-nu_L t_1)(Lambda_K-1)<=1/100", le(iexp(-(nuL * t1)) * (LamK - 1), Fr(1, 100)))
    need("(R1) tau_R>=t_1+s_2+r_3+s_B", le(t1 + s2 + r3 + sB, tR))
    need("(R3) s_2>=1/nu_3, exp(-nu_3 s_2)(q_2+nu_3 c_2 s_2)<=1/200",
         le(1, nu3 * s2) and le(iexp(-(nu3 * s2)) * (q2 + nu3 * c2 * s2), Fr(1, 200)))
    need("(R4) exp(-gamma_3 r_3)u_2<=1/200", le(iexp(-(g3 * r3)) * u2, Fr(1, 200)))
    need("(R5) s_B>=log[(g_0^-2-1)/(g_1^-2-1)]/(2 lambda_B)",
         le(ilog((1 / (g0 * g0) - 1) / (1 / (gG_ * gG_) - 1)), 2 * lamB * sB))
    # monotonicity condition tq:eq:mono of tq:prop:interval (critical damping only)
    if crit:
        need("(Mono) 2 sqrt(kappa)(M'-a_q)_+<=P_S'", le(2 * lam_m * dpos, PSp) or row.get("unrefined", False))
    if quartic:
        cN = N0 * N0 / (2 * E1 * E1)
        C.update(lamP=lamP, BX=BX, Gc=Gc, Sc=Sc, vs=vs, lc=lc, pcat_exp=64 ** (lc - 1) * cN / 2)
        if "pcat_lb" in row:
            need("exponent of p_cat: 64^(l_c-1) c_N/2 >= value stated in tq:tab:quartic", le(Fr(row["pcat_lb"]), C["pcat_exp"]))
    else:
        C.update(mu=mu, Lcap=Lcap, Xsh=Xsh, Bc=Bc, K=K)
    C.update(kappa=kappa, N0=N0, cN=N0 * N0 / (2 * E1 * E1), rho=rho, Gs=Gs, Qsh=Qsh, Fsh=Fsh, GK=GK, LamK=LamK,
             eL=eL, q2=q2, u2=u2, c2=c2, aw=aw, aq=aq, PS=PS, PSp=PSp, bstar=bstar, Qr=Qr, Qr0=Qr0, R=R, LH=LH, F=F,
             qmh=qmh, qph=qph, Tmin=Tmin, qw=qw, uw=uw, cw_max=qw - uw / nu3, qrel_min=qwp + uw / nu3,
             g0_max=(qw - uw / nu3 - 2 * N0 / nu3) / (1 + lamB / nu3), qG=qG, lam_m=lam_m, lam_p=lam_p,
             Cg1=Cg1, Cg3=Cg3, nu3=nu3, g3=g3, thW=imin(Fr(1, 100), 1 / (100 * lam_p)) / (aq + Mbar + PSp / lam_m))
    return C, chk


def suggest(C, row):
    """Floating-point suggestions for the smallest durations (information only)."""
    f = float
    nuL, lamB = float(Fr(row["nuL"])), float(Fr(row["lamB"]))
    nu3 = f(C["nu3"])
    quartic = row.get("pin") == "quartic"
    t1 = math.log((f(C["LamK"]) - 1) * 100) / (2 * nuL if quartic else nuL)
    s = 1 / nu3
    while math.exp(-nu3 * s) * (f(C["q2"]) + nu3 * f(C["c2"]) * s) > 1 / 200:
        s += 0.001
    r3 = math.log(f(C["u2"]) * 200) / f(C["g3"])
    g0, g1 = float(Fr(row["g0"])), float(Fr(row["g1_barrier"]))
    sB = math.log((g0 ** -2 - 1) / (g1 ** -2 - 1)) / (2 * lamB)
    if quartic:
        rate = f(C["lamP"])
        tR3 = math.log(max(f(C["Cg1"]), rate * f(C["BX"])) * 20 / f(C["Cg3"])) / rate
        th5 = f(C["vs"]) / f(C["Sc"])
        tsum = math.log(1.1 * 4096 * 20) / rate
    else:
        rate = f(C["mu"])
        tR3 = math.log(max(f(C["Cg1"]), rate * f(C["Bc"])) * 20 / f(C["Cg3"])) / rate
        th5 = math.sqrt(f(C["Gs"]) / 20 / (1.1 * f(C["Xsh"]) ** 2 * (1.5 * f(C["lam_p"]) ** 2 + 17 / 16 * f(C["K"]))))
        tsum = math.log(1.1 * 64 * 20) / rate
    th = min(th5, f(C["thW"]))
    lo, hi = 0.0, 400.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if (1 + mid) * math.exp(-mid) > th:
            lo = mid
        else:
            hi = mid
    tM = hi / f(C["lam_m"])
    return dict(t1=t1, s2=s, r3=r3, sB=sB, tR_min=max(t1 + s + r3 + sB, tR3), tR_D3=tR3, tM_min=tM,
                tsum_D4=tsum)


SQ32 = isq(32)  # 4 sqrt 2


def crit_row(name, kappa, theta, chi, hold, tauM, tauR, split, cw, qrel, g0, g1b="9/10", Qc=2, nuL="3/4",
             lamB="1/2", g1=None, g3=None, gfrac="1/100", n0="1/200", **kw):
    kappa = Fr(kappa)
    sk = isq(kappa)
    return dict(name=name, kappa=kappa, theta=Fr(theta), chi=chi, g1=SQ32 if g1 is None else g1, g2=2 * sk,
                g3=SQ32 if g3 is None else g3, critical=True, Qc=Fr(Qc), N0=Fr(n0) * sk, gbar=Fr(gfrac) * kappa,
                nuL=Fr(nuL), lamB=Fr(lamB), hold=hold, g1_barrier=Fr(g1b), cw=Fr(cw), qrel=Fr(qrel), g0=Fr(g0),
                tauM=Fr(tauM), tauR=Fr(tauR), split=[Fr(x) for x in split], **kw)


def rows():
    cA = ChiPoly(Fr(1, 4))
    cE = ChiPoly(Fr(1, 50))
    cS = ChiSin()
    R = []
    R.append(crit_row("A: chi_A, theta=0, kappa=1/8", "1/8", 0, cA, ("par", "7/10", "6/5"),
                      26, 29, ["39/2", 3, "5/4", "9/2"], "3/10", "7/5", "1/4"))
    R.append(crit_row("B: chi_A, theta=0, kappa=3/20", "3/20", 0, cA, ("par", "13/20", "6/5"),
                      24, 30, ["39/2", 3, "5/4", "11/2"], "1/5", "7/5", "1/6"))
    R.append(crit_row("C: chi_eps(1/50), theta=0, kappa=1/5", "1/5", 0, cE, ("par", "13/20", "6/5"),
                      20, 30, ["39/2", 3, "5/4", "11/2"], "1/5", "6/5", "1/6"))
    R.append(crit_row("D: chi_A, theta=1, kappa=1/4", "1/4", 1, cA, ("par", "7/10", "6/5"),
                      18, 30, ["41/2", 3, "5/4", 5], "1/4", "7/5", "1/5"))
    R.append(crit_row("E: chi_S, theta=0, kappa=1/4", "1/4", 0, cS, ("par", "7/10", "6/5"),
                      18, 29, [21, 3, "5/4", 3], "3/5", "6/5", "1/2"))
    R.append(crit_row("G: chi_A, theta=0, kappa=1/100 (auxiliary numbers of row B)", "1/100", 0, cA, ("par", "13/20", "6/5"),
                      110, 30, ["39/2", 3, "5/4", "11/2"], "1/5", "7/5", "1/6"))
    R.append(dict(name="F: chi_A, theta=0, kappa=1/8, one friction 4 sqrt2", kappa=Fr(1, 8), theta=Fr(0), chi=cA,
                  g1=SQ32, g2=SQ32, g3=SQ32, critical=False, Qc=Fr(2), N0=Fr(1, 100) * Fr(1, 8) / SQ32, gbar=Fr(1, 800),
                  nuL=Fr(3, 4), lamB=Fr(1, 2), hold=("par", Fr(7, 10), Fr(6, 5)), g1_barrier=Fr(9, 10), cw=Fr(3, 10),
                  qrel=Fr(7, 5), g0=Fr(1, 4), tauM=Fr(600), tauR=Fr(29), split=[Fr(39, 2), Fr(3), Fr(5, 4), Fr(9, 2)]))
    return R


def pub_rows():
    """Rows with the published friction schedule: gamma_1=gamma_2=2 sqrt kappa, gamma_3=4 sqrt 2."""
    cA = ChiPoly(Fr(1, 4))
    R = []
    for nm, kap, th, tM, tR in [
            ("P1: chi_A, theta=0, kappa=1/2000, published frictions", "1/2000", 0, 700, 2600),
            ("P2: chi_A, theta=1, kappa=1/500, published frictions", "1/500", 1, 360, 1500)]:
        kappa = Fr(kap)
        sk = isq(kappa)
        R.append(dict(name=nm, kappa=kappa, theta=Fr(th), chi=cA, g1=2 * sk, g2=2 * sk, g3=SQ32, critical=True, Qc=Fr(2),
                      N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa, nuL=Fr(3, 4), lamB=Fr(1, 2), hold=("lyap", Fr(2, 5)),
                      g1_barrier=Fr(9, 10), cw=Fr(3, 16), qrel=Fr(7, 5), g0=Fr(3, 20), tauM=Fr(tM), tauR=Fr(tR),
                      split=[Fr(45, 2), Fr(3), Fr(5, 4), Fr(11, 2)], unrefined=True))
    return R


def quartic_rows():
    """Rows of tq:tab:quartic: the exact quartic pin (tq:thm:quartic), same couplings and auxiliary numbers as
    rows B, C, D, E of tq:tab:capped and P1, P2 of tq:tab:published; l_c is the catastrophic level."""
    cA = ChiPoly(Fr(1, 4))
    cE = ChiPoly(Fr(1, 50))
    cS = ChiSin()
    q = dict(pin="quartic")
    R = []
    R.append(crit_row("QB: quartic pin, chi_A, theta=0, kappa=3/20, l_c=3", "3/20", 0, cA, ("par", "13/20", "6/5"),
                      46, 104, [12, 3, "5/4", "11/2"], "1/5", "7/5", "1/6", lc=3, pcat_lb="519/1000000", **q))
    R.append(crit_row("QB4: quartic pin, chi_A, theta=0, kappa=3/20, l_c=4", "3/20", 0, cA, ("par", "13/20", "6/5"),
                      58, 104, [12, 3, "5/4", "11/2"], "1/5", "7/5", "1/6", lc=4, pcat_lb="332/10000", **q))
    R.append(crit_row("QC: quartic pin, chi_eps(1/50), theta=0, kappa=1/5, l_c=3", "1/5", 0, cE, ("par", "13/20", "6/5"),
                      40, 105, [12, 3, "5/4", "11/2"], "1/5", "6/5", "1/6", lc=3, pcat_lb="692/1000000", **q))
    R.append(crit_row("QD: quartic pin, chi_A, theta=1, kappa=1/4, l_c=3", "1/4", 1, cA, ("par", "7/10", "6/5"),
                      36, 108, [12, 3, "5/4", 5], "1/4", "7/5", "1/5", lc=3, pcat_lb="866/1000000", **q))
    R.append(crit_row("QE: quartic pin, chi_S, theta=0, kappa=1/4, l_c=3", "1/4", 0, cS, ("par", "7/10", "6/5"),
                      36, 114, ["25/2", 3, "5/4", 3], "3/5", "6/5", "1/2", lc=3, pcat_lb="866/1000000", **q))
    for nm, kap, th, tM, tR, plb in [
            ("QP1: quartic pin, chi_A, theta=0, kappa=1/2000, published frictions, l_c=3", "1/2000", 0, 940, 2750, "173/100000000"),
            ("QP2: quartic pin, chi_A, theta=1, kappa=1/500, published frictions, l_c=3", "1/500", 1, 460, 1400, "692/100000000")]:
        kappa = Fr(kap)
        sk = isq(kappa)
        R.append(dict(name=nm, kappa=kappa, theta=Fr(th), chi=cA, g1=2 * sk, g2=2 * sk, g3=SQ32, critical=True,
                      N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa, nuL=Fr(3, 4), lamB=Fr(1, 2), hold=("lyap", Fr(2, 5)),
                      g1_barrier=Fr(9, 10), cw=Fr(3, 16), qrel=Fr(7, 5), g0=Fr(3, 20), tauM=Fr(tM), tauR=Fr(tR),
                      split=[Fr(13), Fr(3), Fr(5, 4), Fr(11, 2)], unrefined=True, lc=3, pcat_lb=plb, **q))
    return R


def flat_rows():
    """Published friction schedule at kappa=1/4 with interpolations that are flat at the wells:
    capped pin (rows P3, P4 of tq:tab:flat) and exact quartic pin (rows QP3, QP4 of tq:tab:flat)."""
    kappa = Fr(1, 4)
    sk = isq(kappa)
    R = []
    for nm, chi, th in [("P3: chi_5, theta=1, kappa=1/4, published frictions", ChiFlat(5), 1),
                        ("P4: chi_7, theta=0, kappa=1/4, published frictions", ChiFlat(7), 0)]:
        base = dict(kappa=kappa, theta=Fr(th), chi=chi, g1=2 * sk, g2=2 * sk, g3=SQ32, critical=True,
                    N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa, nuL=Fr(3, 4), lamB=Fr(1, 2), hold=("lyap", Fr(3, 20)),
                    g1_barrier=Fr(19, 20), cw=Fr(9, 10), qrel=Fr(21, 20), g0=Fr(3, 4), unrefined=True)
        R.append(dict(base, name=nm, Qc=Fr(2), tauM=Fr(18), tauR=Fr(108 if th == 1 else 110),
                      split=[Fr(25), Fr(3), Fr(5, 4), Fr(2)]))
        R.append(dict(base, name="Q" + nm.replace(":", ": quartic pin,") + ", l_c=3", pin="quartic", lc=3,
                      pcat_lb="866/1000000", tauM=Fr(36), tauR=Fr(131 if th == 1 else 133),
                      split=[Fr(14), Fr(3), Fr(5, 4), Fr(2)]))
    return R


def chi5_theta0_obstruction():
    """sec:open-tq, item 2: with chi_5, theta=0, kappa=1/4, the published frictions, N_0=sqrt(kappa)/200
    and gbar=kappa/100, (H2') fails for A<=0.106 and (H3') fails for every A in [0.106,1/2].
    Certain (interval) checks of the three numerical facts used in that argument."""
    kappa = Fr(1, 4)
    sk = isq(kappa)
    row = dict(name="chi_5, theta=0 (does not close)", kappa=kappa, theta=Fr(0), chi=ChiFlat(5), g1=2 * sk, g2=2 * sk,
               g3=SQ32, critical=True, Qc=Fr(2), N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa, nuL=Fr(3, 4), lamB=Fr(1, 2),
               hold=("lyap", Fr(3, 20)), g1_barrier=Fr(19, 20), cw=Fr(9, 10), qrel=Fr(21, 20), g0=Fr(3, 4),
               tauM=Fr(18), tauR=Fr(110), split=[Fr(25), Fr(3), Fr(5, 4), Fr(2)])
    C, chk = evaluate(row)
    ok = True

    def say(label, cond):
        nonlocal ok
        ok = ok and bool(cond)
        print("  %-92s %s" % (label, "ok" if cond else "FAIL"))

    say("at A=3/20 the row fails (H3') and only (H3'): left %.4f > right %.4f" % (float(C["hb_lhs"]), float(C["hb_rhs"])),
        lt(C["hb_rhs"], C["hb_lhs"]) and [l for l, v in chk if not v] == ["(H3') small-friction tolerance"])
    PSp, N0, gbar, Qr = C["PSp"], C["N0"], Iv.of(row["gbar"]), C["Qr"]
    g1 = row["g1"]

    def mA(A):
        return (2 - A) ** 2 - g1 * g1 / 8

    a, b = Fr(106, 1000), Fr(113, 1000)
    say("(H2') at A=0.106: m_A A^2 < P_S'^2/2 (and A^2 m_A increases on (0,1/2])", lt(mA(a) * a * a, PSp * PSp / 2))
    c = 3 * kappa * Fr(15, 8) * (Qr + 1) / isq(2)          # F/sqrt2 >= c A^2 (2-A)^2 for chi_5, theta=0, Dbar=Mbar=1
    lhs_over_A = c * a * (2 - a) ** 2 + ((gbar + g1 * N0 / 2) / isq(2) + 2 * (1 + a) * (2 + a) * N0 / isq(mA(a))) / b
    rhs_over_A = g1 / 2 * isq(mA(a)) * (1 - 2 * a / mA(a))
    say("(H3') on [0.106,0.113]: left/A >= %.4f > %.4f >= right/A" % (float(lhs_over_A), float(rhs_over_A)),
        lt(rhs_over_A, lhs_over_A))
    v = 2 * c * b * (2 - b) + 2 * b / (2 - b) ** 2
    say("(H3') for A>=0.113: 2c A(2-A) + 2A/(2-A)^2 >= %.4f >= 1 at A=0.113 (increasing in A)" % float(v), le(1, v))
    return ok


def report(row):
    C, chk = evaluate(row)
    f = float
    bad = [l for l, ok in chk if not ok]
    print("=" * 100)
    print(row["name"], "  ->  ", "ALL HYPOTHESES VERIFIED" if not bad else "FAILED: " + "; ".join(bad))
    print("  kappa=%.5g N_0=%.3e c_N=%.3e gbar=%.3e rho_N=%.4f lambda_-=%.4f"
          % (f(C["kappa"]), f(C["N0"]), f(C["cN"]), f(Iv.of(row["gbar"])), f(C["rho"]), f(C["lam_m"])))
    quartic = row.get("pin") == "quartic"
    if quartic:
        print("  cited (quartic pin): lambda_P=%.5f Gamma*=%.3f Q#=%.2f F#=%.3f Gamma_Q=%.4g Lambda_Q=%.4g l_c=%d Gamma_c=%.4g S_c=%.4g"
              % (f(C["lamP"]), f(C["Gs"]), f(C["Qsh"]), f(C["Fsh"]), f(C["GK"]), f(C["LamK"]), C["lc"], f(C["Gc"]), f(C["Sc"])))
        print("  p_cat <= exp(-%.4g v_pin/T) for T<=T_N   (64^(l_c-1) c_N/2)" % f(C["pcat_exp"]))
    else:
        print("  cited: mu=%.4f Gamma*=%.3f Q#=%.2f F#=%.3f Gamma_K=%.1f Lambda_K=%.1f" %
              (f(C["mu"]), f(C["Gs"]), f(C["Qsh"]), f(C["Fsh"]), f(C["GK"]), f(C["LamK"])))
    print("  relax: e_L=%.4f%s q_2=%.4f a_w=%.5f a_q=%.5f P_S=%.5f P_S'=%.5f q_G=%.4f" %
          (f(C["eL"]), "" if quartic else " L_cap=%.4f" % f(C["Lcap"]), f(C["q2"]), f(C["aw"]), f(C["aq"]), f(C["PS"]),
           f(C["PSp"]), f(C["qG"])))
    print("  move: b*=%.4f Q_r=%.4f (unrefined %.4f) R=%.4f L_H=%.4f F=%.4f hold=[%.4f,%.4f] margin=%.4f" %
          (f(C["bstar"]), f(C["Qr"]), f(C["Qr0"]), f(C["R"]), f(C["LH"]), f(C["F"]), f(C["qmh"]), f(C["qph"]), f(C["hold_margin"])))
    print("  write: T_min=%.4f q_w=%.4f u_w=%.4f  c_w<=%.4f  q_rel>=%.4f  g_0<=%.4f" %
          (f(C["Tmin"]), f(C["qw"]), f(C["uw"]), f(C["cw_max"]), f(C["qrel_min"]), f(C["g0_max"])))
    s = suggest(C, row)
    print("  smallest durations (float): tau_M>=%.2f  tau_R>=%.2f  [t_1=%.2f s_2=%.2f r_3=%.2f s_B=%.2f; (D3) %.2f; (D4) sum>=%.2f]"
          % (s["tM_min"], s["tR_min"], s["t1"], s["s2"], s["r3"], s["sB"], s["tR_D3"], s["tsum_D4"]))
    print("  verified with tau_M=%s tau_R=%s split=%s" % (row["tauM"], row["tauR"], [str(x) for x in row["split"]]))
    w = max(v.width() for v in C.values() if isinstance(v, Iv))
    print("  largest interval width among the constants: %.2e" % w)
    return not bad


def lemma_constants():
    """Rational checks of the numbers used in the text of the proofs."""
    ok = True

    def chk(label, cond):
        nonlocal ok
        ok = ok and bool(cond)
        print("  %-78s %s" % (label, "ok" if cond else "FAIL"))

    s3 = isq(3)
    c0 = 8 / (3 * s3)
    chk("8/(3 sqrt3) in (1.5396, 1.5397)", lt(Fr(15396, 10000), c0) and lt(c0, Fr(15397, 10000)))
    qmn = 1 / s3
    chk("tq:lem:sharp: 12*(6/5)-4*(6/5)^3-8/sqrt3 > 8/(3 sqrt3)", lt(c0, 12 * Fr(6, 5) - 4 * Fr(6, 5) ** 3 - 8 * qmn))
    chk("tq:lem:sharp: 8*(6/5-1) = 8/5 > 8/(3 sqrt3)", lt(c0, Fr(8, 5)))
    A = Fr(2, 5)
    mA = (2 - A) ** 2 - Fr(1, 800)
    c = isq(mA) * A * (1 - 2 * A / mA) / isq(2)
    chk("tq:rem:Fstar, A=2/5, gamma=1/10 (m_A=2.55875): sqrt(m_A)A(1-2A/m_A)/sqrt2 > 0.31", lt(Fr(31, 100), c))
    mA1 = (2 - A) ** 2 - Fr(1, 8)
    c1 = isq(mA1) * A * (1 - 2 * A / mA1) / isq(2)
    chk("tq:sec:limits, A=2/5, gamma=1: tolerated F between 0.296 and 0.297", lt(Fr(296, 1000), c1) and lt(c1, Fr(297, 1000)))
    chk("tq:sec:limits: 16(4+k) < sqrt(1728) k fails at k=5/2", lt(isq(1728) * Fr(5, 2), 16 * (4 + Fr(5, 2))))
    chk("tq:rem:Tf: 56 log(896*3^21) < 1700", lt(56 * ilog(896 * 3 ** 21), 1700))
    chk("tq:prop:notheld: 32/27 + sqrt(2 c0)/5 < c0", lt(Fr(32, 27) + isq(2 * c0) / 5, c0))
    chk("lambda_B=1/2, gamma_3=4 sqrt2: 4-lambda_B gamma_3-lambda_B^2 > 0.92", lt(Fr(92, 100), 4 - SQ32 / 2 - Fr(1, 4)))
    chk("tq:lem:initq: (20/19)(1.205+1.155*2) >= 3.7 > 3.04 >= 3 + (1+sqrt2)/64", le(Fr(37, 10), Fr(20, 19) * (Fr(1205, 1000) + Fr(1155, 1000) * 2))
        and le(3 + (1 + isq(2)) / 64, Fr(304, 100)))
    chk("tq:rem:twoterms: (64^2/2)*1700 >= 3.4e6", 64 ** 2 * 1700 // 2 >= 3400000)
    return ok


def sanity():
    import random
    from math import sqrt, exp
    random.seed(1)

    def V(q):
        return (q * q - 1) ** 2

    def Vpf(q):
        return 4 * q * (q * q - 1)

    mx = 0
    for _ in range(20000):
        g = random.uniform(1, 9)
        nu = random.uniform(0.01, g / 2)
        q = random.uniform(-2.5, 2.5)
        u = random.uniform(-5, 5)
        f = random.uniform(-2, 2)
        eta = random.uniform(-1, 1)
        w = u + nu * q
        kn = nu * (g - nu)
        L = 0.5 * w * w + V(q) - 0.5 * kn * q * q
        dq = u + eta
        du = -Vpf(q) - g * u + f
        dL = w * (du + nu * dq) + (Vpf(q) - kn * q) * dq
        rhs = -2 * nu * (L - 1) - (g - 2 * nu) * w * w - nu * 2 * q ** 4 + w * (f + nu * eta) - (kn * q - Vpf(q)) * eta
        mx = max(mx, abs(dL - rhs))
    print("identity tq:eq:Lnu-dot for L, max error over 20000 samples: %.2e" % mx)
    mx = 0
    for _ in range(20000):
        g = random.uniform(0.1, 3)
        lam = g / 2
        q = random.uniform(0.3, 1.7)
        u = random.uniform(-2, 2)
        f = random.uniform(-2, 2)
        eta = random.uniform(-1, 1)
        x = q - 1
        w = u + lam * x
        L = 0.5 * w * w + V(q) - 0.5 * lam * lam * x * x
        dq = u + eta
        du = -Vpf(q) - g * u + f
        dL = w * (du + lam * dq) + (Vpf(q) - lam * lam * x) * dq
        rhs = -g * L - g * (q + 1) * x ** 3 + w * (f + lam * eta) + (Vpf(q) - lam * lam * x) * eta
        mx = max(mx, abs(dL - rhs))
    print("identity tq:eq:Lw-dot for the well-centred L, max error: %.2e" % mx)

    def rk4(fun, y, t, dt):
        k1 = fun(t, y)
        k2 = fun(t + dt / 2, [y[i] + dt / 2 * k1[i] for i in range(2)])
        k3 = fun(t + dt / 2, [y[i] + dt / 2 * k2[i] for i in range(2)])
        k4 = fun(t + dt, [y[i] + dt * k3[i] for i in range(2)])
        return [y[i] + dt / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(2)]

    g = 4 * sqrt(2)
    mu = g / 2
    F, qm, qp, N = 1.3, 0.74, 1.2, 0.002
    lo, hi = 9, -9
    for trial in range(200):
        q = random.uniform(qm - N / mu, qp + N / mu)
        w = random.uniform(mu * qm, mu * qp)
        st = [q, w - mu * q]
        mode = random.choice(["bang", "c-", "c+", "sq"])

        def fun(t, y):
            q, u = y
            if mode == "bang":
                f, e = (-F, -N) if u < 0 else (F, N)
            elif mode == "c-":
                f, e = -F, -N
            elif mode == "c+":
                f, e = F, N
            else:
                f, e = F * math.copysign(1, math.sin(7 * t + trial)), N * math.copysign(1, math.sin(3 * t))
            return [u + e, -Vpf(q) - g * u + f]

        t = 0
        for i in range(3000):
            st = rk4(fun, st, t, 0.005)
            t += 0.005
            lo = min(lo, st[0] - (qm - N / mu), st[1] + mu * st[0] - mu * qm)
            hi = max(hi, st[0] - (qp + N / mu), st[1] + mu * st[0] - mu * qp)
    print("tq:lem:par (gamma=4sqrt2, F=1.3, q_-=0.74, q_+=1.2): smallest slack below %.4f, above %.4f (both must be >= 0)" % (lo, -hi))
    for g in (0.1, 0.5, 1.0):
        A = 0.4
        mA = (2 - A) ** 2 - g * g / 8
        F = 0.99 * sqrt(2) * ((g / 2) * sqrt(mA) * A * (1 - 2 * A / mA))
        st = [1.0, 0.0]
        t = 0
        mxx = 0

        def fun(t, y):
            q, u = y
            return [u, -Vpf(q) - g * u + (F if u >= 0 else -F)]

        for i in range(int(300 / g / 0.002)):
            st = rk4(fun, st, t, 0.002)
            t += 0.002
            mxx = max(mxx, abs(st[0] - 1))
        print("tq:lem:anyfriction (gamma=%.1f, F=%.4f, bang-bang force): max|q-1| = %.4f (must be <= 0.4)" % (g, F, mxx))
    for g in (0.2, 0.5):
        F = 1.5 * g
        st = [1.0, 0.0]
        t = 0

        def fun(t, y):
            q, u = y
            return [u, -Vpf(q) - g * u + (F if u > 0 else -F)]

        while st[0] > 0 and t < 2000:
            st = rk4(fun, st, t, 0.002)
            t += 0.002
        print("sec:open-tq, item 2 (gamma=%.1f, F=1.5 gamma, force F sgn(dq/dt)): q reaches 0 at t = %.1f (observation, not proved)" % (g, t))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "sanity":
        sanity()
        sys.exit(0)
    print("Numbers used in the text:")
    ok = lemma_constants()
    for r in rows() + pub_rows() + quartic_rows() + flat_rows():
        ok = report(r) and ok
    print("=" * 100)
    print("sec:open-tq, item 2: chi_5 with theta=0 at kappa=1/4 and the published frictions does not close:")
    ok = chi5_theta0_obstruction() and ok
    print("=" * 100)
    print("ALL ROWS VERIFIED" if ok else "SOME CHECK FAILED")
    sys.exit(0 if ok else 1)
