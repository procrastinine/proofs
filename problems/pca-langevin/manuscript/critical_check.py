#!/usr/bin/env python3
"""Rigorous checks for the manuscript's section sl:part:critical, Friction of order one (inertial Toom memory).

    python3 critical_check.py     # about 35 s; prints the verified constants, ends with ALL CHECKS PASSED

What is checked (the names sl:... are LaTeX labels of the manuscript majority-vote-memory.tex in this folder):
  sl:lem:crit-hold, sl:lem:crit-speed:  hold polygons Pi_0, Pi_1: strict convexity, winding one, (1,0) and (q*,0)
          interior, edge inequalities m_e < 0 at both ends of the gamma range (m_e is affine in gamma); speed (S1), (S2).
  sl:lem:crit-sources, sl:lem:crit-response, sl:lem:crit-apriori:  for every row (gamma_a, gamma_b, lam, c): the suprema
          S_r, S_a, S^{(1/2)} at both ends of the row (they are convex in gamma); S_r/c < E_1; H > E_1 on every edge
          of the polygon; the a priori bound E_0 (with the polynomial bound for T^{(1/2)} at T > 0); the window length d.
  sl:sec:crit-levels, sl:thm:crit-main:  a_s, Sigma_w, s, L_1, n_gamma, K_eps, the rate, T_0, the prefactor C;
          and the constants of sl:cor:crit-T0.  sl:prop:crit-sharp:  the swing certificate at gamma = 7/10.

Arithmetic: every number entering a check is an interval [lo, hi] with rational endpoints
(fractions.Fraction); after each operation the endpoints are rounded outward to multiples
of 2^-80.  sqrt, exp and log 2 are enclosed by series with explicit remainders.  A strict
inequality a < b is accepted only if a.hi < b.lo.  Floats are used only to *construct*
candidate certificates (the polygon vertices, which are then converted exactly to dyadic
rationals, and numerical targets for suprema, which are then verified) and to print.
Nothing is cached between runs.
"""
import hashlib
import math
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

    def f(a):
        return float((a.lo + a.hi) / 2)

    def __repr__(a):
        return "[%.10g, %.10g]" % (float(a.lo), float(a.hi))


def imax(a, b):
    return I(max(a.lo, b.lo), max(a.hi, b.hi))


def lt(a, b):
    return I.of(a).hi < I.of(b).lo


def le(a, b):
    return I.of(a).hi <= I.of(b).lo


def isqrt_iv(a):
    assert a.lo >= 0
    def fl(x):  # floor(sqrt(x)*SC)/SC
        n = (x.numerator * SC * SC) // x.denominator
        return Fr(isqrt(n), SC)
    lo = fl(a.lo)
    hi = fl(a.hi) + Fr(1, SC)
    return I(lo, hi)


def iexp(x):
    """enclosure of exp(x) for a rational or interval x"""
    x = I.of(x)
    def e1(y):  # y rational -> (lo, hi)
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
        rem = 2 * abs(t) * abs(z)  # tail bound: |sum_{j>k} z^j/j!| <= 2|t||z|/(k+1) <= 2|t||z|
        lo, hi = I(_dn(s - rem)), I(_up(s + rem))
        lo = I(max(lo.lo, Fr(0)))
        for _ in range(m):
            lo, hi = lo * lo, hi * hi
        return lo.lo, hi.hi
    return I(e1(x.lo)[0], e1(x.hi)[1])


def _ln2():
    # ln 2 = sum_{k>=1} 1/(k 2^k); tail after K terms <= 1/(K 2^K)
    s, K = Fr(0), 120
    for k in range(1, K + 1):
        s += Fr(1, k * (1 << k))
    return I(_dn(s), _up(s + Fr(1, K * (1 << K))))


LN2 = _ln2()
EUL = iexp(Fr(1))


def pow2(x):
    return iexp(I.of(x) * LN2)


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


def peval(p, x):
    r = I(0)
    for a in reversed(p):
        r = r * x + a
    return r


def pshift(p, m):
    """coefficients of p(m + t) in t"""
    c = list(p)
    n = len(c)
    m = I.of(m)
    for i in range(n):
        for j in range(n - 2, i - 1, -1):
            c[j] = c[j] + m * c[j + 1]
    return c


def prange(p, lo, hi):
    """enclosure of p on [lo, hi] by the centred (Taylor) form"""
    lo, hi = Fr(lo), Fr(hi)
    m, r = (lo + hi) / 2, (hi - lo) / 2
    c = pshift(p, m)
    rad = I(0)
    rp = Fr(1)
    for j in range(1, len(c)):
        rp *= r
        rad = rad + c[j].absv() * rp
    return I(c[0].lo - rad.hi, c[0].hi + rad.hi)


def max_below(p, lo, hi, target, depth=0, maxdepth=40):
    """True iff verified: p < target on [lo, hi] (strict)"""
    e = prange(p, lo, hi)
    if e.hi < I.of(target).lo:
        return True
    if depth >= maxdepth:
        return False
    mid = (Fr(lo) + Fr(hi)) / 2
    return max_below(p, lo, mid, target, depth + 1, maxdepth) and max_below(p, mid, hi, target, depth + 1, maxdepth)


def min_above(p, lo, hi, target, depth=0, maxdepth=40):
    return max_below([-a for a in p], lo, hi, -I.of(target), depth, maxdepth)


def sup_real(p, target):
    """verify p(x) < target for all real x; p has negative leading coefficient"""
    a4 = -p[-1]
    assert a4.lo > 0
    rest = I(0)
    for c in p[:-1]:
        rest = rest + c.absv()
    X = max(Fr(2), _up(rest.hi / a4.lo) + 1)
    # for |x| >= X >= 1: p(x) <= |x|^deg (-a4 + rest/|x|) < 0 < target
    assert I.of(target).lo > 0
    return max_below(p, -X, X, target)


# ---------------------------------------------------------------- model constants
F = Fr(11, 10)
G0 = Fr(1, 10)
CCHI = Fr(1, 10)
FC_UP = Fr(385, 1000)  # f_c = 2/(3 sqrt 3) <= 0.385
assert FC_UP ** 2 * 27 >= 4


def qstar():
    lo, hi = Fr(13, 10), Fr(14, 10)
    for _ in range(PREC + 8):
        m = (lo + hi) / 2
        if m ** 3 - m - 1 < 0:
            lo = m
        else:
            hi = m
    assert lo ** 3 - lo - 1 < 0 < hi ** 3 - hi - 1
    return I(lo, hi)


QS = qstar()
US = QS ** 4 / 4 - QS ** 2 / 2 - QS          # U(q*)
Q0 = 3 * QS ** 2 / 4 - 1                      # min of Q(q) = q^2 + q q* + q*^2 - 1


def hpoly():  # h(q) = q - q^3 as polynomial in q
    return [I(0), I(1), I(0), I(-1)]


# ---------------------------------------------------------------- polygon construction (floats; certificate only)
def _cycle(g, N, fm, fp, ds=1e-3, ncyc=40):
    def h(q):
        return q - q * q * q
    def choose(q, P):
        for eta in (-N, N):
            for f in (fm, fp):
                vq, vP = P + eta, -g * P + h(q) + f
                if ((f == fp) == (vq > 0)) and ((eta == -N) == (vP > 0)):
                    return eta, f
        eta = -N if (-g * P + h(q) + fp) > 0 else N
        return eta, (fp if P + eta > 0 else fm)
    def vel(q, P):
        eta, f = choose(q, P)
        return P + eta, -g * P + h(q) + f
    q, P, cr, pts, t = 1.3, 0.3, 0, [], 0.0
    while cr < ncyc:
        k1 = vel(q, P); k2 = vel(q + ds / 2 * k1[0], P + ds / 2 * k1[1])
        k3 = vel(q + ds / 2 * k2[0], P + ds / 2 * k2[1]); k4 = vel(q + ds * k3[0], P + ds * k3[1])
        qn = q + ds / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        Pn = P + ds / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        if q < 1.2 <= qn and Pn > 0:
            cr += 1
        if cr == ncyc - 1:
            pts.append((qn, Pn))
        q, P, t = qn, Pn, t + ds
        assert q > 0 and t < 5000, "inflated cycle does not exist"
    return pts


def build_polygon(g, N, m, nv, bits=24):
    pts = _cycle(g, N, -0.1 - m, 1.1 + m)
    L = [0.0]
    for i in range(1, len(pts)):
        dq, dP = pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]
        L.append(L[-1] + math.sqrt(dq * dq + dP * dP))
    out, j = [], 0
    for k in range(nv):
        s = L[-1] * k / nv
        while L[j + 1] < s:
            j += 1
        a = (s - L[j]) / (L[j + 1] - L[j])
        q = pts[j][0] + a * (pts[j + 1][0] - pts[j][0])
        P = pts[j][1] + a * (pts[j + 1][1] - pts[j][1])
        out.append((Fr(round(q * (1 << bits)), 1 << bits), Fr(round(P * (1 << bits)), 1 << bits)))
    # drop vertices that are not strict right turns (exact), until strictly convex
    changed = True
    while changed:
        changed = False
        n = len(out)
        for i in range(n):
            a, b, c = out[i - 1], out[i], out[(i + 1) % n]
            cr = (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])
            if cr >= 0:
                del out[i]
                changed = True
                break
    return out


# ---------------------------------------------------------------- polygon checks (exact)
def check_polygon(V, N, gammas):
    n = len(V)
    # (B1) strict convexity, clockwise, winding one
    ups = 0
    def upper(d):
        return d[1] > 0 or (d[1] == 0 and d[0] < 0)
    D = [(V[(i + 1) % n][0] - V[i][0], V[(i + 1) % n][1] - V[i][1]) for i in range(n)]
    for i in range(n):
        d1, d2 = D[i], D[(i + 1) % n]
        assert d1[0] * d2[1] - d1[1] * d2[0] < 0, "not a strict right turn"
        if upper(d1) and not upper(d2):
            ups += 1
    assert ups == 1, "winding number is not one"
    # (B2) edge conditions for the differential inclusion
    for g in gammas:
        for i in range(n):
            (qa, Pa), (dq, dP) = V[i], D[i]
            nq, nP = -dP, dq
            qs = [I(qa), I(dq)]
            Ps = [I(Pa), I(dP)]
            hq = padd(padd(qs, pscal(-1, pmul(qs, pmul(qs, qs)))), [I(0)])
            poly = padd(pscal(nq, Ps), [I(abs(nq) * N + max(nP * (-G0), nP * F))])
            poly = padd(poly, pscal(nP, padd(pscal(-g, Ps), hq)))
            assert max_below(poly, 0, 1, 0), "edge %d fails at gamma=%s" % (i, g)
    # (B3) (1,0) and (q*,0) interior
    for i in range(n):
        (qa, Pa), (dq, dP) = V[i], D[i]
        assert -dP * (1 - qa) + dq * (0 - Pa) < 0
        assert lt(-dP * (QS - qa) + dq * (0 - Pa), 0)
    return D


def speed_check(V, N, dmax=Fr(7, 8), m=Fr(1, 4), psi=Fr(1, 16)):
    s1 = min(q + m * min(P, Fr(0)) for q, P in V) - F * psi - N * dmax
    Qup = max(q + m * max(P, Fr(0)) for q, P in V) + (FC_UP + F) * psi + N * dmax
    A = F - (Qup - Qup ** 3)
    Pm = max(max(-P, Fr(0)) for q, P in V)
    s2 = 1 - (Pm + A * m) * m - F * psi - N * dmax
    assert Qup > 1 and s1 > CCHI and s2 > CCHI, (float(s1), float(s2))
    return s1, s2, Qup


# ---------------------------------------------------------------- Lyapunov function H
def Qx():  # Q as polynomial in x = q - q*
    return [3 * QS ** 2 - 1, 3 * QS, I(1)]


def kx():  # k as polynomial in x
    return [(6 * QS ** 2 - 2) / 4, QS, I(Fr(1, 4))]


def gpoly(g, lam, c, phi, N, s1, s2, scale=Fr(1)):
    """g_{s1 s2}(x): sup over P of -(scale)(D - cH) + phi|P+lam x| + N|lam P + x Q| for the sign pattern"""
    A = I(scale) * (g - lam - c / 2)
    B2 = I(scale) * lam * (g - c)
    lin = [I(phi * s1 + N * lam * s2), -B2]
    p = pscal(1 / (4 * A), pmul(lin, lin))
    p = padd(p, [I(0), I(lam * phi * s1)])
    p = padd(p, pscal(N * s2, pmul([I(0), I(1)], Qx())))
    C = padd(pscal(lam, Qx()), pscal(-c, kx()))
    p = padd(p, pscal(-I(scale), pmul(C, [I(0), I(0), I(1)])))
    return p


def sup_float(g, lam, c, phi, N, scale=1.0):
    qs = 1.3247179572447460
    A = scale * (g - lam - c / 2); B2 = scale * lam * (g - c)
    best = -1e9
    for i in range(-16000, 16001):
        x = i / 2000.0
        Q = x * x + 3 * qs * x + 3 * qs * qs - 1
        k = ((x + 2 * qs) ** 2 + 2 * qs * qs - 2) / 4
        C = scale * (lam * Q - c * k)
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                l = phi * s1 + N * lam * s2 - B2 * x
                v = l * l / (4 * A) + phi * s1 * lam * x + N * s2 * x * Q - C * x * x
                best = max(best, v)
    return best


def verify_S(gs, lam, c, phi, N, scale=Fr(1)):
    """returns a rational S with: for both gammas, all sign patterns, g < S on R"""
    est = max(sup_float(float(g), float(lam), float(c), float(phi), float(N), float(scale)) for g in gs)
    S = Fr(math.ceil((est * 1.002 + 1e-5) * 10 ** 6), 10 ** 6)
    for g in gs:
        assert g - lam - c / 2 > 0 and lam - c / 4 > 0
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                assert sup_real(gpoly(g, lam, c, phi, N, s1, s2, scale), S), "sup check failed"
    return S


def Tcrude(g, lam, c, th):
    """coefficients t_i >= 0 of a polynomial in N bounding T^{(th)}(N) (sl:lem:crit-sources(d) and sl:eq:crit-Ups, where the t_i are called beta_i)"""
    A = I(g - lam - c / 2); B = I(lam * (g - c) / 2)
    k2 = I(lam - c / 4); k1 = QS * (3 * lam - c)
    k0 = lam * (3 * QS ** 2 - 1) - c * (6 * QS ** 2 - 2) / 4 - 2 * B * B / A
    k0m = I(max(Fr(0), -k0.lo))
    c3 = 3 * QS + (3 * QS ** 2 - 1) / 2
    a = I(th) * k2 / 2
    # 27 (th|k1| + N)^4 / (256 a^3) + (th k0m + c3 N)^2/(4a) + N^2 lam^2/(2 th A) + (3q*^2-1) N/2
    u = I(th) * k1.absv()
    t = [I(0)] * 5
    binom = [1, 4, 6, 4, 1]
    K4 = I(27) / (256 * a ** 3)
    for i in range(5):
        t[i] = t[i] + K4 * binom[i] * u ** (4 - i)
    t[0] = t[0] + (I(th) * k0m) ** 2 / (4 * a)
    t[1] = t[1] + 2 * I(th) * k0m * c3 / (4 * a)
    t[2] = t[2] + c3 ** 2 / (4 * a) + I(lam) ** 2 / (2 * I(th) * A)
    t[1] = t[1] + (3 * QS ** 2 - 1) / 2
    for x in t:
        assert x.lo >= 0
    return t


def Hpoly_edge(qa, dq, Pa, dP, lam, E1):
    qs = [I(qa), I(dq)]
    Ps = [I(Pa), I(dP)]
    q2 = pmul(qs, qs)
    p = pscal(Fr(1, 2), pmul(Ps, Ps))
    p = padd(p, pscal(Fr(1, 4), pmul(q2, q2)))
    p = padd(p, pscal(Fr(-1, 2), q2))
    p = padd(p, pscal(-1, qs))
    p = padd(p, [-US - E1])
    p = padd(p, pscal(lam, pmul(padd(qs, [-QS]), Ps)))
    return p


def sig_dn(x, k=5):
    """decimal string <= x with k significant digits (x > 0 rational)"""
    x = Fr(x)
    e = math.floor(math.log10(float(x))) - k + 1
    m = math.floor(x / Fr(10) ** e)
    while Fr(m) * Fr(10) ** e > x:
        m -= 1
    return "%de%d" % (m, e)


def sig_up(x, k=5):
    x = Fr(x)
    e = math.floor(math.log10(float(x))) - k + 1
    m = math.ceil(x / Fr(10) ** e)
    while Fr(m) * Fr(10) ** e < x:
        m += 1
    return "%de%d" % (m, e)


def delta_of(g):
    return max(Fr(1, 4), Fr(g) / 16)


# ---------------------------------------------------------------- V4: bang-bang expulsion
def v4_certificate(gam, ncell=1500, iters=8):
    gam = Fr(gam)
    def Um(s):
        return s ** 4 / 4 - s ** 2 / 2 + G0 * s
    def Up(s):
        return s ** 4 / 4 - s ** 2 / 2 - F * s
    def Umd(s):
        return s ** 3 - s + G0
    def Upd(s):
        return s ** 3 - s - F
    # barrier top q_b of U_- (root of s - s^3 = g0 near 0.1): enclosure
    lo, hi = Fr(1, 10), Fr(102, 1000)
    assert lo - lo ** 3 - G0 < 0 < hi - hi ** 3 - G0
    for _ in range(90):
        m = (lo + hi) / 2
        if m - m ** 3 - G0 < 0:
            lo = m
        else:
            hi = m
    qb_lo, qb_hi = lo, hi
    # minimum q_+* of U_+ (root of s^3 - s - F near 1.35): enclosure
    lo2, hi2 = Fr(13, 10), Fr(14, 10)
    assert lo2 ** 3 - lo2 - F < 0 < hi2 ** 3 - hi2 - F
    for _ in range(90):
        m = (lo2 + hi2) / 2
        if m ** 3 - m - F < 0:
            lo2 = m
        else:
            hi2 = m
    qp_lo, qp_hi = lo2, hi2
    THETA = Fr(11, 100)
    assert qb_hi < THETA
    def swing(U, Ud, v, end):
        """Swing from (v,0) toward 'end'.  Returns reach r: the swing certainly passes every q
        strictly between v and r with P != 0 (Y_lo > 0).  full=True if r == end."""
        v, end = I.of(v), Fr(end)
        sgn = 1 if end > v.lo else -1
        vv = v.lo if sgn < 0 else v.hi   # use the less favourable end of v
        Lh = abs(end - vv)
        h = Lh / ncell
        pts = [vv + sgn * i * h for i in range(ncell + 1)]
        E = U(I(vv))
        def cellU(a, b):
            lo_, hi_ = min(a, b), max(a, b)
            poly = [I(0), I(0), I(-Fr(1, 2)), I(0), I(Fr(1, 4))]
            poly = padd(poly, [I(0), I(G0 if U is Um else -F)])
            return prange(poly, lo_, hi_)
        Amin, Amax = [], []
        for i in range(ncell):
            r = E - cellU(pts[i], pts[i + 1])
            Amin.append(r.lo); Amax.append(r.hi)
        # first cell: analytic.  |U'| between m1 and M1 on the cell.
        a0, b0 = min(pts[0], pts[1]), max(pts[0], pts[1])
        dpoly = [I(G0 if U is Um else -F), I(-1), I(0), I(1)]
        dr = prange(dpoly, a0, b0)
        assert (dr.lo > 0) if U is Um else (dr.hi < 0), "sign of U' on the first cell"
        m1 = min(abs(dr.lo), abs(dr.hi)); M1 = max(abs(dr.lo), abs(dr.hi))
        root = isqrt_iv(I(2 * M1 * h))
        # Y(q) >= |v-q| (m1 - gam*sqrt(2 M1 |v-q|)*2/3) > 0 on the first cell:
        assert lt(gam * root * Fr(2, 3), m1), "first cell"
        I0 = (root * h * Fr(2, 3)).hi    # int over first cell of sqrt(2Y) <= sqrt(2M1) (2/3) h^{3/2}
        Yup = [max(a, Fr(0)) for a in Amax]
        Ylo = [Fr(0)] * ncell
        for _ in range(iters):
            cum = Fr(I0)
            for i in range(1, ncell):
                cum = _up(cum + h * isqrt_iv(I(2 * max(Yup[i], Fr(0)))).hi)
                Ylo[i] = _dn(Amin[i] - gam * cum)
            cum = Fr(0)
            for i in range(1, ncell):
                Yup[i] = _up(Amax[i] - gam * cum)
                cum = _dn(cum + h * isqrt_iv(I(2 * max(Ylo[i], Fr(0)))).lo)
        last = 1
        while last < ncell and Ylo[last] > 0:
            last += 1
        return pts[last], last == ncell
    # start: release from (q*,0) with f=-g0 (lower bound for q*)
    v = QS.lo
    log = []
    for it in range(30):
        reach, full = swing(Um, Umd, v, qb_lo)
        log.append(("left", float(v), float(reach), full))
        if full:
            return log, (qb_lo, qb_hi, qp_lo, qp_hi, THETA)
        u = reach
        assert THETA < u < qp_lo
        # no equilibrium of the f=-g0 field in [THETA, u]: h - g0 > 0 at both ends, h concave on [0, oo)
        assert THETA - THETA ** 3 > G0 and u - u ** 3 > G0
        # right swing from u (upper bound u for the start of the right phase)
        reach2, full2 = swing(Up, Upd, u, Fr(3))
        assert not full2
        log.append(("right", float(u), float(reach2)))
        assert reach2 > qp_hi and reach2 > v, "no pumping certified"
        v = reach2
    raise AssertionError("no escape certified")


# ---------------------------------------------------------------- main
def main():
    print("q* in", QS, " U(q*) in", US, " Q0 in", Q0)
    H10 = I(Fr(1, 4) - Fr(1, 2) - 1) - US
    print("H(1,0) in", H10)

    GAM1 = Fr(14)
    NS = Fr(1, 200)
    # ---- polygons
    P0 = build_polygon(0.76, 0.004, 0.005, 1000)
    P1 = build_polygon(0.84, 0.01, 0.02, 600)
    for name, V, N, g0 in (("Pi_0", P0, Fr(0), Fr(78, 100)), ("Pi_1", P1, NS, Fr(9, 10))):
        check_polygon(V, N, (g0, GAM1))
        s1, s2, Qup = speed_check(V, N)
        print("%s: %d vertices, q_min=%s, q in [%.6f, %.6f], P in [%.6f, %.6f]; edges OK at gamma=%s,14 with N=%s; "
              "speed S1>=%s S2>=%s Qup<=%s" % (
                  name, len(V), min(v[0] for v in V), float(min(v[0] for v in V)), float(max(v[0] for v in V)),
                  float(min(v[1] for v in V)), float(max(v[1] for v in V)), g0, N,
                  sig_dn(s1, 4), sig_dn(s2, 4), sig_up(Qup, 4)))
        print("    vertex list sha256: %s" % hashlib.sha256(repr([(str(a), str(b)) for a, b in V]).encode()).hexdigest()[:16])
    qmin0 = min(v[0] for v in P0); qmin1 = min(v[0] for v in P1)

    # ---- Lyapunov intervals
    rows = [  # (gamma_a, gamma_b, lam, c)
        (Fr(9, 10), Fr(6, 5), Fr(17, 50), Fr(3, 25)),
        (Fr(6, 5), Fr(9, 5), Fr(7, 25), Fr(9, 100)),
        (Fr(9, 5), Fr(14, 5), Fr(1, 5), Fr(3, 50)),
        (Fr(14, 5), Fr(4), Fr(7, 50), Fr(1, 25)),
        (Fr(4), Fr(6), Fr(2, 25), Fr(1, 40)),
        (Fr(6), Fr(9), Fr(3, 50), Fr(3, 200)),
        (Fr(9), Fr(14), Fr(1, 25), Fr(1, 100)),
    ]
    PHIA, PHIR = Fr(21, 10), Fr(1, 10)
    E1 = Fr(27, 100)
    TH = Fr(1, 2)
    r = 16
    J0 = 2
    # memory factor rho <= e^{-gamma r delta} <= e^{-3.6} on gamma >= 9/10
    rho = iexp(Fr(-36, 10)).hi
    out = []
    for T0flag in (True, False):
        V = P0 if T0flag else P1
        N = Fr(0) if T0flag else NS
        for (ga, gb, lam, c) in rows:
            if T0flag and ga == Fr(9, 10):
                ga = Fr(78, 100)
            assert lam ** 2 < Q0.lo and lam - c / 4 > 0
            Sr = verify_S((ga, gb), lam, c, PHIR, N)
            assert Sr / c < E1
            if T0flag:
                Sa = verify_S((ga, gb), lam, c, PHIA, Fr(0))
                E0 = _up(Fr(Sa) / c) + Fr(1, 1000)
                Xtail = Fr(0)
            else:
                Sa = verify_S((ga, gb), lam, c, PHIA, 8 * NS)
                E0 = None
            # containment H > E1 on all edges
            n = len(V)
            for i in range(n):
                (qa, Pa) = V[i]; (qb_, Pb) = V[(i + 1) % n]
                assert min_above(Hpoly_edge(qa, qb_ - qa, Pa, Pb - Pa, lam, E1), 0, 1, 0), "containment"
            da = delta_of(ga)
            out.append(dict(T0=T0flag, ga=ga, gb=gb, lam=lam, c=c, Sr=Sr, Sa=Sa, da=da, E0=E0))
    # ---- levels, a priori bound, window, product bound (T>0 rows)
    SigW = 1 + (1 - I(rho) ** J0) / (1 - I(rho))
    for row in out:
        ga, gb, lam, c, da = row["ga"], row["gb"], row["lam"], row["c"], row["da"]
        if row["T0"]:
            E0 = row["E0"]
            assert E0 >= 10  # covers |q|,|p| <= 2 (H <= 7.44 + 6.66 lam)
            assert lt(I(15) / 2 + 7 * lam, E0)
        else:
            # s, L1
            s = math.ceil(6 * 0.6931471805599453 / (float(c) * float(da))) + 1
            rhoc = iexp(-c * da)
            assert lt(rhoc * pow2(Fr(4, s)), iexp(-c * da / 3))
            row["s"] = s
        # window length d+1 from tau_R: need E0/(E1 - Sr/c) <= exp(c (d+1) da)
        row["rhoc"] = None
    # global a_s for T>0: Sigma_w with the largest s/r ratio handled per row below
    smin = min(row["s"] for row in out if not row["T0"])
    tail = 2 * pow2(1 + Fr(r, smin)) * I(rho) ** J0 / (1 - I(rho) * pow2(Fr(r, smin)))
    Sigma_w = SigW + tail
    a_s = _dn(NS / Sigma_w.hi)
    a_s = Fr(math.floor(float(a_s) * 10 ** 7), 10 ** 7)
    assert lt(a_s * Sigma_w, NS)
    print("T>0: r=%d J0=%d rho<=%.6f Sigma_w<=%.6f a_s=%s" % (r, J0, float(rho), Sigma_w.hi, a_s))
    results = []
    NTH = 8 * NS
    for row in out:
        ga, gb, lam, c, da = row["ga"], row["gb"], row["lam"], row["c"], row["da"]
        Sr = row["Sr"]
        if row["T0"]:
            E0 = I(row["E0"])
        else:
            s = row["s"]
            th = TH
            Wp = 1 + pow2(Fr(r, s)) / (1 - I(rho) * pow2(Fr(r, s)))
            # crude bound for N > N_th: S^{(1-th)}(phi_a,0) + T^{(th)}(N)
            Sth = verify_S((ga, gb), lam, c, PHIA, Fr(0), scale=1 - th)
            tco = [imax(a, b) for a, b in zip(Tcrude(ga, lam, c, th), Tcrude(gb, lam, c, th))]
            # D0 >= a_s W' 2^{1-(L1-d-r-1)/s}, using L1 - d - r - 1 >= 2r - 1
            D0 = I(a_s) * Wp * pow2(1 - Fr(2 * r - 1, s))
            # j_*: all j < j_* have N_s + D0 2^{j/s} <= N_th
            js = 0
            while le(pow2(Fr(js, s)), (NTH - NS) / D0):
                js += 1
            rhoc = iexp(-c * da)
            # the closed-form tail below is increasing in rho on [0, rhoc]: needs j* (1 - rho) >= rho
            assert js * (1 - rhoc.hi) >= rhoc.hi
            tailsum = (rhoc ** js) * (Sth + tco[0]) / c
            for i in range(1, 5):
                q_ = rhoc * pow2(Fr(i, s))
                assert q_.hi < 1
                part = (I(NS) ** i) * (rhoc ** js) / c + (1 - rhoc) / c * (D0 ** i) * (q_ ** js) / (1 - q_)
                tailsum = tailsum + tco[i] * (I(2) ** (i - 1)) * part
            E0 = imax(Fr(row["Sa"]) / c + tailsum, H10)
            row.update(js=js, tail=tailsum.hi, Sth=Sth)
        # window: E0/(E1 - Sr/c) <= exp(c (d+1) delta_a)
        ratio = E0 / (I(E1) - I(Sr) / c)
        d1 = 1
        while not le(ratio, iexp(c * d1 * da)):
            d1 += 1
        d = d1 - 1
        row["d"] = d
        row["E0"] = E0.hi
        if not row["T0"]:
            L1 = max(d + 3 * r, s)
            assert L1 - d - r - 1 >= 2 * r - 1 and s <= L1
            ngam = math.ceil(2 * float(gb) * r * float(delta_of(gb)) + 1e-9)
            assert 2 * gb * r * delta_of(gb) <= ngam
            row.update(L1=L1, ngam=ngam)
        results.append(row)
    # print table
    print("rows (T=0 first, then T>0):")
    for row in results:
        print(("T=0 " if row["T0"] else "T>0 ") +
              "[%s,%s] lam=%s c=%s Sr<=%s Sa<=%s E0<=%.4f d=%d delta_a=%s" % (
                  row["ga"], row["gb"], row["lam"], row["c"], row["Sr"], row["Sa"],
                  float(row["E0"]), row["d"], row["da"]) +
              ("" if row["T0"] else " S_half<=%s s=%d L1=%d j*=%d tail<=%.2e ngam=%d" % (
                  row["Sth"], row["s"], row["L1"], row["js"], float(row["tail"]), row["ngam"])))
    # theorem constants for T>0 rows
    print("theorem constants (T>0):")
    K = 72 * 48 ** 4
    for row in results:
        if row["T0"]:
            continue
        d, L1, s, ngam = row["d"], row["L1"], row["s"], row["ngam"]
        rate = I(a_s) ** 2 / (6 * EUL * L1)
        # eps <= (2 ngam)^{1/(3 L1)} (3 ceil(L1/r) + 10^-6) x_T  for x_T <= 10^-10
        lead = pow2(Fr(1, 3 * L1) * Fr(math.ceil(math.log2(2 * ngam)) + 0))  # (2 ngam)^{1/(3L1)} <= 2^{ceil(log2(2ngam))/(3L1)}
        assert 2 * ngam <= 2 ** math.ceil(math.log2(2 * ngam))
        Keps = lead * (3 * (-(-L1 // r)) + Fr(1, 10 ** 6))
        # higher levels: sum_{l>=2} 3 ceil(L_l/r) x^{2^{l-1}} <= x * 10^-6 for x <= 10^-10 (L_l <= l L1)
        # x^{2^{l-1}-1} <= x^{l-1} and sum_{l>=2} l x^{l-1} <= 3x for x <= 1/10
        tot = 3 * (Fr(L1, r) + 1) * 3 * Fr(1, 10 ** 10)
        assert tot <= Fr(1, 10 ** 6)
        inv_need = 2 * K * (d + 1) ** 5 * Keps   # need x_T <= 1/inv_need
        assert inv_need.lo > 10 ** 10
        Lg = Fr(math.ceil(math.log(float(inv_need.hi)) * 1e6 + 1), 10 ** 6)
        assert le(inv_need, iexp(Lg))             # exp(Lg) >= inv_need
        T0 = rate.lo / Lg                         # T <= T0  =>  x_T = exp(-rate/T) <= exp(-Lg) <= 1/inv_need
        C = (Fr(2 * 96, 47) * (d + 1) + 1) * Keps
        print("[%s,%s]: d=%d L1=%d n_gam=%d K_eps<=%s c_rate>=%s  T0>=%s  P(q<qmin)<= %s exp(-c_rate/T)" % (
            row["ga"], row["gb"], d, L1, ngam, sig_up(Keps.hi), sig_dn(rate.lo), sig_dn(T0), sig_up(C.hi)))
    print("T=0 corollary constants:")
    for row in results:
        if not row["T0"]:
            continue
        d = row["d"]
        eps0 = Fr(1, 2 * K * (d + 1) ** 5)
        print("[%s,%s]: d=%d  eps0 <= %s suffices;  P(q<qmin(Pi_0)) <= %s eps0" % (
            row["ga"], row["gb"], d, sig_dn(eps0), sig_up(Fr(192 * (d + 1), 47))))
    print("qmin(Pi_0)=%.6f qmin(Pi_1)=%.6f" % (float(qmin0), float(qmin1)))
    # ---- V4
    log, (qb_lo, qb_hi, qp_lo, qp_hi, THETA) = v4_certificate(Fr(7, 10))
    print("V4 at gamma=7/10: q_b in [%.12f, %.12f], q_+* in [%.12f, %.12f], theta=%s" % (
        float(qb_lo), float(qb_hi), float(qp_lo), float(qp_hi), THETA))
    for l in log:
        print("   ", l)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
