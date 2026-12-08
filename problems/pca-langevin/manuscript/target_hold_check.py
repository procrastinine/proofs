#!/usr/bin/env python3
"""Rigorous checks for the joint hold with the target interpolated, theta = 0 (manuscript: tq:sec:fs-target, tq:sec:limit-target).

    python3 -I -B target_hold_check.py          standard library only (Python 3.10+); imports
                                                readers_check.py and check_sharp.py from the same
                                                directory; ends with ALL CHECKS PASSED

Refuses to run under -O (the checks are asserts).  The full SHA-256 of readers_check.py and check_sharp.py
are computed from their bytes and asserted against the values recorded below BEFORE either is imported;
imported modules are compiled from source (sys.pycache_prefix is a new empty directory, removed at exit).
The script prints its own SHA-256.  Asserted, not only printed: the numbers that the manuscript states
for tq:lem:floor, tq:prop:target-obstruction, tq:cor:target-route(b) and the rows of
tq:tab:target-polygons, and the durations and E_cat of tq:thm:fs-target.  Not asserted: the
illustrations and the numbers that the manuscript checks by hand in its proofs.
Names tq:... are LaTeX labels of the manuscript (majority-vote-memory.tex in this folder); (M1), (W1),
(B0), (B2) and (H1')-(H3') are hypotheses of its theorems tq:thm:capped and tq:thm:quartic.

  A  What the hold must deliver.  check_sharp.evaluate at theta = 0 on the rows K4c', K4q' of tq:thm:fs-interval
     (kappa = 1/4, published frictions 1, 1, 4 sqrt 2, chi_A, N_0 = gbar = 1/400, hold interval
     [109/200, 291/200], c_w = 1/100, g_0 = 1/150, lambda_B = 1/4, tau_R = 260, s_B = 30): every condition
     except (H1')-(H3') holds.  tq:lem:floor: (W1), (B0), (B2) force T_min > T_* for all auxiliary
     numbers; T_* and M(-X, b, b) < T_* for b = 5404/10^4 (kappa = 1/4) and b = 5341/10^4
     (kappa = 81/400) with the published N_0, gbar; T_* is nondecreasing in (N_0, gbar), and T_*^0 = T_*(0, 0)
     and M(-X, b, b) < T_*^0 for b = 5239/10^4 and b = 5180/10^4 (every N_0 > 0, gbar >= 0); in rational
     interval arithmetic (readers_check.I).
  B  Consistency check of the polynomial identities in the proof of tq:lem:one-reader (proved by expansion):
     T = a d + s, d (rho - T) = d rho - a d^2 - d s, d - (1 - s^2)/2 = (b - c)^2/8,
     d_hi - X s - d = (X - b)(X - c)/2, d_hi + X s - d = (X + b)(X + c)/2; M odd, dM/da even.
  C  tq:prop:target-obstruction.  Validated integration of the theta = 0 joint-hold system with three identical
     readers (state (q, u, rho, w)), eta = g = 0, (b, c) = (-X, -X) on [0, t_s) and (X, -X) afterwards,
     (q, u)(0) = (1, -27/100), (rho, w)(0) = (-1, -27/100):
       kappa = 1/4    (gamma_1 = gamma_2 = 1,    t_s = 15/8):  q(t*) < 7/25 at a time t* < 5;
       kappa = 81/400 (gamma_1 = gamma_2 = 9/10, t_s = 29/16): q(t*) < 1/2 at a time t* < 5;
     and 0 <= q <= 5/4 on the whole time interval integrated.  Initial data inside G_0 x P_0 for every
     g_1 <= 1 and all N_0 > 0, gbar >= 0 (q_G = g_1 - N_0/nu_3 < 1 <= 201/200 <= a_q,
     27/100 <= P_flat = c_0/(4 sqrt 2) + 1/200 <= P_S').  tq:cor:target-route(b): theta(15) (201/200 + Mbar
     + P_flat/lambda) > 1/100 with theta(t) = (1 + lambda t) exp(-lambda t), so every tau_M allowed by
     (M1) exceeds 15 > t*.
     Method: interval Taylor series of order 24 for the polynomial vector field on {0 <= q <= 1} and on
     {1 <= q <= 5/4} (chi_A = q, resp. q - 2(q-1)^2), with the Lagrange remainder enclosed on an a priori
     box B that satisfies Y + [0,h] f(B) inside int B; where B meets both pieces, the order-0 enclosure
     Y + h f(B) with the piecewise interval extension of chi_A, chi_A'.  Arithmetic: intervals with
     endpoints in 2^-256 Z, rounded outward after every multiplication and division.
  D  tq:thm:fs-target (the paper's friction schedule at theta = 0 for kappa <= 1/13).  check_sharp.evaluate at
     theta = 0 on the rows P5, QP5 of tq:tab:fs (kappa = 1/8, frictions 2 sqrt(kappa),
     2 sqrt(kappa), 4 sqrt 2, hold interval [27/50, 73/50], c_w = 3/100, g_0 = 1/50, lambda_B = 1/2) and on
     the same rows at kappa = 1/13 with the durations of tq:thm:fs-target: every condition except (H1')-(H3')
     holds.  tq:prop:target-polygons: twelve polygons for gamma_1 = 2 sqrt(kappa) in [0.0447, 0.5548],
     checked in exact arithmetic against the asymmetric force bound of tq:lem:one-reader,
         -chi_A'(q) (A_- + B_- chi_A(q)) - gbar <= f <= chi_A'(q) C_+ / (chi_A(q) + 1/X) + gbar,
     with A_- >= 3 kappa_b d_hi Q_r, B_- = 3 kappa_b d_hi^2, C_+ >= 3 kappa_b (Q_r + d_hi/X)^2 / 4 at
     kappa_b = gamma_b^2/4, N^b = max(gamma_b/400, N_0), gbar^b = max(kappa_b/100, gbar); each polygon is
     checked at both ends of its gamma interval (the edge functions m_e are polynomials in the edge
     parameter after multiplying by chi_A + 1/X > 0 where nu_u > 0; centred form with bisection), and
     q(polygon) in [0.54, 1.46].  On each row the closed-form outward end (Q_r + d_hi/X)^2 / (4 (a + 1/X)),
     with Q_r at kappa_b and a = min q(polygon), is below d_hi Q_r (remark after tq:prop:target-polygons).  The rows chain,
     0.5548^2 >= 4/13 and 0.0447^2 <= 4/2000.  A grid check of the one-reader bounds of tq:lem:one-reader
     (consistency only; the lemma is proved in the text).
Printed bounds are rounded outward (lower bounds down, upper bounds up).  Nothing is cached.
"""
import atexit
import hashlib
import math
import os
import shutil
import sys
import tempfile
import time
from fractions import Fraction as Fr

if sys.flags.optimize:
    raise SystemExit("target_hold_check.py: the checks are asserts; do not run under -O")
_PYC = tempfile.mkdtemp()
atexit.register(shutil.rmtree, _PYC, True)
sys.pycache_prefix = _PYC
here = os.path.dirname(os.path.abspath(__file__))
IMPORTED = {  # full SHA-256 of the imported files
    "readers_check.py": "cbe24cb200874098f3fbc29b99b2d9e86ec00010035ae094ccb9b01d3be67073",
    "check_sharp.py": "0f52d5b1c005dfa41c4321a246757bf37d5d0d53e6ccc419c4a7a4a443c65bc1",
}
for _name, _sha in IMPORTED.items():            # hashed from their bytes BEFORE anything is imported
    with open(os.path.join(here, _name), "rb") as _fh:
        assert hashlib.sha256(_fh.read()).hexdigest() == _sha, "%s does not have the recorded SHA-256" % _name
sys.path.insert(0, here)
import readers_check as RC                      # noqa: E402
assert os.path.dirname(os.path.abspath(RC.__file__)) == here
XS = Fr(9, 8)
DLO, DHI = (1 - XS * XS) / 2, (1 + XS * XS) / 2
MBAR = (XS + XS ** 3) / 2


def Mf(a, b, c):
    return (a + b + c - a * b * c) / 2


def sci_up(x, digits=2):
    """x > 0 rounded UP to `digits` significant digits, in scientific notation"""
    x = Fr(x)
    assert x > 0
    e = 0
    while x >= Fr(10) ** (e + 1):
        e += 1
    while x < Fr(10) ** e:
        e -= 1
    m = -((-x * Fr(10) ** (digits - 1 - e)) // 1)          # ceiling
    if m == 10 ** digits:
        m, e = 10 ** (digits - 1), e + 1
    ms = str(m)
    return "%s.%se%d" % (ms[0], ms[1:], e)


# ---------------------------------------------------------------- A: T0 and the floor
def row0(CS, quartic):
    """rows K4c', K4q' (the numbers of tq:thm:fs-interval), with theta = 0"""
    sk, kappa = Fr(1, 2), Fr(1, 4)
    r = dict(name="K4c'0" if not quartic else "K4q'0", kappa=kappa, theta=Fr(0), chi=CS.ChiPoly(Fr(1, 4)),
             g1=2 * sk, g2=2 * sk, g3=CS.SQ32, critical=True, N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa,
             nuL=Fr(3, 4), lamB=Fr(1, 4), hold=("lyap", Fr(91, 200)), g1_barrier=Fr(9, 10), cw=Fr(1, 100),
             qrel=Fr(3, 2), g0=Fr(1, 150))
    if quartic:
        r.update(pin="quartic", lc=3, pcat_lb="43/100000", tauM=Fr(52), tauR=Fr(260),
                 split=[Fr(13), Fr(3), Fr(5, 4), Fr(30)])
    else:
        r.update(Qc=Fr(2), tauM=Fr(30), tauR=Fr(260), split=[Fr(60), Fr(3), Fr(5, 4), Fr(30)])
    Cs, chk = CS.evaluate(r)
    skipped = [lab for lab, ok in chk if lab.startswith(("(H1')", "(H2')", "(H3')"))]
    bad = [lab for lab, ok in chk if not ok and lab not in skipped]
    assert len(skipped) == 3 and not bad, bad
    assert Cs["qmh"].lo <= Fr(109, 200) <= Cs["qmh"].hi and Cs["qph"].lo <= Fr(291, 200) <= Cs["qph"].hi
    return Cs, len(chk) - 3


def floor_Tstar(lam, published=True):
    """tq:lem:floor: T_* with (W1)+(B0)+(B2) => T_min > T_* at kappa = lam^2, for the published N_0 = lam/200,
    gbar = kappa/100, or for N_0 = gbar = 0 (T_*^0; T_* is nondecreasing in N_0 and gbar)"""
    I = RC.I
    lam = Fr(lam)
    kappa = lam * lam
    N0, gb = (I(lam / 200), I(kappa / 100)) if published else (I(0), I(0))
    g2 = I(2 * lam)
    nu3 = 2 * RC.SQ2
    rho = g2 * N0 / kappa
    cstar = (2 * nu3 * N0 + gb) / 4 + 2 * N0 / nu3
    num = cstar + Fr(1, 100) + rho + gb / kappa + (Fr(1, 100) + N0 + (kappa * MBAR + 2 * gb) / g2) / nu3
    return num / (1 + I(kappa) / (g2 * nu3))


def secA(CS):
    print("A (what the hold must deliver at theta = 0; tq:lem:floor)")
    for quartic in (False, True):
        Cs, n = row0(CS, quartic)
        assert n == (23 if quartic else 24)                                   # 23 or 24 conditions
        assert Cs["Tmin"].lo >= Fr(1495, 10000) and Cs["cw_max"].lo >= Fr(139, 10000)
        assert Cs["g0_max"].lo >= Fr(112, 10000)
        print("  %s pin, theta = 0, kappa = 1/4, hold interval [109/200, 291/200]: %d conditions verified,"
              " (H1')-(H3') dropped; T_min >= %s, c_w = 1/100 <= %s, g_0 = 1/150 <= %s; q_G >= %s, a_q <= %s,"
              " P_S' <= %s; F = %s (used only by (H3'))"
              % ("quartic" if quartic else "capped", n, RC.lo_s(Cs["Tmin"].lo, 4), RC.lo_s(Cs["cw_max"].lo, 4),
                 RC.lo_s(Cs["g0_max"].lo, 4), RC.lo_s(Cs["qG"].lo, 5), RC.hi_s(Cs["aq"].hi, 5),
                 RC.hi_s(Cs["PSp"].hi, 5), RC.hi_s(Cs["F"].hi, 3)))
    for lam, cases in ((Fr(1, 2), ((True, Fr(5404, 10000), Fr(142190, 10 ** 6)),
                                   (False, Fr(5239, 10000), Fr(115931, 10 ** 6)))),
                       (Fr(9, 20), ((True, Fr(5341, 10000), Fr(132073, 10 ** 6)),
                                    (False, Fr(5180, 10000), Fr(106446, 10 ** 6))))):
        for published, b, tlow in cases:
            Ts = floor_Tstar(lam, published)
            m = Mf(-XS, b, b)
            assert m < Ts.lo and Ts.lo >= tlow                                # tq:lem:floor
            print("  tq:lem:floor, kappa = %s, %s: %s >= %s > M(-X, b, b) = %s for b = %s, so every accepted hold"
                  " interval has q^_- > %s"
                  % (lam * lam, "published N_0, gbar" if published else "every N_0 > 0, gbar >= 0",
                     "T_*" if published else "T_* >= T_*^0", RC.lo_s(Ts.lo, 6), RC.hi_s(m, 6), RC.lo_s(b, 4),
                     RC.lo_s(b, 4)))
    return Cs


# ---------------------------------------------------------------- B: identities in the proof of tq:lem:one-reader
def secB():
    print("B (identities in the proof of tq:lem:one-reader)")
    G = [Fr(k) for k in range(5)]
    n = 0
    for a in G[:3]:
        for b in G:
            for c in G:
                d, s, T = (1 - b * c) / 2, (b + c) / 2, Mf(a, b, c)
                assert T == a * d + s
                assert d - (1 - s * s) / 2 == (b - c) ** 2 / 8
                assert DHI - XS * s - d == (XS - b) * (XS - c) / 2
                assert DHI + XS * s - d == (XS + b) * (XS + c) / 2
                assert Mf(-a, -b, -c) == -T and (1 - (-b) * (-c)) / 2 == d
                for r in G[:2]:
                    assert d * (r - T) == d * r - a * d * d - d * s
                    n += 1
    print("  T = a d + s, d(rho - T) = d rho - a d^2 - d s, d - (1 - s^2)/2 = (b - c)^2/8,"
          " d_hi -+ X s - d = (X -+ b)(X -+ c)/2, M odd and d = dM/da even: consistency check on %d grid points (proved by expansion in the text)" % n)


# ---------------------------------------------------------------- C: validated integration
PB = 256
ONE = 1 << PB
QMAX = (5 * ONE) // 4


class D:
    """interval [lo, hi] * 2^-256 with integer end points; outward rounding"""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    @staticmethod
    def of(x):
        x = Fr(x)
        return D((x.numerator << PB) // x.denominator, -((-x.numerator << PB) // x.denominator))

    def __add__(s, o):
        return D(s.lo + o.lo, s.hi + o.hi)

    def __neg__(s):
        return D(-s.hi, -s.lo)

    def __sub__(s, o):
        return D(s.lo - o.hi, s.hi - o.lo)

    def __mul__(s, o):
        p = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi)
        return D(min(p) >> PB, -((-max(p)) >> PB))

    def divint(s, n):
        assert isinstance(n, int) and n > 0
        return D(s.lo // n, -((-s.hi) // n))

    def hull(s, o):
        return D(min(s.lo, o.lo), max(s.hi, o.hi))

    def inside(s, o):
        return o.lo < s.lo and s.hi < o.hi

    def width(s):
        return Fr(s.hi - s.lo, ONE)

    def lo_fr(s):
        return Fr(s.lo, ONE)

    def hi_fr(s):
        return Fr(s.hi, ONE)


ZERO = D(0, 0)


def chiA(x):
    """chi_A at a rational x in [0, 5/4]"""
    assert 0 <= x <= Fr(5, 4)
    return x if x <= 1 else x - 2 * (x - 1) ** 2


def dchiA(x):
    assert 0 <= x <= Fr(5, 4)
    return Fr(1) if x <= 1 else 5 - 4 * x


class System:
    """theta = 0 joint-hold system, three identical readers with identical (b, c):
       q' = u, u' = -V'(q) - gamma u + 3 kappa chi'(q) d (r - chi(q) d - s), r' = w, w' = -kappa (r - chi(q) d - s) - gamma w
       (V(q) = (q^2 - 1)^2 on 0 <= q <= 5/4, where all three pins agree)"""

    def __init__(self, kappa, gamma):
        self.k, self.g, self.k3 = D.of(kappa), D.of(gamma), D.of(3 * kappa)
        self.four, self.two, self.five, self.one = D.of(4), D.of(2), D.of(5), D.of(1)

    @staticmethod
    def control(b, c):
        return D.of((1 - b * c) / 2), D.of((b + c) / 2)

    def chi(self, q):     # chi_A nondecreasing on [0, 5/4]
        assert 0 <= q.lo and q.hi <= QMAX
        return D(D.of(chiA(q.lo_fr())).lo, D.of(chiA(q.hi_fr())).hi)

    def dchi(self, q):    # chi_A' nonincreasing on [0, 5/4]
        assert 0 <= q.lo and q.hi <= QMAX
        return D(D.of(dchiA(q.hi_fr())).lo, D.of(dchiA(q.lo_fr())).hi)

    def f(self, z, d, s):
        q, u, r, w = z
        e = r - self.chi(q) * d - s
        return [u, (q - q * q * q) * self.four - self.g * u + self.k3 * self.dchi(q) * d * e, w,
                -(self.k * e) - self.g * w]

    @staticmethod
    def piece(q):
        if 0 <= q.lo and q.hi <= ONE:
            return 1
        if ONE <= q.lo and q.hi <= QMAX:
            return 2
        return 0

    def taylor(self, z, d, s, p, piece):
        """enclosures of the Taylor coefficients 0..p of the solution through every point of the box z"""
        q, u, r, w = [[z[i]] for i in range(4)]
        q2, q3, ch, dch, e, pe = [], [], [], [], [], []
        for k in range(p):
            q2.append(sum_(q[i] * q[k - i] for i in range(k + 1)))
            q3.append(sum_(q2[i] * q[k - i] for i in range(k + 1)))
            if piece == 1:
                ch.append(q[k])
                dch.append(self.one if k == 0 else ZERO)
            else:
                ch.append(q[k] * self.five - q2[k] * self.two - (self.two if k == 0 else ZERO))
                dch.append((self.five if k == 0 else ZERO) - q[k] * self.four)
            e.append(r[k] - ch[k] * d - (s if k == 0 else ZERO))
            pe.append(sum_(dch[i] * e[k - i] for i in range(k + 1)))
            n = k + 1
            q.append(u[k].divint(n))
            u.append(((q[k] - q3[k]) * self.four - self.g * u[k] + self.k3 * d * pe[k]).divint(n))
            r.append(w[k].divint(n))
            w.append((-(self.k * e[k]) - self.g * w[k]).divint(n))
        return q, u, r, w


def sum_(it):
    acc = ZERO
    for x in it:
        acc = acc + x
    return acc


def apriori(S, Y, d, s, h):
    """a box B with Y + [0, h] f(B) inside int(B) and B in 0 <= q <= 5/4, or None"""
    hI = D(0, D.of(h).hi)
    F = S.f(Y, d, s)
    B = [Y[i] + hI * F[i] for i in range(4)]
    for _ in range(30):
        Bi = [D(b.lo - (b.hi - b.lo) // 4 - (1 << (PB - 60)), b.hi + (b.hi - b.lo) // 4 + (1 << (PB - 60))) for b in B]
        if Bi[0].lo < 0 or Bi[0].hi > QMAX:
            return None
        FB = S.f(Bi, d, s)
        new = [Y[i] + hI * FB[i] for i in range(4)]
        if all(new[i].inside(Bi[i]) for i in range(4)):
            return Bi
        B = new
    return None


def step(S, Y, d, s, h, p):
    B = apriori(S, Y, d, s, h)
    if B is None:
        return None
    hh = D.of(h)
    piece = S.piece(B[0])
    if piece == 0:                                  # order 0: y(h) in y(0) + h hull f(B)
        FB = S.f(B, d, s)
        return [Y[i] + hh * FB[i] for i in range(4)], B, 0
    tY = S.taylor(Y, d, s, p, piece)
    tB = S.taylor(B, d, s, p + 1, piece)
    hp1 = D.of(Fr(h) ** (p + 1))
    out = []
    for i in range(4):
        acc = tY[i][p]
        for c in reversed(tY[i][:p]):
            acc = acc * hh + c
        out.append(acc + hp1 * tB[i][p + 1])
    return out, B, piece


def integrate(kappa, gamma, ts, tend, z0, p=24, h0=Fr(1, 64), hmin=Fr(1, 1 << 26)):
    S = System(kappa, gamma)
    ctlC, ctlD = S.control(-XS, -XS), S.control(XS, -XS)
    Y = [D.of(x) for x in z0]
    t, h = Fr(0), h0
    best = None
    qhull = None
    n, n0 = 0, 0
    while t < tend:
        ev = ts if t < ts else tend
        h = min(h, ev - t)
        d, s = ctlC if t < ts else ctlD
        r = step(S, Y, d, s, h, p)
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


def secC(lam_cases):
    print("C (tq:prop:target-obstruction; validated integration)")
    AQ = Fr(201, 200)                            # a_q >= 201/200 for all N_0, gbar >= 0 (gamma_3 = 4 sqrt 2)
    PFL = RC.C0 / (4 * RC.SQ2) + Fr(1, 200)      # P_flat = c_0/(4 sqrt 2) + 1/200 <= P_S' for all N_0, gbar >= 0
    assert PFL.lo >= Fr(27716, 10 ** 5)
    for lam, ts, tend, qbound, tbound, stated in lam_cases:
        kappa, gamma = lam * lam, 2 * lam
        z0 = (Fr(1), Fr(-27, 100), Fr(-1), Fr(-27, 100))
        # q_G = g_1 - N_0/nu_3 < 1 = q(0) (g_1 <= 1 by (B0), N_0 > 0); |rho(0)| <= a_q, |u(0)|, |w(0)| <= P_S'
        assert z0[0] == 1 and z0[0] <= AQ and -z0[1] <= PFL.lo and -z0[2] <= AQ and -z0[3] <= PFL.lo
        assert 0 < lam <= 1                      # critical damping, lambda_+- = lam: the right side of (M1) is 1/100
        m1 = (1 + 15 * lam) * RC.iexp(-15 * lam) * (AQ + MBAR + PFL / lam)
        t0 = time.time()
        best, qh, n, n0 = integrate(kappa, gamma, ts, tend, z0)
        tb, qb, widths = best
        assert qb.hi_fr() < qbound and tb < tbound
        assert 0 <= qh.lo and qh.hi <= QMAX
        q_st, t_st, hlo, hhi, n_st, n0_st, w_st, m1_st = stated              # stated numbers
        assert qb.hi_fr() <= q_st and tb == t_st and qh.lo_fr() >= hlo and qh.hi_fr() <= hhi
        assert n == n_st and n0 == n0_st and max(widths) <= w_st
        assert m1.lo > Fr(1, 100) and m1.lo >= m1_st and tb < 15                # tq:cor:target-route(b)
        print("  kappa = %s (gamma_1 = gamma_2 = %s), switch at t_s = %s: q(t*) <= %s < %s at t* = %s (< %s);"
              " 0 <= %s <= q <= %s <= 5/4 on [0, %s]; %d steps (%d of order 0), widths at t* <= %s; %.1f s"
              % (kappa, gamma, ts, RC.hi_s(qb.hi_fr(), 6), qbound, "%s = %s..." % (tb, RC.lo_s(tb, 5)), tbound,
                 RC.lo_s(qh.lo_fr(), 4), RC.hi_s(qh.hi_fr(), 4), tend, n, n0, sci_up(max(widths)), time.time() - t0))
        print("    initial data in G_0 x P_0 for every g_1 <= 1 and all N_0 > 0, gbar >= 0: q_G = g_1 - N_0/nu_3 < 1"
              " <= 201/200 <= a_q, 27/100 <= P_flat <= P_S' (P_flat = c_0/(4 sqrt 2) + 1/200 >= %s)"
              % RC.lo_s(PFL.lo, 5))
        print("    (M1): theta(15) (201/200 + Mbar + P_flat/lambda) >= %s > 1/100, so every tau_M allowed by"
              " (M1) exceeds 15 > t*" % RC.lo_s(m1.lo, 4))


# ---------------------------------------------------------------- D: the paper's schedule at theta = 0 (asymmetric hold)
EUL = RC.iexp(Fr(1))
CXD = DHI / XS                                   # d_hi / X = 145/144
IXS = 1 / XS                                     # 1/X = 8/9
ROWS = [("0.5509", "0.5548", 3000), ("0.5443", "0.5509", 3000), ("0.528", "0.5443", 3000), ("0.5016", "0.528", 3000),
        ("0.4615", "0.5016", 3000), ("0.3784", "0.4615", 4000), ("0.2838", "0.3784", 4000), ("0.1845", "0.2838", 4000),
        ("0.13", "0.1845", 4000), ("0.0922", "0.13", 4000), ("0.065", "0.0922", 4000), ("0.0447", "0.065", 4000)]   # (gamma_a, gamma_b, vertices)
STATED = {  # tq:tab:target-polygons: vertices, vertex-list hash, upper bounds Q_r, A_-, B_-, C_+, N^b, gbar^b, q- and u-ranges
    ("0.5509", "0.5548"): (2976, "24be7a5d734b3c9d", "1.5617", "0.40838", "0.29625", "0.38076", "0.001388", "0.0007696", "0.5486", "1.2610", "-0.842", "0.923"),
    ("0.5443", "0.5509"): (2970, "3c7c5b04b7b4d9da", "1.5643", "0.40333", "0.29210", "0.37619", "0.001378", "0.0007588", "0.5501", "1.2610", "-0.841", "0.922"),
    ("0.528", "0.5443"): (2967, "272a6a5125e9375d", "1.5687", "0.39486", "0.28514", "0.36851", "0.001361", "0.0007407", "0.5478", "1.2632", "-0.848", "0.928"),
    ("0.5016", "0.528"): (2968, "35c11445f3bd7127", "1.5803", "0.37430", "0.26832", "0.34989", "0.001321", "0.0006970", "0.5541", "1.2631", "-0.847", "0.922"),
    ("0.4615", "0.5016"): (2963, "2ac3f33462bfa1fa", "1.6006", "0.34214", "0.24216", "0.32075", "0.001255", "0.0006291", "0.5650", "1.2622", "-0.843", "0.912"),
    ("0.3784", "0.4615"): (3754, "2601fd9b2cd85796", "1.6359", "0.29601", "0.20499", "0.27891", "0.001154", "0.0005325", "0.5489", "1.2752", "-0.884", "0.948"),
    ("0.2838", "0.3784"): (3766, "0d821b01a359b67a", "1.7328", "0.21080", "0.13781", "0.20152", "0.000947", "0.0003580", "0.5901", "1.2662", "-0.852", "0.896"),
    ("0.1845", "0.2838"): (3775, "6cd4c9b1ea52a1d7", "1.9124", "0.13086", "0.07752", "0.12870", "0.000710", "0.0002014", "0.6168", "1.2617", "-0.836", "0.862"),
    ("0.13", "0.1845"): (3763, "80c10f3dd2ce2952", "2.2990", "0.06649", "0.03277", "0.06976", "0.000462", "0.0000852", "0.7176", "1.2134", "-0.669", "0.680"),
    ("0.0922", "0.13"): (3778, "c25fa942906c4bde", "2.7623", "0.03967", "0.01627", "0.04502", "0.000326", "0.0000423", "0.7421", "1.2011", "-0.627", "0.633"),
    ("0.065", "0.0922"): (3750, "8f988b831007df87", "3.4054", "0.02460", "0.00819", "0.03104", "0.000231", "0.0000213", "0.7398", "1.2039", "-0.636", "0.639"),
    ("0.0447", "0.065"): (3749, "54c78c1b3476cf13", "4.3309", "0.01555", "0.00407", "0.02258", "0.000163", "0.0000106", "0.7073", "1.2240", "-0.704", "0.707"),
}


def Qr_iv(kb, sk):
    """Q_r of tq:sec:constants at kappa_b = sk^2 (critical damping, b_* = 1/(e lam)), published constants;
    asserts a_q < M' and P_S' - lam (M' - a_q) > 0 (so that the closed form below applies)"""
    I = RC.I
    C = RC.published_consts(kb, sk)
    Mp = MBAR + Fr(1, 100)                       # M' = Mbar + gbar/kappa
    aq, PSp = C["aq"], C["PSp"]
    assert RC.lt(aq, Mp)
    inner = PSp - I.of(sk) * (Mp - aq)
    assert inner.lo > 0
    return C, Mp + inner / (EUL * I.of(sk)) + Fr(1, 100)   # + rho_N = gamma_2 N_0 / kappa = 1/100


def coeffs(kb, sk):
    """upper bounds A_-, B_-, C_+ of 3 kappa d_hi Q_r, 3 kappa d_hi^2, 3 kappa (Q_r + d_hi/X)^2 / 4 at kappa_b"""
    C, Qr = Qr_iv(kb, sk)
    assert Qr.lo >= Fr(5, 4)                    # tq:lem:one-reader needs Q >= 5/4
    Am = RC._up((3 * kb * DHI * Qr).hi)
    Bm = 3 * kb * DHI * DHI
    Cp = RC._up((3 * kb * (Qr + CXD) * (Qr + CXD) / 4).hi)
    return C, Qr, Am, Bm, Cp


def _cycle_asym(g, N, Am, Bm, Cp, gb, ds=1e-3, ncyc=40):
    """float: the closed orbit of the extremal inclusion (construction only)"""
    def chi_f(q):
        return q if q <= 1 else (q - 2 * (q - 1) * (q - 1) if q <= 1.25 else 1.125)

    def vel(q, u):
        dc, c = RC.chid_f(q), chi_f(q)
        P = dc * Cp / (c + 8 / 9) + gb
        M = dc * (Am + Bm * c) + gb
        for eta in (-N, N):
            for sg in (-1, 1):
                F = P if sg == 1 else -M
                vq, vu = u + eta, -g * u + 4 * q - 4 * q * q * q + F
                if ((sg == 1) == (vq > 0)) and ((eta == -N) == (vu > 0)):
                    return vq, vu
        eta = -N if (-g * u + 4 * q - 4 * q * q * q + P) > 0 else N
        sg = 1 if u + eta > 0 else -1
        return u + eta, -g * u + 4 * q - 4 * q * q * q + (P if sg == 1 else -M)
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


def build_polygon_asym(g, N, Am, Bm, Cp, gb, nv, bits=24):
    """float construction of candidate vertices (dyadic, denominator 2^24); the rounded vertices are the
    certificate.  Arclength sampling as in readers_check.build_polygon."""
    pts = _cycle_asym(g, N, Am, Bm, Cp, gb, ncyc=int(40 + 12 / g))
    pts.append(pts[0])
    L = [0.0]
    for k in range(1, len(pts)):
        dq_, du_ = pts[k][0] - pts[k - 1][0], pts[k][1] - pts[k - 1][1]
        L.append(L[-1] + math.sqrt(dq_ * dq_ + du_ * du_))
    iq = [max(range(len(pts)), key=lambda k: pts[k][0]), min(range(len(pts)), key=lambda k: pts[k][0])]
    out, j = [], 0
    for sv in sorted([L[-1] * k / nv for k in range(nv)] + [L[k] for k in iq]):
        while L[j + 1] < sv:
            j += 1
        a = (sv - L[j]) / (L[j + 1] - L[j]) if L[j + 1] > L[j] else 0.0
        q = pts[j][0] + a * (pts[j + 1][0] - pts[j][0])
        u = pts[j][1] + a * (pts[j + 1][1] - pts[j][1])
        out.append((Fr(round(q * (1 << bits)), 1 << bits), Fr(round(u * (1 << bits)), 1 << bits)))
    changed = True
    while changed:
        changed = False
        n = len(out)
        for k in range(n):
            a, b, c = out[k - 1], out[k], out[(k + 1) % n]
            if (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0]) >= 0:
                del out[k]
                changed = True
                break
    return out


def check_polygon_asym(Vx, gams, N, Am, Bm, Cp, gb, box):
    """Hypotheses of tq:lem:polygon-asym, exactly: strict convexity (clockwise, winding one), 0 < q < 2, the box strictly
    inside, and m_e < 0 on every edge for each gamma in gams, where
      m_e = nu_q u + |nu_q| N + nu_u (-gamma u - V'(q)) + nu_u^+ Phi_+(q) + nu_u^- Phi_-(q),
      Phi_+ = chi_A'(q) C_+ / (chi_A(q) + 1/X) + gbar,   Phi_- = chi_A'(q) (A_- + B_- chi_A(q)) + gbar.
    For nu_u > 0, m_e < 0 is checked in the form m_e (chi_A + 1/X) < 0 (chi_A + 1/X > 0 for q > 0)."""
    I = RC.I
    padd, pmul, pscal = RC.padd, RC.pmul, RC.pscal
    n = len(Vx)
    Dv = [(Vx[(k + 1) % n][0] - Vx[k][0], Vx[(k + 1) % n][1] - Vx[k][1]) for k in range(n)]
    ups = 0

    def upper(d):
        return d[1] > 0 or (d[1] == 0 and d[0] < 0)
    for k in range(n):
        d1, d2 = Dv[k], Dv[(k + 1) % n]
        assert d1[0] * d2[1] - d1[1] * d2[0] < 0, "not a strict right turn"
        if upper(d1) and not upper(d2):
            ups += 1
    assert ups == 1, "winding number is not one"
    assert all(0 < q < 2 for q, u in Vx)
    N, gb, Am, Bm, Cp = Fr(N), Fr(gb), Fr(Am), Fr(Bm), Fr(Cp)
    for k in range(n):
        (qa, ua), (dq, du) = Vx[k], Dv[k]
        nq, nu = -du, dq
        for bq, bu in box:
            assert nq * (bq - qa) + nu * (bu - ua) < 0, "box not inside"
        qs, us = [I(qa), I(dq)], [I(ua), I(du)]
        cuts = [Fr(0), Fr(1)]
        if dq != 0:
            for qb in (Fr(1), Fr(5, 4)):
                sv = (qb - qa) / dq
                if 0 < sv < 1:
                    cuts.append(sv)
        cuts.sort()
        Vp = padd(pscal(4, pmul(qs, pmul(qs, qs))), pscal(-4, qs))
        for g in gams:
            base = padd(pscal(nq, us), [I(abs(nq) * N)])
            base = padd(base, pscal(nu, padd(pscal(-Fr(g), us), pscal(-1, Vp))))
            for m in range(len(cuts) - 1):
                s0, s1 = cuts[m], cuts[m + 1]
                qm = qa + dq * (s0 + s1) / 2
                if qm <= 1:
                    ch, dch = qs, [I(1)]
                elif qm <= Fr(5, 4):
                    ch = padd(padd(pscal(-2, pmul(qs, qs)), pscal(5, qs)), [I(-2)])
                    dch = padd([I(5)], pscal(-4, qs))
                else:
                    ch, dch = [I(XS)], [I(0)]
                if nu > 0:
                    P = padd(pmul(padd(base, [I(nu * gb)]), padd(ch, [I(IXS)])), pscal(nu * Cp, dch))
                else:
                    P = padd(base, pscal(-nu, padd([I(gb)], pmul(dch, padd([I(Am)], pscal(Bm, ch))))))
                assert RC.max_below(P, s0, s1, 0), "edge %d fails at gamma=%s" % (k, g)
    return (min(q for q, u in Vx), max(q for q, u in Vx), min(u for q, u in Vx), max(u for q, u in Vx))


def onereader_bounds():
    """tq:lem:one-reader, consistency check (the proof is in the text): on a grid of (b, c) in [-X, X]^2, rho in {-Q, Q},
    a in [0, X], -d_hi (Q + a d_hi) <= d (rho - T) <= (Q + d_hi/X)^2 / (4 (a + 1/X)), with equality cases."""
    pts = [XS * Fr(k, 8) for k in range(-8, 9)]
    for Q in (Fr(5, 4), Fr(3, 2), Fr(2)):
        for a in (Fr(0), Fr(1, 2), Fr(1), XS):
            up = (Q + CXD) ** 2 / (4 * (a + IXS))
            for b in pts:
                for c in pts:
                    d = (1 - b * c) / 2
                    T = Mf(a, b, c)
                    for rho in (-Q, Q):
                        v = d * (rho - T)
                        assert -DHI * (Q + a * DHI) <= v <= up
            assert DHI * (-Q - Mf(a, XS, -XS)) == -DHI * (Q + a * DHI)


def sharp_row_D(CS, kappa, quartic, tM, tR, split, pcat=None):
    sk = CS.isq(kappa)
    r = dict(name="P5-0" if not quartic else "QP5-0", kappa=kappa, theta=Fr(0), chi=CS.ChiPoly(Fr(1, 4)),
             g1=2 * sk, g2=2 * sk, g3=CS.SQ32, critical=True, N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa,
             nuL=Fr(3, 4), lamB=Fr(1, 2), hold=("lyap", Fr(23, 50)), g1_barrier=Fr(9, 10), cw=Fr(3, 100),
             qrel=Fr(7, 5), g0=Fr(1, 50), tauM=Fr(tM), tauR=Fr(tR), split=[Fr(x) for x in split])
    if quartic:
        r.update(pin="quartic", lc=3, pcat_lb=pcat)
    else:
        r.update(Qc=Fr(2))
    Cs, chk = CS.evaluate(r)
    skipped = [lab for lab, ok in chk if lab.startswith(("(H1')", "(H2')", "(H3')"))]
    bad = [lab for lab, ok in chk if not ok and lab not in skipped]
    assert len(skipped) == 3 and not bad, bad
    assert Cs["qmh"].lo <= Fr(27, 50) <= Cs["qmh"].hi and Cs["qph"].lo <= Fr(73, 50) <= Cs["qph"].hi
    return Cs, len(chk) - 3


def polygon_row(ga, gbnd, nv):
    ga, gbnd = Fr(ga), Fr(gbnd)
    kb = gbnd * gbnd / 4
    C, Qr, Am, Bm, Cp = coeffs(kb, gbnd / 2)
    N = max(gbnd / 400, C["N0"].hi)
    gbar = max(kb / 100, C["gb"].hi)
    P = build_polygon_asym(float(ga) * (1 - 0.004), float(N) + 0.0025, float(Am) * 1.006 + 0.002,
                           float(Bm) * 1.006, float(Cp) * 1.006 + 0.002, float(gbar) + 0.003, nv)
    r = check_polygon_asym(P, (ga, gbnd), N, Am, Bm, Cp, gbar, RC.BOX)
    return P, r, (Qr, Am, Bm, Cp, N, gbar)


def secD(CS):
    print("D (tq:thm:fs-target: the paper's schedule at theta = 0 for kappa <= 1/13)")
    onereader_bounds()
    print("  tq:lem:one-reader (consistency check only; proved in the text): -d_hi (Q + a d_hi) <= d (rho - T) <="
          " (Q + d_hi/X)^2 / (4 (a + 1/X)) on a 17 x 17 grid of (b, c), rho = +-Q, Q in {5/4, 3/2, 2},"
          " a in {0, 1/2, 1, X}; the lower bound is attained at b = X, c = -X, rho = -Q")
    for kappa, quartic, tM, tR, split, pcat in (
            (Fr(1, 8), False, 26, 140, (23, 3, Fr(5, 4), Fr(19, 2)), None),
            (Fr(1, 8), True, 52, 175, (13, 3, Fr(5, 4), Fr(19, 2)), "43/100000"),
            (Fr(1, 13), False, 34, 175, (23, 3, Fr(5, 4), Fr(19, 2)), None),
            (Fr(1, 13), True, 66, 220, (13, 3, Fr(5, 4), Fr(19, 2)), "266/1000000")):
        Cs, n = sharp_row_D(CS, kappa, quartic, tM, tR, split, pcat)
        assert n == (23 if quartic else 24)
        print("  theta = 0, kappa = %s, %s pin, hold interval [27/50, 73/50], c_w = 3/100, g_0 = 1/50, lambda_B = 1/2:"
              " %d conditions verified, (H1')-(H3') dropped; T_min >= %s, tau_M = %d, tau_R = %d%s"
              % (kappa, "quartic" if quartic else "capped", n, RC.lo_s(Cs["Tmin"].lo, 4), tM, tR,
                 (", E_cat >= %s" % pcat) if quartic else ""))
    assert Fr(ROWS[0][1]) ** 2 >= 4 * Fr(1, 13) and Fr(ROWS[0][1]) ** 2 <= 4 * Fr(1, 8)
    assert Fr(ROWS[-1][0]) ** 2 <= 4 * Fr(1, 2000)
    for j in range(len(ROWS) - 1):
        assert ROWS[j][0] == ROWS[j + 1][1]
    for ga, gbs, nv in ROWS:
        t0 = time.time()
        P, r, (Qr, Am, Bm, Cp, N, gbar) = polygon_row(ga, gbs, nv)
        assert r[0] >= Fr(54, 100) and r[1] <= Fr(146, 100)
        st = STATED[(ga, gbs)]
        assert len(P) == st[0] and RC.vhash(P) == st[1]
        assert Qr.hi <= Fr(st[2]) and Am <= Fr(st[3]) and Bm <= Fr(st[4]) and Cp <= Fr(st[5])
        assert N <= Fr(st[6]) and gbar <= Fr(st[7])
        assert r[0] >= Fr(st[8]) and r[1] <= Fr(st[9]) and r[2] >= Fr(st[10]) and r[3] <= Fr(st[11])
        assert r[0] <= 1                         # so chi_A(q) >= chi_A(r[0]) = r[0] on the polygon
        cf = (Qr + CXD) * (Qr + CXD) / (4 * (r[0] + IXS))
        assert cf.hi < (DHI * Qr).lo             # remark after tq:prop:target-polygons: closed form below d_hi Q_r
        print("  gamma_1 in [%s, %s]: %d vertices, Q_r <= %s, A_- = %s, B_- = %s, C_+ = %s, N^b = %s, gbar^b = %s;"
              " q in [%s, %s], u in [%s, %s]; vertex list sha256 %s; closed-form outward end <= %s < d_hi Q_r (%.0f s)"
              % (ga, gbs, len(P), RC.hi_s(Qr.hi, 4), RC.hi_s(Am, 5), RC.hi_s(Bm, 5), RC.hi_s(Cp, 5), RC.hi_s(N, 6),
                 RC.hi_s(gbar, 7), RC.lo_s(r[0], 4), RC.hi_s(r[1], 4), RC.lo_s(r[2], 3), RC.hi_s(r[3], 3),
                 RC.vhash(P), RC.hi_s(cf.hi, 4), time.time() - t0))


def main():
    t0 = time.time()
    with open(os.path.abspath(__file__), "rb") as fh:
        print("target_hold_check.py, Python %s, sha256 %s" % (sys.version.split()[0], hashlib.sha256(fh.read()).hexdigest()))
    for name, sha in IMPORTED.items():
        with open(os.path.join(here, name), "rb") as fh:
            got = hashlib.sha256(fh.read()).hexdigest()
        assert got == sha, (name, got)
        print("  imported %s, sha256 %s (as recorded)" % (name, sha))
    CS = RC.import_check_sharp()
    secA(CS)
    secB()
    secC([(Fr(1, 2), Fr(15, 8), Fr(5), Fr(7, 25), Fr(5),
           (Fr(273155, 10 ** 6), Fr(288007523, 1 << 26), Fr(2730, 10 ** 4), Fr(10409, 10 ** 4), 407, 4, Fr(3, 10 ** 8),
            Fr(133, 10 ** 4))),
          (Fr(9, 20), Fr(29, 16), Fr(5), Fr(1, 2), Fr(5),
           (Fr(494930, 10 ** 6), Fr(116930715, 1 << 25), Fr(4948, 10 ** 4), Fr(10445, 10 ** 4), 408, 5, Fr(3, 10 ** 9),
            Fr(262, 10 ** 4)))])
    secD(CS)
    print("ALL CHECKS PASSED (%.0f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
