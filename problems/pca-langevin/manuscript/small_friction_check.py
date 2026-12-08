#!/usr/bin/env python3
"""small_friction_check.py -- computer-assisted steps of the manuscript's section sl:part:small (Small friction).

Synchronized mode of the inertial Toom array at T = 0:
    Q' = P,   P' = -gamma P + h(Q) + chi(Q) + G(t),
    h(q) = q - q^3,  chi(q) = max(-1, min(1, 10 q)),  |G| <= 1/10.

Checks (all exact; the manuscript says how they are used; names sl:... are its LaTeX labels):
  A. constants: z_lo (V_eff < 0 on (0, z_lo]), s < z_lo, the saddle q_s of U_L,
     sign of U_L' and U_R' on the intervals used, the minimum q_+ of U_R;
  A'. constants of sl:sec:sf-field (fields of size eps in (0, 1/10], gamma <= eps/3):
     the velocity bound, the turning-point bounds and the rational inequalities
     of sl:lem:sf-gain, sl:lem:sf-theta and of sl:lem:sf-capture with E_1 = -eps^2/100;
  B. the swing certificate at gamma_ref: a chain of reference swings from
     (1, 0), ending with a left swing that passes q_b = 1/200 < q_s.

Arithmetic: exact rationals (fractions.Fraction).  Polynomials with rational
coefficients are evaluated exactly at rational points; ranges on cells use exact
monotonicity tests and, where these fail, the mean-value form with bisection.
Square roots are enclosed by exact integer square roots, and sums are rounded
outward to multiples of 2^-80.  A strict inequality is accepted only if it holds
for the enclosures.  Floats are used only to print.  Nothing is cached, and no
file is imported.  Standard library only.
"""
from fractions import Fraction as Fr
from math import isqrt
import sys

PREC = 80
SC = 1 << PREC


def dn(x):
    """round down to a multiple of 2^-PREC"""
    return Fr((x.numerator * SC) // x.denominator, SC)


def up(x):
    """round up to a multiple of 2^-PREC"""
    return Fr(-((-x.numerator * SC) // x.denominator), SC)


def sqrt_dn(x):
    """lower bound for sqrt(x), x >= 0 rational"""
    assert x >= 0
    n = (x.numerator * SC * SC) // x.denominator
    return Fr(isqrt(n), SC)


def sqrt_up(x):
    """upper bound for sqrt(x), x >= 0 rational"""
    assert x >= 0
    n = -((-x.numerator * SC * SC) // x.denominator)
    r = isqrt(n)
    if r * r < n:
        r += 1
    return Fr(r, SC)


# ---------------------------------------------------------------- polynomials (rational coefficients)
def pev(p, x):
    r = Fr(0)
    for a in reversed(p):
        r = r * x + a
    return r


def pder(p):
    return [i * p[i] for i in range(1, len(p))]


def pnaive(p, a, b):
    """crude enclosure of p on [a, b] by interval Horner (exact rational endpoints)"""
    lo, hi = Fr(0), Fr(0)
    for c in reversed(p):
        cands = (lo * a, lo * b, hi * a, hi * b)
        lo, hi = min(cands) + c, max(cands) + c
    return lo, hi


def prange(p, a, b, depth=0):
    """enclosure (lo, hi) of p on [a, b], a <= b"""
    if a == b:
        v = pev(p, a)
        return v, v
    dlo, dhi = pnaive(pder(p), a, b)
    if dlo > 0 or dhi < 0:          # monotone on [a, b]: exact range
        pa, pb = pev(p, a), pev(p, b)
        return min(pa, pb), max(pa, pb)
    if depth < 6:
        m = (a + b) / 2
        l1, h1 = prange(p, a, m, depth + 1)
        l2, h2 = prange(p, m, b, depth + 1)
        return min(l1, l2), max(h1, h2)
    m = (a + b) / 2                 # mean-value form
    pm = pev(p, m)
    r = (b - a) / 2 * max(abs(dlo), abs(dhi))
    return pm - r, pm + r


def neg_on(p, a, b, depth=0, maxdepth=40):
    """True iff verified p < 0 on [a, b]"""
    lo, hi = prange(p, a, b)
    if hi < 0:
        return True
    if depth >= maxdepth:
        return False
    m = (a + b) / 2
    return neg_on(p, a, m, depth + 1, maxdepth) and neg_on(p, m, b, depth + 1, maxdepth)


def pos_on(p, a, b):
    return neg_on([-c for c in p], a, b)


# ---------------------------------------------------------------- piecewise potentials
G0 = Fr(1, 10)
CCHI = Fr(1, 10)
S = Fr(19, 10)           # pumping is switched off above s on right swings
THETA = Fr(1, 50)        # theta-rule on the left phases L_1..L_{N-1}
QB = Fr(1, 200)          # target of the final left swing (below the saddle q_s)
ZLO = Fr(198, 100)       # V_eff < 0 on (0, ZLO]

# polynomials as coefficient lists [c0, c1, c2, c3, c4]
QUART = [Fr(0), Fr(0), Fr(-1, 2), Fr(0), Fr(1, 4)]          # q^4/4 - q^2/2


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


# V_eff = q^4/4 - q^2/2 - Phi(q),  Phi(q) = 5 q^2 (|q| <= 1/10),  |q| - 1/20 (|q| >= 1/10)
VE_out_pos = padd(QUART, [Fr(1, 20), Fr(-1)])               # q >= 1/10
VE_mid = padd(QUART, [Fr(0), Fr(0), Fr(-5)])                # |q| <= 1/10
VE_out_neg = padd(QUART, [Fr(1, 20), Fr(1)])                # q <= -1/10


def piece_list(kind):
    """list of (a, b, poly) with poly = potential on [a, b]; a, b may be None (infinite)"""
    if kind == "L":      # U_L = V_eff + q/10
        return [(None, -CCHI, padd(VE_out_neg, [0, G0])),
                (-CCHI, CCHI, padd(VE_mid, [0, G0])),
                (CCHI, None, padd(VE_out_pos, [0, G0]))]
    if kind == "R":      # U_R = V_eff - q/10 (q <= s), V_eff + q/10 - s/5 (q >= s)
        return [(None, -CCHI, padd(VE_out_neg, [0, -G0])),
                (-CCHI, CCHI, padd(VE_mid, [0, -G0])),
                (CCHI, S, padd(VE_out_pos, [0, -G0])),
                (S, None, padd(VE_out_pos, [-S / 5, G0]))]
    raise ValueError(kind)


def pieces_on(kind, a, b):
    """pieces of the potential meeting [a, b]: list of (a', b', poly)"""
    out = []
    for (pa, pb, poly) in piece_list(kind):
        lo = a if pa is None else max(a, pa)
        hi = b if pb is None else min(b, pb)
        if lo <= hi:
            out.append((lo, hi, poly))
    return out


def U_at(kind, x):
    for (pa, pb, poly) in piece_list(kind):
        if (pa is None or pa <= x) and (pb is None or x <= pb):
            return pev(poly, x)
    raise AssertionError


def U_range(kind, a, b):
    lo, hi = None, None
    for (pa, pb, poly) in pieces_on(kind, a, b):
        l, h = prange(poly, pa, pb)
        lo = l if lo is None else min(lo, l)
        hi = h if hi is None else max(hi, h)
    return lo, hi


def Ud_range(kind, a, b):
    """enclosure of U' on [a, b] (one-sided derivatives at the kinks included)"""
    lo, hi = None, None
    for (pa, pb, poly) in pieces_on(kind, a, b):
        l, h = prange(pder(poly), pa, pb)
        lo = l if lo is None else min(lo, l)
        hi = h if hi is None else max(hi, h)
    return lo, hi


# ---------------------------------------------------------------- A. constants
def bisect_root(p, a, b, n=90):
    """p(a) < 0 < p(b) or p(a) > 0 > p(b); returns an enclosure (lo, hi) of a root"""
    fa, fb = pev(p, a), pev(p, b)
    assert fa * fb < 0
    for _ in range(n):
        m = (a + b) / 2
        fm = pev(p, m)
        if (fm < 0) == (fa < 0):
            a, fa = m, fm
        else:
            b = m
    return a, b


def constants():
    out = {}
    # z_lo: V_eff < 0 on (0, ZLO].  On (0, 1/10]: V_eff = q^4/4 - 11 q^2/2 < 0 (q^2 < 22).
    # On [1/10, ZLO]: V_eff' = q^3 - q - 1 changes sign once (at q*), so the max is at an endpoint.
    assert pev(VE_mid, CCHI) < 0 and pev(VE_out_pos, CCHI) == pev(VE_mid, CCHI)
    # V_eff < 0 on (0, 1/10]: V_eff = q^2 (q^2/4 - 11/2) there
    assert neg_on([Fr(-11, 2), Fr(0), Fr(1, 4)], Fr(0), CCHI)
    assert pev(VE_out_pos, ZLO) < 0
    assert neg_on(padd(pder(VE_out_pos), []), CCHI, Fr(13, 10))      # V_eff' < 0 on [1/10, 13/10]
    assert pos_on(pder(pder(VE_out_pos)), Fr(13, 10), ZLO)             # V_eff convex on [13/10, ZLO]
    # (with V_eff' < 0 on [1/10,13/10] and convexity on [13/10,ZLO], max over [1/10,ZLO] is at an end)
    assert S < ZLO
    out["Veff(ZLO)"] = pev(VE_out_pos, ZLO)
    out["s/5 (bound for the crossing energy)"] = S / 5
    out["ZLO/5 (capture threshold)"] = ZLO / 5
    out["Veff(1) (energy of the all-plus state)"] = pev(VE_out_pos, Fr(1))
    assert pev(VE_out_pos, Fr(1)) < 0
    # saddle q_s of U_L in (0, 1/10): U_L' = q^3 - 11 q + 1/10 there
    ULd_mid = pder(padd(VE_mid, [0, G0]))
    qs = bisect_root(ULd_mid, Fr(0), CCHI)
    out["q_s"] = qs
    assert QB < qs[0]
    assert pos_on(ULd_mid, Fr(0), QB)                                  # U_L' > 0 on [0, q_b]
    kappa1 = pev(ULd_mid, QB)                                          # U_L' decreasing on [0, 1/10]
    assert neg_on(pder(ULd_mid), Fr(0), CCHI)
    out["kappa1=U_L'(q_b)"] = kappa1
    assert kappa1 > 0
    # U_L' < 0 on [THETA, 13/10]: no critical point of U_L there
    assert neg_on(ULd_mid, THETA, CCHI)
    assert neg_on(pder(padd(VE_out_pos, [0, G0])), CCHI, Fr(13, 10))
    # U_L' > 0 on [13/10 + 1/100, 3]: left swings started there move left
    assert pos_on(pder(padd(VE_out_pos, [0, G0])), Fr(131, 100), Fr(3))
    # U_L' > 0 and U_R' > 0 on [3, oo): both are q^3 - q - 9/10 there (U_R beyond s);
    # their derivative 3 q^2 - 1 is increasing on [0, oo) and positive at 3
    assert pder(padd(VE_out_pos, [0, G0])) == pder(padd(VE_out_pos, [-S / 5, G0]))
    assert pev(pder(padd(VE_out_pos, [0, G0])), Fr(3)) > 0
    assert pev([Fr(-1), Fr(0), Fr(3)], Fr(3)) > 0
    # U_R' < 0 on (0, q_+): q^3 - 11 q - 1/10 on [0, 1/10], q^3 - q - 11/10 on [1/10, q_+)
    URd_mid = pder(padd(VE_mid, [0, -G0]))
    assert neg_on(URd_mid, Fr(0), CCHI)
    URd_out = pder(padd(VE_out_pos, [0, -G0]))                         # q^3 - q - 11/10
    qp = bisect_root(URd_out, Fr(13, 10), Fr(14, 10))
    out["q_+"] = qp
    assert qp[0] >= Fr(131, 100)                                       # q_+ > 131/100
    assert pos_on(pder(URd_out), Fr(13, 10), Fr(14, 10))               # q_+ unique in [13/10, 14/10]
    assert neg_on(URd_out, CCHI, qp[0])
    assert pos_on(URd_out, qp[1], S)                                   # U_R' > 0 on (q_+, s]
    assert pos_on(pder(padd(VE_out_pos, [-S / 5, G0])), S, Fr(3))      # and on [s, 3]
    # left-basin rest points used in the capture lemma (sl:lem:sf-capture)
    # leftward braked leg: U_1 = V_eff - q/10; rightward braked leg: U_2 = V_eff + q/10
    U1n = padd(VE_out_neg, [0, -G0]); U1m = padd(VE_mid, [0, -G0])
    r1 = bisect_root(pder(U1n), Fr(-14, 10), Fr(-12, 10))              # q^3 - q + 9/10
    r1m = bisect_root(pder(U1m), Fr(-1, 10), Fr(-1, 1000))             # q^3 - 11 q - 1/10
    U2n = padd(VE_out_neg, [0, G0])
    r2 = bisect_root(pder(U2n), Fr(-14, 10), Fr(-13, 10))              # q^3 - q + 11/10
    # V_eff at these points (negative); E_1 = -1/10000 lies above V_eff(r1m)
    v_r1 = max(U_range_ve(r1)); v_r1m = max(U_range_ve(r1m)); v_r2 = max(U_range_ve(r2))
    out["leftward rest points"] = (r1, r1m, v_r1, v_r1m)
    out["rightward rest point"] = (r2, v_r2)
    assert v_r1 < Fr(-1, 10000) and v_r1m < Fr(-1, 10000) and v_r2 < Fr(-1, 10000)
    # these are the only zeros of U_1' resp. U_2' on [-z0', 0): checked by sign
    # U_1' = q^3 - q + 9/10 on (-oo,-1/10]: one real root (cubic with discriminant < 0)
    assert 4 * 1 ** 3 - 27 * Fr(9, 10) ** 2 < 0      # disc of q^3 - q + c is 4 - 27 c^2
    assert 4 * 1 ** 3 - 27 * Fr(11, 10) ** 2 < 0
    # U_1' on [-1/10, 0): q^3 - 11 q - 1/10, decreasing there, one root r1m
    assert neg_on(pder(pder(U1m)), Fr(-1, 10), Fr(0))
    # U_2' on [-1/10, 0]: q^3 - 11 q + 1/10 > 0 (no rest point in [-1/10, 0])
    assert pos_on(pder(padd(VE_mid, [0, G0])), Fr(-1, 10), Fr(0))
    # forces at q <= -ZLO on the rightward leg: h + chi - 1/10 = -(q^3 - q + 11/10) > 0
    assert neg_on(pder(U2n), Fr(-3), -ZLO)
    # V_eff(-1/10) bound: on [-1/10, 0], V_eff >= V_eff(-1/10)
    out["Veff(-1/10)"] = pev(VE_mid, -CCHI)
    return out


def U_range_ve(enc):
    lo, hi = enc
    return prange(VE_out_neg, lo, hi) if hi <= -CCHI else prange(VE_mid, lo, hi)


# ---------------------------------------------------------------- A'. constants of sl:sec:sf-field
def constants_eps(c):
    """Exact checks for sl:sec:sf-field (fields of size eps <= 1/10, gamma <= eps/3).
    All of them are independent of eps; eps enters the text only through the
    analytic reductions stated there."""
    out = {}
    CUB = [Fr(-1), Fr(-1), Fr(0), Fr(1)]                               # q^3 - q - 1 (root q*)
    PBAR = Fr(47, 25)                                                  # velocity bound
    lam = 1 - PBAR / 3                                                 # 28/75
    Lam = 1 + PBAR / 3                                                 # 122/75
    assert lam == Fr(28, 75) and Lam == Fr(122, 75)
    # V_eff >= VMIN on R: checked on [1/10, 3]; V_eff is increasing on [q*, oo) and even,
    # and V_eff >= V_eff(1/10) on [-1/10, 1/10]
    VMIN = Fr(-1387, 1000)
    assert pos_on(padd(VE_out_pos, [-VMIN]), CCHI, Fr(3))
    assert pev(VE_out_pos, Fr(3)) > VMIN and pev(VE_mid, CCHI) > VMIN
    assert pev(CUB, Fr(1)) < 0 < pev(CUB, Fr(133, 100))                # 1 < q* < 133/100
    assert pev(CUB, S) > 0                                             # q* < s
    # before the crossing E <= 2 eps s <= 19/50, hence |P| < PBAR
    assert 2 * G0 * S == Fr(19, 50)
    assert 2 * (Fr(19, 50) - VMIN) < PBAR ** 2
    # turning points (sl:lem:sf-gain)
    assert pev(VE_out_pos, Fr(1)) == Fr(-6, 5)
    assert pev(VE_out_pos, Fr(159, 100)) < Fr(-6, 5)                   # case A: w > 159/100
    assert pev(VE_out_pos, Fr(203, 100)) > G0 * S                      # case B: w < 203/100
    v_r1 = c["leftward rest points"][2]                                # = V_eff(rho_9) (evenness)
    v_r2 = c["rightward rest point"][1]                                # = V_eff(q_+)
    assert v_r1 < Fr(-138, 100) and v_r2 < Fr(-138, 100) and Fr(-138, 100) < Fr(-6, 5)
    # gain per cycle (sl:lem:sf-gain)
    gA = lam * 2 * (Fr(159, 100) - 1)
    pre = lam * (Fr(9, 10) + (S - Fr(133, 100))) - Lam * (Fr(203, 100) - S)
    gB = lam * 2 * (S - 1) - Lam * (Fr(203, 100) - S)
    assert gA >= Fr(2, 5) and pre > 0 and gB >= Fr(2, 5)
    # theta-passage (sl:lem:sf-theta(a)), theta = eps/5
    pas = lam / 5 - Fr(1, 22) - Fr(1, 250000)
    assert pas > 0
    # one theta-switch suffices (sl:lem:sf-theta(b) and the proof of sl:thm:sf-field): 2/5 - (11/50) eps > 0
    assert Fr(2, 5) - Fr(11, 50) * G0 > 0
    # capture with E_1 = -eps^2/100 (sl:lem:sf-capture): V_eff(-eps/11) < E_1
    assert G0 ** 2 / (4 * 11 ** 4) < Fr(1, 22) - Fr(1, 100)
    out["lambda, Lambda"] = (lam, Lam)
    out["2(19/50 - VMIN), PBAR^2"] = (2 * (Fr(19, 50) - VMIN), PBAR ** 2)
    out["Veff(159/100), Veff(203/100)"] = (pev(VE_out_pos, Fr(159, 100)), pev(VE_out_pos, Fr(203, 100)))
    out["gains: case A, case B (pre), case B"] = (gA, pre, gB)
    out["theta-passage margin (units eps^2)"] = pas
    return out


# ---------------------------------------------------------------- B. swings
def swing(kind, v, end, gam, ncell, iters=8):
    """Reference swing from rest at v toward 'end' with potential U_kind, friction gam.
    Y(q) = U(v) - U(q) - gam * int_{between v and q} sqrt(2Y).
    Returns (r, full): the swing passes every point between v and r, r included,
    with P != 0; full is True iff r == end."""
    sgn = 1 if end > v else -1
    h = abs(end - v) / ncell
    pts = [v + sgn * i * h for i in range(ncell + 1)]
    Uv = U_at(kind, v)
    Amin, Amax = [], []
    for i in range(ncell):
        a, b = min(pts[i], pts[i + 1]), max(pts[i], pts[i + 1])
        lo, hi = U_range(kind, a, b)
        Amin.append(Uv - hi)
        Amax.append(Uv - lo)
    # first cell: U' has the sign of the swing direction, |U'| in [m1, M1]
    a0, b0 = min(pts[0], pts[1]), max(pts[0], pts[1])
    dlo, dhi = Ud_range(kind, a0, b0)
    if sgn < 0:
        assert dlo > 0, "sign of U' on the first cell (left swing)"
        m1, M1 = dlo, dhi
    else:
        assert dhi < 0, "sign of U' on the first cell (right swing)"
        m1, M1 = -dhi, -dlo
    root = sqrt_up(2 * M1 * h)                       # sqrt(2 M1 h)
    # Y(q) >= |v-q| (m1 - (2/3) gam sqrt(2 M1 |v-q|)) > 0 on the first cell
    assert gam * root * Fr(2, 3) < m1, "first cell"
    I0 = up(root * h * Fr(2, 3))                     # int_cell0 sqrt(2Y) <= (2/3) sqrt(2 M1) h^{3/2}
    Yup = [max(a, Fr(0)) for a in Amax]
    Ylo = [Fr(0)] * ncell
    for _ in range(iters):
        cum = I0
        for i in range(1, ncell):
            cum = up(cum + h * sqrt_up(2 * max(Yup[i], Fr(0))))
            Ylo[i] = dn(Amin[i] - gam * cum)
        cum = Fr(0)
        for i in range(1, ncell):
            Yup[i] = up(Amax[i] - gam * cum)
            cum = dn(cum + h * sqrt_dn(2 * max(Ylo[i], Fr(0))))
    last = 1
    while last < ncell and Ylo[last] > 0:
        last += 1
    return pts[last], last == ncell


def dyadic_dn(x, bits=30):
    return Fr((x.numerator << bits) // x.denominator, 1 << bits)


def dyadic_up(x, bits=30):
    return Fr(-((-(x.numerator << bits)) // x.denominator), 1 << bits)


def certificate(gam, ncell, qp_hi, maxsteps=60, verbose=True):
    """Chain of reference swings at friction gam.  Returns the list of certified
    turning-point bounds and N (number of left phases)."""
    u = Fr(1)                                        # start (1, 0): first a right swing
    log = []
    prev_v = None
    for j in range(1, maxsteps + 1):
        # right swing R_j from rest at u (u is an upper bound for the true start)
        assert Fr(0) < u < Fr(13, 10)
        r, full = swing("R", u, Fr(3), gam, ncell)
        assert not full
        v = dyadic_dn(r)
        assert v > qp_hi, "R_%d does not pass q_+" % j
        if prev_v is not None:
            assert v > prev_v, "no pumping certified at step %d" % j
        prev_v = v
        # final left swing from v: does it pass q_b?
        rL, fullL = swing("L", v, QB, gam, ncell)
        log.append((j, u, v, rL, fullL))
        if verbose:
            print("  step %2d: R from u <= %.6f reaches v >= %.6f;  L from v reaches %.6f%s"
                  % (j, float(u), float(v), float(rL), "  (passes q_b: escape)" if fullL else ""))
            sys.stdout.flush()
        if fullL:
            return log, j
        # left swing L_j with the theta-rule: next right swing starts at u_j <= max(reach, THETA)
        if rL <= THETA:
            u = THETA
        else:
            u = dyadic_up(rL)
        assert u < Fr(13, 10)
    raise AssertionError("no escape certified")


def main():
    print("A. constants")
    c = constants()
    for k, val in c.items():
        if isinstance(val, tuple):
            print("  %s: %s" % (k, ", ".join(
                "[%.12g, %.12g]" % (float(x[0]), float(x[1])) if isinstance(x, tuple) else "%.6g" % float(x)
                for x in val)))
        else:
            print("  %s: %.9g" % (k, float(val)))
    print("A'. constants for fields of size eps (gamma <= eps/3)")
    ce = constants_eps(c)
    for k, val in ce.items():
        if isinstance(val, tuple):
            print("  %s: %s" % (k, ", ".join("%.9g" % float(x) for x in val)))
        else:
            print("  %s: %.9g" % (k, float(val)))
    qp_hi = c["q_+"][1]
    gam = Fr(sys.argv[1]) if len(sys.argv) > 1 else Fr(3, 40)
    ncell = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    print("B. swing certificate at gamma_ref = %s, %d cells per swing" % (gam, ncell))
    log, N = certificate(gam, ncell, qp_hi)
    print("  N = %d left phases (theta-rule on L_1..L_%d)" % (N, N - 1))
    if len(sys.argv) <= 1:
        assert N == 29
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
