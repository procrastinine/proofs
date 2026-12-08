#!/usr/bin/env python3
"""Rigorous checks for the published protocol for every kappa in [1/8, 4/25] (manuscript: tq:thm:fs-425, tq:sec:proof-joint).

    python3 -I -B interval425_check.py    # Python 3.10+, standard library only; ends with ALL CHECKS PASSED

Imports, from the directory of this file and without modifying them, readers_check.py (interval class I,
exp, the polygon test check_polygon of tq:lem:polygon) and check_sharp.py (the verified
checker of tq:thm:capped and tq:thm:quartic); their SHA-256 prefixes are printed.

What is checked (names tq:... are LaTeX labels of the manuscript majority-vote-memory.tex in this folder):
  A  tq:lem:qsup(i) on each friction cell [g_a, g_b] (lambda = sqrt(kappa) in [g_a/2, g_b/2], cut into
          SUB equal pieces): the constants a_q, P_S' of tq:sec:constants as interval functions of lambda, alpha < 0
          < beta, the bound Q_sup of tq:lem:reader-time, and F^b >= 3 kappa Dbar Q_sup on the whole cell.
  B  tq:lem:polygons-425: for each cell a polygon (dyadic vertices, denominator 2^32) satisfying the hypotheses
          (E1)-(E4) of tq:lem:polygon at both frictions g_a and g_b, with noise N^b = g_b/400 and
          force F^b chi_A' + g_b^2/400: strict convexity, winding one, 0 < q < 2, the box
          [0.89,1.01]x[-0.29,0.29] strictly inside, m_e < 0 on every edge (centred form with bisection);
          q(polygon) inside [107/200, 293/200].  The cells are contiguous, g_a(1) = 707/1000 with
          (707/1000)^2 < 1/2, and g_b(last) = 4/5.
  C  tq:prop:other-425: (a) check_sharp.evaluate at kappa_0 = 4/25 on the rows R3c, R3q of readers_check.py
          (the hypotheses other than the hold).  (b) evaluate_iv = check_sharp.evaluate with its single line
          `kappa = Iv(row["kappa"])` replaced by `kappa = Iv.of(row["kappa"])`, so that kappa may be an
          interval (asserted: the line occurs once; at rational kappa the two functions return identical
          constants and conditions).  On each of 35 cells of [1/8, 4/25] (width 1/1000), with
          sqrt(kappa), N_0 = sqrt(kappa)/200, gbar = kappa/100 and gamma_1 = gamma_2 = 2 sqrt(kappa) as
          interval enclosures over the cell: every condition except (H1')-(H3') holds, for the capped pin
          (tau_M = 30, tau_R = 260, split (60, 3, 5/4, 30)) and the quartic pin (tau_M = 52, tau_R = 260,
          split (13, 3, 5/4, 30), l_c = 3, E_cat >= 43/100000); q_G >= 89/100, a_q <= 101/100,
          P_S' <= 29/100.

Arithmetic: the interval classes of readers_check.py (2^-80) and check_sharp.py (2^-96), rational endpoints
rounded outward; sqrt by integer square roots, exp and log by series with explicit remainders.  A strict
inequality is accepted only if it holds for the whole intervals.  Floats are used only to construct
candidate polygon vertices (rounded to dyadic rationals; the rounded vertices are the certificate,
identified by a printed SHA-256 prefix of the vertex list) and to print.  Printed bounds are rounded
outward (lower bounds down, upper bounds up).  Nothing is cached.
"""
import hashlib
import inspect
import math
import os
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
if sys.path[0] != HERE:
    sys.path.insert(0, HERE)
import readers_check as RC          # noqa: E402
import check_sharp as CS            # noqa: E402

I, lo_s, hi_s, vhash = RC.I, RC.lo_s, RC.hi_s, RC.vhash
MBAR, DHI = RC.MBAR, RC.DHI                      # 1305/1024, 145/128 (chi_A)
QLO, QHI = Fr(107, 200), Fr(293, 200)            # the hold interval
CELLS = [(Fr(707, 1000), Fr(187, 250)), (Fr(187, 250), Fr(387, 500)), (Fr(387, 500), Fr(197, 250)),
         (Fr(197, 250), Fr(199, 250)), (Fr(199, 250), Fr(4, 5))]       # friction cells [g_a, g_b]
SUB = 16                                          # lambda-pieces per cell for tq:lem:qsup(i)
KCELLS = 35                                       # kappa-cells of [1/8, 4/25] in tq:prop:other-425


def report_modules():
    for mod in (RC, CS):
        path = os.path.abspath(mod.__file__)
        assert os.path.dirname(path) == HERE, "%s imported from %s" % (mod.__name__, path)
        with open(path, "rb") as fh:
            print("  imported %s, sha256 %s" % (os.path.basename(path), hashlib.sha256(fh.read()).hexdigest()[:16]))


# ---------------------------------------------------------------- A: the reader bound on cells
def consts_lambda(lam):
    """a_q, P_S' of tq:sec:constants for gamma_3 = 4 sqrt 2 (nu_3^2 = 8, q_m = a_w = 1), N_0 = lam/200,
    gbar = lam^2/100, chi_A; lam is an interval (I)."""
    kappa = lam * lam
    N0, gb = lam / 200, kappa / 100
    g3, nu3 = 4 * RC.SQ2, 2 * RC.SQ2
    aq = 1 + (gb + nu3 * N0) / 8 + N0 / nu3 + Fr(1, 200)
    Vaq = 4 * aq * (aq * aq - 1)
    c0p = I(max(RC.C0.lo, Vaq.lo), max(RC.C0.hi, Vaq.hi))
    PSp = (c0p + gb) / g3 + Fr(1, 200) + N0
    return dict(kappa=kappa, N0=N0, gb=gb, aq=aq, PSp=PSp)


def qsup_piece(la, lb):
    """tq:lem:reader-time for every lambda in [la, lb], with a = a_q(kappa), P = P_S'(kappa).
    M' = Mbar + gbar/kappa = Mbar + 1/100 and Q_inf = M' + 2 N_0/lambda = Mbar + 1/50 exactly."""
    lam = I(la, lb)
    C = consts_lambda(lam)
    Mp = MBAR + Fr(1, 100)
    Qinf = MBAR + Fr(1, 50)
    al = C["aq"] - Qinf
    be = C["PSp"] - C["N0"] - lam * (Mp - C["aq"])
    assert al.hi < 0 and be.lo > 0
    Qs = Qinf + (be / lam) * RC.iexp(-1 + lam * al / be)
    FA = 3 * C["kappa"] * DHI * Qs
    return Qs, FA, al, be, C


def sec2():
    print("A  tq:lem:qsup(i): the reader bound and the force on each friction cell")
    t0 = time.time()
    out = []
    for ga, gb in CELLS:
        la, lb = ga / 2, gb / 2
        Qmax = FAmax = Fr(0)
        almax, bemin, aqmax, Pmax = Fr(-10), Fr(10), Fr(0), Fr(0)
        for k in range(SUB):
            Qs, FA, al, be, C = qsup_piece(la + (lb - la) * k / SUB, la + (lb - la) * (k + 1) / SUB)
            Qmax, FAmax = max(Qmax, Qs.hi), max(FAmax, FA.hi)
            almax, bemin = max(almax, al.hi), min(bemin, be.lo)
            aqmax, Pmax = max(aqmax, C["aq"].hi), max(Pmax, C["PSp"].hi)
        Fb = Fr(math.ceil(FAmax * 10 ** 6), 10 ** 6)
        Nb, gbb = gb / 400, gb * gb / 400
        assert FAmax <= Fb and Nb == lb / 200 and gbb == lb * lb / 100
        qG = Fr(9, 10) - I(lb / 200) / (2 * RC.SQ2)              # q_G = g_1 - N_0/nu_3 >= this
        assert qG.lo >= Fr(89, 100) and aqmax <= Fr(101, 100) and Pmax <= Fr(29, 100)   # G_0 in the box
        out.append(dict(ga=ga, gb=gb, Fb=Fb, Nb=Nb, gbb=gbb))
        print("  gamma_1 in [%s, %s] (kappa in [%s, %s]): a_q <= %s, P_S' <= %s, q_G >= %s, alpha <= %s,"
              " beta >= %s, Q_sup <= %s; F^b = %s >= 3 kappa Dbar Q_sup, N^b = %s, gbar^b = %s"
              % (ga, gb, lo_s(ga * ga / 4, 5), hi_s(gb * gb / 4, 5), hi_s(aqmax, 5), hi_s(Pmax, 5),
                 lo_s(qG.lo, 5), hi_s(almax, 5), lo_s(bemin, 5), hi_s(Qmax, 5), Fb, Nb, gbb))
    # cross-check of consts_lambda against check_sharp at kappa = 1/8 and 4/25 (both rigorous enclosures)
    for kappa, lam in ((Fr(1, 8), RC.isqrt_iv(I(Fr(1, 8)))), (Fr(4, 25), I(Fr(2, 5)))):
        C = consts_lambda(lam)
        Cs, _ = CS.evaluate(sharp_row(kappa, False))
        for key in ("aq", "PSp"):
            assert C[key].lo <= Cs[key].hi and Cs[key].lo <= C[key].hi
    print("  a_q, P_S' agree with check_sharp at kappa = 1/8 and 4/25; time %.1f s" % (time.time() - t0))
    return out


# ---------------------------------------------------------------- B: polygons (construction in floats)
def _chid(q):
    a = abs(q)
    return 1.0 if a <= 1 else (5 - 4 * a if a <= 1.25 else 0.0)


def _vel(g, N, FA, gb):
    def vel(q, u):
        F = FA * _chid(q) + gb
        for eta in (-N, N):
            for s in (-1, 1):
                vq, vu = u + eta, -g * u + 4 * q - 4 * q ** 3 + s * F
                if ((s == 1) == (vq > 0)) and ((eta == -N) == (vu > 0)):
                    return vq, vu
        eta = -N if (-g * u + 4 * q - 4 * q ** 3 + F) > 0 else N
        s = 1 if u + eta > 0 else -1
        return u + eta, -g * u + 4 * q - 4 * q ** 3 + s * F
    return vel


def _rk4(vel, q, u, ds):
    k1 = vel(q, u)
    k2 = vel(q + ds / 2 * k1[0], u + ds / 2 * k1[1])
    k3 = vel(q + ds / 2 * k2[0], u + ds / 2 * k2[1])
    k4 = vel(q + ds * k3[0], u + ds * k3[1])
    return (q + ds / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]),
            u + ds / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]))


def build_polygon(g, N, FA, gb, ds=1e-3, dsf=2e-5, c=5e-4, hmax=0.02, bits=32):
    """float construction (certificate candidates only): the closed orbit of the extremal inclusion
    (friction g, noise N, force FA chi_A' + gb, signs chosen to maximise the outward velocity), converged
    with step ds, one more period with step dsf; a vertex is placed whenever |v| times the accumulated
    turning angle exceeds c (or the arclength exceeds hmax), and at the extreme points in q and u;
    vertices rounded to multiples of 2^-bits; vertices that are not strict right turns deleted."""
    vel = _vel(g, N, FA, gb)
    q, u, cr, t = 1.0, 0.3, 0, 0.0
    while cr < int(40 + 12 / g):
        qn, un = _rk4(vel, q, u, ds)
        if q < 1.0 <= qn and un > 0:
            cr += 1
        q, u, t = qn, un, t + ds
        assert q > 0 and t < 20000, "inflated cycle does not exist"
    pts, cr = [], 0
    while cr < 2:
        qn, un = _rk4(vel, q, u, dsf)
        if q < 1.0 <= qn and un > 0:
            cr += 1
        if cr == 1:
            pts.append((qn, un))
        q, u = qn, un
    n = len(pts)
    ext = {max(range(n), key=lambda i: pts[i][0]), min(range(n), key=lambda i: pts[i][0]),
           max(range(n), key=lambda i: pts[i][1]), min(range(n), key=lambda i: pts[i][1])}
    keep, cost, arc = [0], 0.0, 0.0
    prev = math.atan2(pts[1][1] - pts[0][1], pts[1][0] - pts[0][0])
    for i in range(1, n):
        a, b = pts[i], pts[(i + 1) % n]
        ang = math.atan2(b[1] - a[1], b[0] - a[0])
        d = (ang - prev + math.pi) % (2 * math.pi) - math.pi
        seg = math.hypot(a[0] - pts[i - 1][0], a[1] - pts[i - 1][1])
        cost += abs(d) * seg / dsf
        arc += seg
        prev = ang
        if i in ext or cost > c or arc > hmax:
            keep.append(i)
            cost = arc = 0.0
    D = 1 << bits
    V = [(Fr(round(pts[i][0] * D), D), Fr(round(pts[i][1] * D), D)) for i in keep]
    changed = True
    while changed:
        changed = False
        W = []
        m = len(V)
        for i in range(m):
            a, b, cc = (W[-1] if W else V[i - 1]), V[i], V[(i + 1) % m]
            if (b[0] - a[0]) * (cc[1] - b[1]) - (b[1] - a[1]) * (cc[0] - b[0]) >= 0:
                changed = True
                continue
            W.append(b)
        V = W
    return V


EPS = 4e-4          # inflation of the construction (friction factor 1 - EPS; EPS added to noise, F, gbar)


def sec3(cells):
    print("B  tq:lem:polygons-425: polygons on the friction cells, hold interval [107/200, 293/200]")
    t0 = time.time()
    assert cells[0]["ga"] == Fr(707, 1000) and Fr(707, 1000) ** 2 < Fr(1, 2) and cells[-1]["gb"] == Fr(4, 5)
    assert all(cells[j]["gb"] == cells[j + 1]["ga"] for j in range(len(cells) - 1))
    assert all(c["ga"] < c["gb"] for c in cells)
    for c in cells:
        t1 = time.time()
        P = build_polygon(float(c["ga"]) * (1 - EPS), float(c["Nb"]) + EPS, float(c["Fb"]) + EPS,
                          float(c["gbb"]) + EPS)
        r = RC.check_polygon(P, (c["ga"], c["gb"]), c["Nb"], c["Fb"], c["gbb"], True, RC.BOX)
        assert QLO < r[0] and r[1] < QHI
        c["q"] = r
        print("  gamma_1 in [%s, %s]: %d vertices, |eta| <= %s, |f| <= %s chi_A' + %s, checked at both"
              " frictions; q in [%s, %s], u in [%s, %s]; box inside (%.0f s)"
              % (c["ga"], c["gb"], len(P), c["Nb"], c["Fb"], c["gbb"], lo_s(r[0], 5), hi_s(r[1], 5),
                 lo_s(r[2], 4), hi_s(r[3], 4), time.time() - t1))
        print("    vertex list sha256: %s" % vhash(P))
    qmin = min(c["q"][0] for c in cells)
    qmax = max(c["q"][1] for c in cells)
    assert qmin >= Fr(5441, 10000) and qmax <= Fr(12935, 10000) and qmin - QLO >= Fr(91, 10000)
    print("  asserted: q in [0.5441, 1.2935] on every polygon, margin above 107/200 at least 0.0091"
          " (smallest q_min %s, largest q_max %s); time %.1f s"
          % (lo_s(qmin, 5), hi_s(qmax, 5), time.time() - t0))


# ---------------------------------------------------------------- C: the other hypotheses
def sharp_row(kappa, quartic, sk=None):
    """the rows R3c / R3q of readers_check.py (the numbers of tq:thm:fs-425) at coupling kappa; kappa and sk
    may be intervals (check_sharp.Iv) enclosing kappa and sqrt(kappa)"""
    sk = CS.isq(kappa) if sk is None else sk
    row = dict(name="R3q" if quartic else "R3c", kappa=kappa, theta=Fr(1), chi=CS.ChiPoly(Fr(1, 4)),
               g1=2 * sk, g2=2 * sk, g3=CS.SQ32, critical=True, N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kappa,
               nuL=Fr(3, 4), lamB=Fr(1, 4), hold=("lyap", Fr(93, 200)), g1_barrier=Fr(9, 10), cw=Fr(3, 200),
               qrel=Fr(3, 2), g0=Fr(1, 100))
    if quartic:
        row.update(pin="quartic", lc=3, pcat_lb="43/100000", tauM=Fr(52), tauR=Fr(260),
                   split=[Fr(13), Fr(3), Fr(5, 4), Fr(30)])
    else:
        row.update(Qc=Fr(2), tauM=Fr(30), tauR=Fr(260), split=[Fr(60), Fr(3), Fr(5, 4), Fr(30)])
    return row


def all_but_hold(chk):
    skipped = [lab for lab, ok in chk if lab.startswith(("(H1')", "(H2')", "(H3')"))]
    bad = [lab for lab, ok in chk if not ok and lab not in skipped]
    assert len(skipped) == 3 and not bad, bad
    return len(chk) - 3


def make_evaluate_iv():
    """check_sharp.evaluate with kappa allowed to be an interval: the source of evaluate with its single
    line 'kappa = Iv(row["kappa"])' replaced by 'kappa = Iv.of(row["kappa"])', executed in a copy of the
    namespace of check_sharp.  Everything else is the verified code, byte for byte."""
    src = inspect.getsource(CS.evaluate)
    old, new = '    kappa = Iv(row["kappa"])\n', '    kappa = Iv.of(row["kappa"])\n'
    assert src.count(old) == 1 and src.startswith("def evaluate(row):\n")
    src = src.replace(old, new).replace("def evaluate(row):", "def evaluate_iv(row):", 1)
    ns = dict(vars(CS))
    exec(compile(src, CS.__file__ + " (evaluate, kappa an interval)", "exec"), ns)
    return ns["evaluate_iv"]


def same_iv(a, b):
    return isinstance(a, CS.Iv) and isinstance(b, CS.Iv) and a.lo == b.lo and a.hi == b.hi


def sec4():
    print("C  tq:prop:other-425: the other hypotheses of tq:thm:capped and tq:thm:quartic on [1/8, 4/25]")
    t0 = time.time()
    # (a) kappa_0 = 4/25: the rows R3c, R3q of readers_check.py
    for quartic in (False, True):
        Cs, chk = CS.evaluate(sharp_row(Fr(4, 25), quartic))
        n = all_but_hold(chk)
        print("  (a) kappa_0 = 4/25, %s pin: %d conditions verified by check_sharp.evaluate ((H1')-(H3') dropped);"
              " T_min >= %s, c_w = 3/200 <= %s" % ("quartic" if quartic else "capped", n,
                                                   lo_s(Cs["Tmin"].lo, 4), lo_s(Cs["cw_max"].lo, 5)))
    # (b) evaluate_iv: identical to evaluate at rational kappa, then on the kappa-cells
    ev = make_evaluate_iv()
    for kappa in (Fr(1, 8), Fr(4, 25), Fr(9, 64)):
        for quartic in (False, True):
            C1, k1 = CS.evaluate(sharp_row(kappa, quartic))
            C2, k2 = ev(sharp_row(kappa, quartic))
            assert k1 == k2 and set(C1) == set(C2)
            assert all(same_iv(C1[x], C2[x]) or C1[x] == C2[x] for x in C1)
    print("  (b) evaluate_iv returns the same constants and conditions as check_sharp.evaluate at kappa ="
          " 1/8, 9/64, 4/25 (both pins)")
    k0, k1 = Fr(1, 8), Fr(4, 25)
    w = (k1 - k0) / KCELLS
    worst = {}
    for i in range(KCELLS):
        kap = CS.Iv(k0 + i * w, k0 + (i + 1) * w)
        sk = CS.isq(kap)
        for quartic in (False, True):
            Cs, chk = ev(sharp_row(kap, quartic, sk))
            n = all_but_hold(chk)
            assert Cs["qG"].lo >= Fr(89, 100) and Cs["aq"].hi <= Fr(101, 100) and Cs["PSp"].hi <= Fr(29, 100)
            wq = worst.setdefault(quartic, dict(n=n, cw=Fr(10), qG=Fr(10), aq=Fr(0), P=Fr(0), Tmin=Fr(10)))
            assert wq["n"] == n
            wq["cw"] = min(wq["cw"], Cs["cw_max"].lo)
            wq["qG"] = min(wq["qG"], Cs["qG"].lo)
            wq["aq"] = max(wq["aq"], Cs["aq"].hi)
            wq["P"] = max(wq["P"], Cs["PSp"].hi)
            wq["Tmin"] = min(wq["Tmin"], Cs["Tmin"].lo)
    for quartic in (False, True):
        wq = worst[quartic]
        print("  (b) %s pin, %d kappa-cells of width %s covering [1/8, 4/25]: on every cell %d conditions verified"
              " ((H1')-(H3') dropped), tau_M = %d, tau_R = 260; c_w = 3/200 <= %s, T_min >= %s"
              % ("quartic" if quartic else "capped", KCELLS, w, wq["n"], 52 if quartic else 30,
                 lo_s(wq["cw"], 5), lo_s(wq["Tmin"], 4)))
    print("  G_0 inside the box on every cell: q_G >= %s, a_q <= %s, P_S' <= %s (asserted 89/100, 101/100, 29/100)"
          % (lo_s(min(worst[q]["qG"] for q in worst), 5), hi_s(max(worst[q]["aq"] for q in worst), 5),
             hi_s(max(worst[q]["P"] for q in worst), 5)))
    print("  time %.1f s" % (time.time() - t0))


def main():
    t0 = time.time()
    report_modules()
    cells = sec2()
    sec3(cells)
    sec4()
    print("ALL CHECKS PASSED (%.0f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
