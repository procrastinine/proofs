#!/usr/bin/env python3
"""Rigorous checks for the manuscript's section tq:sec:short: shorter stages for the published protocol.

    python3 -I -B durations_check.py
Standard library only (Python 3.10+).  Imports check_sharp.py from the directory of this file and prints the
full SHA-256 of check_sharp.py and of this file; reads the node files iq_cert_0.json, ..., iq_cert_4.json of
tq:sec:cert-cells from the same directory and asserts their full SHA-256.  Refuses to run under -O (the
checks are asserts).  Nothing is cached: sys.pycache_prefix is a new empty directory, so imported modules are
compiled from source, and the data files are read and hashed on every run.  Ends with ALL CHECKS PASSED.

Setting: chi_A, theta = 1, gamma_1 = gamma_2 = 2 lam, lam = sqrt(kappa), gamma_3 = 4 sqrt 2, N_0 = lam/200,
gbar = kappa/100, kappa in [4/25, 1/4]; capped pin (Q_c = 2, tangent parabola) and exact quartic pin (l_c = 3).
Names tq:..., app:... are LaTeX labels of the manuscript majority-vote-memory.tex in this folder.
  A  The route of tq:thm:fs-interval (its auxiliary numbers) with shorter stages; no proof uses A:
     check_sharp.evaluate at kappa = 1/4 and the same code with kappa an interval (its line
     'kappa = Iv(row["kappa"])' replaced by 'kappa = Iv.of(row["kappa"])') on 90 kappa-cells of width
     1/1000 covering [4/25, 1/4]; every condition except (H1')-(H3'), which the hold certificate replaces.
     The interval version is first compared with check_sharp.evaluate (conditions and all constants) at
     kappa = 4/25, 49/256, 1/4, as in interval_quarter_check.py.
  B  The conditions of tq:sec:short with an earlier catch, which no proof uses: for both pins, at kappa = 1/4
     with tau_M = 37/4, tau_R = 7, and on the same 90 kappa-cells with tau_M = 23/2, tau_R = 7.  The
     compatibility condition (C) of that catch is checked once per set of catch numbers, with constants
     A*, Z*, D*, U* that are asserted, on every cell, to dominate the ones of the cell.  Then the numbers
     E_cat, T_f and C_1 of tq:thm:fs-short and tq:thm:fs-seven.
  C  An obstruction for that catch at tau_M = sqrt 50 (no proof uses C): kappa = 1/4 and the 90 kappa-cells.
  D  The hold interval [11/20, 131/100] of tq:lem:hold-short: -h_128 >= 11/20 and h_0 <= 131/100 at every grid vertex of every
     node file, exactly.
In A and B the labels of the conditions are compared with fixed lists, so no condition can go missing.

Interval arithmetic: check_sharp's Iv (rational end points rounded outward to multiples of 2^-96; sqrt, exp,
log enclosed with explicit remainders).  An inequality a < b (a <= b) is accepted only if a.hi < b.lo
(a.hi <= b.lo).  Conditions between exact rationals are decided exactly.  No float enters a check; floats
are used only to print, and printed bounds are rounded outward.
"""
import hashlib
import inspect
import json
import math
import os
import sys
import tempfile
import time
import types
from fractions import Fraction as Fr

sys.pycache_prefix = tempfile.mkdtemp()         # empty, so imports compile from source (no stale bytecode)
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import check_sharp as CS                        # noqa: E402
assert os.path.dirname(os.path.abspath(CS.__file__)) == here
Iv = CS.Iv
B = types.SimpleNamespace(isq=CS.isq, iexp=CS.iexp, ilog=CS.ilog, imax=CS.imax, imin=CS.imin, le=CS.le,
                          lt=CS.lt, E1=CS.E1, hi=lambda x: Iv.of(x).hi, lo=lambda x: Iv.of(x).lo)

KAPPA_LO, KAPPA_HI, KCELLS = Fr(4, 25), Fr(1, 4), 90
X = Fr(9, 8)                     # chi_A saturates at X
MBAR = (X + X ** 3) / 2          # max |M| on [-X, X]^3
DBAR = (1 + X * X) / 2           # max |dM/da| on [-X, X]^3
G1B = Fr(9, 10)                  # g_1
HOLD = (Fr(11, 20), Fr(131, 100))   # hold interval of tq:lem:hold-short (section D)
T_MIN = Fr(1009, 6400)           # M(-X, 11/20, 11/20)
IQ_CERTS = {  # full SHA-256 of the node files, as stated in the manuscript's appendix app:checks
    0: "cc73ffa883d019097edeaba0fa56d94dfbe9564bd66606e32b3aa47e5c9696b3",
    1: "f1e1f1ca1df62ee21291098b4968d3925aec40c2c3ea7cfef99d1a1ccbbe5efe",
    2: "3f92190080dd5a1d7ad9b5db70975bd9468d5a0331c5b0126795bb0bd3f96d97",
    3: "8ef3e3d5b636d91f23b31c69598b456a5ceab00d87e65364a6d857943e6a436b",
    4: "a3b9235c173b9e7553d42cb0336920ed5db6c855cd4f616b88a471a77147c740",
}


def lo_s(x, d):
    x = Fr(B.lo(x))
    return ("%%.%df" % d) % (math.floor(x * 10 ** d) / 10 ** d)


def hi_s(x, d):
    x = Fr(B.hi(x))
    return ("%%.%df" % d) % (math.ceil(x * 10 ** d) / 10 ** d)


def sha256(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def cells():
    w = (KAPPA_HI - KAPPA_LO) / KCELLS
    for i in range(KCELLS):
        kap = Iv(KAPPA_LO + i * w, KAPPA_LO + (i + 1) * w)
        yield kap, CS.isq(kap)


def prefix(lab):
    """the tag of a condition label: '(...)' if it starts with '(', else its first word"""
    return lab[:lab.index(")") + 1] if lab.startswith("(") else lab.split()[0]


def hold_target(hold):
    """beta_-, beta_+ = chi_A at the ends of the hold interval, computed as check_sharp.evaluate does
    (ChiPoly(1/4).val), and T_min = min M(a, b, c) over a in {-X, X}, b, c in {beta_-, beta_+}
    (M is affine in each variable, so this is its minimum on [-X, X] x [beta_-, beta_+]^2)"""
    chi = CS.ChiPoly(Fr(1, 4))
    assert chi.X.lo == chi.X.hi == X
    bm, bp = chi.val(hold[0]), chi.val(hold[1])
    assert bm.lo == bm.hi and bp.lo == bp.hi          # point values
    bm, bp = bm.lo, bp.lo
    Tmin = min((a + b + c - a * b * c) / 2 for a in (-X, X) for b in (bm, bp) for c in (bm, bp))
    return bm, bp, Tmin


# ---------------------------------------------------------------- A: the route of tq:thm:fs-interval
def iq_row(kap, quartic, sk, tM, tR, split):
    """the rows K4c', K4q' of interval_quarter_check.sharp_row (numbers of tq:thm:fs-interval) with other durations"""
    row = dict(name="IQ", kappa=kap, theta=Fr(1), chi=CS.ChiPoly(Fr(1, 4)), g1=2 * sk, g2=2 * sk, g3=CS.SQ32,
               critical=True, N0=Fr(1, 200) * sk, gbar=Fr(1, 100) * kap, nuL=Fr(3, 4), lamB=Fr(1, 4),
               hold=("lyap", Fr(91, 200)), g1_barrier=G1B, cw=Fr(1, 100), qrel=Fr(3, 2), g0=Fr(1, 150),
               tauM=Fr(tM), tauR=Fr(tR), split=[Fr(x) for x in split])
    if quartic:
        row.update(pin="quartic", lc=3, pcat_lb="43/100000")
    else:
        row.update(Qc=Fr(2))
    return row


def make_evaluate_iv():
    src = inspect.getsource(CS.evaluate)
    old, new = '    kappa = Iv(row["kappa"])\n', '    kappa = Iv.of(row["kappa"])\n'
    assert src.count(old) == 1 and src.startswith("def evaluate(row):\n")
    src = src.replace(old, new).replace("def evaluate(row):", "def evaluate_iv(row):", 1)
    ns = dict(vars(CS))
    exec(compile(src, CS.__file__ + " (evaluate, kappa an interval)", "exec"), ns)
    return ns["evaluate_iv"]


def same_iv(a, b):
    return isinstance(a, Iv) and isinstance(b, Iv) and a.lo == b.lo and a.hi == b.hi


LABELS_A = {  # the conditions of check_sharp.evaluate other than (H1')-(H3')
    False: ["(1.1)", "(N)", "(L1)", "(L2)", "(L3)", "(L4)", "(L5)", "hold", "(W1)", "(W2)", "(B0)", "(B1)", "(B2)",
            "(B3)", "(M1)", "(D5c)", "(D3c)", "(D4c)", "(R2)", "(R1)", "(R3)", "(R4)", "(R5)", "(Mono)"],
    True: ["(1.1)", "(N)", "(L1q)", "(L4)", "(L5)", "hold", "(W1)", "(W2)", "(B0)", "(B1)", "(B2)", "(B3)", "(M1)",
           "(P D1)", "(P D3)", "(P D4)", "(R2q)", "(R1)", "(R3)", "(R4)", "(R5)", "(Mono)", "exponent"],
}


def all_but_hold(chk, quartic):
    skipped = [lab for lab, ok in chk if prefix(lab) in ("(H1')", "(H2')", "(H3')")]
    kept = [(lab, ok) for lab, ok in chk if lab not in skipped]
    assert len(skipped) == 3 and [prefix(lab) for lab, ok in kept] == LABELS_A[quartic]
    bad = [lab for lab, ok in kept if not ok]
    assert not bad, bad
    return len(kept)


ROUTE_A = {  # (tau_M, tau_R, (t_1, s_2, r_3, s_B)) at kappa = 1/4 and on [4/25, 1/4]
    (False, "1/4"): (17, 98, (24, 3, Fr(5, 4), 23)),
    (True, "1/4"): (35, 122, (13, 3, Fr(5, 4), 23)),
    (False, "int"): (22, 121, (24, 3, Fr(5, 4), 23)),
    (True, "int"): (45, 152, (13, 3, Fr(5, 4), 23)),
}


def secA():
    print("A  the route of tq:thm:fs-interval with shorter stages (check_sharp.evaluate; c_w = 1/100,"
          " g_0 = 1/150, lam_B = 1/4, hold interval [109/200, 291/200])")
    t0 = time.time()
    ev = make_evaluate_iv()
    for kap, sk in ((Fr(4, 25), Fr(2, 5)), (Fr(49, 256), Fr(7, 16)), (Fr(1, 4), Fr(1, 2))):
        for quartic in (False, True):
            tM, tR, split = ROUTE_A[(quartic, "int")]
            C1, k1 = CS.evaluate(iq_row(kap, quartic, sk, tM, tR, split))
            C2, k2 = ev(iq_row(kap, quartic, sk, tM, tR, split))
            assert k1 == k2 and set(C1) == set(C2)
            assert all(same_iv(C1[x], C2[x]) or C1[x] == C2[x] for x in C1)
    print("  self-test: the interval version agrees with check_sharp.evaluate (conditions and all constants)"
          " at kappa = 4/25, 49/256, 1/4, both pins")
    for quartic in (False, True):
        tM, tR, split = ROUTE_A[(quartic, "1/4")]
        C, chk = CS.evaluate(iq_row(Fr(1, 4), quartic, Fr(1, 2), tM, tR, split))
        n = all_but_hold(chk, quartic)
        print("  kappa = 1/4, %s pin: tau_M = %s, tau_R = %s, split %s: %d conditions verified,"
              " (H1')-(H3') dropped" % ("quartic" if quartic else "capped", tM, tR,
                                        "(%s)" % ", ".join(str(x) for x in split), n))
    for quartic in (False, True):
        tM, tR, split = ROUTE_A[(quartic, "int")]
        ns = set()
        for kap, sk in cells():
            C, chk = ev(iq_row(kap, quartic, sk, tM, tR, split))
            ns.add(all_but_hold(chk, quartic))
        assert len(ns) == 1
        print("  %s pin, %d kappa-cells covering [4/25, 1/4]: tau_M = %s, tau_R = %s, split %s: %d conditions"
              " verified on every cell" % ("quartic" if quartic else "capped", KCELLS, tM, tR,
                                           "(%s)" % ", ".join(str(x) for x in split), ns.pop()))
    print("  section A time %.1f s" % (time.time() - t0))


# ---------------------------------------------------------------- B: the new chain
def psi(q):
    """psi(q) = q + 4q(1 - q^2)/nu_3^2 with nu_3^2 = 8; exact on rationals"""
    return q + q * (1 - q * q) / 2


def lyap(pin, gam, lam_, mu, beta):
    """the structural constants of tq:lem:lyap for G = u^2/2 + W(q) + lam_ u q, rate mu, auxiliary beta"""
    A = gam - lam_ - mu / 2
    cp = lam_ * (gam - mu)
    a = 4 * lam_ - mu
    b = 4 * lam_ - 2 * mu + beta
    det = 4 * A * beta - cp * cp
    conds = [B.lt(0, mu), B.le(0, lam_), B.lt(0, beta), B.lt(0, A), B.le(mu, gam), B.lt(0, det), B.lt(0, a),
             B.le(0, b)]
    if pin == "capped":
        conds.append(B.le(beta, 12 * lam_ - 6 * mu))
    return dict(A=A, cp=cp, a=a, b=b, det=det, beta=beta, pin=pin, k2=12 if pin == "capped" else 4,
                ok=all(conds))


def CPA(L):
    """the part of C_P that does not involve N"""
    return L["b"] ** 2 / (4 * L["a"]) if L["pin"] == "capped" else L["b"] ** 2 / (2 * L["a"])


def CPB(L, N):
    """the part of C_P proportional to N^4 (quartic pin only)"""
    return 0 if L["pin"] == "capped" else 216 * N ** 4 / L["a"] ** 3


def CF(L, a1, a2):
    return (L["beta"] * a1 * a1 + L["cp"] * a1 * a2 + L["A"] * a2 * a2) / L["det"]


def Dl(l):
    """D_lam = -min_q (W(q) - lam^2 q^2/2)"""
    return l * l / 2 + l ** 4 / 16


def qbar(pin, l, G):
    """bound on |q| on {G_l <= G} (tq:lem:lyap-props(ii))"""
    if pin == "capped":
        return B.isq((G + 15) / (6 - l * l / 2))
    bt = 2 + l * l / 2
    return B.isq((bt + B.isq(bt * bt - 4 + 4 * G)) / 2)


def conv(l, lp, eps):
    """G_lp <= (1 + eps) G_l + E (tq:lem:lyap-props(iv)); returns (E, kappa')"""
    kp = ((1 + eps) * l - lp) ** 2 / (2 * eps)
    return kp + kp * kp / (4 * eps), kp


def gsub(g0, lamB, s):
    """the subsolution: g(s)^-2 = 1 + (g_0^-2 - 1) exp(-2 lam_B s)"""
    return 1 / B.isq(1 + (1 / (g0 * g0) - 1) * B.iexp(-(2 * lamB * s)))


def compat(cat, n):
    """condition (C) of the earlier catch on the grid s_i = sBbar i/n, for every i < n: the upper bound
    U_i* = min(U*, A* + exp(-nu_3 s_i) max(0, Z* + nu_3 D* s_{i+1})) of q on [s_i, s_{i+1}] has rational upper
    end u_i > 1 (asserted, so no i is skipped), and psi(u_i) >= psi(min(1, upper end of g(s_{i+1}))).  psi is
    evaluated exactly at rational points."""
    nu3 = 2 * B.isq(2)
    m, worst = cat["compat"], None
    for i in range(n):
        si, sj = cat["sBbar"] * i / n, cat["sBbar"] * (i + 1) / n
        U = B.imin(m["U"], m["A"] + B.iexp(-(nu3 * si)) * B.imax(0, m["Z"] + nu3 * m["D"] * sj))
        u = B.hi(U)
        assert u > 1
        g = min(Fr(1), B.hi(gsub(cat["g0"], cat["lamB"], sj)))
        d = psi(u) - psi(g)
        worst = d if worst is None else min(worst, d)
        assert d >= 0, ("compatibility fails", i)
    return worst


LABELS_B = ["(K)", "(L)", "(L')", "(K')", "(S0)", "(S1)", "(S2)", "(S3)", "(S4)", "(T1)", "(T2)", "(T3)", "(T4)",
            "(T5)", "(T6)", "(H)", "(W1')", "(W2)", "(B0')", "(B2)", "(B4)", "(C')", "(B3')", "(B5)", "(B6)"]


def evaluate_new(row):
    """constants (dict) and conditions (list of (label, bool)) of tq:sec:short (with the earlier catch) for one row"""
    out, chk = {}, []

    def need(lab, c):
        chk.append((lab, bool(c)))

    pin, kap, lam = row["pin"], row["kappa"], row["sk"]
    n0, gs = Fr(1, 200), Fr(1, 100)
    N0, gb = n0 * lam, gs * kap
    g1 = 2 * lam
    nu3 = 2 * B.isq(2)
    g3 = 2 * nu3
    Mp = MBAR + gs                            # M' = Mbar + gbar/kappa
    need("(K) 4/25 <= kappa <= 1/4", B.le(KAPPA_LO, kap) and B.le(kap, KAPPA_HI))
    # settled set of tq:sec:constants (gamma_3 = 4 sqrt 2, so q_m = a_w = 1)
    abar = 1 + (gb + nu3 * N0) / 8
    aq = abar + N0 / nu3 + Fr(1, 200)
    c0p = B.imax(8 / (3 * B.isq(3)), 4 * aq * (aq * aq - 1))
    PS = (c0p + gb) / g3 + Fr(1, 200)
    PSp = PS + N0
    qG = G1B - N0 / nu3
    out.update(abar=abar, aq=aq, PS=PS, PSp=PSp, qG=qG)
    tM, tR = row["tauM"], row["tauR"]
    L1, M1, b1 = row["lyap1"]
    L3, M3, b3 = row["lyap3"]
    eJ, e31, e13 = row["eps"]
    vp, ee = row["varpi"], row["epsq"]
    ly1 = lyap(pin, g1, L1, M1, b1)
    ly3 = lyap(pin, g3, L3, M3, b3)
    need("(L) tq:lem:lyap for (gamma_1; lam_1, mu_1, beta_1) and (gamma_3; lam_3, mu_3, beta_3)", ly1["ok"] and ly3["ok"])
    D3 = Dl(L3)
    E31, kp31 = conv(L3, L1, e31)
    E13, kp13 = conv(L1, L3, e13)
    need("(L') eps_J, eps_31, eps_13, varpi, eps > 0; lam_3 <= nu_3; capped pin: lam_1^2, lam_3^2 < 12 and"
         " kappa' <= 6 eps in both conversions", min(eJ, e31, e13, vp, ee) > 0 and B.le(L3, nu3) and
         (pin == "quartic" or (L1 * L1 < 12 and L3 * L3 < 12 and kp31 <= 6 * e31 and kp13 <= 6 * e13)))
    # move-stage kernels at tau_M (tq:lem:active-short: bounds for every tau >= tau_M when lam tau_M >= 2)
    need("(K') lam tau_M >= 2", B.le(2, lam * tM))
    e = B.iexp(-(lam * tM))
    a0 = (1 + lam * tM) * e
    b0 = tM * e
    d0 = (lam * tM - 1) * e
    Ac0 = a0 - kap * b0 / nu3
    Bc0 = b0 - d0 / nu3
    bstar = 1 / (B.E1 * lam)
    Iinf = 2 / lam
    Jinf = 2 / lam - 1 / nu3
    phib = 2 * kap * Mp / (B.E1 * lam)
    out.update(a0=a0, b0=b0, d0=d0, Ac0=Ac0, Bc0=Bc0)
    Psi = 64 if pin == "capped" else 4096
    G0, dl = row["Gamma0"], row["delta"]
    CF3 = CF(ly3, gb + L3 * N0, ly3["k2"] * N0 + L3 * gb)
    CP3A, CP3B = CPA(ly3), CPB(ly3, N0)
    eR = B.iexp(-(M3 * tR))
    # ---- sizes (tq:lem:sizes-short)
    G3S = PSp * PSp / 2 + 1 + L3 * PSp * aq
    need("(S0) a_q^2 <= 2 and 1 + P_S'^2/2 + lam_3 P_S' a_q <= Gamma0 (so G_3 <= Gamma0 on S)",
         B.le(aq * aq, 2) and B.le(G3S, G0))
    incr = Psi * dl
    q0A = qbar(pin, L3, G0)
    q0B = B.isq(incr / (6 - L3 * L3 / 2)) if pin == "capped" else B.isq(B.isq(incr))
    p0A = L3 * q0A + B.isq(2 * (G0 + D3))
    p0B = L3 * q0B + B.isq(2 * incr)
    if pin == "capped":
        QA = B.imax(Mp, a0 * q0A + (1 - a0) * Mp) + b0 * p0A
        QB = a0 * q0B + b0 * p0B + N0 * Iinf
        UA = kap * b0 * q0A + d0 * p0A + phib
        UB = kap * b0 * q0B + d0 * p0B + N0
        cu, cq = (1 + L3 * vp) / 2, 6 + L3 / (2 * vp)
        HA = (1 + ee) * (cu * UA * UA + cq * QA * QA)
        HB = (1 + 1 / ee) * (cu * UB * UB + cq * QB * QB)
    else:
        Gc = G0 + Psi ** (row["lc"] - 1) * dl
        qcA = qbar(pin, L3, Gc)
        pcA = L3 * qcA + B.isq(2 * (Gc + D3))
        QA = B.imax(Mp, a0 * qcA + (1 - a0) * Mp) + b0 * pcA
        QB = N0 * Iinf
        UA = kap * b0 * qcA + d0 * pcA + phib
        UB = N0
        cu, cq = (1 + L3 * vp) / 2, L3 / (2 * vp)
        HA = 2 * cu * UA * UA + 8 * QA ** 4 + 2 * cq * QA * QA
        HB = 2 * cu * UB * UB + 8 * QB ** 4 + 2 * cq * QB * QB
        out.update(Gc=Gc)
    actA = (1 + eJ) * (1 + CP3A / M3 + eR * HA) + eJ * D3
    actB = (1 + eJ) * ((CP3B + CF3) / M3 + eR * HB) + (1 + 1 / eJ) * N0 * N0 / 2
    need("(S1) active oscillator: base <= Gamma0", B.le(actA, G0))
    need("(S2) active oscillator: increment <= delta", B.le(actB, dl))
    QrA = B.imax(q0A, Mp) + bstar * p0A
    QrB = q0B + bstar * p0B + N0 * Iinf
    FA = 3 * kap * DBAR * QrA + gb
    FB = 3 * kap * DBAR * QrB
    CFA = (1 + ee) * CF(ly1, FA, L1 * FA)
    CFB = (1 + 1 / ee) * CF(ly1, FB + L1 * N0, L1 * FB + ly1["k2"] * N0)
    eM = B.iexp(-(M1 * tM))
    G1eA = 1 + (CPA(ly1) + CFA) / M1 + eM * ((1 + e31) * G0 + E31)
    G1eB = (CPB(ly1, N0) + CFB) / M1 + eM * (1 + e31) * incr
    G3sA = (1 + e13) * G1eA + E13
    G3sB = (1 + e13) * G1eB
    memA = (1 + eJ) * (1 + CP3A / M3 + eR * G3sA) + eJ * D3
    memB = (1 + eJ) * ((CP3B + CF3) / M3 + eR * G3sB) + (1 + 1 / eJ) * N0 * N0 / 2
    need("(S3) memory oscillator: base <= Gamma0", B.le(memA, G0))
    need("(S4) memory oscillator: increment <= delta", B.le(memB, dl))
    out.update(G3S=G3S, actA=actA, actB=actB, memA=memA, memB=memB, FA=FA)
    # ---- settled (tq:lem:settle-short)
    Gam1 = G0 + Psi * dl
    qr1 = qbar(pin, L3, Gam1)
    Q1 = B.imax(qr1, Mp) + bstar * (L3 * qr1 + B.isq(2 * (Gam1 + D3))) + N0 * Iinf
    F1 = 3 * kap * DBAR * Q1 + gb
    C1 = CPA(ly1) + CPB(ly1, N0) + CF(ly1, F1 + L1 * N0, ly1["k2"] * N0 + L1 * F1)
    G1end = 1 + C1 / M1 + eM * ((1 + e31) * Gam1 + E31)
    Lam = (1 + e13) * G1end + E13
    fl3 = 1 + (CP3A + CP3B + CF3) / M3
    Gs = row["Gs"]
    t1, s2, r3 = row["split"]
    need("(T1) 1 + C_3/mu_3 < Gamma_s", B.lt(fl3, Gs))
    need("(T2) 1 + C_3/mu_3 + exp(-mu_3 t_1)(Lambda - 1 - C_3/mu_3)_+ <= Gamma_s",
         B.le(fl3 + B.iexp(-(M3 * t1)) * B.imax(0, Lam - fl3), Gs))
    qs = qbar(pin, L3, Gs)
    need("(T3) qbar_3(Gamma_s) <= 2", B.le(qs, 2))
    ws = B.isq(2 * (Gs + D3))
    cs = (ws + (nu3 - L3) * qs) / nu3
    us = L3 * qs + ws
    d = B.imax(cs - abar, 0)
    Z1 = qs - abar - N0 / nu3
    need("(T4) exp(-nu_3 s_2)(Z_1 + nu_3 d s_2) <= 1/200 and d - Z_1 <= nu_3 d s_2",
         B.le(B.iexp(-(nu3 * s2)) * (Z1 + nu3 * d * s2), Fr(1, 200)) and B.le(d - Z1, nu3 * d * s2))
    need("(T5) exp(-gamma_3 r_3) u_s <= 1/200", B.le(B.iexp(-(g3 * r3)) * us, Fr(1, 200)))
    need("(T6) t_1, s_2, r_3 >= 0 and t_1 + s_2 + r_3 <= tau_R", min(t1, s2, r3) >= 0 and t1 + s2 + r3 <= tR)
    out.update(Lam=Lam, fl3=fl3, qs=qs, us=us, F1=F1)
    # ---- write (tq:lem:write-short)
    bm, bp, Tmin = hold_target(row["hold"])
    need("(H) hold interval [11/20, 131/100]; beta_- = chi_A(11/20) = 11/20, beta_+ = chi_A(131/100) = 9/8;"
         " T_min = 1009/6400 > gbar/kappa",
         row["hold"] == HOLD and (bm, bp) == (Fr(11, 20), Fr(9, 8)) and Tmin == T_MIN and Tmin > gs)
    Tg = Tmin - gs
    q_lo = -a0 * aq - b0 * PSp - N0 * Iinf + Tg * (1 - a0)
    q_hi = B.imax(Mp, a0 * aq + (1 - a0) * Mp) + b0 * PSp + N0 * Iinf
    c_lo = -Ac0 * aq - Bc0 * PSp - N0 * Jinf + Tg * (1 - Ac0)
    c_hi = B.imax(Mp, Ac0 * aq + (1 - Ac0) * Mp) + Bc0 * PSp + N0 * Jinf
    out.update(Tmin=Tmin, q_lo=q_lo, q_hi=q_hi, c_lo=c_lo, c_hi=c_hi)
    # ---- the earlier catch (no proof uses it)
    cw, qrel, g0, lamB = row["cw"], row["qrel"], row["g0"], row["lamB"]
    need("(W1') N_0/nu_3 < c_w <= c_lo, c_w - N_0/nu_3 <= q_lo, c_hi <= q_rel, q_hi <= q_rel + N_0/nu_3",
         B.lt(N0 / nu3, cw) and B.le(cw, c_lo) and B.le(cw - N0 / nu3, q_lo) and B.le(c_hi, qrel)
         and B.le(q_hi, qrel + N0 / nu3))

    def h3(q, c):
        return -4 * q * (q * q - 1) + 8 * (q - c)

    pi3 = gb + nu3 * N0
    need("(W2) pi_3 < h_3(c_w - N_0/nu_3; c_w), pi_3 < h_3(q_rel + N_0/nu_3; c_w), pi_3 < 8 q_rel - 8,"
         " q_rel + N_0/nu_3 <= 2", B.lt(pi3, h3(cw - N0 / nu3, cw)) and B.lt(pi3, h3(qrel + N0 / nu3, cw))
         and B.lt(pi3, 8 * qrel - 8) and B.le(qrel + N0 / nu3, 2))
    need("(B0') 0 < g_0 < g_1, g_0 < q_lo, g_0 (1 + lam_B/nu_3) < c_lo - N_0/nu_3",
         0 < g0 < G1B and B.lt(g0, q_lo) and B.lt(g0 * (1 + lamB / nu3), c_lo - N0 / nu3))
    sB0 = 4 - lamB * g3 - lamB * lamB
    need("(B2) s_B^0 = 4 - lam_B gamma_3 - lam_B^2 > 0, s_B^0 min(g_0(1 - g_0^2), g_1(1 - g_1^2)) >= 2 nu_3 N_0"
         " + gbar", B.lt(0, sB0) and B.le(2 * nu3 * N0 + gb, sB0 * min(g0 * (1 - g0 * g0), G1B * (1 - G1B * G1B))))
    sBs = B.ilog((1 / (g0 * g0) - 1) / (1 / (G1B * G1B) - 1)) / (2 * lamB)
    sBbar = row["sBbar"]
    need("(B4) s_B* <= sBbar <= tau_R", B.le(sBs, sBbar) and sBbar <= tR)
    dC = B.imax(c_hi - abar, 0)
    Z0 = q_hi - abar - N0 / nu3
    m = row["compat"]
    need("(C') A* >= abar + N_0/nu_3, Z* >= Z_0, D* >= d_C, U* >= q_rel + N_0/nu_3 (grid checked separately)",
         B.le(abar + N0 / nu3, m["A"]) and B.le(Z0, m["Z"]) and B.le(dC, m["D"]) and B.le(qrel + N0 / nu3, m["U"]))
    UsB = B.imin(qrel + N0 / nu3, abar + N0 / nu3 + B.iexp(-(nu3 * sBs)) * (Z0 + nu3 * dC * sBs))
    cB = B.imin(qrel, abar + B.iexp(-(nu3 * sBs)) * dC)
    qtop = B.imax(UsB, cB, aq + PS / nu3)      # the third term is the q_top of check_sharp.evaluate
    need("(B3') pi_3 < h_3(q_G; g_1), pi_3 < h_3(q_top + N_0/nu_3; g_1), pi_3 < 8 q_top - 8,"
         " q_top + N_0/nu_3 <= 2, q_G > 0", B.lt(pi3, h3(qG, G1B)) and B.lt(pi3, h3(qtop + N0 / nu3, G1B))
         and B.lt(pi3, 8 * qtop - 8) and B.le(qtop + N0 / nu3, 2) and B.lt(0, qG))
    s3, r3c = row["catch"]
    need("(B5) exp(-nu_3 s_3)(Z_0 + nu_3 d_C s_3) <= 1/200 and d_C - Z_0 <= nu_3 d_C s_3",
         B.le(B.iexp(-(nu3 * s3)) * (Z0 + nu3 * dC * s3), Fr(1, 200)) and B.le(dC - Z0, nu3 * dC * s3))
    umax = nu3 * (qrel - cw + N0 / nu3)
    need("(B6) exp(-gamma_3 r_3') u_max <= 1/200; s_3, r_3' >= 0, s_3 + r_3' <= tau_R",
         B.le(B.iexp(-(g3 * r3c)) * umax, Fr(1, 200)) and min(s3, r3c) >= 0 and s3 + r3c <= tR)
    out.update(sBs=sBs, Z0=Z0, dC=dC, qtop=qtop)
    assert [prefix(lab) for lab, ok in chk] == LABELS_B
    return out, chk


# the numbers of the top part of tq:tab:short (one set for both pins, except Gamma0 and delta)
COMMON = dict(lyap1=(Fr(3, 10), Fr(2, 5), Fr(1)), lyap3=(Fr(3, 2), Fr(5, 2), Fr(3)),
              eps=(Fr(1, 10), Fr(13, 20), Fr(2, 5)), varpi=Fr(1), epsq=Fr(1), Gs=Fr(3), hold=HOLD, lc=3,
              split=(Fr(2), Fr(27, 10), Fr(13, 10)))
SIZES = {"capped": (Fr(44, 25), Fr(3, 10000)), "quartic": (Fr(113, 50), Fr(1, 10000))}
# numbers of the earlier catch: kappa-range, tau_M, (c_w, q_rel, g_0, lam_B, sBbar, s_3, r_3'), (A*, Z*, D*, U*)
CATCH = [
    ("k", Fr(1, 4), Fr(1, 4), Fr(37, 4),
     (Fr(47, 1000), Fr(1321, 1000), Fr(119, 2500), Fr(73, 125), Fr(323, 50), Fr(217, 100), Fr(59, 50)),
     (Fr(5011, 5000), Fr(3179, 10000), Fr(393, 1250), Fr(13219, 10000))),
    ("i1", Fr(4, 25), Fr(19, 100), Fr(23, 2),
     (Fr(39, 1000), Fr(166, 125), Fr(79, 2000), Fr(291, 500), Fr(681, 100), Fr(109, 50), Fr(59, 50)),
     (Fr(10019, 10000), Fr(3253, 10000), Fr(3217, 10000), Fr(1661, 1250))),
    ("i2", Fr(19, 100), Fr(11, 50), Fr(23, 2),
     (Fr(17, 250), Fr(1317, 1000), Fr(127, 2000), Fr(599, 1000), Fr(291, 50), Fr(217, 100), Fr(117, 100)),
     (Fr(10021, 10000), Fr(1571, 5000), Fr(623, 2000), Fr(13179, 10000))),
    ("i3", Fr(11, 50), Fr(1, 4), Fr(23, 2),
     (Fr(87, 1000), Fr(1311, 1000), Fr(97, 1250), Fr(151, 250), Fr(136, 25), Fr(54, 25), Fr(117, 100)),
     (Fr(5011, 5000), Fr(3073, 10000), Fr(3053, 10000), Fr(13119, 10000))),
]
TAU_R = Fr(7)
NGRID = 200


def catch_dict(entry):
    cw, qrel, g0, lamB, sBbar, s3, r3c = entry[4]
    A, Z, D, U = entry[5]
    return dict(cw=cw, qrel=qrel, g0=g0, lamB=lamB, sBbar=sBbar, catch=(s3, r3c), compat=dict(A=A, Z=Z, D=D, U=U))


def new_row(pin, kap, sk, tM, cat):
    r = dict(COMMON)
    r.update(pin=pin, kappa=kap, sk=sk, tauM=tM, tauR=TAU_R, Gamma0=SIZES[pin][0], delta=SIZES[pin][1])
    r.update(cat)
    return r


def secB():
    print("B  the conditions of tq:sec:short with the earlier catch: tq:lem:lyap with (lam_1, mu_1, beta_1) = (3/10, 2/5, 1),"
          " (lam_3, mu_3, beta_3) = (3/2, 5/2, 3); hold interval [11/20, 131/100]; tau_R = %s" % TAU_R)
    t0 = time.time()
    for entry in CATCH:
        cat = catch_dict(entry)
        worst = compat(cat, NGRID)
        print("  catch set %s: (C) on all %d grid intervals of [0, %s] (u_i > 1 on each), smallest"
              " psi(u_i) - psi(g_{i+1}) = %s" % (entry[0], NGRID, cat["sBbar"], lo_s(worst, 5)))
    # kappa = 1/4
    entry = CATCH[0]
    cat = catch_dict(entry)
    for pin in ("capped", "quartic"):
        o, chk = evaluate_new(new_row(pin, Fr(1, 4), Iv(Fr(1, 2)), entry[3], cat))
        bad = [lab for lab, ok in chk if not ok]
        assert not bad, bad
        print("  kappa = 1/4, %s pin, tau_M = %s, tau_R = %s: %d conditions verified" % (pin, entry[3], TAU_R, len(chk)))
        print("    a_q <= %s, P_S' <= %s, q_G >= %s, T_min = %s >= %s; end of move: q in [%s, %s], c in [%s, %s]"
              % (hi_s(o["aq"], 5), hi_s(o["PSp"], 5), lo_s(o["qG"], 5), o["Tmin"], lo_s(o["Tmin"], 5),
                 lo_s(o["q_lo"], 4), hi_s(o["q_hi"], 4), lo_s(o["c_lo"], 4), hi_s(o["c_hi"], 4)))
        print("    sizes: Gamma0 = %s >= max(%s, %s, %s), delta = %s >= max(%s, %s); settling: Lambda <= %s,"
              " 1 + C_3/mu_3 <= %s; catch time s_B* <= %s"
              % (SIZES[pin][0], hi_s(o["G3S"], 4), hi_s(o["actA"], 4), hi_s(o["memA"], 4), SIZES[pin][1],
                 hi_s(o["actB"], 7), hi_s(o["memB"], 7), hi_s(o["Lam"], 2), hi_s(o["fl3"], 4), hi_s(o["sBs"], 3)))
    # 90 kappa-cells
    w = (KAPPA_HI - KAPPA_LO) / KCELLS
    for pin in ("capped", "quartic"):
        ext, ncond, ncell = {}, set(), 0
        for kap, sk in cells():
            entry = [en for en in CATCH[1:] if en[1] <= kap.lo and kap.hi <= en[2]]
            assert len(entry) == 1
            entry = entry[0]
            o, chk = evaluate_new(new_row(pin, kap, sk, entry[3], catch_dict(entry)))
            bad = [lab for lab, ok in chk if not ok]
            assert not bad, (pin, kap.lo, bad)
            ncond.add(len(chk))
            ncell += 1
            for k in ("q_lo", "c_lo"):
                ext[k] = min(ext.get(k, Fr(9)), B.lo(o[k]))
            for k in ("actA", "memA", "actB", "memB", "Lam", "sBs"):
                ext[k] = max(ext.get(k, Fr(-9)), B.hi(o[k]))
        assert ncell == KCELLS and len(ncond) == 1
        print("  %s pin, %d kappa-cells of width %s covering [4/25, 1/4], tau_M = 23/2, tau_R = %s: %d conditions"
              " verified on every cell; q_lo >= %s, c_lo >= %s, active/memory base <= %s/%s, increments <= %s/%s,"
              " Lambda <= %s, s_B* <= %s" % (pin, KCELLS, w, TAU_R, ncond.pop(), lo_s(ext["q_lo"], 4),
                                            lo_s(ext["c_lo"], 4), hi_s(ext["actA"], 4), hi_s(ext["memA"], 4),
                                            hi_s(ext["actB"], 7), hi_s(ext["memB"], 7), hi_s(ext["Lam"], 2),
                                            hi_s(ext["sBs"], 3)))
    # tq:thm:fs-short: E_cat (quartic pin, l_c = 3) = 64^2 N_0^2/(4 e^2) = 1024 kappa/(40000 e^2), increasing in kappa
    e2 = CS.E1 * CS.E1
    Ec, Ec4 = Fr(1024, 40000) * KAPPA_LO / e2, Fr(1024, 40000) * KAPPA_HI / e2
    assert B.le(Fr(554, 10 ** 6), Ec) and B.le(Fr(866, 10 ** 6), Ec4)
    print("  quartic pin, l_c = 3: E_cat = 64^2 N_0^2/(4 e^2) >= %s >= 554/10^6 on [4/25, 1/4], >= %s >= 866/10^6"
          " at kappa = 1/4" % (lo_s(Ec, 7), lo_s(Ec4, 7)))
    # T_f = c_N/1700 with c_N = N_0^2/(2 e^2) = kappa/(80000 e^2); C_1 = 2 ceil((gamma_1 + gamma_3) tau_max)
    Tf, Tf4 = KAPPA_LO / (80000 * 1700 * e2), KAPPA_HI / (80000 * 1700 * e2)
    assert B.le(Fr(1592, 10 ** 13), Tf) and B.le(Tf, Fr(1593, 10 ** 13))
    assert B.le(Fr(2487, 10 ** 13), Tf4) and B.le(Tf4, Fr(2488, 10 ** 13))
    gsum = (2 * Fr(1, 2) + 4 * B.isq(2)) * 12       # (gamma_1 + gamma_3) tau_max at lam = 1/2, the largest
    assert B.le(gsum, 80) and B.le(160, B.iexp(Fr(6)))
    print("  T_f = c_N/1700 in [1.592e-10, 1.593e-10] at kappa = 4/25 and in [2.487e-10, 2.488e-10] at kappa = 1/4;"
          " tau_max = 12: (gamma_1 + gamma_3) tau_max <= %s <= 80, so C_1 <= 160 <= e^6 <= e^850" % hi_s(gsum, 4))
    print("  section B time %.1f s" % (time.time() - t0))


# ---------------------------------------------------------------- C: the obstruction at tau_M = sqrt 50
def obstruction(kap, lam, tM):
    """an admissible path at tau_M = sqrt 50: T = T_min, eta = g = 0, (q_0, p_0) = (-a_q, -P_S');
    returns (q_R, c_R) at the end of the move stage and T_min"""
    N0, gb = lam / 200, kap / 100
    nu3 = 2 * B.isq(2)
    aq = 1 + (gb + nu3 * N0) / 8 + N0 / nu3 + Fr(1, 200)
    c0p = B.imax(8 / (3 * B.isq(3)), 4 * aq * (aq * aq - 1))
    PSp = (c0p + gb) / (2 * nu3) + Fr(1, 200) + N0
    bm, bp, Tmin = hold_target(HOLD)
    assert (bm, bp) == (Fr(11, 20), Fr(9, 8)) and Tmin == T_MIN
    e = B.iexp(-(lam * tM))
    a, b, bd = (1 + lam * tM) * e, tM * e, (1 - lam * tM) * e
    qR = -a * aq - b * PSp + Tmin * (1 - a)
    uR = kap * b * aq - bd * PSp + kap * Tmin * b
    cR = qR + uR / nu3
    return qR, cR, Tmin


def secC():
    print("C  the obstruction at tau_M = sqrt 50 (for the earlier catch): T = T_min = 1009/6400 (hold interval"
          " [11/20, 131/100]), eta = g = 0, (q_0, p_0) = (-a_q, -P_S')")
    tM = B.isq(50)
    worst_q, worst_c = Fr(-9), Fr(-9)
    for kap, lam in [(Fr(1, 4), Iv(Fr(1, 2)))] + list(cells()):
        qR, cR, Tmin = obstruction(kap, lam, tM)
        assert B.hi(qR) < 0 and B.hi(cR) < 0
        qm = min(-B.hi(qR), -B.hi(cR))              # rational, 0 < q_- <= -q_R, -c_R
        qp = Fr(101, 100)
        assert 0 < qm and -B.lo(qR) <= qp and -B.lo(cR) <= qp
        # tq:lem:par at the well -1 with N = F = 0 (so qhat_+- = q_+-), k = nu_3^2 = 8, q_k = 1:
        # h(q_-) > 0, h(q_+) > 0, 8 q_+ - 8 > 0, qhat_+ = q_+ <= Q_c = 2
        assert 4 * qm * (1 - qm * qm) > 0 and -4 * qp * (qp * qp - 1) + 8 * (qp - qm) > 0 and 8 * qp - 8 > 0
        assert qp <= 2
        if kap == Fr(1, 4):
            print("  kappa = 1/4: q_R in [%s, %s], c_R in [%s, %s]; mirrored parallelogram q_- = %s, q_+ = 101/100"
                  " <= Q_c = 2; the relax stage keeps q <= -q_- < 0" % (lo_s(qR, 4), hi_s(qR, 4), lo_s(cR, 4),
                                                                       hi_s(cR, 4), lo_s(qm, 4)))
        else:
            worst_q, worst_c = max(worst_q, B.hi(qR)), max(worst_c, B.hi(cR))
    print("  %d kappa-cells covering [4/25, 1/4]: q_R <= %s, c_R <= %s on every cell; the same parallelogram"
          " argument applies" % (KCELLS, hi_s(worst_q, 4), hi_s(worst_c, 4)))


# ---------------------------------------------------------------- D: the hold interval
def secD():
    print("D  the hold interval [11/20, 131/100] of tq:lem:hold-short from the node files (exact fractions)")
    grid0 = None
    for c in sorted(IQ_CERTS):
        name = "iq_cert_%d.json" % c
        with open(os.path.join(here, name), "rb") as fh:
            raw = fh.read()
        sha = hashlib.sha256(raw).hexdigest()
        assert sha == IQ_CERTS[c], name
        d = json.loads(raw)
        K, nden, hden, g, h = d["K"], d["nden"], d["hden"], d["grid"], d["h"]
        assert type(K) is int and type(nden) is int and K == 256 and nden > 0 and hden == 2 ** 24
        assert d["n"][0] == [nden, 0] and d["n"][K // 2] == [-nden, 0]       # n_0 = (1, 0), n_128 = (-1, 0)
        assert grid0 is None or g == grid0                                    # one grid for all node files
        grid0 = g
        assert len(h) == g["nr"] * g["nw"] and all(len(r) == K for r in h)
        assert all(type(r[0]) is int and type(r[K // 2]) is int for r in h)
        lo = min(Fr(-r[K // 2], hden) for r in h)
        hi = max(Fr(r[0], hden) for r in h)
        assert lo >= HOLD[0] and hi <= HOLD[1]
        print("  %s sha256 %s (as in the manuscript's appendix app:checks); at all %d grid vertices: -h_128 >= %s >= 11/20,"
              " h_0 <= %s <= 131/100" % (name, sha, len(h), lo_s(lo, 10), hi_s(hi, 10)))


def main():
    if not __debug__:
        sys.exit("run without -O")
    t0 = time.time()
    if len(sys.argv) > 1:
        raise SystemExit("no arguments")
    print("durations_check.py, Python %s" % sys.version.split()[0])
    print("  sha256 %s  %s" % (sha256(os.path.abspath(__file__)), os.path.basename(__file__)))
    print("  sha256 %s  %s (imported)" % (sha256(os.path.abspath(CS.__file__)), os.path.basename(CS.__file__)))
    secA()
    secB()
    secC()
    secD()
    print("ALL CHECKS PASSED (%.0f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
