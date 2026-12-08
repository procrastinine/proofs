#!/usr/bin/env python3
"""refined_hold_rate_check.py -- the arithmetic of the explicit rate for the refined hold (manuscript: tq:sec:refined-rate).

0  imported files by SHA-256 (exactly the hashed bytes are executed); the constants of the rows K4c'0, K4q'0 of
   target_hold_check.row0 (kappa = 1/4, theta = 0), as computed by check_sharp.evaluate
A  consistency checks of tq:lem:dual on finite windows, r = 1..4 (exact integers; the proofs are in the text)
B  the speed bound U of tq:lem:speed at kappa = 1/4 for both pins (outward-rounded rational intervals), and the
   ranges r of tq:cor:rate-quarter(i),(ii)
C  the constants M_r, K_r, C_r, eps_r, T_r of tq:thm:refined-rate for these r (rigorous logarithms); the stated table values
   are asserted to be the true values rounded outward in their last digit

Run from this folder:  python3 -I -B refined_hold_rate_check.py   (Python 3.10+, standard library).  Names tq:... are LaTeX
labels of the manuscript.  Every check is an assert; the script refuses to run under -O.
"""
import atexit
import hashlib
import os
import shutil
import sys
import tempfile
import types
from fractions import Fraction as Fr

if sys.flags.optimize:
    raise SystemExit("refined_hold_rate_check.py: the checks are asserts; do not run under -O")
_PYC = tempfile.mkdtemp()
atexit.register(shutil.rmtree, _PYC, True)
sys.pycache_prefix = _PYC
here = os.path.dirname(os.path.abspath(__file__))
IMPORTED = {  # full SHA-256 of the imported files, in loading order (as recorded in refined_hold_cert.py)
    "readers_check.py": "cbe24cb200874098f3fbc29b99b2d9e86ec00010035ae094ccb9b01d3be67073",
    "check_sharp.py": "0f52d5b1c005dfa41c4321a246757bf37d5d0d53e6ccc419c4a7a4a443c65bc1",
    "target_hold_check.py": "dc63822108ff7a27d118e47400366f246abfbe824bec0259c76c16dfaadc4138",
}
_SRC = {}
for _name, _sha in IMPORTED.items():            # read once and hashed BEFORE anything is executed
    with open(os.path.join(here, _name), "rb") as _fh:
        _SRC[_name] = _fh.read()
    assert hashlib.sha256(_SRC[_name]).hexdigest() == _sha, "%s does not have the recorded SHA-256" % _name
with open(os.path.abspath(__file__), "rb") as _fh:
    OWN = hashlib.sha256(_fh.read()).hexdigest()


def _load(fname):
    """execute exactly the hashed bytes _SRC[fname] as the module fname[:-3]"""
    m = types.ModuleType(fname[:-3])
    m.__file__ = os.path.join(here, fname)
    sys.modules[m.__name__] = m
    exec(compile(_SRC[fname], m.__file__, "exec"), m.__dict__)
    return m


for _name in IMPORTED:                          # each module's own imports find the modules loaded before it
    assert _name[:-3] not in sys.modules
    _load(_name)


def _unpath():
    while here in sys.path:                     # the loaded modules may put their directory on sys.path
        sys.path.remove(here)


_unpath()
RC = sys.modules["readers_check"]
CS = sys.modules["check_sharp"]
TH = sys.modules["target_hold_check"]
Iv, isq, ilog, iexp, imin, imax = CS.Iv, CS.isq, CS.ilog, CS.iexp, CS.imin, CS.imax


def lo(x, d=5):
    return RC.lo_s(Iv.of(x).lo, d)


def hi(x, d=5):
    return RC.hi_s(Iv.of(x).hi, d)


# ---------------------------------------------------------------- 0: row constants
KAPPA, N0, GB = Fr(1, 4), Fr(1, 400), Fr(1, 400)
XS = Fr(9, 8)
MBAR, DBAR = (XS + XS ** 3) / 2, (1 + XS * XS) / 2
QG, AQ, PS = Fr(89911, 100000), Fr(100709, 100000), Fr(28011, 100000)   # as in refined_hold_cert.py


def sec0():
    print("0 (row constants, target_hold_check.row0, kappa = 1/4, theta = 0)")
    cs = RC.import_check_sharp()
    _unpath()
    assert cs is CS
    rows = {}
    for quartic, name, ncond in ((False, "K4c'0", 24), (True, "K4q'0", 23)):
        Cs, n = TH.row0(CS, quartic)
        assert n == ncond
        assert Cs["qG"].lo >= QG and Cs["aq"].hi <= AQ and Cs["PSp"].hi <= PS
        assert Cs["N0"].lo == Cs["N0"].hi == N0 and Cs["kappa"].lo == Cs["kappa"].hi == KAPPA
        rows[name] = Cs
        print("  row %s (%d conditions): q_G >= %s, a_q <= %s, P_S' <= %s, Q_r <= %s"
              % (name, n, lo(Cs["qG"], 6), hi(Cs["aq"], 6), hi(Cs["PSp"], 6), hi(Cs["Qr"], 6)))
    for key in ("qG", "aq", "PSp", "Qr"):
        assert (rows["K4c'0"][key].lo, rows["K4c'0"][key].hi) == (rows["K4q'0"][key].lo, rows["K4q'0"][key].hi)
    assert MBAR == Fr(1305, 1024) and DBAR == Fr(145, 128)
    print("  q_G, a_q, P_S', Q_r are identical for the two rows; Mbar = 1305/1024, Dbar = 145/128, N_0 = gbar = 1/400")
    return rows


# ---------------------------------------------------------------- A: the eroder Psi_r on finite windows
S1 = ((0, 0), (1, 0), (0, 1))
SIX = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1))
HA = tuple(z for z in SIX if z[1] <= 0)
HB = tuple(z for z in SIX if z[0] <= 0)
HC = tuple(z for z in SIX if z[0] + z[1] >= 0)
HALF = (HA, HB, HC)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def hexnorm(z):
    return max(abs(z[0]), abs(z[1]), abs(z[0] + z[1]))


def W(r):
    return frozenset(add(n, (i, j)) for n in S1 for i in range(-r, r + 1) for j in range(-r, r + 1)
                     if hexnorm((i, j)) <= r)


def zero_in_psi(Bset, r):
    """whether 0 is in Psi_r(B) = NEC(F_r(B)); B is given on W_r, which determines the answer"""
    dom = {add(n, (i, j)) for n in S1 for i in range(-r - 1, r + 2) for j in range(-r - 1, r + 2)}
    F = {y for y in dom if y in Bset}
    for _ in range(r):                          # after pass k: F = F_k(B) on dom, the sites whose k-step
        dom2 = {y for y in dom if all(add(y, z) in dom for z in SIX)}       # neighbourhood lies in the window
        F = {y for y in dom2 if y in F or all(any(add(y, z) in F for z in H) for H in HALF)}
        dom = dom2
    assert all(n in dom for n in S1)            # S_1 + r Delta_0 = W_r lies in the initial window
    return sum(n in F for n in S1) >= 2


def L(z):
    return (-z[1], -z[0], z[0] + z[1])


def secA():
    print("A (tq:lem:dual: one-sets of the dual of Psi_r; exact consistency checks on finite windows, r = 1..4)")
    assert set(HA) == {(1, 0), (-1, 0), (0, -1), (1, -1)} and len(HA) == 4      # tq:lem:half-hexagons(ii), explicitly
    assert set(HB) == {(0, 1), (-1, 0), (0, -1), (-1, 1)} and len(HB) == 4
    assert set(HC) == {(1, 0), (0, 1), (1, -1), (-1, 1)} and len(HC) == 4
    print("  H_a = {e1, -e1, -e2, e1-e2}, H_b = {e2, -e1, -e2, -e1+e2}, H_c = {e1, e2, e1-e2, -e1+e2} (tq:lem:half-hexagons(ii))")
    for r in range(1, 5):
        Wr = W(r)
        assert all(-r <= z[0] <= r + 1 and -r <= z[1] <= r + 1 for z in Wr) and len(Wr) <= (2 * r + 2) ** 2
        sup = tuple(max(-L(z)[s] for z in Wr) for s in range(3))
        assert sup == (r + 1, r + 1, r)
        assert zero_in_psi(Wr, r) and not zero_in_psi(frozenset(), r)          # phi_r(0) = 0, phi_r(1) = 1
        for pair in (((1, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 0), (0, 1))):
            assert zero_in_psi(frozenset(pair), r)                              # one-sets meet every pair
        Ns = (frozenset(z for z in Wr if z[1] <= 0), frozenset(z for z in Wr if z[0] <= 0),
              frozenset(z for z in Wr if z[0] + z[1] >= 1))
        As = []
        for s, N in enumerate(Ns):
            assert not zero_in_psi(Wr - N, r)                                    # N_s is a one-set
            assert min(L(z)[s] for z in N) == (0, 0, 1)[s]
            A = set(N)                                                           # greedy deletion: a minimal one-set
            for z in sorted(N):
                if not zero_in_psi(Wr - (A - {z}), r):
                    A.discard(z)
            for z in A:
                assert zero_in_psi(Wr - (A - {z}), r)                            # minimal
            assert min(L(z)[s] for z in A) == (0, 0, 1)[s]                       # attains the edge speed
            As.append(A)
        Delta = set().union(*As)
        R = sum(-min(L(z)[s] for z in Delta) for s in range(3))
        assert R == 3 * r + 2                                                    # equality in tq:lem:dual(v)
        print("  r = %d: |W_r| = %d <= (2r+2)^2 = %d; sup_W (-L_s) = %s; N_1, N_2, N_3 are one-sets; minimal one-sets"
              " A_s in N_s of sizes %s attain the edge speeds (0, 0, 1); |Delta| = %d, R = %d = 3r+2"
              % (r, len(Wr), (2 * r + 2) ** 2, sup, [len(A) for A in As], len(Delta), R))


# ---------------------------------------------------------------- B: the speed bound U of tq:lem:speed
def speed_bound(Cs, quartic):
    g1, g3 = Fr(1), CS.SQ32                     # gamma_1 = 2 lambda = 1, gamma_3 = 4 sqrt 2 (an interval)
    F1 = 3 * KAPPA * DBAR * (Cs["Qr"] + MBAR) + GB
    qG, aq, PSp = Cs["qG"], Cs["aq"], Cs["PSp"]
    assert aq.hi <= Fr(5, 4) and 0 < qG.lo < 1 < aq.lo
    if quartic:
        lam = imin(g1, g3, 1) / 8               # lambda_P of tq:sec:quartic-statements
        assert lam.lo == lam.hi == Fr(1, 8) and Cs["lamP"].lo <= Fr(1, 8) <= Cs["lamP"].hi
        C = lam * (4 + lam * g1) ** 2 / 8 + 216 * Iv(N0) ** 4 / lam ** 3 \
            + Fr(3, 4) * CS.ipow(4 * N0 + lam * F1, Fr(4, 3)) / CS.ipow(2 * lam, Fr(1, 3)) \
            + 2 * F1 * F1 / g1 + 2 * lam ** 2 * N0 * N0 / g1           # tq:eq:Cq, gamma = gamma_1
        rate = lam

        def pbar(G):
            q = isq(isq(2 * G + Fr(208, 100)))
            return lam * q + isq(lam ** 2 * q ** 2 + 2 * G)
    else:
        Qc = Fr(2)                              # tangent parabola: k_- = k_+ = 4(Q_c^2 - 1)
        k = 4 * (Qc * Qc - 1)
        K = max(Fr(4), k)
        ck = k / 2 + k * k / 16
        lam = imin(imin(g1, g3) / 8, k / (4 * imax(g1, g3)))
        mu = Fr(16, 17) * lam * k / K
        assert (k, K, ck) == (12, 12, 15) and lam.lo == lam.hi == Fr(1, 8) and mu.lo <= Fr(2, 17) <= mu.hi
        assert Cs["mu"].lo <= Fr(2, 17) <= Cs["mu"].hi and Cs["K"].lo == Cs["K"].hi == 12  # as in check_sharp
        C = lam * (4 + k) ** 2 / 16 + 2 * K * K * N0 * N0 / (lam * k) + 2 * F1 * F1 * (1 / Iv(g1) + lam / k) \
            + 2 * lam ** 2 * N0 * N0 / g1                                # tq:eq:Cc, gamma = gamma_1
        rate = mu

        def pbar(G):
            q = 2 * isq((G + ck) / k)
            return lam * q + isq(lam ** 2 * q ** 2 + 2 * G)
    # Gamma_G: G(q,u) = u^2/2 + V(q) + lam u q on q_G <= |q| <= a_q, |u| <= P_S' (V_c = V there, a_q <= 5/4 <= Q_c)
    GG = Iv(PSp.hi) ** 2 / 2 + imax((1 - Iv(qG.lo) ** 2) ** 2, (Iv(aq.hi) ** 2 - 1) ** 2) + lam * PSp.hi * aq.hi
    assert GG.hi <= 1                                                   # so (Gamma_G - 1)_+ = 0
    GU = 1 + C / rate
    U = pbar(GU) + N0
    return dict(F1=F1, C=C, rate=rate, GG=GG, GU=GU, U=U)


def ceil_fr(x):
    return -((-x.numerator) // x.denominator)


CASES = [  # (label, pin, move-stage bound tau_M^sup, margin m, stated r, stated (log10 C_r <=, log10 eps_r >=, T_r >=))
    ("long, capped, row K4c'0", False, Fr(30), Fr(27, 25600), 439183, (Fr(49900000), Fr(-100600000), Fr(326, 10 ** 19))),
    ("long, quartic, row K4q'0", True, Fr(52), Fr(27, 25600), 675954, (Fr(79080000), Fr(-159400000), Fr(205, 10 ** 19))),
    ("short, capped, tau_M = 43/5", False, Fr(43, 5), Fr(31, 5120), 21931, (Fr(1978000), Fr(-3996000), Fr(82, 10 ** 17))),
    ("short, capped, tau_M = 37/4", False, Fr(37, 4), Fr(31, 5120), 23589, (Fr(2141000), Fr(-4325000), Fr(75, 10 ** 17))),
    ("short, capped, tau_M = 10", False, Fr(10), Fr(31, 5120), 25501, (Fr(2331000), Fr(-4707000), Fr(69, 10 ** 17))),
    ("short, quartic, tau_M = 43/5", True, Fr(43, 5), Fr(31, 5120), 19474, (Fr(1739000), Fr(-3512000), Fr(93, 10 ** 17))),
    ("short, quartic, tau_M = 37/4", True, Fr(37, 4), Fr(31, 5120), 20946, (Fr(1882000), Fr(-3802000), Fr(86, 10 ** 17))),
    ("short, quartic, tau_M = 10", True, Fr(10), Fr(31, 5120), 22644, (Fr(2048000), Fr(-4137000), Fr(79, 10 ** 17))),
]
UBOUND = {False: Fr(1544, 100), True: Fr(1371, 100)}                     # stated upper bounds on U
UNIT = {"long": (Fr(10 ** 4), Fr(10 ** 5), Fr(1, 10 ** 19)),               # last stated digit of the three values
        "short": (Fr(10 ** 3), Fr(10 ** 3), Fr(1, 10 ** 17))}


def secB(rows, record):
    print("B (tq:lem:speed at kappa = 1/4: the speed bound U, outward-rounded rational intervals)")
    Us = {}
    for quartic in (False, True):
        name = "K4q'0" if quartic else "K4c'0"
        o = speed_bound(rows[name], quartic)
        assert o["U"].hi <= UBOUND[quartic] and o["U"].lo >= Fr(277, 1000)
        Us[quartic] = UBOUND[quartic]
        print("  %s pin: F_1 <= %s, Gamma_G <= %s <= 1, C_gamma1(N_0, F_1) <= %s, rate = %s, Gamma_U <= %s,"
              " U <= %s <= %s" % ("quartic" if quartic else "capped", hi(o["F1"]), hi(o["GG"]), hi(o["C"]),
                                  "1/8" if quartic else "mu = 2/17", hi(o["GU"]), hi(o["U"]), UBOUND[quartic]))
    out = []
    for label, quartic, tM, m, r_stated, stated in CASES:
        r = ceil_fr(tM * Us[quartic] / m)      # r >= tau_M^sup U / m, so r m/U >= tau_M^sup (tq:thm:refined-rate)
        if not record:
            assert r == r_stated
        out.append((label, quartic, tM, m, r, stated))
        print("  %s: m = %s, r = ceil(tau_M^sup * %s / m) = %d" % (label, m, Us[quartic], r))
    return out


# ---------------------------------------------------------------- C: the constants of tq:thm:refined-rate
LN10 = ilog(Iv(10))


def log10(x):
    return ilog(Iv(x)) / LN10


def secC(cases, record):
    print("C (tq:thm:refined-rate: M_r = (2r+2)^2, K_r = 3r+3, C_r = (9r+13)(162 M_r^3)^(3r+3), eps_r = (324 M_r^3)^(-6(r+1)))")
    E1 = CS.E1
    cN = Iv(N0) ** 2 / (2 * E1 * E1)
    print("  c_N = N_0^2/(2e^2) in [%s, %s] x 1e-7" % (lo(cN * 10 ** 7, 6), hi(cN * 10 ** 7, 6)))
    for label, quartic, tM, m, r, stated in cases:
        M = (2 * r + 2) ** 2
        Kr = 3 * r + 3
        lC = log10(9 * r + 13) + Kr * log10(162 * M ** 3)               # log10 C_r
        le = -(6 * r + 6) * log10(324 * M ** 3)                          # log10 eps_r
        lnr = ilog(Iv(896)) - le * LN10                                  # ln(896/eps_r)
        Tr = cN / (56 * lnr)                                             # T_r = c_N / (56 ln(896/eps_r))
        lam = 81 * M ** 3                                                # lambda_r = 3^4 M_r^3
        lCd = log10(3 * Kr + 4) + Kr * log10(2 * lam)                    # log10 of (3K_r+4)(2 lambda_r)^K_r
        led = -2 * Kr * log10(4 * lam)                                   # log10 of (4 lambda_r)^(-2K_r)
        assert lCd.lo <= lC.hi and lC.lo <= lCd.hi and led.lo <= le.hi and le.lo <= led.hi   # the closed forms
        assert lC.hi < -le.lo                                            # C_r eps_r < 1 (indeed tiny)
        if not record:
            uC, ue, uT = UNIT[label.split(",")[0]]                       # one unit in the last stated digit
            assert stated[0] - uC < lC.lo and lC.hi <= stated[0]
            assert stated[1] <= le.lo and le.hi < stated[1] + ue
            assert stated[2] <= Tr.lo and Tr.hi < stated[2] + uT
        print("  %s (r = %d): log10 C_r <= %s, log10 eps_r >= %s, ln(896/eps_r) <= %s, T_r >= %s x 1e-17"
              % (label, r, hi(lC, 1), lo(le, 1), hi(lnr, 1), lo(Tr * 10 ** 17, 4)))


def main():
    print("refined_hold_rate_check.py, Python %s, sha256 %s" % (sys.version.split()[0], OWN))
    for _name, _sha in IMPORTED.items():
        print("  executed %s, sha256 %s (as recorded)" % (_name, _sha))
    rows = sec0()
    secA()
    cases = secB(rows, record="--record" in sys.argv)
    secC(cases, record="--record" in sys.argv)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
