#!/usr/bin/env python3
"""refined_hold_short_check.py -- rigorous checks for the short stages with the target interpolated (manuscript: tq:sec:refined-short).

theta = 0 (interpolated target), chi_A, kappa = 1/4, gamma_1 = gamma_2 = 1, gamma_3 = 4 sqrt 2, N_0 = gbar = 1/400;
capped pin (Q_c = 2, tangent parabola) and exact quartic pin (l_c = 3).

0  The imported files check_sharp.py, durations_check.py, durations_sqrt50_check.py are read once, their SHA-256 is
   asserted, and exactly those bytes are executed as the modules (no import system; each module's own imports find
   the modules loaded before it). refined_hold_cert.py is hashed, not executed: its result is cited.
A  The hold: I = [11/20, 5/4], m = 31/5120, so beta' = 11/20 - m = 557/1024, the input floor of the certificate
   (tq:thm:rh-quarter, tq:lem:rh-short); its certified range [0.56205, 1.22962] lies in I. T_min of I, computed as in
   durations_check.hold_target, is 1009/6400, and beta_+ = chi_A(5/4) = 9/8.
B  The chain of tq:sec:short at theta = 0 (tq:prop:short-conditions-target). Its sizes and settling use the theta = 1
   back-action bound 3 kappa Dbar max|q_r| + gbar on a memory oscillator. At theta = 0 the bound is
   3 kappa Dbar (max|q_r| + Mbar) + gbar (tq:lem:sizes-short-target). evaluate_new is taken from the hashed bytes of
   durations_check.py, its two lines 'FA = ...' and 'F1 = ...' are replaced by their theta = 0 forms (each
   asserted to occur exactly once), and it is compiled in a copy of the module's namespace. For kappa = 1/4 and
   (tau_M, tau_R) = (43/5, 7), (37/4, 23/4), (10, 57/10), both pins:
   - the conditions (K), (L), (L'), (K'), (S0)-(S4), (T1)-(T6) at theta = 0 (labels compared with a fixed list);
   - the theta = 0 and theta = 1 evaluations agree on every constant except FA, F1 and the constants computed
     from them (memA, Lam); in particular the end-of-move box (q_lo, q_hi, c_lo, c_hi) is the same;
   - q_G >= 89911/100000, a_q <= 100709/100000, P_S' <= 28011/100000 (the enclosures for which the certificate
     is proved), and q_G > 0;
   - the catch of tq:lem:catch from the box: durations_sqrt50_check.catch, which asserts
     (R0)-(R6); its phase-data digest is asserted equal to the one that durations_sqrt50_check.py prints.
   A remark used by no proof: with the split (17/10, 27/10, 13/10) of tq:tab:short, (T2) fails at theta = 0
   for the quartic pin at (10, 57/10).
C  tau_M = sqrt 50.
   - The sufficient lower ends of tq:prop:sqrt50-sufficient (theta = 0): tau_M = 707/100, split
     (2, 27/10, 13/10), both pins; hold lower end 1217/2000 with (K)-(T6) at tau_R = 7 and the catch at
     tau_R = 707/100; lower end 373/625 with (K)-(T6) and the catch at tau_R = 10 (digests as for section B).
   - The admissible path of tq:prop:sqrt50-route, with the constant target T* = M(-X, b*, b*),
     b* = 56205/100000 (the lower end of the certified range), ends the move stage with q < 0 and c < 0 inside a
     mirrored parallelogram of tq:lem:par, so it stays at q < 0 in the relax stage.

Run from this folder:  python3 -I -B refined_hold_short_check.py   (Python 3.10+).  Names tq:... are LaTeX labels of
the manuscript.  Standard library only. Interval arithmetic is check_sharp's Iv (rational end points, outward rounding); an
inequality between intervals is accepted only between whole intervals, and every check is an assert. Refuses to
run under -O. Ends with ALL CHECKS PASSED.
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
    raise SystemExit("refined_hold_short_check.py: the checks are asserts; do not run under -O")
_PYC = tempfile.mkdtemp()
atexit.register(shutil.rmtree, _PYC, True)
sys.pycache_prefix = _PYC
here = os.path.dirname(os.path.abspath(__file__))
IMPORTED = {  # full SHA-256 of the imported files, in loading order
    "check_sharp.py": "0f52d5b1c005dfa41c4321a246757bf37d5d0d53e6ccc419c4a7a4a443c65bc1",
    "durations_check.py": "351538281ea91b7c4d5329704f971c1eda8c44e5d41163b13b0a85513ff0fdd7",
    "durations_sqrt50_check.py": "c93697faa4f655d275d553c98f466dc9c8fdee50b291d115bc79e9c5131f3411",
}
CITED = {  # hashed only (the certificate of (RH), tq:prop:rh-cert); not executed here
    "refined_hold_cert.py": "3d21dff584c95a096fd0fe3c155cfb3f0e0ee80a3c9e58bc4596157a3bc9cc63",
}
_SRC = {}
for _name, _sha in IMPORTED.items():            # read once and hashed BEFORE anything is executed
    with open(os.path.join(here, _name), "rb") as _fh:
        _SRC[_name] = _fh.read()
    assert hashlib.sha256(_SRC[_name]).hexdigest() == _sha, "%s does not have the recorded SHA-256" % _name
for _name, _sha in CITED.items():
    with open(os.path.join(here, _name), "rb") as _fh:
        assert hashlib.sha256(_fh.read()).hexdigest() == _sha, "%s does not have the recorded SHA-256" % _name
with open(os.path.abspath(__file__), "rb") as _fh:
    OWN = hashlib.sha256(_fh.read()).hexdigest()


def _load(fname):
    """execute exactly the hashed bytes _SRC[fname] as the module fname[:-3]"""
    m = types.ModuleType(fname[:-3])
    m.__file__ = os.path.join(here, fname)
    sys.modules[m.__name__] = m
    exec(compile(_SRC[fname], m.__file__, "exec"), m.__dict__)
    return m


def _rmdir_quiet(d):
    try:
        os.rmdir(d)
    except OSError:
        pass


for _name in IMPORTED:
    assert _name[:-3] not in sys.modules
    _load(_name)
    if sys.pycache_prefix != _PYC:              # durations_check.py and durations_sqrt50_check.py each set
        _d = sys.pycache_prefix                 # sys.pycache_prefix to a new temporary directory; nothing is
        assert os.path.isdir(_d) and not os.listdir(_d)   # compiled into it (exec of hashed bytes); remove it
        atexit.register(_rmdir_quiet, _d)       # at exit (empty directories only) and restore our own
        sys.pycache_prefix = _PYC
while here in sys.path:                         # the loaded modules put their directory on sys.path; remove it
    sys.path.remove(here)
CS = sys.modules["check_sharp"]
DC = sys.modules["durations_check"]
S5 = sys.modules["durations_sqrt50_check"]
assert DC.CS is CS and S5.CS is CS and S5.DC is DC
Iv, B = CS.Iv, DC.B
X, MBAR, DBAR = DC.X, DC.MBAR, DC.DBAR
assert X == Fr(9, 8) and MBAR == Fr(1305, 1024) and DBAR == Fr(145, 128)

KAP, LAM = Fr(1, 4), Fr(1, 2)
HOLD_RH = (Fr(11, 20), Fr(5, 4))                # hold interval I of tq:lem:rh-short
MARGIN = Fr(31, 5120)                           # m
BETA = Fr(557, 1024)                            # beta' of tq:thm:rh-quarter
CERT_Q = (Fr(56205, 100000), Fr(122962, 100000))     # certified q-range (tq:thm:rh-quarter)
CERT_G0 = (Fr(89911, 100000), Fr(100709, 100000), Fr(28011, 100000))   # q_G >= ., a_q <= ., P_S' <= .
T_MIN = Fr(1009, 6400)
SPLIT_7 = (Fr(2), Fr(27, 10), Fr(13, 10))      # (t_1, s_2, r_3) of the top part of tq:tab:short
SPLIT_RH = (Fr(7, 4), Fr(53, 20), Fr(13, 10))  # (t_1, s_2, r_3) for tau_R in {23/4, 57/10}; sum 57/10
PAIRS = [(Fr(43, 5), Fr(7), SPLIT_7), (Fr(37, 4), Fr(23, 4), SPLIT_RH), (Fr(10), Fr(57, 10), SPLIT_RH)]
# phase-data digests of the catch, as printed by durations_sqrt50_check.py (its sections C and A/B)
D50_DIGEST = {
    (Fr(43, 5), Fr(7)): "5fbbd29edbcd2268168037585b093bd472c294269a32b90e38268652283113ad",
    (Fr(37, 4), Fr(23, 4)): "00364c4acf462d442cb9222f449db503107b4c86b39558b92f93351bfd64534f",
    (Fr(10), Fr(57, 10)): "c8c2a94a57cd00585433ebc8a5d33d4f6c387902706f8a34a0efd32c879a43c4",
    (Fr(1217, 2000), Fr(707, 100)): "40878e7cb169ca8817296d01be3c9f3dc7871257d86868b7d690bec82c3cfc74",
    (Fr(373, 625), Fr(10)): "74ff9c31e604602263f6fedcefbc3e0ea1efcbe7869fcb10b21f7f08646f6899",
}
# tq:prop:sqrt50-sufficient: (hold lower end, tau_R of the conditions, tau_R of the catch), tau_M = 707/100
SQ50 = [(Fr(1217, 2000), Fr(7), Fr(707, 100)), (Fr(373, 625), Fr(10), Fr(10))]
G0Q = Fr(227, 100)                              # Gamma0 of the quartic pin, as in durations_sqrt50_check.py
CHANGED = {"FA", "F1", "memA", "Lam"}   # the constants that depend on theta (mem_B does not: F_B has no Mbar)


def L(x, d=5):
    return S5.lo_s(x, d)


def U(x, d=5):
    return S5.hi_s(x, d)


def same(a, b):
    a, b = Iv.of(a), Iv.of(b)
    return a.lo == b.lo and a.hi == b.hi


# ---------------------------------------------------------------- A: the hold
def secA():
    print("A (the hold)")
    assert HOLD_RH[0] - MARGIN == BETA and 0 < BETA < 1                 # beta' = 11/20 - 31/5120 = 557/1024
    assert HOLD_RH[0] <= CERT_Q[0] and CERT_Q[1] <= HOLD_RH[1]          # certified range inside I
    assert N0_REF == Fr(1, 400) and GB_REF == Fr(1, 400)
    bm, bp, Tmin = DC.hold_target(HOLD_RH)
    assert (bm, bp, Tmin) == (Fr(11, 20), Fr(9, 8), T_MIN)              # beta_+ = chi_A(5/4) = X
    assert DC.hold_target(DC.HOLD) == (bm, bp, Tmin)                    # same T_min as [11/20, 131/100]
    assert Tmin == (-X + 2 * bm + X * bm * bm) / 2 and Tmin - Fr(1, 100) > 0
    print("  I = [11/20, 5/4], m = 31/5120, beta' = 11/20 - m = 557/1024 (the input floor of tq:thm:rh-quarter);"
          " certified range [0.56205, 1.22962] inside I")
    print("  beta_- = chi_A(11/20) = 11/20, beta_+ = chi_A(5/4) = 9/8, T_min = M(-X, 11/20, 11/20) = 1009/6400, the"
          " same as for [11/20, 131/100]; T_g = T_min - 1/100 > 0")


N0_REF, GB_REF = Fr(1, 200) * LAM, Fr(1, 100) * KAP      # N_0 = sqrt(kappa)/200, gbar = kappa/100


# ---------------------------------------------------------------- B: the chain at theta = 0
def theta0_evaluate():
    """evaluate_new of durations_check.py with the theta = 0 back-action bound, from the hashed bytes"""
    src = _SRC["durations_check.py"].decode("utf-8")
    head = "\ndef evaluate_new(row):\n"
    assert src.count(head) == 1
    start = src.index(head) + 1
    end = src.index("\n\n\n", start)
    f = src[start:end] + "\n"
    assert f.count("3 * kap * DBAR") == 3                              # FA, FB, F1: the back-action bounds
    assert f.count("    FB = 3 * kap * DBAR * QrB\n") == 1                # FB: no Mbar term at either theta
    repl = [("    FA = 3 * kap * DBAR * QrA + gb\n", "    FA = 3 * kap * DBAR * (QrA + MBAR) + gb\n"),
            ("    F1 = 3 * kap * DBAR * Q1 + gb\n", "    F1 = 3 * kap * DBAR * (Q1 + MBAR) + gb\n"),
            ("def evaluate_new(row):\n", "def evaluate_theta0(row):\n")]
    for old, new in repl:
        assert f.count(old) == 1, old
        f = f.replace(old, new)
    ns = dict(vars(DC))
    exec(compile(f, DC.__file__ + " (evaluate_new with theta = 0)", "exec"), ns)
    return ns["evaluate_theta0"]


def make_row(pin, tM, tR, split, hold=HOLD_RH):
    row = DC.new_row(pin, KAP, Iv(LAM), tM, DC.catch_dict(DC.CATCH[0]))   # catch numbers of durations_check not used
    row.update(hold=hold, tauR=tR, split=split)
    if pin == "quartic":
        row["Gamma0"] = G0Q
    return row


def run_chain(ev0, pin, tM, tR, split, hold=HOLD_RH):
    """(K)-(T6) at theta = 0 (asserted), and the comparison with theta = 1; returns row, o0, o1, (T2) left sides"""
    row = make_row(pin, tM, tR, split, hold)
    o0, chk0 = ev0(row)
    o1, chk1 = DC.evaluate_new(dict(row))
    assert [DC.prefix(lab) for lab, ok in chk0] == DC.LABELS_B
    kept = [(lab, ok) for lab, ok in chk0 if DC.prefix(lab) in S5.KEEP]
    assert [DC.prefix(lab) for lab, ok in kept] == S5.KEEP
    bad = [lab for lab, ok in kept if not ok]
    assert not bad, (pin, tM, tR, bad)
    # theta enters only FA, F1 and what is computed from them
    assert set(o0) == set(o1)
    for k in o0:
        if k not in CHANGED:
            assert same(o0[k], o1[k]), k
    for k in ("FA", "F1"):
        assert B.lt(o1[k], o0[k])
    assert B.lt(0, o0["qG"])
    bm, bp, Tmin = DC.hold_target(hold)
    assert bm == hold[0] and Fr(1, 2) <= bm <= Fr(3, 4) and bp == X                 # chi_A(q) = q on [0, 1]
    assert Tmin == (-X + 2 * bm + X * bm * bm) / 2 and Tmin - Fr(1, 100) > 0 and o0["Tmin"] == Tmin
    assert DC.COMMON["lyap3"][1] == Fr(5, 2)
    t1 = split[0]
    T2 = o0["fl3"] + B.iexp(-(Fr(5, 2) * t1)) * B.imax(0, o0["Lam"] - o0["fl3"])
    T2_1 = o1["fl3"] + B.iexp(-(Fr(5, 2) * t1)) * B.imax(0, o1["Lam"] - o1["fl3"])
    return row, o0, o1, T2, T2_1


def line(pin, row, o0, o1, T2, T2_1):
    return ("    %-7s (K)-(T6) hold at theta = 0. F_A <= %s (theta = 1: %s), F_1 <= %s (%s), Lambda <= %s (%s);"
            " (T2) left side <= %s (%s) <= Gamma_s; (S3) mem_A <= %s <= Gamma0 = %s; (S4) mem_B <= %s <= delta"
            " = %s" % (pin, U(o0["FA"], 3), U(o1["FA"], 3), U(o0["F1"], 3), U(o1["F1"], 3), U(o0["Lam"], 2),
                       U(o1["Lam"], 2), U(T2, 4), U(T2_1, 4), U(o0["memA"], 4), row["Gamma0"],
                       U(o0["memB"], 7), row["delta"]))


def secB(ev0):
    print("B (the chain of tq:sec:short at theta = 0, kappa = 1/4)")
    print("  evaluate_new with FA = 3 kappa Dbar (Q_r^A + Mbar) + gbar and F1 = 3 kappa Dbar (Q_1 + Mbar) + gbar")
    for tM, tR, split in PAIRS:
        print("  tau_M = %s, tau_R = %s, (t_1, s_2, r_3) = (%s, %s, %s), Gamma_s = %s"
              % (tM, tR, split[0], split[1], split[2], DC.COMMON["Gs"]))
        assert split[0] + split[1] + split[2] <= tR
        boxes = []
        for pin in ("capped", "quartic"):
            row, o0, o1, T2, T2_1 = run_chain(ev0, pin, tM, tR, split)
            # the start set and reader data lie in the enclosures for which the certificate is proved
            assert B.le(CERT_G0[0], o0["qG"]) and B.le(o0["aq"], CERT_G0[1]) and B.le(o0["PSp"], CERT_G0[2])
            assert o0["Tmin"] == T_MIN
            print(line(pin, row, o0, o1, T2, T2_1))
            boxes.append(o0)
        o = boxes[0]
        for k in ("q_lo", "q_hi", "c_lo", "c_hi", "abar", "qG"):
            assert same(boxes[0][k], boxes[1][k]), k                   # the box does not depend on the pin
        print("    q_G >= %s >= 0.89911, a_q <= %s <= 1.00709, P_S' <= %s <= 0.28011; T_min = 1009/6400; box q in"
              " [%s, %s], c in [%s, %s]" % (L(o["qG"], 6), U(o["aq"], 6), U(o["PSp"], 6), L(o["q_lo"], 5),
                                            U(o["q_hi"], 4), L(o["c_lo"], 5), U(o["c_hi"], 4)))
        res = S5.catch(S5.catch_data(o, KAP, Iv(LAM)), tR)
        assert res["digest"] == D50_DIGEST[(tM, tR)]                   # the catch data of durations_sqrt50_check
        print("    tq:lem:catch with tau_R = %s: (R0)-(R6) verified; phase data as printed by"
              " durations_sqrt50_check.py" % tR)
        S5.report(res, "      ")
    # remark (used by no proof): why the split differs from that of tq:tab:short for tau_R < 6
    row = make_row("quartic", Fr(10), Fr(57, 10), S5.SPLIT_SHORT)
    o0, chk0 = ev0(row)
    o1, chk1 = DC.evaluate_new(dict(row))
    t2 = dict((DC.prefix(lab), ok) for lab, ok in chk0)["(T2)"]
    t2_1 = dict((DC.prefix(lab), ok) for lab, ok in chk1)["(T2)"]
    lhs = o0["fl3"] + B.iexp(-(Fr(5, 2) * S5.SPLIT_SHORT[0])) * B.imax(0, o0["Lam"] - o0["fl3"])
    assert t2_1 and not t2 and B.lt(DC.COMMON["Gs"], lhs)
    print("  remark (not used): with (t_1, s_2, r_3) = (17/10, 27/10, 13/10) of tq:tab:short, tau_M = 10,"
          " tau_R = 57/10, quartic pin, (T2) holds at theta = 1 but fails at theta = 0: left side >= %s > Gamma_s = 3"
          % L(lhs, 4))


# ---------------------------------------------------------------- C: tau_M = sqrt 50
def secC(ev0):
    print("C (tau_M = sqrt 50)")
    print("  sufficient lower ends of tq:prop:sqrt50-sufficient (theta = 0): tau_M = 707/100, (t_1, s_2, r_3) ="
          " (2, 27/10, 13/10), constants of tq:lem:sizes-short-target")
    tM = Fr(707, 100)
    for qm, tRc, tRk in SQ50:
        hold = (qm, HOLD_RH[1])
        boxes = []
        print("  hold lower end %s: conditions with tau_R = %s, catch with tau_R = %s" % (qm, tRc, tRk))
        for pin in ("capped", "quartic"):
            row, o0, o1, T2, T2_1 = run_chain(ev0, pin, tM, tRc, SPLIT_7, hold)
            print(line(pin, row, o0, o1, T2, T2_1))
            boxes.append(o0)
        o = boxes[0]
        for k in ("q_lo", "q_hi", "c_lo", "c_hi", "abar", "qG"):
            assert same(boxes[0][k], boxes[1][k]), k
        res = S5.catch(S5.catch_data(o, KAP, Iv(LAM)), tRk)
        assert res["digest"] == D50_DIGEST[(qm, tRk)]
        print("    T_min = M(-X, %s, %s) >= %s, T_g > 0; box q in [%s, %s], c in [%s, %s]; tq:lem:catch"
              " with tau_R = %s: (R0)-(R6) verified; phase data as printed by durations_sqrt50_check.py"
              % (qm, qm, L(o["Tmin"], 6), L(o["q_lo"], 5), U(o["q_hi"], 4), L(o["c_lo"], 5), U(o["c_hi"], 4), tRk))
    print("  the path of tq:prop:sqrt50-route with T = T* = M(-X, b*, b*), b* = 56205/100000,"
          " eta = g = 0, (q_0, p_0) = (-a_q, -P_S'), tau_M = sqrt 50")
    bs = CERT_Q[0]
    assert 0 < bs and 1 + X * bs > 0          # d/db M(-X, b, b) = 1 + X b > 0 on [0, oo): T_min <= T* for (0, b*]
    Ts = (-X + 2 * bs + X * bs * bs) / 2
    Mf = lambda a, b, c: (a + b + c - a * b * c) / 2                     # noqa: E731
    assert Ts == min(Mf(a, b, c) for a in (-X, X) for b in (bs, X) for c in (bs, X))   # T_min of [b*, 5/4]
    assert T_MIN < Ts < MBAR
    kap, lam = KAP, Iv(LAM)
    N0, gb = lam / 200, kap / 100
    nu3 = 2 * B.isq(2)
    aq = 1 + (gb + nu3 * N0) / 8 + N0 / nu3 + Fr(1, 200)                # as in durations_check.obstruction
    c0p = B.imax(8 / (3 * B.isq(3)), 4 * aq * (aq * aq - 1))
    PSp = (c0p + gb) / (2 * nu3) + Fr(1, 200) + N0
    tM = B.isq(50)
    e = B.iexp(-(lam * tM))
    a, b, bd = (1 + lam * tM) * e, tM * e, (1 - lam * tM) * e
    qR = -a * aq - b * PSp + Ts * (1 - a)
    uR = kap * b * aq - bd * PSp + kap * Ts * b
    cR = qR + uR / nu3
    assert B.hi(qR) < 0 and B.hi(cR) < 0
    qm, qp = min(-B.hi(qR), -B.hi(cR)), Fr(101, 100)
    assert 0 < qm and -B.lo(qR) <= qp and -B.lo(cR) <= qp
    # tq:lem:par at the well -1 with N = F = 0, k = nu_3^2 = 8, q_k = 1, exactly as in durations_check.secC
    assert 4 * qm * (1 - qm * qm) > 0 and -4 * qp * (qp * qp - 1) + 8 * (qp - qm) > 0 and 8 * qp - 8 > 0
    assert qp <= 2
    print("  T* = %s (T_min of every hold interval with lower end <= b* is <= T*); q_R in [%s, %s], c_R in [%s, %s];"
          " mirrored parallelogram q_- = %s, q_+ = 101/100: the relax stage keeps q <= -q_- < 0"
          % (L(Ts, 5), L(qR, 4), U(qR, 4), L(cR, 4), U(cR, 4), L(qm, 4)))


def main():
    if len(sys.argv) > 1:
        raise SystemExit("no arguments")
    print("refined_hold_short_check.py, Python %s, sha256 %s" % (sys.version.split()[0], OWN))
    for name in IMPORTED:
        print("  imported %s, sha256 %s (as recorded; the executed bytes)" % (name, IMPORTED[name]))
    for name in CITED:
        print("  cited %s, sha256 %s (as recorded; hashed, not executed)" % (name, CITED[name]))
    secA()
    ev0 = theta0_evaluate()
    secB(ev0)
    secC(ev0)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
