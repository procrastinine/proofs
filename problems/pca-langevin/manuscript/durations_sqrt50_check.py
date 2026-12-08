#!/usr/bin/env python3
"""Rigorous checks for the manuscript's tq:prop:short-conditions and tq:lem:hold-short: the catch of tq:lem:catch, short stages.

    python3 -I -B durations_sqrt50_check.py
Standard library only (Python 3.10+).  Imports check_sharp.py and durations_check.py from the directory of this
file, asserts their full SHA-256 against the values recorded below and prints them and that of this file.
Refuses to run under -O (the checks are asserts).  Nothing is cached: sys.pycache_prefix is a new empty
directory, so imported modules are compiled from source.  Ends with ALL CHECKS PASSED.
Names tq:..., app:... are LaTeX labels of the manuscript majority-vote-memory.tex in this folder.
Setting of tq:sec:short: chi_A, theta = 1, gamma_1 = gamma_2 = 2 lam, lam = sqrt(kappa), gamma_3 = 4 sqrt 2,
N_0 = lam/200, gbar = kappa/100; capped pin (Q_c = 2) and exact quartic pin (l_c = 3).

  A  The conditions of tq:sec:short that do not involve the catch, (K), (L), (L'), (K'), (S0)-(S4), (T1)-(T6), computed by
     durations_check.evaluate_new, with Gamma0 = 227/100 for the quartic pin; T_min of the hold interval and
     T_g = T_min - 1/100 > 0.
  B  The catch of tq:lem:catch (comparison solution with chord minorants of psi), conditions (R0)-(R6), from the
     end-of-move box tq:eq:box of tq:lem:active-short(iii), for: kappa = 1/4, tau_M = 707/100 (<= sqrt 50), hold lower end
     6085/10000 with tau_R = 707/100, and hold lower end 5968/10000 with tau_R = 10.
  C  tq:prop:short-conditions(a), (b), hold interval [11/20, 131/100]: kappa = 1/4 with (tau_M, tau_R) =
     (43/5, 7), (37/4, 23/4), (10, 57/10), and the 90 kappa-cells of durations_check.py covering [4/25, 1/4] with
     (tau_M, tau_R) = (11, 7).
  D  Section D of durations_check.py (DC.secD): the SHA-256 of the node files iq_cert_0..4.json (tq:sec:cert-cells) and
     -h_128 >= 11/20, h_0 <= 131/100 at every grid vertex, the hold interval used in C (tq:lem:hold-short).
  E  tq:prop:short-conditions(c), with the hold of tq:prop:hold-raised: the SHA-256 of hr_cert_raised.json, its
     fields parsed exactly (grid origin rho = -707/512, q_1 = 123/200), and -h_128 >= 123/200, h_0 <= 131/100 at
     every grid vertex; then sections A and B with the hold interval [123/200, 131/100]: kappa = 1/4,
     tau_M = tau_R = 7, T_min = M(-X, 123/200, 123/200).  hold_raise_check.py is not imported.

Interval arithmetic: check_sharp's Iv (rational end points rounded outward to multiples of 2^-96; sqrt, exp
enclosed with explicit remainders).  An inequality between intervals is accepted only between whole intervals;
conditions between rationals are decided exactly.  No float enters a check; floats are used only to print, and
printed bounds are rounded outward.
"""
import hashlib
import json
import math
import os
import sys
import tempfile
import time
from fractions import Fraction as Fr

sys.pycache_prefix = tempfile.mkdtemp()         # empty, so imports compile from source (no stale bytecode)
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import check_sharp as CS                        # noqa: E402
import durations_check as DC                    # noqa: E402
assert os.path.dirname(os.path.abspath(CS.__file__)) == here
assert os.path.dirname(os.path.abspath(DC.__file__)) == here
IMPORTED = {  # full SHA-256 of the imported files
    "durations_check.py": "351538281ea91b7c4d5329704f971c1eda8c44e5d41163b13b0a85513ff0fdd7",
    "check_sharp.py": "0f52d5b1c005dfa41c4321a246757bf37d5d0d53e6ccc419c4a7a4a443c65bc1",
}
Iv = CS.Iv
B = DC.B
X = DC.X
NU3 = 2 * CS.isq(2)
G3 = 2 * NU3
DT = Fr(1, 32)                   # length of a phase of the comparison solution
BITS = 64                        # restart points are rounded down to multiples of 2^-BITS
G0Q = Fr(227, 100)               # Gamma0 of the quartic pin (durations_check.SIZES has 113/50)
SPLIT_SHORT = (Fr(17, 10), Fr(27, 10), Fr(13, 10))   # (t_1, s_2, r_3) for tau_R < 6
KEEP = ["(K)", "(L)", "(L')", "(K')", "(S0)", "(S1)", "(S2)", "(S3)", "(S4)", "(T1)", "(T2)", "(T3)", "(T4)",
        "(T5)", "(T6)"]
DROPPED = ["(H)", "(W1')", "(W2)", "(B0')", "(B2)", "(B4)", "(C')", "(B3')", "(B5)", "(B6)"]   # the earlier catch of durations_check.py, and (H)
assert KEEP == DC.LABELS_B[:15] and DC.LABELS_B[15:] == DROPPED


def lo_s(x, d):
    x = Fr(B.lo(x))
    return ("%%.%df" % d) % (math.floor(x * 10 ** d) / 10 ** d)


def hi_s(x, d):
    x = Fr(B.hi(x))
    return ("%%.%df" % d) % (math.ceil(x * 10 ** d) / 10 ** d)


def sha256(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def dfl(x):
    return Fr(math.floor(Fr(x) * 2 ** BITS), 2 ** BITS)


def dce(x):
    return Fr(math.ceil(Fr(x) * 2 ** BITS), 2 ** BITS)


def psi(x):
    """psi(q) = q + 4q(1 - q^2)/nu_3^2 = (3q - q^3)/2, exact on rationals"""
    return (3 * x - x ** 3) / 2


# ---------------------------------------------------------------- A: the conditions that do not involve the catch
def chain(pin, kap, lam, tM, tR, hold, split=None):
    """the conditions (K)-(T6) of durations_check.evaluate_new (asserted) and the box tq:eq:box of tq:lem:active-short(iii);
    the catch numbers in the row are not used"""
    row = DC.new_row(pin, kap, lam, tM, DC.catch_dict(DC.CATCH[0]))
    row.update(hold=hold, tauR=tR)
    if split is not None:
        row["split"] = split
    if pin == "quartic":
        row["Gamma0"] = G0Q
    o, chk = DC.evaluate_new(row)
    kept = [(lab, ok) for lab, ok in chk if DC.prefix(lab) in KEEP]
    assert [DC.prefix(lab) for lab, ok in kept] == KEEP
    bad = [lab for lab, ok in kept if not ok]
    assert not bad, (pin, bad)
    bm, bp, Tmin = DC.hold_target(hold)
    assert bm == hold[0] and Fr(1, 2) <= bm <= bp <= X                           # chi_A(q) = q on [0, 1]
    assert Tmin == (-X + 2 * bm + X * bm * bm) / 2 and Tmin - Fr(1, 100) > 0      # T_min = M(-X, b, b), T_g > 0
    assert o["Tmin"] == Tmin
    assert B.lt(0, o["qG"])                                                     # q_G > 0 (tq:prop:short-conditions)
    return o


# ---------------------------------------------------------------- B: the catch of tq:lem:catch
def catch_data(o, kap, lam):
    """the numbers of tq:lem:catch from the box: upper bounds over the kappa-cell where a bound is needed"""
    N0, gb = lam / 200, kap / 100
    abar = o["abar"]
    Z0 = o["q_hi"] - abar - N0 / NU3
    dC = B.imax(o["c_hi"] - abar, 0)
    return dict(N0=B.hi(N0), gb=B.hi(gb), p0=dfl(B.lo(o["q_lo"])) - Fr(1, 2 ** BITS),
                r0=dfl(B.lo(o["c_lo"])) - Fr(1, 2 ** BITS), qG=B.hi(o["qG"]), A=B.hi(abar + N0 / NU3),
                ab=B.hi(abar), Z0=B.hi(Z0), dC=B.hi(dC))


def chord(a, b):
    k = (psi(b) - psi(a)) / (b - a)
    return k, psi(a) - k * a


def minorant(a, b, k, m):
    """(R2): -1 <= a < b <= 1, k > 0 and psi(x) >= k x + m on [a, b], decided exactly.  P = psi - k x - m is
    concave on [0, 1]; on [a, 0] it is convex with P' increasing, so P' (a) >= 0 makes it increasing there."""
    def P(x):
        return psi(x) - k * x - m
    assert -1 <= a < b <= 1 and k > 0
    if a >= 0:
        return P(a) >= 0 and P(b) >= 0
    return Fr(3, 2) * (1 - a * a) - k >= 0 and P(a) >= 0 and P(Fr(0)) >= 0 and P(b) >= 0


class Flow:
    """the comparison system p' = nu_3 (r - p) - N, r' = nu_3 (k p + m - r) - Pi of one phase (Pi = pi_3/nu_3)"""

    def __init__(self, N, Pi):
        self.N, self.Pi = N, Pi
        self.eq = Pi / NU3 + N / NU3                 # pi_3/nu_3^2 + N/nu_3
        self.e = CS.iexp(-(NU3 * DT))

    def pstar(self, k, m):
        assert k != 1
        return (self.eq - m) / (k - 1)

    def step(self, p, r, k, m):
        """(p, r) after time DT: z* + e^{nu_3 M DT}(z - z*), e^{nu_3 M t} = e^{-nu_3 t}[[ch, sh/sk], [sk sh, ch]]"""
        sk = CS.isq(k)
        ex = CS.iexp(NU3 * sk * DT)
        exi = 1 / ex
        ch, sh = (ex + exi) / 2, (ex - exi) / 2
        ps = self.pstar(k, m)
        rs = ps + self.N / NU3
        dp, dr = p - ps, r - rs
        return ps + self.e * (ch * dp + sh / sk * dr), rs + self.e * (sk * sh * dp + ch * dr)

    def w(self, p, r, k, m):
        return NU3 * (r - p) - self.N, NU3 * (k * p + m - r) - self.Pi


def catch(cd, tR):
    """construct the comparison solution of tq:lem:catch and assert (R0)-(R6); returns a summary"""
    N = cd["N0"]
    fl = Flow(N, (cd["gb"] + NU3 * N) / NU3)
    assert cd["dC"] <= cd["Z0"] and cd["A"] + cd["Z0"] < 2           # (R3): U nonincreasing; U(0) < 2
    p, r = cd["p0"], cd["r0"]                                       # (R0)
    t, ph, wmin = Fr(0), [], None
    while p < cd["qG"]:
        assert t + DT <= tR, "the comparison solution does not reach q_G in time"
        a = p
        b = max(a + Fr(1, 1000), -2 * a)
        for _ in range(30):
            k, m = chord(a, b)
            p1, r1 = fl.step(p, r, k, m)
            if B.hi(p1) <= b:
                break
            b = dce(B.hi(p1)) + Fr(1, 2 ** 40)
        else:
            raise AssertionError("no chord interval")
        assert minorant(a, b, k, m)                                  # (R2)
        wp, wr = fl.w(p, r, k, m)
        mono = wp + B.imin(wr, 0) / CS.isq(k)
        assert B.le(0, wp) and B.le(0, mono)                         # (R1)
        wmin = B.lo(mono) if wmin is None else min(wmin, B.lo(mono))
        ph.append(dict(t=t, a=a, b=b, k=k, m=m, p=p, r=r, e=B.hi(p1)))
        p, r = dfl(B.lo(p1)), dfl(B.lo(r1))                          # (R0): restart below the end point
        t += DT
    a, b = p, Fr(1)
    k, m = chord(a, b)
    assert minorant(a, b, k, m) and k < 1                            # (R2), last phase
    wp, wr = fl.w(p, r, k, m)
    assert B.le(0, wp) and B.le(0, wr)                               # (R1), last phase
    ps = fl.pstar(k, m)
    assert B.hi(ps) <= b
    ph.append(dict(t=t, a=a, b=b, k=k, m=m, p=p, r=r, e=B.hi(ps)))
    tG = t                                                           # (R4): p_J >= q_G, t_J <= tau_R
    assert p >= cd["qG"] and tG <= tR

    def Uhat(s):
        return cd["A"] + CS.iexp(-(NU3 * s)) * (cd["Z0"] + NU3 * cd["dC"] * s)
    cmin = None
    for P in ph:                                                     # (R3)
        u = max(B.hi(Uhat(P["t"])), Fr(1))
        d = psi(u) - (P["k"] * P["e"] + P["m"])
        assert d >= 0, ("compatibility", P["t"])
        cmin = d if cmin is None else min(cmin, d)
    for P in ph:                                                     # (R5): the first phase start that works
        s3 = P["t"]
        if B.le(CS.iexp(-(NU3 * s3)) * (cd["Z0"] + NU3 * cd["dC"] * s3), Fr(1, 200)):
            break
    else:
        raise AssertionError("(R5)")
    umax = NU3 * B.imax(cd["ab"] + CS.iexp(-(NU3 * s3)) * cd["dC"] - P["p"], Uhat(s3) - P["r"])
    r3 = Fr(0)
    while not B.le(CS.iexp(-(G3 * r3)) * umax, Fr(1, 200)):
        r3 += Fr(1, 16)
    assert s3 + r3 <= tR                                             # (R6)
    dig = hashlib.sha256(repr([(P["t"], P["a"], P["b"], P["p"], P["r"]) for P in ph]).encode()).hexdigest()
    return dict(n=len(ph), tG=tG, s3=s3, r3=r3, umax=umax, cmin=cmin, wmin=wmin, pstar=ps, p0=cd["p0"],
                r0=cd["r0"], digest=dig)


def report(res, indent="    "):
    print("%scomparison solution: start (%s, %s), %d phases of length %s; lower q >= q_G from t_J = %s; last phase"
          " lower q <= q* <= %s; s_3 = %s, u_max <= %s, r_3' = %s; smallest margins: (R1) %s, (R3) %s; phase data"
          " sha256 %s" % (indent, lo_s(res["p0"], 5), lo_s(res["r0"], 5), res["n"], DT, res["tG"], hi_s(res["pstar"], 5),
                          res["s3"], hi_s(res["umax"], 4), res["r3"], lo_s(res["wmin"], 6), lo_s(res["cmin"], 6),
                          res["digest"]))


SQ50 = [  # (hold lower end, tau_R) at kappa = 1/4, tau_M = 707/100
    (Fr(6085, 10000), Fr(707, 100)),
    (Fr(5968, 10000), Fr(10)),
]


def secA_B():
    print("A, B  kappa = 1/4, tau_M = 707/100 (<= sqrt 50 = 7.0710...): conditions (K)-(T6) of tq:sec:short with tau_R >= 7"
          " and Gamma0 = 227/100 (quartic), and the catch of tq:lem:catch")
    t0 = time.time()
    tM = Fr(707, 100)
    for qm, tR in SQ50:
        hold = (qm, Fr(131, 100))
        for pin in ("capped", "quartic"):
            o = chain(pin, Fr(1, 4), Iv(Fr(1, 2)), tM, Fr(7), hold)
        print("  hold lower end %s: T_min = M(-X, %s, %s) = %s, T_g > 0; (K)-(T6) verified for both pins; box"
              " q in [%s, %s], c in [%s, %s]" % (qm, qm, qm, lo_s(o["Tmin"], 6), lo_s(o["q_lo"], 5), hi_s(o["q_hi"], 4),
                                                lo_s(o["c_lo"], 5), hi_s(o["c_hi"], 4)))
        res = catch(catch_data(o, Fr(1, 4), Iv(Fr(1, 2))), tR)
        print("    tq:lem:catch with tau_R = %s: (R0)-(R6) verified" % tR)
        report(res)
    print("  sections A, B time %.1f s" % (time.time() - t0))


# ---------------------------------------------------------------- C: the hold interval [11/20, 131/100]
HOLD_D = (Fr(11, 20), Fr(131, 100))
PRESENT = [  # (tau_M, tau_R, split) at kappa = 1/4
    (Fr(43, 5), Fr(7), None),
    (Fr(37, 4), Fr(23, 4), SPLIT_SHORT),
    (Fr(10), Fr(57, 10), SPLIT_SHORT),
]


def secC():
    print("C  the hold interval [11/20, 131/100] of tq:lem:hold-short, T_min = 1009/6400")
    t0 = time.time()
    for tM, tR, split in PRESENT:
        for pin in ("capped", "quartic"):
            o = chain(pin, Fr(1, 4), Iv(Fr(1, 2)), tM, tR, HOLD_D, split)
        res = catch(catch_data(o, Fr(1, 4), Iv(Fr(1, 2))), tR)
        print("  kappa = 1/4, tau_M = %s, tau_R = %s, (t_1, s_2, r_3) = %s: (K)-(T6) for both pins, (R0)-(R6) of"
              " tq:lem:catch" % (tM, tR, "(%s)" % ", ".join(str(x) for x in (split or DC.COMMON["split"]))))
        report(res)
    tM, tR = Fr(11), Fr(7)
    worst = dict(tG=Fr(0), s3r3=Fr(0), cmin=None, wmin=None, q_lo=Fr(9), c_lo=Fr(9))
    ncell = 0
    for kap, lam in DC.cells():
        for pin in ("capped", "quartic"):
            o = chain(pin, kap, lam, tM, tR, HOLD_D)
        res = catch(catch_data(o, kap, lam), tR)
        ncell += 1
        worst["tG"] = max(worst["tG"], res["tG"])
        worst["s3r3"] = max(worst["s3r3"], res["s3"] + res["r3"])
        for k in ("cmin", "wmin"):
            worst[k] = res[k] if worst[k] is None else min(worst[k], res[k])
        worst["q_lo"] = min(worst["q_lo"], B.lo(o["q_lo"]))
        worst["c_lo"] = min(worst["c_lo"], B.lo(o["c_lo"]))
    assert ncell == DC.KCELLS
    print("  %d kappa-cells covering [4/25, 1/4], tau_M = %s, tau_R = %s: (K)-(T6) for both pins and (R0)-(R6) on"
          " every cell; q_lo >= %s, c_lo >= %s; t_J <= %s, s_3 + r_3' <= %s; smallest margins (R1) %s, (R3) %s"
          % (ncell, tM, tR, lo_s(worst["q_lo"], 4), lo_s(worst["c_lo"], 4), worst["tG"], worst["s3r3"],
             lo_s(worst["wmin"], 6), lo_s(worst["cmin"], 6)))
    print("  section C time %.1f s" % (time.time() - t0))


# ---------------------------------------------------------------- E: the hold of tq:prop:hold-raised, for tq:thm:fs-seven
HR_CERT = "hr_cert_raised.json"
HR_SHA = "0d948b94c9d00b212d2755fe9d6a160a6eb8c88122108ca9f9b5c7cdb17e9636"   # as stated in the manuscript's appendix app:checks
HOLD_HR = (Fr(123, 200), Fr(131, 100))


def secE():
    print("E  the hold interval [123/200, 131/100] of tq:prop:hold-raised from hr_cert_raised.json (exact"
          " fractions), and the conditions for tq:thm:fs-seven")
    t0 = time.time()
    with open(os.path.join(here, HR_CERT), "rb") as fh:
        raw = fh.read()
    sha = hashlib.sha256(raw).hexdigest()
    assert sha == HR_SHA, HR_CERT
    d = json.loads(raw)
    assert type(d["lam"]) is str and type(d["Q"]) is str and type(d["q1"]) is str
    assert Fr(d["lam"]) == Fr(1, 2) and Fr(d["Q"]) == Fr(1363, 1024)           # lambda = sqrt(1/4), the control bound Q
    assert Fr(d["q1"]) == HOLD_HR[0]                                          # the recorded lower end
    K, nden, hden, g, h = d["K"], d["nden"], d["hden"], d["grid"], d["h"]
    assert type(K) is int and type(nden) is int and K == 256 and nden > 0 and hden == 2 ** 24
    assert d["n"][0] == [nden, 0] and d["n"][K // 2] == [-nden, 0]           # n_0 = (1, 0), n_128 = (-1, 0)
    assert all(type(g[k]) is int for k in ("den", "r0", "w0", "dr", "dw", "nr", "nw")) and g["den"] > 0
    assert Fr(g["r0"], g["den"]) == Fr(-707, 512) and Fr(g["w0"], g["den"]) == -1      # grid origin
    assert Fr(g["dr"], g["den"]) == Fr(g["dw"], g["den"]) == Fr(1, 16) and (g["nr"], g["nw"]) == (45, 33)
    assert len(h) == g["nr"] * g["nw"] == 1485 and all(len(r) == K for r in h)
    assert all(type(r[0]) is int and type(r[K // 2]) is int for r in h)
    lo = min(Fr(-r[K // 2], hden) for r in h)
    hi = max(Fr(r[0], hden) for r in h)
    assert lo >= HOLD_HR[0] and hi <= HOLD_HR[1]
    print("  %s sha256 %s (as in the manuscript's appendix app:checks); lambda = 1/2, Q = 1363/1024, q_1 = 123/200; grid rho ="
          " -707/512 + i/16, delta = -1 + j/16; at all %d grid vertices: -h_128 >= %s >= 123/200, h_0 <= %s <= 131/100"
          % (HR_CERT, sha, len(h), lo_s(lo, 10), hi_s(hi, 10)))
    tM, tR = Fr(7), Fr(7)
    for pin in ("capped", "quartic"):
        o = chain(pin, Fr(1, 4), Iv(Fr(1, 2)), tM, tR, HOLD_HR)
    assert o["Tmin"] == Fr(169761, 640000)                                    # M(-X, 123/200, 123/200)
    print("  kappa = 1/4, tau_M = %s, tau_R = %s, hold interval [123/200, 131/100]: T_min = M(-X, 123/200, 123/200) ="
          " 169761/640000 = %s, T_g > 0; (K)-(T6) verified for both pins; box q in [%s, %s], c in [%s, %s]"
          % (tM, tR, lo_s(o["Tmin"], 6), lo_s(o["q_lo"], 5), hi_s(o["q_hi"], 4), lo_s(o["c_lo"], 5),
             hi_s(o["c_hi"], 4)))
    res = catch(catch_data(o, Fr(1, 4), Iv(Fr(1, 2))), tR)
    print("    tq:lem:catch with tau_R = %s: (R0)-(R6) verified" % tR)
    report(res)
    print("  section E time %.1f s" % (time.time() - t0))

def main():
    if not __debug__:
        sys.exit("run without -O")
    t0 = time.time()
    if len(sys.argv) > 1:
        raise SystemExit("no arguments")
    print("durations_sqrt50_check.py, Python %s" % sys.version.split()[0])
    print("  sha256 %s  %s" % (sha256(os.path.abspath(__file__)), os.path.basename(__file__)))
    for mod in (DC, CS):
        name, sha = os.path.basename(mod.__file__), sha256(os.path.abspath(mod.__file__))
        assert sha == IMPORTED[name], name
        print("  sha256 %s  %s (imported; as recorded)" % (sha, name))
    secA_B()
    secC()
    DC.secD()
    secE()
    print("ALL CHECKS PASSED (%.0f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
