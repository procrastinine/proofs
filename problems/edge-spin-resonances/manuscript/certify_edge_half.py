"""Certificate for the absorption profile at x0 = +-1/2.

Proves, in ball arithmetic (Arb via python-flint), with every error term bounded inside the script:

  (A) an enclosure  pi f_0(0) in [lo, hi]  and  int_0^inf tau_inf in [Flo, Fhi];
  (B) pi f_lambda(0) > 0 for every |lambda| <= LAMBDA_1, by an adaptive cover of [0, LAMBDA_1]
      (f_lambda(0) is even in lambda, manuscript lem:even), and explicit lower bounds on [0, b] for
      the checkpoints b <= LAMBDA_1.
Every printed bound is an exact rational rounded OUTWARD from the exact Arb endpoint (lower bounds rounded
down, upper bounds rounded up, at the digits printed; each rounding is checked by an Arb comparison).
The claimed numbers (CLAIMS below: a finer set, and the rounded set stated in the manuscript's proposition) are asserted.

Ingredients (manuscript labels; the manuscript proves each bound):
  pi f_lambda(0) = (64/9) F(lambda),  F(lambda) = int_0^inf cos(4 lambda u) tau_inf(u) du   (prop:halfbound(a))
  tau_k(u) = (1/4) det[(1/4) e^{uA} + (3/4) e^{uA_c}]_{S^c,S^c}                          (lem:taueven(a))
  tau_k(u) = int cos(u w) d mu_k(w), mu_k >= 0, mass 1/4                                  (lem:taueven(b))
  |tau_inf(u) - tau_k(u)| <= eta_{k,kappa}(u)  for every kappa > 0   (lem:local, lem:tauinf)
        eta_{k,kappa}(u) = e^{-kappa(k-1) + 2u sinh kappa} [(1+e^{-kappa})/(2 sinh kappa) + 3 pi/(8 sinh^2 kappa)]
  |tau_inf(u)| <= exp(-(3/16) int_0^u (u-r) a11(r)^2 dr),  a11(r) = J_1(2r)/r   (proof of lem:tautail)
  even moments m_{2R} of mu_k: exact rationals from moments_exact.py
        (m0 = m2 = 1/4, m4 = 9/16, m6 = 29/16, m8 = 63/8, m10 = 1503/32).

Quadrature: Euler-Maclaurin for the trapezoid rule T_h with step h on [0,T], T = J h,
g(u) = cos(w u) tau_k(u) (even, so odd derivatives vanish at 0), with R_EM - 1 correction terms:
  |T_h(g) - int_0^T g| <= sum_{r<R_EM} |B_2r|/(2r)! h^2r |g^(2r-1)(T)| + 2|B_2R|/(2R)! h^2R T sup|g^(2R)|,
  sup|g^(n)| <= sum_j C(n,j) w^j M_{n-j},  M_j = int |w|^j d mu_k (odd j: Cauchy-Schwarz);
  |tau_k^(l)(T)| (l <= 3) bounded by central differences from |tau_k| <= epsT near T.

Usage:  PROFILE=B python certify_edge_half.py   (k=270, T=100, prec 384: about 24 minutes, one core; definitive)
        PROFILE=A python certify_edge_half.py   (k=220, T=80,  prec 256: about 8 minutes; consistency run)
By default the tau_k grid is computed from scratch.  The run also writes it to tau_grid_k*_h8_J*.txt (exact
decimal enclosures of the Arb balls) and prints the file's SHA-256.  Opt-in re-analysis from that file:
USE_CACHE=1 CACHE_SHA256=<hash printed by the generating run>; the file is refused unless its SHA-256
matches.  Requires python-flint (tested with 0.9.0).
"""
import hashlib
import os
import sys
import time
from decimal import Decimal
from fractions import Fraction as Fr

from flint import arb, acb, arb_mat, ctx, fmpq

PROFILE = os.environ.get("PROFILE", "A")
R_EM = 5                 # Euler-Maclaurin order (4 correction terms; needs m_10)
if PROFILE == "A":       # T = 80
    ctx.prec = 256
    K, J, KAPPA_Q = 220, 640, Fr(21, 25)
elif PROFILE == "B":     # T = 100
    ctx.prec = 384
    K, J, KAPPA_Q = 270, 800, Fr(4, 5)
else:
    raise SystemExit("PROFILE must be A or B")
assert R_EM == 5
os.environ["MOMENT_DEG"] = str(max(8, 2 * R_EM))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from moments_exact import moments  # noqa: E402
NS = K + 1               # matrix size; old path has K sites, new path K+1 sites
H_Q = Fr(1, 8)           # time step
T_Q = H_Q * J            # = 80 (A) or 100 (B)
T1_Q = Fr(10)            # range for the a11^2 integrals in the tail bound
EPS_Q = Fr(1, 100)       # lower cut-off for those integrals
LAMBDA_TARGET = Fr(3, 2)  # try to cover [0, LAMBDA_TARGET]
SMOKE = os.environ.get("SMOKE") == "1"   # quick code test only (assertions on conclusions skipped)
if SMOKE:
    K, NS, J, T_Q, T1_Q = 40, 41, 120, Fr(15), Fr(5)
print("profile %s: k=%d, h=%s, T=%s, Euler-Maclaurin order %d, prec %d" % (PROFILE, K, H_Q, T_Q, R_EM, ctx.prec))


def A(q):
    return arb(q.numerator) / q.denominator


h, T, kappa, T1, eps = map(A, (H_Q, T_Q, KAPPA_Q, T1_Q, EPS_Q))


def up(x):
    """Upper endpoint of a ball, as an exact ball."""
    return x.upper()


def lo(x):
    return x.lower()


def down(x, d):
    """A multiple of 10^-d below every point of the ball x (outward rounding), as a Fraction."""
    n = (x * 10 ** d).lower().floor().unique_fmpz()
    assert n is not None
    q = Fr(int(n), 10 ** d)
    assert A(q) <= x
    return q


def upr(x, d):
    """A multiple of 10^-d above every point of the ball x (outward rounding), as a Fraction."""
    n = (x * 10 ** d).upper().ceil().unique_fmpz()
    assert n is not None
    q = Fr(int(n), 10 ** d)
    assert A(q) >= x
    return q


def sig_d(x, s):
    """Number of decimals giving s significant digits for the (positive) ball x; only selects digits."""
    from math import floor, log10
    return s - 1 - floor(log10(float(x.mid())))


def fmt(q, d):
    """Exact decimal string of q = n / 10^d."""
    assert (q * 10 ** d).denominator == 1
    return format(Decimal(int(q * 10 ** d)).scaleb(-d), "f")


def _show(q, d):
    n = int(q * 10 ** d)
    if abs(q) >= Fr(1, 1000) or n == 0:
        return fmt(q, d)
    return format(Decimal(n).scaleb(-d), ".%dE" % (len(str(abs(n))) - 1))   # exact: no digit is dropped


def pd(x, s=5):
    """x rounded DOWN to s significant digits, as an exact decimal string."""
    d = sig_d(x, s)
    return _show(down(x, d), d)


def pu(x, s=5):
    """x rounded UP to s significant digits, as an exact decimal string."""
    d = sig_d(x, s)
    return _show(upr(x, d), d)


def dec(q):
    """Exact decimal string of a terminating rational q (the claimed constants)."""
    d = next(d for d in range(40) if (q * 10 ** d).denominator == 1)
    return fmt(q, d)


# Claimed numbers (a finer set, and the rounded set of the manuscript's proposition), asserted below.
CLAIMS = {
    "B": {
        "pf": [(Fr(18716682, 10 ** 7), Fr(18716885, 10 ** 7)),     # finer set
               (Fr(1871668, 10 ** 6), Fr(1871689, 10 ** 6)),       # manuscript's proposition
               (Fr(187166, 10 ** 5), Fr(187169, 10 ** 5))],        # Theorem I(c) proposal
        "F": [(Fr(26320334, 10 ** 8), Fr(26320620, 10 ** 8))],
        "lambda1": [Fr(1177417, 1048576), Fr(112, 100)],
        "table": {Fr(1, 300): [Fr(18716, 10 ** 4)],
                  Fr(1, 10): [Fr(18187, 10 ** 4), Fr(1818, 10 ** 3)],
                  Fr(1, 4): [Fr(15252, 10 ** 4), Fr(1525, 10 ** 3)],
                  Fr(3, 8): [Fr(10279, 10 ** 4)],
                  Fr(1, 2): [Fr(27086, 10 ** 5), Fr(2708, 10 ** 4)],
                  Fr(5, 8): [Fr(24265, 10 ** 6)],
                  Fr(3, 4): [Fr(34267, 10 ** 7), Fr(342, 10 ** 5)],
                  Fr(7, 8): [Fr(54152, 10 ** 8)],
                  Fr(1): [Fr(70168, 10 ** 9), Fr(70, 10 ** 6)]},
    },
    "A": {
        "pf": [(Fr(1871493, 10 ** 6), Fr(1871864, 10 ** 6))],
        "F": [(Fr(26317871, 10 ** 8), Fr(26323083, 10 ** 8))],
        "lambda1": [Fr(1988961, 2097152)],
        "table": {Fr(1, 300): [Fr(18714, 10 ** 4)], Fr(1, 10): [Fr(18185, 10 ** 4)],
                  Fr(1, 4): [Fr(15250, 10 ** 4)], Fr(3, 8): [Fr(10278, 10 ** 4)],
                  Fr(1, 2): [Fr(27069, 10 ** 5)], Fr(5, 8): [Fr(24090, 10 ** 6)],
                  Fr(3, 4): [Fr(32512, 10 ** 7)], Fr(7, 8): [Fr(36600, 10 ** 8)]},
    },
}[PROFILE]


# ---------------------------------------------------------------- 1. moments (exact)
t0 = time.time()
mom = moments(K)
assert mom[0] == Fr(1, 4) and mom[2] == Fr(1, 4) and mom[4] == Fr(9, 16) and mom[6] == Fr(29, 16)
assert mom[8] == Fr(63, 8)
if 10 in mom:
    assert mom[10] == Fr(1503, 32)
DEGM = max(mom)
mA = [A(mom[r]) for r in range(0, DEGM + 1, 2)]
# sup_u |tau_k^{(j)}(u)| <= int |w|^j d mu_k =: Mb[j]  (odd j by Cauchy-Schwarz)
Mb = []
for j in range(DEGM + 1):
    Mb.append(mA[j // 2] if j % 2 == 0 else (mA[j // 2] * mA[j // 2 + 1]).sqrt())
Mb = [up(x) for x in Mb]
print("moments of mu_k (k=%d): " % K + ", ".join("m%d=%s" % (r, mom[r]) for r in sorted(mom)))

# ---------------------------------------------------------------- 2. spatial truncation
sk = kappa.sinh()
eta_pref = (1 + (-kappa).exp()) / (2 * sk) + 3 * arb.pi() / (8 * sk * sk)


def eta(u):
    return up((-kappa * (K - 1) + 2 * u * sk).exp() * eta_pref)


E_space = up(T * eta(T))           # >= int_0^T eta_{k,kappa}(u) du (eta increasing in u)
print("spatial truncation: int_0^T eta <= %s" % pu(E_space))

# ---------------------------------------------------------------- 3. time tail
f0 = lambda z, an: ((2 * z).bessel_j(1) / z) ** 2          # a11(r)^2
f1 = lambda z, an: (2 * z).bessel_j(1) ** 2 / z            # r a11(r)^2
I0 = lo(acb.integral(f0, eps, T1).real)                     # <= int_0^{T1} a11^2
I1 = up(acb.integral(f1, eps, T1).real + eps * eps / 2)     # >= int_0^{T1} r a11^2 (a11^2 <= 1)
c = arb(3) / 16
print("tail integrals: int_eps^T1 a11^2 >= %s, eps^2/2 + int_eps^T1 r a11^2 <= %s (eps = %s, T1 = %s)"
      % (pd(I0, 10), pu(I1, 10), EPS_Q, T1_Q))


def env(u):
    """|tau_inf(u)| <= env(u) for u >= T1."""
    assert u >= T1
    return up((c * (I1 - I0 * u)).exp())


E_tail = up((c * I1).exp() * (-c * I0 * T).exp() / (c * I0))   # >= int_T^inf |tau_inf|
print("time tail: int_T^inf |tau_inf| <= %s  (T = %s)" % (pu(E_tail), T_Q))

# Boundary derivatives at T.  epsT >= sup |tau_k| on [T - 1/10, T + 1/10] (Lemmas T and L).
# Taylor / central differences with steps d1, d2, d3 <= 1/20:
#   |tau_k^(1)(T)| <= epsT/d1 + d1 M2/2
#   |tau_k^(2)(T)| <= 4 epsT/d2^2 + d2^2 M4/12
#   |tau_k^(3)(T)| <= 3 epsT/d3^3 + (17/60) d3^2 M5
W_Q = Fr(1, 10)
epsT = up(env(T - A(W_Q)) + eta(T + A(W_Q)))


def rat_upto(x, cap):
    """A positive rational close to the (ball) x, at most cap."""
    q = Fr(float(x.mid())).limit_denominator(10 ** 6)
    return min(max(q, Fr(1, 10 ** 6)), cap)


d1 = rat_upto((2 * epsT / Mb[2]).sqrt(), Fr(1, 20))
d2 = rat_upto((48 * epsT / Mb[4]).root(4), Fr(1, 20))
d3 = rat_upto((epsT / Mb[5]).root(5) * 2, Fr(1, 20))
d1T = up(epsT / A(d1) + A(d1) * Mb[2] / 2)
d2T = up(4 * epsT / A(d2) ** 2 + A(d2) ** 2 * Mb[4] / 12).min(Mb[2])
d3T = up(3 * epsT / A(d3) ** 3 + A(17) / 60 * A(d3) ** 2 * Mb[5]).min(Mb[3])
print("boundary: |tau_k| <= %s on [T-1/10, T+1/10]; |tau_k^(1,2,3)(T)| <= %s, %s, %s"
      % (pu(epsT), pu(d1T), pu(d2T), pu(d3T)))


def binom(n, r):
    from math import comb
    return comb(n, r)


from math import factorial  # noqa: E402


BERN = {2: Fr(1, 6), 4: Fr(-1, 30), 6: Fr(1, 42), 8: Fr(-1, 30), 10: Fr(5, 66)}


def E_total(w):
    """Upper bound for |F(lambda) - S(lambda)| at frequency w = 4|lambda| (monotone in w >= 0).

    Euler-Maclaurin with R_EM - 1 correction terms: sum_r |B_2r|/(2r)! h^2r |g^(2r-1)(T)| plus the
    remainder 2|B_2R|/(2R)! h^2R T sup|g^(2R)|;  |g^(n)(T)| <= sum_l C(n,l) w^(n-l) D_l with D_0 = epsT,
    D_1, D_2, D_3 = d1T, d2T, d3T, D_l = Mb[l] (l >= 4);  sup|g^(2R)| <= sum_j C(2R,j) w^j Mb[2R-j].
    """
    w = up(abs(w))
    D = [epsT, d1T, d2T, d3T] + Mb[4:]
    Eq = arb(0)
    for r in range(1, R_EM):
        n = 2 * r - 1
        gn = sum(binom(n, l) * w ** (n - l) * D[l] for l in range(n + 1))
        Eq += A(abs(BERN[2 * r]) / factorial(2 * r)) * h ** (2 * r) * gn
    R2 = 2 * R_EM
    Ssup = sum(binom(R2, j) * w ** j * Mb[R2 - j] for j in range(R2 + 1))
    Eq += 2 * A(abs(BERN[R2]) / factorial(R2)) * h ** R2 * T * Ssup
    return up(Eq + E_space + E_tail), up(Eq)


# ---------------------------------------------------------------- 4. tau_k on the grid
def gen(cut):
    a = arb_mat(NS, NS)
    for i in range(NS - 1):
        if cut and i == 0:
            continue
        a[i + 1, i] = 1
        a[i, i + 1] = -1
    return a


CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                     "tau_grid_k%d_h%d_J%d.txt" % (K, H_Q.denominator, J))
HEADER = "# tau_k(j h) balls as (j, m, r, e): tau in [m - r, m + r] * 10^e; K=%d h=%s J=%d prec=%d" % (
    K, H_Q, J, ctx.prec)


def ball(mm, rr, ee):
    sc = fmpq(10) ** ee if ee >= 0 else fmpq(1, 10 ** (-ee))
    return arb(fmpq(mm) * sc, fmpq(rr) * sc)


tau = None
if os.environ.get("USE_CACHE") == "1" and not SMOKE:     # opt-in only; default is from scratch
    with open(CACHE, "rb") as fh:
        raw = fh.read()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != os.environ.get("CACHE_SHA256", ""):
        raise SystemExit("cache %s has SHA-256 %s, not the CACHE_SHA256 printed by a generating run; refused"
                         % (os.path.basename(CACHE), digest))
    lines = raw.decode().split("\n")
    assert lines[0] == HEADER
    tau = []
    for ln in lines[1:]:
        if ln.strip():
            jj, mm, rr, ee = (int(x) for x in ln.split())
            assert jj == len(tau)
            tau.append(ball(mm, rr, ee))
    assert len(tau) == J + 1
    print("OPT-IN: loaded tau_k grid from %s, SHA-256 %s (matches CACHE_SHA256)" % (os.path.basename(CACHE), digest))
if tau is None:
    print("computing the tau_k grid from scratch (no cache used)")
    Eh = (gen(False) * h).exp()
    Ech = (gen(True) * h).exp()
    W = arb_mat(NS, NS)
    C = arb_mat(NS, NS)
    for i in range(NS):
        W[i, i] = 1
        C[i, i] = 1
    tau = []
    m = NS - 2
    for j in range(J + 1):
        Mm = arb_mat(m, m)
        for a_ in range(m):
            for b_ in range(m):
                Mm[a_, b_] = (W[a_ + 2, b_ + 2] + 3 * C[a_ + 2, b_ + 2]) / 4
        tau.append(Mm.det() / 4)
        if j < J:
            W = Eh * W
            C = Ech * C
        if j % 80 == 0:
            print("  tau_k(%s) in %s   [%.0fs]" % (H_Q * j, tau[-1].str(8, radius=True), time.time() - t0))
            sys.stdout.flush()
    if not SMOKE:
        out = HEADER + "\n" + "".join("%d %d %d %d\n" % ((jj,) + tuple(t.mid_rad_10exp())) for jj, t in enumerate(tau))
        with open(CACHE, "w") as fh:
            fh.write(out)
        print("grid written to %s (not used by this run), SHA-256 %s"
              % (os.path.basename(CACHE), hashlib.sha256(out.encode()).hexdigest()))
assert tau[0].contains(arb(1) / 4)
maxrad = max(x.rad() for x in tau)
print("max radius of the tau_k balls: %s" % pu(arb(maxrad), 3))
assert maxrad < arb("1e-15")

us = [h * j for j in range(J + 1)]
wts = [h / 2 if j in (0, J) else h for j in range(J + 1)]


def S(lam):
    w = 4 * lam
    return sum(wt * (w * u).cos() * t for wt, u, t in zip(wts, us, tau))


def Sp(lam):
    w = 4 * lam
    return -4 * sum(wt * u * (w * u).sin() * t for wt, u, t in zip(wts, us, tau))


S2sup = up(16 * sum(wt * u * u * abs(t) for wt, u, t in zip(wts, us, tau)))   # >= sup |S''|
print("sup |S''| <= %s" % pu(S2sup))

# ---------------------------------------------------------------- 5. (A) enclosure of pi f_0(0)
Etot0, Eq0 = E_total(arb(0))
S0 = S(arb(0))
F_lo, F_hi = lo(S0 - Etot0), up(S0 + Etot0)
pf_lo, pf_hi = lo(arb(64) / 9 * F_lo), up(arb(64) / 9 * F_hi)
print("(A) trapezoid S(0) in %s; quadrature error <= %s; total error <= %s"
      % (S0.str(12), pu(Eq0), pu(Etot0)))
FD = 10            # decimals printed for the enclosures (outward rounded)
print("(A) int_0^inf tau_inf in [%s, %s]   (outward rounded)" % (fmt(down(F_lo, FD), FD), fmt(upr(F_hi, FD), FD)))
print("(A) pi f_0(0)        in [%s, %s]   (outward rounded), width <= %s"
      % (fmt(down(pf_lo, FD), FD), fmt(upr(pf_hi, FD), FD), fmt(upr(pf_hi - pf_lo, FD), FD)))
if not SMOKE:
    assert pf_hi - pf_lo <= arb(5) / 100
    assert pf_lo > arb(32) / 45
    for (a, b) in CLAIMS["pf"]:
        assert A(a) < pf_lo and pf_hi < A(b)
        print("    asserted: %s < pi f_0(0) < %s" % (dec(a), dec(b)))
    for (a, b) in CLAIMS["F"]:
        assert A(a) < F_lo and F_hi < A(b)
        print("    asserted: %s < int_0^inf tau_inf < %s" % (dec(a), dec(b)))

# ---------------------------------------------------------------- 6. (B) positivity cover
# On [a, a+2r] with centre cc:  S(l) >= S(cc) - r|S'(cc)| - r^2/2 sup|S''|,  F(l) >= S(l) - E_total(4(a+2r)).
a_q = Fr(0)
r_q = Fr(1, 64)
n_int = 0
min_margin_report = []
checkpoints = [Fr(1, 300), Fr(1, 10), Fr(1, 4), Fr(3, 8), Fr(1, 2), Fr(5, 8), Fr(3, 4), Fr(7, 8), Fr(1), Fr(9, 8)]
while a_q < LAMBDA_TARGET and r_q >= Fr(1, 2 ** 22):
    nxt = [b for b in checkpoints if b > a_q]
    if nxt and 2 * r_q > nxt[0] - a_q:      # intervals never straddle a checkpoint
        r_q = (nxt[0] - a_q) / 2
    cc = A(a_q + r_q)
    r = A(r_q)
    Etot, _ = E_total(4 * A(a_q + 2 * r_q))
    LB = S(cc) - r * abs(Sp(cc)) - r * r / 2 * S2sup - Etot
    if LB > 0:
        n_int += 1
        if n_int % 25 == 0 or a_q + 2 * r_q >= LAMBDA_TARGET:
            min_margin_report.append((a_q, a_q + 2 * r_q, lo(LB)))
        a_q += 2 * r_q
        r_q = min(r_q * 2, Fr(1, 64))
    else:
        r_q /= 2
LAMBDA_1 = a_q
print("(B) intervals used: %d" % n_int)
for (aa, bb, lb) in min_margin_report[-8:]:
    print("    on [%s, %s]: F >= %s" % (aa, bb, pd(lb, 4)))
print("(B) F(lambda) > 0, hence pi f_lambda(0) > 0, for all |lambda| <= %s = %s..."
      % (LAMBDA_1, fmt(Fr(int(LAMBDA_1 * 10 ** 6), 10 ** 6), 6)))
if not SMOKE:
    assert LAMBDA_1 >= Fr(3, 4)
    for l1 in CLAIMS["lambda1"]:
        assert LAMBDA_1 >= l1
        print("    asserted: lambda_1 >= %s" % l1)

# ---------------------------------------------------------------- 7. explicit lower bounds on [0, b]
# Uniform cover of [0, b_max] (b_max the largest checkpoint <= LAMBDA_1) by intervals of half-width RU;
# the minimum of the interval lower bounds over [0, b] is a lower bound for F on [0, b].
RU = Fr(1, 4096)
cps = [b for b in checkpoints if b <= LAMBDA_1]
low = {}
a_q, cur = Fr(0), None
for b in cps:
    while a_q < b:
        rq = min(RU, (b - a_q) / 2)
        cc, r = A(a_q + rq), A(rq)
        Etot, _ = E_total(4 * A(a_q + 2 * rq))
        LB = lo(S(cc) - r * abs(Sp(cc)) - r * r / 2 * S2sup - Etot)
        assert LB > 0
        cur = LB if cur is None else LB.min(cur)
        a_q += 2 * rq
    low[b] = cur
for b in cps:
    pfb = lo(arb(64) / 9 * low[b])
    dF, dP = sig_d(low[b], 6), sig_d(pfb, 6)
    print("(B) for |lambda| <= %-6s  F(lambda) >= %s,  pi f_lambda(0) >= %s   (rounded down)"
          % (b, fmt(down(low[b], dF), dF), fmt(down(pfb, dP), dP)))
if not SMOKE:
    for b, vals in sorted(CLAIMS["table"].items()):
        assert b in low
        for v in vals:
            assert A(v) <= arb(64) / 9 * low[b]
        print("    asserted: pi f_lambda(0) >= %s for |lambda| <= %s" % (" and ".join(dec(v) for v in vals), b))
print("done in %.0fs" % (time.time() - t0))
