"""Exact constants for Sections 6, 7 and 12 of the manuscript
"Which couplings let the first Ising spin flip resonantly?"
(problems/edge-spin-resonances/manuscript).  This program accompanies the paper as an
ancillary file.

Run with Python 3.8 or later and its standard library only:
    python3 -I exact_constants.py
All arithmetic in the checks is on Python integers and fractions.Fraction, so
it is exact; floats appear only in print().  Runtime a few seconds.  It
must end with "all checks passed" and exit with status 0 (every assert passes).

NOTATION (Section 6 of the manuscript).  Sites 1..L are stored as bits
0..L-1 of an integer; bit i of a configuration s set means s_{i+1} = -1.  An
operator T is stored by its flip-mask entries T_A(s) = <s^A|T|s> in a dict
{(A, s): value}, A and s bit masks; this is the sparse matrix of T with row
s^A and column s.  Values are exact polynomials, stored as dicts
{exponent tuple: Fraction}: polynomials in (lambda,) for Lemma 6.6, and
trigonometric polynomials sum_{r,s} c_rs e^{i(ra+sb)}, keyed by (r, s), for
the Fourier sums of Section 7.  ||T||_2^2 = 2^{-L} sum_{A,s} |T_A(s)|^2 and
<T> = 2^{-L} sum_s T_empty(s) (eq. (hsmask)).  h_* = -sum Z_iZ_{i+1}
- sum Z_iZ_{i+2}, W = -sum Z_iZ_{i+2}, V = sum X_i, d_A(s) = E_*(s^A) - E_*(s);
P and I act entrywise: (P T)_A(s) = [d_A(s) = 0] T_A(s),
(I T)_A(s) = [d_A(s) != 0] T_A(s)/d_A(s).

Commutators are formed in two independent ways: by the rule (ops),
[X_j,T]_{A xor {j}}(s) = T_A(s) - T_A(s^j) and [D,T]_A(s) = (D(s^A)-D(s))T_A(s)
for diagonal D, and by sparse matrix multiplication, [S,T] = ST - TS.

CHECKS
 (1) Lemma 6.6: the polynomials delta^2/g^2, b, c (in g and lambda) of the
     dressed spin Q = Z + g Q_1 + g^2 Q_2 of Lemma 6.5, computed on the chains
     L = 5, 6, 7, 8 by the rule (ops), equal the polynomials printed in the
     lemma (with (u_L, v_L, w_L) for L = 5, 6 and L >= 7); on the same four
     chains the polynomials are recomputed with every commutator taken by
     matrix multiplication.  As a check of Lemma 6.5, at (g, lambda) =
     (1/7, 3/5) and L = 5, 6, 7, 8, ||Q - Z||_2^2, ||[h,Q]||_2^2 and ||[h,[h,Q]]||_2^2 are
     computed directly from h = h_* + g(V + lambda W) by matrix
     multiplication and compared with the polynomials.
 (2) Proof of Theorem D (Section 6.4): the bounds delta < 0.01774,
     1.99673 < b <= 2, c < 9.62334 (lambda = 0) and delta < 0.01796,
     b > 1.99662, c < 11.7466 (|lambda| <= 1/2), for 0 < g <= 1/20 and all
     L >= 5, and the four inequalities
       (D1) right side of Prop. 6.4(a) at u = 1.08, lambda = 0:   < 0.3656
       (D2) right side of Prop. 6.4(a) at u = pi/sqrt5, lambda = 0: < 0.2175
       (D3) 2*0.01774 + 2r sin(0.8 sqrt2/(2r)), r = (1+0.01774^2)^{1/2}:
            < 1.1075, and (1.1075)^2/2 < 0.6133 < 1 - 1/e
       (D4) right side of Prop. 6.4(a) at u = pi/sqrt6, |lambda| <= 1/2:
            < 0.3628.
     At u = pi/sqrt5 and pi/sqrt6, (u/pi)^2 = 1/5, 1/6 is rational and no
     enclosure of pi is needed.  At u = 1.08, pi is enclosed by Machin's
     formula with alternating-series bounds.  Square roots are enclosed by
     math.isqrt.  sin is bounded above by its Taylor polynomial of degree 9
     (Lemma 6.3(iii) integrated).
 (3) Remark after the proof of Theorem E(a): P_14(0.946528) > 1/e + 4e-7
     and P_12(0.946538) < 1/e - 8e-7, with the moments of Lemma 6.12 (computed by
     edge_moments.py).
 (4) Lemma 7.2: <X_1 T_0> = 3/8 and ||T_0||_2^2, ||T_1||_2^2 for L = 5, 6, 7,
     8, 9 (the values for L = 7, 8, 9 agree, as the lemma states for L >= 7).
 (5) Proof of Theorem F(a): the Fourier coefficients of <D(a,b) Z T_1> and
     ||[V, D(a,b)]||_2^2 for L = 5, ..., 9, giving c_00 = 292,
     sum k_rs c_rs = 26639/900 and sum l_rs d_rs = 79/288, 7/288, -97/2304
     (L = 5, 6, >= 7), with the tables l_rs, k_rs of the proof; and the final
     inequalities: the bound at u = 1/6 exceeds 0.0676 (indeed 0.06763), so
     1 - M >= 0.0676^2/8 > 1/1800; and the bound at v = 2 pi, divided by g,
     exceeds 2.25369 > 9/4.
 (6) Proposition 12.24 (two-dimensional bulk spin): for the zero-cost flips
     R of the square lattice (all weights 1 around the spin), mu_2 =
     ||[R,Z_0]||_2^2 = 3/2 and mu_4 = ||[R,[R,Z_0]]||_2^2 = 21/2, computed on
     the 13 sites within graph distance 2 of the spin; hence
     mu_2/mu_4 = 1/7 and 1 - 2 mu_2^2/mu_4 = 4/7.
"""
import sys
import time
from collections import defaultdict
from fractions import Fraction as F
from math import factorial, isqrt

T_START = time.time()

# ---------------------------------------------------------------- polynomials
def padd(a, b, sign=1):
    out = dict(a)
    for k, v in b.items():
        w = out.get(k, 0) + sign * v
        if w:
            out[k] = w
        else:
            out.pop(k, None)
    return out


def pmul(a, b):
    out = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            w = out.get(k, 0) + va * vb
            if w:
                out[k] = w
            else:
                out.pop(k, None)
    return out


def pscale(a, c):
    return {k: v * c for k, v in a.items()} if c else {}


def pshift(a, sh):
    return {tuple(x + y for x, y in zip(k, sh)): v for k, v in a.items()}


def pconj(a):
    """complex conjugate of a trigonometric polynomial with real coefficients"""
    return {tuple(-x for x in k): v for k, v in a.items()}


def const(c, nvar):
    return {(0,) * nvar: F(c)} if c else {}


# ---------------------------------------------------------------- operators
def oadd(S, T, sign=1):
    out = dict(S)
    for k, v in T.items():
        w = padd(out.get(k, {}), v, sign)
        if w:
            out[k] = w
        else:
            out.pop(k, None)
    return out


def oscale(T, c):
    return {k: pscale(v, c) for k, v in T.items()} if c else {}


def mul(S, T):
    """matrix product S T in flip-mask form"""
    by_col = defaultdict(list)
    for (B, s), v in S.items():
        by_col[s].append((B, v))
    acc = defaultdict(dict)
    for (A, s), tv in T.items():
        for B, sv in by_col.get(s ^ A, ()):
            key = (A ^ B, s)
            acc[key] = padd(acc[key], pmul(sv, tv))
    return {k: v for k, v in acc.items() if v}


def comm_mul(S, T):
    return oadd(mul(S, T), mul(T, S), -1)


def comm_X(j, T):
    """[X_j, T] by the rule (ops)"""
    bj = 1 << j
    acc = defaultdict(dict)
    for (A, s), v in T.items():
        acc[(A ^ bj, s)] = padd(acc[(A ^ bj, s)], v)
        acc[(A ^ bj, s ^ bj)] = padd(acc[(A ^ bj, s ^ bj)], v, -1)
    return {k: v for k, v in acc.items() if v}


def comm_diag(D, T, coef):
    """[coef*D, T] for a diagonal D with eigenvalues D[s], by the rule (ops)"""
    out = {}
    for (A, s), v in T.items():
        d = D[s ^ A] - D[s]
        if d:
            out[(A, s)] = pmul(coef, pscale(v, d))
    return out


def norm2(T, L):
    """||T||_2^2 for real-valued entries"""
    tot = {}
    for v in T.values():
        tot = padd(tot, pmul(v, v))
    return pscale(tot, F(1, 2 ** L))


def inner(S, T, L):
    """2^{-L} sum_{A,s} S_A(s) T_A(s) (real entries)"""
    tot = {}
    for k, v in S.items():
        if k in T:
            tot = padd(tot, pmul(v, T[k]))
    return pscale(tot, F(1, 2 ** L))


class Chain:
    def __init__(self, L, nvar):
        self.L, self.nvar = L, nvar
        n = 2 ** L
        sp = lambda s, i: 1 - 2 * ((s >> i) & 1)
        self.E = [-sum(sp(s, i) * sp(s, i + 1) for i in range(L - 1))
                  - sum(sp(s, i) * sp(s, i + 2) for i in range(L - 2)) for s in range(n)]
        self.W = [-sum(sp(s, i) * sp(s, i + 2) for i in range(L - 2)) for s in range(n)]
        self.Z = {(0, s): const(sp(s, 0), nvar) for s in range(n)}
        self.n = n

    def d(self, A, s):
        return self.E[s ^ A] - self.E[s]

    def P(self, T):
        return {k: v for k, v in T.items() if self.d(*k) == 0}

    def I(self, T):
        out = {}
        for (A, s), v in T.items():
            dd = self.d(A, s)
            if dd:
                out[(A, s)] = pscale(v, F(1, dd))
        return out

    def L0(self, T):
        return comm_diag(self.E, T, const(1, self.nvar))

    def X(self, j):
        return {(1 << j, s): const(1, self.nvar) for s in range(self.n)}

    def Vop(self, lam_poly):
        """V + lambda W as a flip-mask operator (lam_poly = the polynomial lambda)"""
        out = {}
        for j in range(self.L):
            out.update(self.X(j))
        for s in range(self.n):
            if self.W[s]:
                out[(0, s)] = pscale(lam_poly, self.W[s])
        return out


# ============================================================ (1) Lemma 6.6
LAM = {(1,): F(1)}             # the polynomial lambda


def lemma66_ops(ch, rule):
    """Q_1, Q_2, F_0..F_2, G_0..G_2 of Lemma 6.5 (polynomials in lambda)"""
    if rule:
        def calV(T):
            out = {}
            for j in range(ch.L):
                out = oadd(out, comm_X(j, T))
            return oadd(out, comm_diag(ch.W, T, LAM))
    else:
        Vl = ch.Vop(LAM)
        calV = lambda T: comm_mul(Vl, T)
    Z = ch.Z
    VZ = calV(Z)
    F0 = ch.P(VZ)
    Q1 = oscale(ch.I(VZ), -1)
    VF0 = calV(F0)
    Q2 = oadd(oscale(ch.I(calV(Q1)), -1), oscale(ch.I(ch.I(VF0)), -1))
    F1 = oadd(ch.P(calV(Q1)), oscale(ch.I(VF0), -1))
    F2 = calV(Q2)
    G0 = ch.P(VF0)
    G1 = oadd(calV(F1), ch.L0(F2))
    G2 = calV(F2)
    return Q1, Q2, (F0, F1, F2), (G0, G1, G2)


def gpoly(terms, L):
    """||T_0 + g T_1 + g^2 T_2 + ...||_2^2 as a polynomial in (lambda, g)"""
    out = {}
    for i, Ti in enumerate(terms):
        for j, Tj in enumerate(terms):
            for (k,), v in inner(Ti, Tj, L).items():
                out = padd(out, {(k, i + j): v})
    return out


def text_polys(L):
    uL, vL, wL = {5: (F(490285, 10368), F(7548617, 41472), F(1220437, 6912)),
                  6: (F(2025245, 41472), F(3832217, 20736), F(14761061, 82944))}.get(
        L, (F(4062883, 82944), F(7676827, 41472), F(7386727, 41472)))
    d2 = {(0, 0): F(1, 8), (1, 1): F(-1, 8), (0, 2): F(216473, 663552), (2, 2): F(1, 32)}
    b = {(0, 0): F(2), (0, 2): F(-1505, 1152), (1, 3): F(12565, 6912), (0, 4): F(1545437, 331776),
         (2, 4): F(599753, 165888), (4, 4): F(1, 8)}
    c = {(0, 0): F(19, 2), (2, 0): F(8), (1, 1): F(-41, 12), (0, 2): uL, (2, 2): F(1841, 48),
         (4, 2): F(2), (1, 3): vL, (3, 3): F(88753, 864), (5, 3): F(2), (0, 4): F(5785003, 41472),
         (2, 4): wL, (4, 4): F(2338937, 41472), (6, 4): F(1, 2)}
    return d2, b, c


def peval(p, lam, g):
    return sum(v * lam ** k[0] * g ** k[1] for k, v in p.items())


print("(1) Lemma 6.6")
for L in (5, 6, 7, 8):
    ch = Chain(L, 1)
    Q1, Q2, Fs, Gs = lemma66_ops(ch, rule=True)
    got = (gpoly([Q1, Q2], L), gpoly(list(Fs), L), gpoly(list(Gs), L))
    assert got == text_polys(L), ("Lemma 6.6 polynomials differ at L =", L)
    if L <= 8:
        Q1m, Q2m, Fm, Gm = lemma66_ops(ch, rule=False)
        gotm = (gpoly([Q1m, Q2m], L), gpoly(list(Fm), L), gpoly(list(Gm), L))
        assert gotm == got, ("rule and matrix products disagree at L =", L)
        # direct check of Lemma 6.5 at a rational sample point
        g, lam = F(1, 7), F(3, 5)
        num = lambda T: {k: {(0,): sum(c * lam ** e[0] for e, c in v.items())} for k, v in T.items()}
        Q = oadd(oadd(ch.Z, oscale(num(Q1m), g)), oscale(num(Q2m), g * g))
        h = {(0, s): {(0,): F(ch.E[s]) + g * lam * ch.W[s]} for s in range(ch.n)
             if F(ch.E[s]) + g * lam * ch.W[s]}
        for j in range(L):
            for s in range(ch.n):
                h[(1 << j, s)] = {(0,): g}
        hQ = comm_mul(h, Q)
        hhQ = comm_mul(h, hQ)
        QmZ = oadd(Q, ch.Z, -1)
        assert all(Q.get((A, s ^ A)) == v for (A, s), v in Q.items())      # Q Hermitian (real symmetric)
        assert inner(ch.Z, QmZ, L) == {}                                    # <Z(Q-Z)> = 0
        d2t, bt, ct = text_polys(L)
        nz = lambda p: p.get((0,), F(0))
        assert nz(norm2(QmZ, L)) == g * g * peval(d2t, lam, g)
        assert nz(norm2(hQ, L)) == g ** 2 * peval(bt, lam, g)
        assert nz(norm2(hhQ, L)) == g ** 4 * peval(ct, lam, g)
    print("   L = %d: delta^2/g^2, b, c equal the printed polynomials%s" %
          (L, "; matrix-product recomputation and direct check at (g,lambda)=(1/7,3/5) agree" if L <= 8 else ""))

# ---------------------------------------------------------------- enclosures
def sqrt_lo(x, digits=40):
    N = 10 ** digits
    x = F(x)
    return F(isqrt(x.numerator * N * N // x.denominator), N)


def sqrt_hi(x, digits=40):
    N = 10 ** digits
    x = F(x)
    return F(isqrt(-(-x.numerator * N * N // x.denominator)) + 1, N)


def atan_bounds(x, n=40):
    s, lo, hi = F(0), None, None
    for k in range(n + 1):
        s += F((-1) ** k) * x ** (2 * k + 1) / (2 * k + 1)
        if k % 2 == 0:
            hi = s
        else:
            lo = s
    return lo, hi           # alternating series with decreasing terms, n odd


a5, b5 = atan_bounds(F(1, 5), 41)
a239, b239 = atan_bounds(F(1, 239), 41)
PI_LO, PI_HI = 16 * a5 - 4 * b239, 16 * b5 - 4 * a239
assert F(314159265358979, 10 ** 14) < PI_LO < PI_HI < F(314159265358980, 10 ** 14)


def inv_e(N):
    return sum(F((-1) ** k, factorial(k)) for k in range(N + 1))


IE_LO, IE_HI = inv_e(31), inv_e(30)         # IE_LO < 1/e < IE_HI
assert IE_LO < IE_HI


def sin_hi(z):
    """upper bound for sin z, z >= 0: Taylor polynomial of degree 9 (Lemma 6.3(iii))"""
    return z - z ** 3 / 6 + z ** 5 / 120 - z ** 7 / 5040 + z ** 9 / 362880


def prop64a_upper(b_lo, c_hi, d_hi, s_lo, s_hi):
    """upper bound for 1 - 2(sqrt[2bs - cs^2]_+ - delta)_+^2 with s in [s_lo, s_hi]"""
    X = min(2 * b_lo * s - c_hi * s * s for s in (s_lo, s_hi))   # concave in s
    assert X > 0
    root = sqrt_lo(X) - d_hi
    assert root > 0
    return 1 - 2 * root * root


# ============================================================ (2) Theorem D
print("(2) Theorem D")
d2t, bt, _ = text_polys(7)
cpolys = [text_polys(L)[2] for L in (5, 6, 7)]
g0 = F(1, 20)
uL = [p[(0, 2)] for p in cpolys]
assert uL[0] < uL[1] < uL[2]                                   # u_5 < u_6 < u_L (L >= 7)
assert bt[(0, 4)] > 0 and bt[(0, 4)] * g0 ** 2 < -bt[(0, 2)]    # b <= 2 at lambda = 0
# (a) lambda = 0: each polynomial is monotone in g on (0, 1/20]
d2a = g0 ** 2 * (d2t[(0, 0)] + d2t[(0, 2)] * g0 ** 2)
b_a = 2 + bt[(0, 2)] * g0 ** 2
c_a = max(p[(0, 0)] + p[(0, 2)] * g0 ** 2 + p[(0, 4)] * g0 ** 4 for p in cpolys)
assert d2a < F(1774, 10 ** 5) ** 2 and b_a > F(199673, 10 ** 5) and c_a < F(962334, 10 ** 5)
DA, BA, CA = F(1774, 10 ** 5), F(199673, 10 ** 5), F(962334, 10 ** 5)
u = F(108, 100)
D1 = prop64a_upper(BA, CA, DA, u * u / PI_HI ** 2, u * u / PI_LO ** 2)
D2 = prop64a_upper(BA, CA, DA, F(1, 5), F(1, 5))
assert D1 < F(3656, 10 ** 4) < IE_LO
assert D2 < F(2175, 10 ** 4)
# (D3): sup over 0 <= u <= 0.8 via Prop. 6.4(b); 2r sin(y/2r) increases in y and r
y_hi = F(8, 10) * sqrt_hi(2)
r_hi = sqrt_hi(1 + DA ** 2)
D3 = 2 * DA + 2 * r_hi * sin_hi(y_hi / (2 * r_hi))
assert y_hi < PI_LO                                            # u sqrt(b) <= 0.8 sqrt2 < pi <= pi r
assert D3 < F(11075, 10 ** 4)
assert F(11075, 10 ** 4) ** 2 / 2 < F(6133, 10 ** 4) < 1 - IE_HI
# (b) |lambda| <= 1/2: every term bounded by its modulus at |lambda| = 1/2, g = 1/20
lam0 = F(1, 2)
absval = lambda p: sum(abs(v) * lam0 ** k[0] * g0 ** k[1] for k, v in p.items())
d2b = g0 ** 2 * absval(d2t)
b_b = 2 + bt[(0, 2)] * g0 ** 2 - abs(bt[(1, 3)]) * lam0 * g0 ** 3   # drop the positive g^4 terms
c_b = max(absval(p) for p in cpolys)
assert d2b < F(1796, 10 ** 5) ** 2 and b_b > F(199662, 10 ** 5) and c_b < F(117466, 10 ** 4)
D4 = prop64a_upper(F(199662, 10 ** 5), F(117466, 10 ** 4), F(1796, 10 ** 5), F(1, 6), F(1, 6))
assert D4 < F(3628, 10 ** 4) < F(365, 1000) < IE_LO
for name, val, bound in (("D1 C(1.08)", D1, "0.3656"), ("D2 C(pi/sqrt5)", D2, "0.2175"),
                         ("D3 sup ||Z(v)-Z||_2 on [0,0.8]", D3, "1.1075"), ("D4 C(pi/sqrt6)", D4, "0.3628")):
    print("   %-32s <= %.9f < %s   (margin %.2e)" % (name, float(val), bound, float(F(bound) - val)))
print("   lambda=0: delta < 0.01774, b > 1.99673, c < 9.62334;  |lambda|<=1/2: delta < 0.01796, b > 1.99662, c < 11.7466")

# ============================================================ (3) remark after Theorem E(a)
print("(3) Remark after Theorem E(a)")
MU = [F(1), F(2), F(19, 2), F(491, 8), F(16363, 32), F(701775, 128), F(39186671, 512),
      F(2855415547, 2048), F(267787956563, 8192)]        # mu_0..mu_16, Lemma 6.12


def Pm(m, x):
    return sum((-1) ** k * MU[k] * x ** (2 * k) / factorial(2 * k) for k in range(m + 1))


ul, uh = F(946528, 10 ** 6), F(946538, 10 ** 6)
assert Pm(7, ul) > IE_HI + F(4, 10 ** 7) and Pm(6, uh) < IE_LO - F(8, 10 ** 7)
assert uh ** 2 < F(24, 19)              # C^R decreasing on [0, u_+] (proof of Theorem E(a))
print("   P_14(0.946528) - 1/e > %.2e,  1/e - P_12(0.946538) > %.2e" %
      (float(Pm(7, ul) - IE_HI), float(IE_LO - Pm(6, uh))))

# ============================================================ (4), (5) Section 7
print("(4) Lemma 7.2 and (5) Fourier sums of Theorem F(a)")


def l_rs(r, s):
    if r == 0 and s == 0:
        return F(0)
    if r == 0:
        return F(1, s)
    if s == 0:
        return F(1, r)
    if r == s:
        return F(-1, r)
    return F(0)


def k_rs(r, s):
    if r == 0 and s == 0:
        return F(0)
    if r == 0:
        return F(1, s * s)
    if s == 0:
        return F(1, r * r)
    if r == s:
        return F(-2, r * r)
    return F(-1, r * s)


def phase(ch, T, which):
    """alpha^{h_*}_a (which = 0) or alpha^{h_*}_b (which = 1): multiply by e^{i a d_A(s)}"""
    out = {}
    for (A, s), v in T.items():
        dd = ch.d(A, s)
        out[(A, s)] = pshift(v, (dd, 0) if which == 0 else (0, dd))
    return out


def calV2(ch, T):
    out = {}
    for j in range(ch.L):
        out = oadd(out, comm_X(j, T))
    return out


EXPECT7 = {5: (F(9, 8), F(2257, 576), F(79, 288)), 6: (F(17, 16), F(11353, 2304), F(7, 288))}
EXP7 = (F(43, 32), F(29291, 9216), F(-97, 2304))
T0max = T1max = F(0)
for L in (5, 6, 7, 8, 9):
    ch = Chain(L, 2)
    def R(j):
        return {(1 << j, s): const(1, 2) for s in range(ch.n) if ch.d(1 << j, s) == 0}
    R1, R3 = R(0), R(2)
    O = comm_mul(R3, R1)
    assert set(A for A, s in O) == {0b101}                      # single mask {1,3}
    Y = calV2(ch, O)
    T0 = ch.P(Y)
    T1 = oscale(calV2(ch, ch.I(Y)), -1)
    X1T0 = sum(v[(0, 0)] for (A, s), v in mul(ch.X(0), T0).items() if A == 0) / F(2 ** L)
    assert X1T0 == F(3, 8)
    n0, n1 = norm2(T0, L)[(0, 0)], norm2(T1, L)[(0, 0)]
    assert inner(T0, T1, L) == {}                                # parity: <T_0^dag T_1> = 0
    T0max, T1max = max(T0max, n0), max(T1max, n1)
    # D(a,b) = alpha_b([V, alpha_a([V, Z])]), entries as trigonometric polynomials in (a, b)
    VZ = calV2(ch, ch.Z)
    D = phase(ch, calV2(ch, phase(ch, VZ, 0)), 1)
    assert set(A for A, s in D) == {0, 0b011, 0b101}              # masks empty, {1,2}, {1,3}
    VD = calV2(ch, D)
    assert set(A for A, s in VD) == {0b001, 0b010, 0b100, 0b111, 0b1011, 0b1101, 0b10101}
    # d_rs: <D Z T_1> = 2^{-L} tr(D Z T_1)
    DZT1 = mul(D, mul(ch.Z, T1))
    drs = {}
    for (A, s), v in DZT1.items():
        if A == 0:
            drs = padd(drs, v)
    drs = pscale(drs, F(1, 2 ** L))
    # c_rs: ||[V,D]||_2^2 = 2^{-L} sum |entry|^2
    crs = {}
    for v in VD.values():
        crs = padd(crs, pmul(v, pconj(v)))
    crs = pscale(crs, F(1, 2 ** L))
    c00 = crs.get((0, 0), F(0))
    skc = sum(k_rs(r, s) * c for (r, s), c in crs.items())
    sld = sum(l_rs(r, s) * c for (r, s), c in drs.items())
    exp = EXPECT7.get(L, EXP7)
    assert (n0, n1, sld) == exp, (L, n0, n1, sld)
    assert c00 == 292 and skc == F(26639, 900)
    print("   L = %d: <X1 T0> = 3/8, ||T0||^2 = %s, ||T1||^2 = %s, c00 = %s, sum k c = %s, sum l d = %s"
          % (L, n0, n1, c00, skc, sld))
assert T0max < F(27, 20) and T1max < 5 and abs(F(79, 288)) < F(28, 100)
# final inequalities of Theorem F(a), g = 1/20 (the right sides decrease in g)
g = F(1, 20)
TT_hi = sqrt_hi(F(27, 20) + 5 * g * g)
u = F(1, 6)
bound1 = (F(3, 4) * u - 2 * g * u * u * sqrt_hi(15)) / TT_hi - F(8, 3) * sqrt_hi(6) * u ** 3
assert bound1 > F(6763, 10 ** 5) > F(676, 10 ** 4) and F(676, 10 ** 4) ** 2 / 8 > F(1, 1800)
v_lo, v_hi = 2 * PI_LO, 2 * PI_HI
first = (F(3, 4) * v_lo - F(28, 100) * g * g * v_lo) / TT_hi
second = g * g / 6 * sqrt_hi(292 * v_hi ** 6 + 6 * F(26639, 900) * v_hi ** 4)
bound2 = first - second
assert bound2 > F(225369, 10 ** 5) > F(9, 4)
print("   u = 1/6: bound %.8f > 0.06763 > 0.0676;  v = 2pi: bound/g %.8f > 2.25369 > 9/4"
      % (float(bound1), float(bound2)))

# ============================================================ (6) square lattice
print("(6) Two-dimensional bulk spin (square lattice)")
pts = [(x, y) for x in range(-2, 3) for y in range(-2, 3) if abs(x) + abs(y) <= 2]
idx = {p: i for i, p in enumerate(pts)}
NS = len(pts)
assert NS == 13
edges = [(idx[p], idx[(p[0] + dx, p[1] + dy)]) for p in pts for dx, dy in ((1, 0), (0, 1))
         if (p[0] + dx, p[1] + dy) in idx]
spin = lambda s, i: 1 - 2 * ((s >> i) & 1)
E2 = [-sum(spin(s, a) * spin(s, b) for a, b in edges) for s in range(2 ** NS)]
inner_sites = [idx[p] for p in pts if abs(p[0]) + abs(p[1]) <= 1]     # all four neighbours in the patch
R2 = {}
for j in inner_sites:
    bj = 1 << j
    for s in range(2 ** NS):
        if E2[s ^ bj] == E2[s]:
            R2[(bj, s)] = const(1, 1)
i0 = idx[(0, 0)]
Z0 = {(0, s): const(spin(s, i0), 1) for s in range(2 ** NS)}
f1 = comm_mul(R2, Z0)
f2 = comm_mul(R2, f1)
mu2 = norm2(f1, NS)[(0,)]
mu4 = norm2(f2, NS)[(0,)]
assert mu2 == F(3, 2) and mu4 == F(21, 2)
assert mu2 / mu4 == F(1, 7) and 1 - 2 * mu2 ** 2 / mu4 == F(4, 7)
assert 2 * mu2 / 7 - mu4 / 49 == F(3, 14)
print("   mu_2 = %s, mu_4 = %s, mu_2/mu_4 = 1/7, 1 - 2 mu_2^2/mu_4 = 4/7" % (mu2, mu4))

print("all checks passed (%.1f s)" % (time.time() - T_START))
sys.exit(0)
