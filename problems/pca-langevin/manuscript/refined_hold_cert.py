#!/usr/bin/env python3
"""refined_hold_cert.py -- computer-assisted certificate of (RH) at kappa = 1/4 (manuscript: tq:thm:rh-quarter, tq:prop:rh-cert).

0  imported files by SHA-256; the row constants q_G, a_q, P_S' of the rows K4c', K4q' of target_hold_check.row0 (theta = 0)
A  outward-rounded float intervals
B  the control-box maxima G(a, rho) of one reader's force, and the node table (tq:lem:rc-force, Jensen interpolation)
C  reader envelopes (exact dyadic intervals of readers_check, tq:lem:rc-envelopes)
D  force chords on a face (tq:lem:rc-chords)
E  the slice check of a moving polygon (tq:lem:rc-angular to tq:lem:rc-contain)
F  design (untrusted floats): the moving polygon.  It only proposes data; section G checks them with E.
G  the chain (trusted): initial containment, every slice (check() called here, with envelopes computed here),
   every change of template, the static closure, the q-bands, the final q-range

Run from this folder:  python3 -I -B refined_hold_cert.py   (Python 3.10+, numpy).  Names tq:... are LaTeX labels of the
manuscript; (RH) is defined in tq:def:refined.  numpy is imported first. The four local modules are read once, their SHA-256
is asserted, and exactly those bytes are executed as the modules (no import system, so no .pyc, extension-module or package
shadowing, and no window between hashing and executing). No result is read from disk: everything is recomputed on every run.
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
    raise SystemExit("refined_hold_cert.py: the checks are asserts; do not run under -O")
_PYC = tempfile.mkdtemp()
atexit.register(shutil.rmtree, _PYC, True)
sys.pycache_prefix = _PYC
import numpy as np                              # noqa: E402  (before any local directory is on sys.path)
here = os.path.dirname(os.path.abspath(__file__))
IMPORTED = {  # full SHA-256 of the imported files, in loading order
    "readers_check.py": "cbe24cb200874098f3fbc29b99b2d9e86ec00010035ae094ccb9b01d3be67073",
    "check_sharp.py": "0f52d5b1c005dfa41c4321a246757bf37d5d0d53e6ccc419c4a7a4a443c65bc1",
    "target_hold_check.py": "dc63822108ff7a27d118e47400366f246abfbe824bec0259c76c16dfaadc4138",
    "refined_hold_check.py": "107e1bb20c360770629ce902492ce4238a3339cc5fbec272d1569cc18ce6020f",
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
    while here in sys.path:                     # the loaded modules put their directory on sys.path; remove it
        sys.path.remove(here)


_unpath()
RHC = sys.modules["refined_hold_check"]
TH = RHC.TH
RC = TH.RC
assert TH is sys.modules["target_hold_check"] and RC is sys.modules["readers_check"]
assert RC.XS == Fr(9, 8)


def L(x, d=5):
    """printed lower bound: x rounded down to d decimals"""
    return RC.lo_s(Fr(float(x)), d)


def U(x, d=5):
    """printed upper bound: x rounded up to d decimals"""
    return RC.hi_s(Fr(float(x)), d)


# ---------------------------------------------------------------- 0: constants
KAPPA, LAM = Fr(1, 4), Fr(1, 2)                 # kappa = lambda^2, gamma_1 = gamma_2 = 2 lambda = 1
N0Q, GBQ = Fr(1, 400), Fr(1, 400)               # N_0 = lambda/200, gbar = kappa/100
XS = Fr(9, 8)
QG, AQ, PS = Fr(89911, 100000), Fr(100709, 100000), Fr(28011, 100000)   # q_G >= QG, a_q <= AQ, P_S' <= PS
BETA = Fr(557, 1024)                            # beta' = q^_- - m
QLO, QHI = Fr(109, 200), Fr(5, 4)               # hold interval I = [q^_-, q^_+]
MARG = QLO - BETA                               # m = 27/25600
DT = Fr(1, 256)                                 # slice length
SPB = 64                                        # slices per q-band block (block length 1/4)
N1 = 12 * 256                                   # slices on [0, T1], T1 = 12; static envelopes afterwards
NS = 4 * 256                                    # slices of the static closure (length 4)
EVERY = 16                                      # change of template every 16 slices
# q-bands (design data, verified in G): block b covers [b/4, (b+1)/4); entries are numerators over 4096
BANDS = [(3355, 4393), (3056, 4502), (2826, 4594), (2567, 4602), (2436, 4613), (2417, 4737), (2363, 4836),
         (2303, 4908), (2297, 4978), (2292, 5011), (2319, 5014), (2373, 5032), (2360, 5045), (2359, 5047),
         (2364, 5048), (2369, 5034), (2401, 5026), (2456, 5028), (2488, 5028), (2528, 5026), (2569, 5022),
         (2626, 5010), (2662, 4995), (2691, 4986), (2722, 4973), (2751, 4959), (2783, 4942), (2818, 4932),
         (2847, 4922), (2877, 4912), (2905, 4902), (2935, 4891), (2958, 4879), (2980, 4869), (3000, 4859),
         (3020, 4849), (3040, 4839), (3059, 4831), (3076, 4823), (3092, 4816), (3108, 4809), (3123, 4801),
         (3136, 4795), (3148, 4788), (3160, 4782), (3171, 4776), (3182, 4771), (3191, 4766)]
BAND_INF = (3193, 4769)                         # q-band for t >= T1
BANDS = [(Fr(a, 4096), Fr(b, 4096)) for a, b in BANDS]
BAND_INF = (Fr(BAND_INF[0], 4096), Fr(BAND_INF[1], 4096))
assert len(BANDS) * SPB == N1


def sec0():
    print("0 (constants)")
    CS = RC.import_check_sharp()
    _unpath()
    rows = {}
    for quartic, name, ncond in ((False, "K4c'0", 24), (True, "K4q'0", 23)):
        Cs, n = TH.row0(CS, quartic)            # rows K4c', K4q' at theta = 0, kappa = 1/4 (capped / quartic pin)
        assert n == ncond
        assert Cs["qG"].lo >= QG and Cs["aq"].hi <= AQ and Cs["PSp"].hi <= PS
        rows[name] = Cs
        print("  target_hold_check.row0, row %s (%d conditions): q_G >= %s >= %s, a_q <= %s <= %s, P_S' <= %s <= %s"
              % (name, n, RC.lo_s(Cs["qG"].lo, 6), QG, RC.hi_s(Cs["aq"].hi, 6), AQ, RC.hi_s(Cs["PSp"].hi, 6), PS))
    for key in ("qG", "aq", "PSp"):             # the two rows have the same start set G_0 and reader data
        assert (rows["K4c'0"][key].lo, rows["K4c'0"][key].hi) == (rows["K4q'0"][key].lo, rows["K4q'0"][key].hi)
    print("  the enclosures of q_G, a_q, P_S' are identical for the two rows")
    assert 0 < MARG and 0 < BETA < 1 and QLO == BETA + MARG and Fr(109, 200) <= QLO and QHI <= Fr(291, 200)
    assert KAPPA == LAM * LAM and N0Q == LAM / 200 and GBQ == KAPPA / 100
    print("  I = [%s, %s], beta' = %s, m = %s; N_0 = gbar = 1/400, lambda = 1/2, X = 9/8" % (QLO, QHI, BETA, MARG))


# ---------------------------------------------------------------- A: outward-rounded float intervals
def dn(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


def flo(x):
    """largest float <= the rational x"""
    x = Fr(x)
    f = float(x)
    return f if Fr(f) <= x else float(np.nextafter(f, -np.inf))


def fhi(x):
    x = Fr(x)
    f = float(x)
    return f if Fr(f) >= x else float(np.nextafter(f, np.inf))


class I:
    """interval [lo, hi] of float64 arrays; every operation rounds outward by one ulp"""
    __slots__ = ("lo", "hi")
    __array_priority__ = 1000

    def __init__(self, lo, hi=None):
        if isinstance(lo, Fr) or isinstance(hi, Fr):
            raise TypeError("no Fractions in float intervals (use flo/fhi)")
        self.lo = np.asarray(lo, dtype=np.float64)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=np.float64)

    @staticmethod
    def of(x):
        return x if isinstance(x, I) else I(x)

    def __add__(a, b):
        b = I.of(b)
        return I(dn(a.lo + b.lo), up(a.hi + b.hi))

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        b = I.of(b)
        return I(dn(a.lo - b.hi), up(a.hi - b.lo))

    def __rsub__(a, b):
        return I.of(b) - a

    def __mul__(a, b):
        b = I.of(b)
        p1, p2, p3, p4 = a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi
        return I(dn(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))),
                 up(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))))

    __rmul__ = __mul__

    def sq(a):
        l2, h2 = a.lo * a.lo, a.hi * a.hi
        lo = np.where(a.lo >= 0, l2, np.where(a.hi <= 0, h2, 0.0))
        return I(np.where(lo > 0, dn(lo), 0.0), up(np.maximum(l2, h2)))

    def inv(a):
        assert np.all((a.lo > 0) | (a.hi < 0)), "division by an interval containing 0"
        return I(dn(1.0 / a.hi), up(1.0 / a.lo))

    def __truediv__(a, b):
        return a * I.of(b).inv()

    def mag(a):
        return np.maximum(np.abs(a.lo), np.abs(a.hi))

    def __getitem__(a, k):
        return I(a.lo[k], a.hi[k])


def _c(Z, c):
    return I(Z.lo[..., c], Z.hi[..., c])


KAPI = I(0.25)
N0I = I(flo(N0Q), fhi(N0Q))
GBI = I(flo(GBQ), fhi(GBQ))
INV_DT = 256.0
XF = 1.125
assert Fr(float(KAPI.lo)) == Fr(float(KAPI.hi)) == KAPPA and Fr(INV_DT) == 1 / DT and Fr(XF) == XS


# ---------------------------------------------------------------- B: control-box maxima of one reader's force
# g = a d^2 + d s - rho d = -d (rho - T), d = (1 - b c)/2, s = (b + c)/2; G(a, rho) = max over the box of sgn*g.
def edge_max(a, r, e, y1, y2, sgn):
    """upper bound of max over y in [y1, y2] of sgn*(A y^2 + B y + C): one input fixed at e, the other y"""
    a, r = I(a), I(r)
    A = (a * (e * e) - e) * 0.25
    B = (1.0 - 2.0 * e * a - e * e) * 0.25 + r * (0.5 * e)
    C = (a + e) * 0.25 - r * 0.5
    if sgn < 0:
        A, B, C = -A, -B, -C

    def val(y):
        return A * (y * y) + B * y + C
    best = np.maximum(val(y1).hi, val(y2).hi)
    neg = A.hi < 0                                   # concave: the vertex, if inside
    Asafe = I(np.where(neg, A.lo, -1.0), np.where(neg, A.hi, -1.0))
    ys = -(B / (Asafe * 2.0))
    vv = C - B.sq() / (Asafe * 4.0)
    inside = neg & (ys.hi >= y1) & (ys.lo <= y2)
    best = np.where(inside, np.maximum(best, vv.hi), best)
    strad = (A.lo < 0) & (A.hi >= 0)                 # sign of A undecided: A y^2 <= max(A, 0) max(y1^2, y2^2)
    lin = np.maximum((B * y1 + C).hi, (B * y2 + C).hi)
    st = up(lin + up(np.maximum(A.hi, 0.0) * max(y1 * y1, y2 * y2)))
    return np.where(strad, np.maximum(best, st), best)


def diag_max(a, r, x1, x2, sgn, M=24):
    """upper bound of max over b = c = x in [x1, x2]: M pieces, second-order Taylor bound at the midpoints"""
    a, r = I(a), I(r)
    best = None
    xs = np.linspace(x1, x2, M + 1)
    xs[0], xs[-1] = x1, x2
    for k in range(M):
        xl, xr = float(xs[k]), float(xs[k + 1])
        xm = I(0.5 * (xl + xr))
        rad = up(max(xr - xm.lo, xm.hi - xl))
        X = I(min(xl, xr), max(xl, xr))
        om = 1.0 - xm * xm
        g = a * om.sq() * 0.25 + xm * om * 0.5 - r * om * 0.5
        g1 = -(a * xm * om) + (1.0 - 3.0 * xm * xm) * 0.5 + r * xm
        g2 = -a + a * (X * X) * 3.0 - X * 3.0 + r
        if sgn < 0:
            g, g1, g2 = -g, -g1, -g2
        b = up(up(g.hi + up(g1.mag() * rad)) + up(0.5 * up(g2.mag() * up(rad * rad))))
        best = b if best is None else np.maximum(best, b)
    return best


def G_upper(a, r, kind, sgn, beta):
    """tq:lem:rc-force: max(0, the four edges, the diagonal) bounds G; kind 'one' (b held) or 'clean' (b, c held)"""
    if kind == "one":
        edges = [(beta, -XF, XF), (XF, -XF, XF), (-XF, beta, XF), (XF, beta, XF)]
    else:
        edges = [(beta, beta, XF), (XF, beta, XF)]  # the c-edges equal these by symmetry
    best = np.zeros(np.broadcast(np.asarray(a), np.asarray(r)).shape)
    for e, y1, y2 in edges:
        best = np.maximum(best, edge_max(a, r, e, y1, y2, sgn))
    return np.maximum(best, diag_max(a, r, beta, XF, sgn))


class Grid:
    """upper bounds of G at the nodes a_i = 1/2 + i/512 (i <= 320), rho_j = -5/4 + j/512 (j <= 1536)"""

    def __init__(self, beta, a0=0.5, na=321, ha=1.0 / 512, r0=-1.25, nr=1537, hr=1.0 / 512):
        assert float(beta) == beta
        self.a0, self.ha, self.na, self.r0, self.hr, self.nr = a0, ha, na, r0, hr, nr
        assert a0 + ha * (na - 1) == XF
        A = a0 + ha * np.arange(na)
        R = r0 + hr * np.arange(nr)
        AA, RR = np.meshgrid(A, R, indexing="ij")
        self.tab = {}
        for kind in ("one", "clean"):
            for sgn in (1, -1):
                self.tab[kind, sgn] = G_upper(AA, RR, kind, sgn, float(beta))

    @staticmethod
    def _cell(x, x0, h, n):
        """the cell index i with node_i <= x <= node_{i+1}, decided by exact float comparisons with the nodes"""
        nodes = x0 + h * np.arange(n)
        i = np.clip(np.floor((x - x0) / h).astype(int), 0, n - 2)
        i = np.where(nodes[i] > x, i - 1, i)
        i = np.where((i < n - 2) & (nodes[np.minimum(i + 1, n - 1)] < x), i + 1, i)
        assert np.all(i >= 0) and np.all(i <= n - 2)
        assert np.all(nodes[i] <= x) and np.all(x <= nodes[i + 1]), "point outside its cell"
        return i, nodes[i]

    @staticmethod
    def _weight(x, node, inv_h):
        """enclosure of the true weight (x - node)/h, which lies in [0, 1] by the exact cell test"""
        w = (I(x) - I(node)) * inv_h
        assert np.all(w.lo <= 1.0) and np.all(w.hi >= 0.0)
        return I(np.maximum(w.lo, 0.0), np.minimum(w.hi, 1.0))

    def interp(self, kind, sgn, a, r):
        """upper bound of G(a, rho): bilinear (Jensen) combination of the node bounds; G is convex"""
        a = np.asarray(a, float)
        r = np.asarray(r, float)
        i, ai = self._cell(a, self.a0, self.ha, self.na)
        j, rj = self._cell(r, self.r0, self.hr, self.nr)
        wa = self._weight(a, ai, 1.0 / self.ha)
        wr = self._weight(r, rj, 1.0 / self.hr)
        T = self.tab[kind, sgn]
        g00, g10, g01, g11 = T[i, j], T[i + 1, j], T[i, j + 1], T[i + 1, j + 1]
        one_a, one_r = 1.0 - wa, 1.0 - wr
        val = one_a * one_r * I(g00) + wa * one_r * I(g10) + one_a * wr * I(g01) + wa * wr * I(g11)
        return val.hi


def secB_validate(grid, nrand=2000):
    """consistency check (not used by any proof): on a sub-grid of nodes the node bounds, and at random points the
    interpolated bounds, are at least the maximum of g sampled on the box (edges, diagonal, interior grid)"""
    rng = np.random.default_rng(20261129)
    worst_node, worst_rand = np.inf, np.inf
    ii, jj = np.arange(0, grid.na, 8), np.arange(0, grid.nr, 32)
    II, JJ = np.meshgrid(ii, jj, indexing="ij")
    an, rn = grid.a0 + grid.ha * II.ravel(), grid.r0 + grid.hr * JJ.ravel()
    ar = rng.uniform(grid.a0, grid.a0 + grid.ha * (grid.na - 1), nrand)
    rr = rng.uniform(grid.r0, grid.r0 + grid.hr * (grid.nr - 1), nrand)
    b0 = float(BETA)
    for kind in ("one", "clean"):
        c0 = -XF if kind == "one" else b0
        e1, e2 = np.linspace(c0, XF, 401), np.linspace(b0, XF, 401)
        B = np.concatenate([np.full(401, b0), np.full(401, XF), e2, e2, np.linspace(max(b0, c0), XF, 401)])
        C = np.concatenate([e1, e1, np.full(401, c0), np.full(401, XF), np.linspace(max(b0, c0), XF, 401)])
        Bi, Ci = np.meshgrid(np.linspace(b0, XF, 41), np.linspace(c0, XF, 81), indexing="ij")
        B, C = np.concatenate([B, Bi.ravel()]), np.concatenate([C, Ci.ravel()])
        d, s = (1 - B * C) / 2, (B + C) / 2
        D2, DS = d * d, d * s
        for sgn in (1, -1):
            def gmax(a, r):
                return (sgn * (a[:, None] * D2[None, :] + DS[None, :] - r[:, None] * d[None, :])).max(1)
            worst_node = min(worst_node, float((grid.tab[kind, sgn][II, JJ].ravel() - gmax(an, rn)).min()))
            worst_rand = min(worst_rand, float((grid.interp(kind, sgn, ar, rr) - gmax(ar, rr)).min()))
    assert worst_node >= -1e-12 and worst_rand >= -1e-12
    return len(an), nrand, worst_node, worst_rand


# ---------------------------------------------------------------- C: reader envelopes (exact dyadic intervals)
def chiA(x):
    x = Fr(x)
    assert 0 <= x <= Fr(5, 4)
    return x if x <= 1 else x - 2 * (x - 1) ** 2


def Mf(a, b, c):
    return (a + b + c - a * b * c) / 2


def Tbounds(kind, alo, ahi):
    """extremes of T = M(a, b, c) over a in [alo, ahi], b in [beta', X], c in [beta', X] or [-X, X] (corners)"""
    B = (BETA, XS)
    C = (-XS, XS) if kind == "one" else (BETA, XS)
    vals = [Mf(a, b, c) for a in (alo, ahi) for b in B for c in C]
    return min(vals), max(vals)


def envelopes(kind, bands, nslices):
    """tq:lem:rc-envelopes: per-slice bounds rho^-_j <= rho <= rho^+_j (floats) and the cascade states at the end"""
    E = RC.iexp(-LAM * DT)
    ldt = LAM * DT
    c2 = DT * DT * LAM * LAM / 8
    res = {}
    for sgn in (-1, 1):
        rho = RC.I(sgn * AQ)
        v = RC.I(sgn * (AQ + PS / LAM))
        out = []
        for j in range(nslices):
            lo_b, hi_b = bands[j // SPB]
            tlo, thi = Tbounds(kind, chiA(lo_b), chiA(hi_b))
            T = tlo if sgn < 0 else thi
            vs = T + sgn * (N0Q + GBQ / LAM) / LAM
            rs = vs + sgn * N0Q / LAM
            dr, dv = rho - rs, v - vs
            dr1 = E * (dr + dv * ldt)
            dv1 = E * dv
            corr = c2 * (dr.absv() + dv.absv() * (2 + ldt))
            if sgn < 0:
                out.append(flo((RC.I(min(dr.lo, dr1.lo)) - corr + rs).lo))
            else:
                out.append(fhi((RC.I(max(dr.hi, dr1.hi)) + corr + rs).hi))
            rho, v = dr1 + rs, dv1 + vs
        res[sgn] = (out, rho, v)
    return res


def static_bound(kind, band, state_lo, state_hi):
    """tq:lem:rc-envelopes(b): bounds valid at all times after T1 while q stays in the band"""
    tlo, thi = Tbounds(kind, chiA(band[0]), chiA(band[1]))
    einv = Fr(3679, 10000)
    assert RC.iexp(RC.I(-1)).hi <= einv
    out = []
    for sgn, (rho, v), T in ((-1, state_lo, tlo), (1, state_hi, thi)):
        vs = T + sgn * (N0Q + GBQ / LAM) / LAM
        rs = vs + sgn * N0Q / LAM
        dr, dv = rho - rs, v - vs
        if sgn < 0:
            out.append(flo(rs + min(dr.lo, 0) + min(dv.lo, 0) * einv))
        else:
            out.append(fhi(rs + max(dr.hi, 0) + max(dv.hi, 0) * einv))
    return tuple(out)


# ---------------------------------------------------------------- D: force chords on a face
def chi_iv(q):
    """chi_A at the endpoints of q (monotone on [0, 5/4]): lower bound at q.lo, upper bound at q.hi"""
    def f(x):
        x = np.asarray(x, float)
        X = I(x)
        c = X - (X - 1.0).sq() * 2.0
        return np.where(x <= 1.0, x, c.lo), np.where(x <= 1.0, x, c.hi)
    return f(q.lo)[0], f(q.hi)[1]


def chords(grid, env, qlo, qhi):
    """tq:lem:rc-chords: a-range [Alo, Ahi] of each face and the chord (S0, slope) of S = 2 H_one + H_clean,
    for sense +1 (F_in) and -1 (F_out); env = kind -> (rho^-, rho^+) for this slice"""
    assert np.all(qlo >= 0.5) and np.all(qhi <= 1.25), "face q-range outside [1/2, 5/4]"
    Alo, _ = chi_iv(I(qlo))
    _, Ahi = chi_iv(I(qhi))
    Alo, Ahi = np.asarray(Alo), np.asarray(Ahi)
    out = {}
    for sgn in (1, -1):
        Sv = []
        for A in (Alo, Ahi):
            tot = I(np.zeros_like(A))
            for kind, w in (("one", 2.0), ("clean", 1.0)):
                rm, rp = env[kind]
                h = np.maximum(grid.interp(kind, sgn, A, np.full_like(A, rm)),
                               grid.interp(kind, sgn, A, np.full_like(A, rp)))
                tot = tot + I(h) * w
            Sv.append(tot)
        dA = I(Ahi) - I(Alo)
        flat = (Ahi - Alo) <= 0
        dAs = I(np.where(flat, 1.0, dA.lo), np.where(flat, 1.0, dA.hi))
        slope = (Sv[1] - Sv[0]) / dAs
        slope = I(np.where(flat, 0.0, slope.lo), np.where(flat, 0.0, slope.hi))
        top = np.maximum(Sv[0].hi, Sv[1].hi)
        S0 = I(np.where(flat, top, Sv[0].lo), np.where(flat, top, Sv[0].hi))
        out[sgn] = (S0, slope)
    return Alo, Ahi, out


def Fhat(q, Alo, S0, slope, formula):
    """the force bound (F_in or F_out) and its q-derivative on intervals q; formula 1: q <= 1, 2: 1 <= q <= 5/4"""
    if formula == 1:
        return GBI + KAPI * (S0 + (q - Alo) * slope), KAPI * slope
    chi = q - (q - 1.0).sq() * 2.0
    cp = 5.0 - q * 4.0
    br = S0 + (chi - Alo) * slope
    return GBI + KAPI * cp * br, KAPI * (br * (-4.0) + cp.sq() * slope)


# ---------------------------------------------------------------- E: the slice check of a moving polygon
class Slice:
    """P(theta) = {x : n_k(theta).x <= h_k(theta) for all k}, theta = tau/DT in [0, 1],
    n_k linear (n0 -> n1), h_k quadratic through h0, hm, h1 at theta = 0, 1/2, 1"""

    def __init__(self, n0, n1, h0, hm, h1):
        self.K = len(h0)
        self.n0, self.dn_ = I(n0), I(n1) - I(n0)
        H0, Hm, H1 = I(h0), I(hm), I(h1)
        self.H0, self.Ph, self.Qh = H0, Hm * 4.0 - H0 * 3.0 - H1, H0 * 2.0 + H1 * 2.0 - Hm * 4.0
        self._coef()

    def nrm(self, k, th):
        return [_c(self.n0, c)[k] + _c(self.dn_, c)[k] * th for c in (0, 1)]

    def hd(self, k, th):
        return self.Ph[k] + self.Qh[k] * th * 2.0

    def _coef(self):
        """theta-polynomial coefficients of det_k, numx_k, numy_k: W_k = line k cap line k+1 = (numx, numy)/det"""
        K = self.K
        kp = (np.arange(K) + 1) % K
        A0 = [_c(self.n0, c) for c in (0, 1)]
        A1 = [_c(self.dn_, c) for c in (0, 1)]
        B0 = [x[kp] for x in A0]
        B1 = [x[kp] for x in A1]
        H, P, Q = self.H0, self.Ph, self.Qh
        H_, P_, Q_ = H[kp], P[kp], Q[kp]

        def cr(u, v):
            return u[0] * v[1] - u[1] * v[0]
        self.cdet = [cr(A0, B0), cr(A0, B1) + cr(A1, B0), cr(A1, B1)]
        self.cnx = [H * B0[1] - H_ * A0[1],
                    H * B1[1] + P * B0[1] - H_ * A1[1] - P_ * A0[1],
                    P * B1[1] + Q * B0[1] - P_ * A1[1] - Q_ * A0[1],
                    Q * B1[1] - Q_ * A1[1]]
        self.cny = [A0[0] * H_ - B0[0] * H,
                    A0[0] * P_ + A1[0] * H_ - B0[0] * P - B1[0] * H,
                    A0[0] * Q_ + A1[0] * P_ - B0[0] * Q - B1[0] * P,
                    A1[0] * Q_ - B1[0] * Q]

    @staticmethod
    def _pv(cs, k, th):
        """value and derivative of sum_i c_i theta^i (Horner)"""
        v = cs[-1][k]
        for c in reversed(cs[:-1]):
            v = v * th + c[k]
        d = cs[-1][k] * float(len(cs) - 1)
        for i in range(len(cs) - 2, 0, -1):
            d = d * th + cs[i][k] * float(i)
        return v, d

    def W(self, k, th):
        """vertex W_k(theta) and dW_k/dtheta"""
        det, ddet = self._pv(self.cdet, k, th)
        nx, dnx = self._pv(self.cnx, k, th)
        ny, dny = self._pv(self.cny, k, th)
        idet = det.inv()
        i2 = idet.sq()
        return (nx * idet, ny * idet), ((dnx * det - nx * ddet) * i2, (dny * det - ny * ddet) * i2)


def order_ok(n0, n1, pieces=(1, 4, 16)):
    """Hypotheses of tq:lem:rc-angular: cross(n_k(theta), n_{k+1}(theta)) > 0 on [0, 1] for every k, and winding one"""
    K = len(n0)
    A0, dA = I(n0), I(n1) - I(n0)
    kp = (np.arange(K) + 1) % K
    ok = np.zeros(K, bool)
    for m in pieces:
        if ok.all():
            break
        good = np.ones(K, bool)
        for p in range(m):
            T, tc, rt = I(p / m, (p + 1) / m), I((p + 0.5) / m), 0.5 / m
            a = [_c(A0, c) + _c(dA, c) * tc for c in (0, 1)]
            b = [_c(A0, c)[kp] + _c(dA, c)[kp] * tc for c in (0, 1)]
            aB = [_c(A0, c) + _c(dA, c) * T for c in (0, 1)]
            bB = [_c(A0, c)[kp] + _c(dA, c)[kp] * T for c in (0, 1)]
            da = [_c(dA, c) for c in (0, 1)]
            db = [_c(dA, c)[kp] for c in (0, 1)]
            cr = a[0] * b[1] - a[1] * b[0]
            dcr = da[0] * bB[1] - da[1] * bB[0] + aB[0] * db[1] - aB[1] * db[0]
            good &= dn(cr.lo - up(dcr.mag() * rt)) > 0
        ok |= good
    ny = np.asarray(n0)[:, 1]
    wind = int(np.sum((ny < 0) & (np.roll(ny, -1) >= 0)))
    return bool(ok.all()) and wind == 1


def implied(n_a, n_b, h_a, h_b, e):
    """upper bound of e.x on {n_a.x <= h_a, n_b.x <= h_b} when e = al n_a + be n_b with al, be >= 0"""
    det = n_a[0] * n_b[1] - n_a[1] * n_b[0]
    al = (I(e[0]) * n_b[1] - I(e[1]) * n_b[0]) / det
    be = (n_a[0] * I(e[1]) - n_a[1] * I(e[0])) / det
    valid = (al.lo >= 0) & (be.lo >= 0)
    return (al * h_a + be * h_b).hi, valid


def vertex_qrange(S, ks, pieces=16):
    """enclosure of q(W_k(theta)) on [0, 1]: per theta piece, centered form intersected with direct evaluation"""
    lo, hi = np.full(len(ks), np.inf), np.full(len(ks), -np.inf)
    r = 0.5 / pieces
    for p in range(pieces):
        T, tc = I(p / pieces, (p + 1) / pieces), I((p + 0.5) / pieces)
        (Wc, _), (Wb, dWb) = S.W(ks, tc), S.W(ks, T)
        plo = np.maximum(dn(Wc[0].lo - up(dWb[0].mag() * r)), Wb[0].lo)
        phi = np.minimum(up(Wc[0].hi + up(dWb[0].mag() * r)), Wb[0].hi)
        lo, hi = np.minimum(lo, plo), np.maximum(hi, phi)
    return lo, hi


def face_bounds(S, ks, sa, sb, ta, tb, Alo, ch, formula):
    """tq:lem:rc-slice: upper bound of bar-Psi_k on x = W_{k-1} + s (W_k - W_{k-1}), s in [sa, sb], theta in [ta, tb]"""
    km = (ks - 1) % S.K
    sc, tc = I(0.5 * (sa + sb)), I(0.5 * (ta + tb))
    rs, rt = 0.5 * (sb - sa), 0.5 * (tb - ta)
    Sb, Tb = I(sa, sb), I(ta, tb)
    (Wa_c, _), (Wb_c, _) = S.W(km, tc), S.W(ks, tc)
    (Wa_b, dWa_b), (Wb_b, dWb_b) = S.W(km, Tb), S.W(ks, Tb)
    n_c, n_b = S.nrm(ks, tc), S.nrm(ks, Tb)
    dnk = [_c(S.dn_, c)[ks] for c in (0, 1)]
    ndot = [d * INV_DT for d in dnk]
    E_c = [Wb_c[c] - Wa_c[c] for c in (0, 1)]
    x_c = [Wa_c[c] + E_c[c] * sc for c in (0, 1)]
    dE_b = [dWb_b[c] - dWa_b[c] for c in (0, 1)]
    rtI, rsI = I(-rt, rt), I(-rs, rs)
    dsx = [E_c[c] + dE_b[c] * rtI for c in (0, 1)]                 # dx/ds on the box
    dtx = [dWa_b[c] + dE_b[c] * Sb for c in (0, 1)]                # dx/dtheta on the box
    X_b = [x_c[c] + dsx[c] * rsI + dtx[c] * rtI for c in (0, 1)]   # x on the box
    s1 = np.where(n_b[0].lo > 0, 1.0, np.where(n_b[0].hi < 0, -1.0, 0.0))
    s2 = np.where(n_b[1].lo > 0, 1.0, np.where(n_b[1].hi < 0, -1.0, 0.0))
    Sin, slin = ch[1]
    Sout, slout = ch[-1]
    Sin, slin, Sout, slout, Al = Sin[ks], slin[ks], Sout[ks], slout[ks], Alo[ks]
    q_c, u_c = x_c
    q_b, u_b = X_b
    Fo_c, _ = Fhat(q_c, Al, Sout, slout, formula)
    Fi_c, _ = Fhat(q_c, Al, Sin, slin, formula)
    Fo_b, dFo_b = Fhat(q_b, Al, Sout, slout, formula)
    Fi_b, dFi_b = Fhat(q_b, Al, Sin, slin, formula)

    def sel(Fo, Fi):
        return I(np.where(s2 > 0, Fo.lo, np.where(s2 < 0, -Fi.hi, 0.0)),
                 np.where(s2 > 0, Fo.hi, np.where(s2 < 0, -Fi.lo, 0.0)))
    phi_c, phi_b, dphi_b = sel(Fo_c, Fi_c), sel(Fo_b, Fi_b), sel(dFo_b, dFi_b)
    noise = I(s1) * N0I
    g_c = (u_c + noise, q_c * 4.0 - q_c * q_c.sq() * 4.0 - u_c + phi_c)
    g_b = (u_b + noise, q_b * 4.0 - q_b * q_b.sq() * 4.0 - u_b + phi_b)
    a21 = 4.0 - q_b.sq() * 12.0 + dphi_b
    psi_c = (ndot[0] * x_c[0] + ndot[1] * x_c[1] + n_c[0] * g_c[0] + n_c[1] * g_c[1]
             - S.hd(ks, tc) * INV_DT)
    Dg_s = (dsx[1], a21 * dsx[0] - dsx[1])
    d_s = ndot[0] * dsx[0] + ndot[1] * dsx[1] + n_b[0] * Dg_s[0] + n_b[1] * Dg_s[1]
    Dg_t = (dtx[1], a21 * dtx[0] - dtx[1])
    d_t = (ndot[0] * dtx[0] + ndot[1] * dtx[1] + dnk[0] * g_b[0] + dnk[1] * g_b[1]
           + n_b[0] * Dg_t[0] + n_b[1] * Dg_t[1] - S.Qh[ks] * (2.0 * INV_DT))
    bound = up(up(psi_c.hi + up(d_s.mag() * rs)) + up(d_t.mag() * rt))
    ns1 = s1 == 0                                                  # sign of n_q undecided: + |n_q| N_0
    bound = np.where(ns1, up(bound + up(n_b[0].mag() * N0I.hi)), bound)
    ns2 = s2 == 0                                                  # sign of n_u undecided: + |n_u| max F
    fmax = np.maximum(np.maximum(Fo_b.hi, Fi_b.hi), 0.0)
    bound = np.where(ns2, up(bound + up(n_b[1].mag() * fmax)), bound)
    nl = np.sqrt(np.maximum(n_c[0].sq().lo + n_c[1].sq().lo, 1e-300))
    return bound, nl


def check(n0, n1, h0, hm, h1, env, grid, maxdepth=3):
    """tq:lem:rc-slice on one slice: (normalised face bounds (all < 0 means verified), order ok, q-range enclosure)"""
    S = Slice(n0, n1, h0, hm, h1)
    if not order_ok(n0, n1):
        return None, False, None, None
    K = S.K
    ks = np.arange(K)
    vlo, vhi = vertex_qrange(S, ks)
    km = (ks - 1) % K
    eq_lo, eq_hi = np.minimum(vlo, vlo[km]), np.maximum(vhi, vhi[km])  # q-range of the segment of face k
    Alo, _, ch = chords(grid, env, eq_lo, eq_hi)
    worst = np.full(K, -np.inf)
    boxes = (ks, np.zeros(K), np.ones(K), np.zeros(K), np.ones(K))
    for depth in range(maxdepth + 1):
        idx, sa, sb, ta, tb = boxes
        b = np.full(len(idx), -np.inf)
        nl = None
        for formula in (1, 2):
            use = (eq_lo[idx] <= 1.0) if formula == 1 else (eq_hi[idx] >= 1.0)
            if not use.any():
                continue
            bb, nl = face_bounds(S, idx, sa, sb, ta, tb, Alo, ch, formula)
            b = np.where(use, np.maximum(b, bb), b)
        val = b / nl
        fail = b >= 0
        if depth == maxdepth or not fail.any():
            np.maximum.at(worst, idx, val)
            break
        np.maximum.at(worst, idx[~fail], val[~fail])
        fi, fsa, fsb, fta, ftb = idx[fail], sa[fail], sb[fail], ta[fail], tb[fail]
        sm, tm = 0.5 * (fsa + fsb), 0.5 * (fta + ftb)
        boxes = (np.concatenate([fi] * 4), np.concatenate([fsa, sm, fsa, sm]), np.concatenate([sm, fsb, sm, fsb]),
                 np.concatenate([fta, fta, tm, tm]), np.concatenate([tm, tm, ftb, ftb]))
    return worst, True, float(vlo.min()), float(vhi.max())


def contains(nE, hE, nS, hS):
    """tq:lem:rc-contain: {nE.x <= hE} is contained in {nS.x <= hS}: every row of S is a row of E, or is bounded by the
    implied bound alpha h_i + beta h_{i+1} of two rows of E with alpha, beta >= 0 (the angle search only picks them)"""
    rows = {(a, b, c) for (a, b), c in zip(nE.tolist(), hE.tolist())}
    same = np.array([(a, b, c) in rows for (a, b), c in zip(nS.tolist(), hS.tolist())], bool)
    if same.all():
        return True, int(len(hS)), 0.0
    ang_E = np.arctan2(nE[:, 1], nE[:, 0])
    ang_S = np.arctan2(nS[:, 1], nS[:, 0])
    K = len(hE)
    o = np.argsort(ang_E)
    idx = np.searchsorted(ang_E[o], ang_S, side="right") - 1
    i = o[idx % K]
    ip = (i + 1) % K
    hh, valid = implied([I(nE[i, 0]), I(nE[i, 1])], [I(nE[ip, 0]), I(nE[ip, 1])], I(hE[i]), I(hE[ip]),
                        (nS[:, 0], nS[:, 1]))
    ok = same | (valid & (hh <= hS))
    return bool(ok.all()), int(same.sum()), float(np.min(np.where(same, np.inf, hS - hh)))


# ---------------------------------------------------------------- F: design (untrusted floats)
DTF = 1.0 / 256
assert Fr(DTF) == DT
QGRID = 0.5 + np.arange(769) / 1024.0


def chi_f(q):
    q = np.asarray(q, float)
    return np.where(q <= 1, q, np.where(q <= 1.25, q - 2 * (q - 1) ** 2, 1.125))


def dchi_f(q):
    q = np.asarray(q, float)
    return np.where(q <= 1, 1.0, np.where(q <= 1.25, 5 - 4 * q, 0.0))


def interp_f(grid, kind, sgn, a, r):
    T = grid.tab[kind, sgn]
    xa = (a - grid.a0) / grid.ha
    xr = (r - grid.r0) / grid.hr
    i = np.clip(np.floor(xa).astype(int), 0, grid.na - 2)
    j = np.clip(np.floor(xr).astype(int), 0, grid.nr - 2)
    wa = np.clip(xa - i, 0, 1)
    wr = np.clip(xr - j, 0, 1)
    return ((1 - wa) * (1 - wr) * T[i, j] + wa * (1 - wr) * T[i + 1, j] + (1 - wa) * wr * T[i, j + 1]
            + wa * wr * T[i + 1, j + 1])


class Force:
    """float force tables F_in, F_out on QGRID, one row per envelope index"""

    def __init__(self, grid, envs):
        a = chi_f(QGRID)[None, :]
        dc = dchi_f(QGRID)[None, :]
        out = {}
        for sgn in (1, -1):
            tot = 0
            for kind, w in (("one", 2.0), ("clean", 1.0)):
                lo, hi = envs[kind]
                lo = np.asarray(lo)[:, None]
                hi = np.asarray(hi)[:, None]
                A = np.broadcast_to(a, (lo.shape[0], a.shape[1]))
                h = np.maximum(interp_f(grid, kind, sgn, A, np.broadcast_to(lo, A.shape)),
                               interp_f(grid, kind, sgn, A, np.broadcast_to(hi, A.shape)))
                tot = tot + w * h
            out[sgn] = 0.0025 + 0.25 * dc * tot
        self.Fin, self.Fout = out[1], out[-1]

    def _tab(self, which):
        return self.Fout if which else self.Fin

    def F(self, j, q, which):
        tab = self._tab(which)
        x = (np.clip(q, 0.5, 1.25) - 0.5) * 1024.0
        i = np.clip(np.floor(x).astype(int), 0, 767)
        w = x - i
        return tab[j, i] * (1 - w) + tab[j, i + 1] * w

    def dF(self, j, q, which):
        tab = self._tab(which)
        x = (np.clip(q, 0.5, 1.25) - 0.5) * 1024.0
        i = np.clip(np.floor(x).astype(int), 0, 767)
        return (tab[j, i + 1] - tab[j, i]) * 1024.0


def fsel(Fo, j, q, u, n):
    """the extremal velocity for outward normal n"""
    F = np.where(n[:, 1] > 0, Fo.F(j, q, 1), -Fo.F(j, q, 0))
    return np.stack([u + 0.0025 * np.sign(n[:, 0]), 4 * q - 4 * q ** 3 - u + F], 1)


def ext_rhs(Fo, j, p, n):
    v = fsel(Fo, j, p[:, 0], p[:, 1], n)
    q = p[:, 0]
    dF = np.where(n[:, 1] > 0, Fo.dF(j, q, 1), -Fo.dF(j, q, 0))
    a21 = 4 - 12 * q ** 2 + dF
    return v, np.stack([-a21 * n[:, 1], -n[:, 0] + n[:, 1]], 1)


def rk4(Fo, j, p, n, h):
    k1 = ext_rhs(Fo, j, p, n)
    k2 = ext_rhs(Fo, j, p + h / 2 * k1[0], n + h / 2 * k1[1])
    k3 = ext_rhs(Fo, j, p + h / 2 * k2[0], n + h / 2 * k2[1])
    k4 = ext_rhs(Fo, j, p + h * k3[0], n + h * k3[1])
    p1 = p + h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
    n1 = n + h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
    return p1, n1 / np.hypot(n1[:, 0], n1[:, 1])[:, None]


def isect(n1, h1, n2, h2):
    det = n1[..., 0] * n2[..., 1] - n1[..., 1] * n2[..., 0]
    return np.stack([(h1 * n2[..., 1] - h2 * n1[..., 1]) / det, (n1[..., 0] * h2 - n2[..., 0] * h1) / det], -1)


def canon(n, h, it=200):
    """lower offsets to the implied ones (the polygon is unchanged)"""
    nm, npl = np.roll(n, 1, 0), np.roll(n, -1, 0)
    det = nm[:, 0] * npl[:, 1] - nm[:, 1] * npl[:, 0]
    al = (n[:, 0] * npl[:, 1] - n[:, 1] * npl[:, 0]) / det
    be = (nm[:, 0] * n[:, 1] - nm[:, 1] * n[:, 0]) / det
    for _ in range(it):
        hn = al * np.roll(h, 1) + be * np.roll(h, -1)
        if (hn >= h).all():
            break
        h = np.minimum(h, hn)
    return h


def facelen(n, h):
    V = isect(n, h, np.roll(n, -1, 0), np.roll(h, -1))
    t = np.stack([-n[:, 1], n[:, 0]], 1)
    return np.einsum('ij,ij->i', V - np.roll(V, 1, 0), t)


def facesup(Fo, j, n0, n1, h0, b, c, ns=7, nt=5):
    """sampled sup of Psi_k on the faces (design only)"""
    nd = (n1 - n0) / DTF
    best = np.full(len(h0), -np.inf)
    for tau in np.linspace(0, DTF, nt):
        n = n0 + tau * nd
        h = h0 + b * tau + c * tau * tau
        hd = b + 2 * c * tau
        Em = isect(np.roll(n, 1, 0), np.roll(h, 1), n, h)
        Ep = isect(n, h, np.roll(n, -1, 0), np.roll(h, -1))
        L = np.einsum('ij,ij->i', Ep - Em, np.stack([-n[:, 1], n[:, 0]], 1))
        ok = L >= 0
        Em = np.where(ok[:, None], Em, 1.0)
        Ep = np.where(ok[:, None], Ep, 1.0)
        for s in np.linspace(0, 1, ns):
            x = (1 - s) * Em + s * Ep
            f = fsel(Fo, j, x[:, 0], x[:, 1], n)
            val = np.einsum('ij,ij->i', nd, x) + np.einsum('ij,ij->i', n, f) - hd
            best = np.maximum(best, np.where(ok, val, -np.inf))
    return best


def cross_n(n):
    m = np.roll(n, -1, 0)
    return n[:, 0] * m[:, 1] - n[:, 1] * m[:, 0]


class Design:
    K, R0, CMIN, MARGIN, DELTA, SLACK = 256, 2.0 ** -13, 1e-3, 3e-4, 2.0 ** -9, 1e-9

    def __init__(self, grid, envs_t, env_static):
        """envs_t: kind -> (lo[N1], hi[N1]) per-slice envelopes on [0, T1]; env_static: kind -> (lo, hi)"""
        self.grid = grid
        self.env_t, self.env_s = envs_t, env_static
        tab = {k: (np.concatenate([np.asarray(envs_t[k][0]), [env_static[k][0]]]),
                   np.concatenate([np.asarray(envs_t[k][1]), [env_static[k][1]]])) for k in ("one", "clean")}
        self.Fo = Force(grid, tab)
        self.stats = dict(checks=0, drops=0)

    def env(self, j):
        if j == N1:
            return dict(self.env_s)
        return {k: (self.env_t[k][0][j], self.env_t[k][1][j]) for k in ("one", "clean")}

    def initial(self, K, r0):
        """K uniform normals from angle -pi, tangent to the rounded box G_0' + disc(r0)"""
        th = -np.pi + 2 * np.pi * np.arange(K) / K
        n = np.stack([np.cos(th), np.sin(th)], 1)
        n[np.abs(n) < 1e-15] = 0.0
        C = np.array([[float(QG), -float(PS)], [float(QG), float(PS)], [float(AQ), -float(PS)], [float(AQ), float(PS)]])
        p = C[(n @ C.T).argmax(1)] + r0 * n
        return n, p, np.einsum('ij,ij->i', n, p)

    def retemplate(self, n, p, h, extra=0.0):
        """uniform normals; offsets = rounded-up implied bounds of the old polygon (+ extra)"""
        nn, _, _ = self.initial(self.K, 0.0)
        ang_old = np.arctan2(n[:, 1], n[:, 0])
        ang_new = np.arctan2(nn[:, 1], nn[:, 0])
        K = len(h)
        o = np.argsort(ang_old)
        idx = np.searchsorted(ang_old[o], ang_new, side="right") - 1
        i = o[idx % K]
        ip = (i + 1) % K
        hh, valid = implied([I(n[i, 0]), I(n[i, 1])], [I(n[ip, 0]), I(n[ip, 1])], I(h[i]), I(h[ip]),
                            (nn[:, 0], nn[:, 1]))
        assert valid.all()
        W = isect(n[i], h[i], n[ip], h[ip])
        hh = up(hh + extra) if extra else up(hh)
        return nn, W.copy(), hh, hh - np.einsum('ij,ij->i', nn, W)

    def slice(self, j, n, p, h, eps):
        """propose (n0, n1, h0, hm, h1) for slice j (envelope index j) starting from a sub-family of the rows
        (n, h); returns the proposal and the design's end point. Section G checks the proposal itself."""
        Fo, m = self.Fo, self.MARGIN
        env = self.env(j)
        for attempt in range(40):
            pm, nmm = rk4(Fo, j, p, n, DTF / 2)
            p1, n1 = rk4(Fo, j, pm, nmm, DTF / 2)
            nmid = 0.5 * (n + n1)
            hm = canon(nmid, np.einsum('ij,ij->i', nmid, pm) + eps)
            h1 = canon(n1, np.einsum('ij,ij->i', n1, p1) + eps)
            c0, cm_, c1 = cross_n(n), cross_n(nmid), cross_n(n1)
            bad = (np.minimum(cm_, c1) < self.CMIN) | (c1 < 0.6 * c0)
            drop = np.zeros(len(h), bool)
            if bad.any():                                   # converging normals: drop the shorter face
                Lmid = facelen(nmid, hm)
                for k in np.where(bad)[0]:
                    kp = (k + 1) % len(h)
                    drop[kp if Lmid[kp] <= Lmid[k] else k] = True
            else:                                           # vertices far out or inverted faces: drop
                for nn_, hh_ in ((n, h), (nmid, hm), (n1, h1)):
                    Wz = isect(nn_, hh_, np.roll(nn_, -1, 0), np.roll(hh_, -1))
                    badW = (Wz[:, 0] < 0.52) | (Wz[:, 0] > 1.245) | (np.abs(Wz[:, 1]) > 3)
                    drop |= badW | np.roll(badW, 1)
                    drop |= facelen(nn_, hh_) < -1e-12
            if drop.any():
                self.stats["drops"] += int(drop.sum())
                keep = ~drop
                n, p, h, eps = n[keep], p[keep], h[keep], eps[keep]
                continue
            for it in range(6):                             # sampled inflation
                c_ = 2 * (h1 - 2 * hm + h) / DTF ** 2
                b_ = (h1 - h) / DTF - c_ * DTF
                v = facesup(Fo, j, n, n1, h, b_, c_)
                badv = v > -m
                if not badv.any():
                    break
                b_ = b_ + np.where(badv, v + 2 * m, 0)
                hm = canon(nmid, h + b_ * DTF / 2 + c_ * DTF * DTF / 4)
                h1 = canon(n1, h + b_ * DTF + c_ * DTF * DTF)
            dropmask = None
            for it in range(12):                            # rigorous check; raise the failing faces
                self.stats["checks"] += 1
                res = check(n, n1, h, hm, h1, env, self.grid)
                worst = res[0]
                assert res[1], "slice %d: order check failed" % j
                if (worst < -self.SLACK).all():               # design target: every face below -1e-9
                    return (n, n1, h, hm, h1), p1
                fail = worst >= -m
                if it >= 2:                                 # degenerate failing faces, later every failing face
                    degen = (worst >= -self.SLACK) & ((facelen(nmid, hm) < 1e-9) | (facelen(n1, h1) < 1e-9) | (it >= 5))
                    if degen.any():
                        dropmask = degen
                        break
                add = np.where(fail, worst + 2 * m, 0.0)
                hm_new = canon(nmid, hm + add * DTF / 2)
                h1_new = canon(n1, h1 + add * DTF)
                clipped = fail & ((hm_new < hm + add * DTF / 2 - 1e-15) | (h1_new < h1 + add * DTF - 1e-15))
                if clipped.any():
                    add2 = np.zeros_like(add)
                    for k in np.where(clipped)[0]:
                        for kk in ((k - 1) % len(h), (k + 1) % len(h)):
                            add2[kk] = max(add2[kk], add[k])
                    hm_new = canon(nmid, hm_new + add2 * DTF / 2)
                    h1_new = canon(n1, h1_new + add2 * DTF)
                hm, h1 = hm_new, h1_new
            assert dropmask is not None, "slice %d: faces still failing" % j
            self.stats["drops"] += int(dropmask.sum())
            keep = ~dropmask
            n, p, h, eps = n[keep], p[keep], h[keep], eps[keep]
        raise AssertionError("slice %d: too many drops" % j)


# ---------------------------------------------------------------- G: the chain
def run_phase(D, grid, start, nsl, jenv, env_of, band, log, t0):
    """slices of one phase. D (untrusted) proposes each slice for envelope index jenv(j); here, check() is called on
    the proposal with the envelope bounds env_of(j) computed in secG, and tq:lem:rc-slice, tq:lem:rc-contain and the band are asserted.
    start = (n, p, h, eps) is the polygon at the start of the phase (already shown to contain the states)"""
    n, p, h, eps = start
    st = dict(lo=np.inf, hi=-np.inf, slack=np.inf, retemplates=0, verified=0, drops=0, dropslices=0, tight=-np.inf)
    for j in range(nsl):
        if j > 0 and j % EVERY == 0:
            nn, pp, hh, ee = D.retemplate(n, p, h)
            ok, _, _ = contains(n, h, nn, hh)
            assert ok, "change of template at slice %d does not contain the polygon" % j
            n, p, h, eps = nn, pp, hh, ee
            st["retemplates"] += 1
        (n0, n1, h0, hm, h1), p1 = D.slice(jenv(j), n, p, h, eps)
        ok, nsame, _ = contains(n, h, n0, h0)            # the slice starts from a sub-family of the rows
        assert ok and nsame == len(h0), "slice %d does not start from a sub-family of the previous rows" % j
        if len(h0) < len(h):                            # rows dropped at the start of this slice
            st["drops"] += len(h) - len(h0)
            st["dropslices"] += 1
        worst, okord, qlo, qhi = check(n0, n1, h0, hm, h1, env_of(j), grid)
        assert okord and (worst < 0).all(), "slice %d not verified" % j
        lo_b, hi_b = band(j)
        assert flo(lo_b) < qlo and qhi < fhi(hi_b) and Fr(qlo) > lo_b and Fr(qhi) < hi_b, \
            "slice %d: q-range [%r, %r] not inside the band" % (j, qlo, qhi)
        st["verified"] += 1
        st["tight"] = max(st["tight"], float(worst.max()))
        st["lo"], st["hi"] = min(st["lo"], qlo), max(st["hi"], qhi)
        st["slack"] = min(st["slack"], min(Fr(qlo) - lo_b, hi_b - Fr(qhi)))
        if (j + 1) % 256 == 0:
            log.append((t0 + (j + 1) // 256, qlo, qhi, len(h1)))
        n, h, p = n1, h1, p1
        eps = h - np.einsum('ij,ij->i', n, p)
    assert st["verified"] == nsl
    return (n, p, h, eps), st


def secG(grid):
    print("G (the chain)")
    envs, stat = {}, {}
    for kind in ("one", "clean"):
        e = envelopes(kind, BANDS, N1)
        envs[kind] = (e[-1][0], e[1][0])
        stat[kind] = static_bound(kind, BAND_INF, (e[-1][1], e[-1][2]), (e[1][1], e[1][2]))
        assert grid.r0 <= min(e[-1][0]) and max(e[1][0]) <= grid.r0 + grid.hr * (grid.nr - 1)
        assert grid.r0 <= stat[kind][0] and stat[kind][1] <= grid.r0 + grid.hr * (grid.nr - 1)
        print("  envelopes, %s readers: %s <= rho <= %s on [0, 12]; %s <= rho <= %s for t >= 12"
              % (kind, L(min(e[-1][0]), 4), U(max(e[1][0]), 4), L(stat[kind][0], 4), U(stat[kind][1], 4)))

    def env_t(j):                                       # tq:lem:rc-envelopes(a): slice j < N1
        return {k: (envs[k][0][j], envs[k][1][j]) for k in ("one", "clean")}

    def env_s(j):                                       # tq:lem:rc-envelopes(b): t >= 12
        return {k: stat[k] for k in ("one", "clean")}
    D = Design(grid, envs, stat)
    # initial polygon contains G_0' = [QG, AQ] x [-PS, PS]
    n, p, h = D.initial(D.K, D.R0)
    for c in ((QG, -PS), (QG, PS), (AQ, -PS), (AQ, PS)):
        cq, cu = I(flo(c[0]), fhi(c[0])), I(flo(c[1]), fhi(c[1]))
        assert np.all((I(n[:, 0]) * cq + I(n[:, 1]) * cu).hi <= h)
    print("  P(0): %d half-planes containing G_0' = [%s, %s] x [-%s, %s]" % (len(h), QG, AQ, PS, PS))
    log = []
    end1, st1 = run_phase(D, grid, (n, p, h, h - np.einsum('ij,ij->i', n, p)), N1, lambda j: j, env_t,
                          lambda j: BANDS[j // SPB], log, 0)
    print("  [0, 12]: %d slices verified, %d changes of template, %d rows dropped at the starts of %d slices;"
          " q-range of P(t) within [%s, %s]; band slack >= %s"
          % (st1["verified"], st1["retemplates"], st1["drops"], st1["dropslices"], L(st1["lo"]), U(st1["hi"]),
             L(st1["slack"])))
    # static closure: Q = P(12) re-templated and raised by DELTA; slices from Q with the static envelopes
    nQ, pQ, hQ, eQ = D.retemplate(end1[0], end1[1], end1[2], extra=D.DELTA)
    ok, _, mg0 = contains(end1[0], end1[2], nQ, hQ)
    assert ok
    end2, st2 = run_phase(D, grid, (nQ, pQ, hQ, eQ), NS, lambda j: N1, env_s, lambda j: BAND_INF, log, 12)
    ok, nsame, mg = contains(end2[0], end2[2], nQ, hQ)
    assert ok, "static closure fails"
    print("  static closure: Q (%d half-planes) contains P(12) (least margin %s); %d slices verified from Q with the"
          " static envelopes, %d changes of template, %d rows dropped at the starts of %d slices; P'(4) is contained"
          " in Q (least margin %s); q-range of P'(s), s in [0, 4], within [%s, %s]; band slack >= %s"
          % (len(hQ), L(mg0, 6), st2["verified"], st2["retemplates"], st2["drops"], st2["dropslices"], L(mg, 6),
             L(st2["lo"]), U(st2["hi"]), L(st2["slack"])))
    print("  q-range of the certified polygons on the slice ending at t (t, q_min, q_max, faces at t):")
    for t, a, b, k in log:
        print("    t = %2d (%s)  [%s, %s]  %d" % (t, "from G_0" if t <= 12 else "from Q, s = %d" % (t - 12), L(a), U(b), k))
    lo, hi = min(st1["lo"], st2["lo"]), max(st1["hi"], st2["hi"])
    assert Fr(lo) > QLO and Fr(hi) < QHI
    print("  every certified polygon has q in [%s, %s], inside I = [%s, %s]: (RH) holds at kappa = 1/4"
          " (tq:thm:rh-quarter)" % (L(lo), U(hi), QLO, QHI))
    tight = max(st1["tight"], st2["tight"])
    assert tight < 0
    print("  largest face bound over all slices and faces, divided by |n_k|: <= %s" % U(tight, 12))
    print("  design statistics (not a check): %d calls of the slice check inside the design"
          % D.stats["checks"])
    return lo, hi


def main():
    print("refined_hold_cert.py, Python %s, numpy %s, sha256 %s" % (sys.version.split()[0], np.__version__, OWN))
    for _name, _sha in IMPORTED.items():
        print("  imported %s, sha256 %s (as recorded; the executed bytes)" % (_name, _sha))
    sec0()
    print("B (control-box maxima)")
    grid = Grid(BETA)
    nn, nr, wn, wr = secB_validate(grid)
    print("  node table %d x %d, a in [1/2, 9/8], rho in [-5/4, 7/4]; consistency check, not used by any proof:"
          " node bound - sampled max >= %.1e on %d nodes, interpolated bound - sampled max >= %.1e at %d random"
          " points (per table)" % (grid.na, grid.nr, wn, nn, wr, nr))
    secG(grid)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
