"""Exact computations for Section 10.13 (the widths of the detuning profiles at the
resonances with |p| < q) of the manuscript
"Which couplings let the first Ising spin flip resonantly?"
(problems/edge-spin-resonances/manuscript).  This program accompanies the paper as an
ancillary file.

Run with Python 3.8 or later and its standard library only:
    python3 -I edge_widths.py
All arithmetic is on Python integers and fractions.Fraction, so it is exact;
floats are used only to compare with the decimal approximations printed in the
text.  No randomness.  Runtime a few seconds.  It must end with
"all checks passed" and exit with status 0 (every assert passes).

CONVENTIONS (Section 10 of the manuscript).  x0 = p/q with 0 < p < q,
gcd(p, q) = 1, p odd, K = q; J = 1 and J_2 = x0.  A configuration s of the
chain of L = 2K+1 sites is a tuple of signs, s_1 first; walls b_i = s_i s_{i+1};
E(s) = -sum_i s_i s_{i+1} - x0 sum_i s_i s_{i+2}.  A multi-index mu is a tuple
of nonnegative integers indexed by the sites, F(mu) = {i : mu_i odd}, e_i the
unit multi-index at i, r^i the configuration r with the spin i reversed.

WHAT IT COMPUTES
 (R) Lemma 10.66 (lem:ampgeneral)(a)-(c): the functions
       a_mu(r) = <r^{F(mu)}| [t^mu] Zt |r>
     by the finite recursion a_0(r) = r_1; a_mu = 0 if mu_1 = 0 or supp mu is
     disconnected (bonds of lengths one and two); otherwise
       a_mu(r) = -B_mu(r)/D_mu(r),  B_mu(r) = sum_i (a_{mu-e_i}(r) - a_{mu-e_i}(r^i)),
       D_mu(r) = E(r^{F(mu)}) - E(r),
     and the resonant amplitude <s^F|[t^nu] Heff|s> = B_nu(s)/(2 s_1).
 (P) The pairs k = (F, y) of a Case-A set F and a sign vector y admissible for
     F, listed from the definitions before Lemma 10.67 (lem:caseA); the words
     alpha(F, y), beta(F, y); the Case-A processes (F, nu); and
     gamma_k = 2 sum_nu c(F, nu, y), each amplitude c evaluated by (R) at a
     configuration with walls alpha(F, y) on [1, l].
 (K) |I(alpha^k)| and the set S from their definitions, and
     ||Phi_+||_2^2 = sum_k gamma_k^2 2^{-l_k} and kappa by the formula of
     Proposition 10.73 (prop:widthA)(a),(d).

WHAT IT ASSERTS
 (E1) Lemma 10.70 (lem:phiA) at x0 = 3/5: the amplitudes -15625/32768,
      -78125/7392 and -1259375/354816 of the three processes with a doubly
      visited site, each separately, and the intermediate values of the bridge
      recursion given in its proof.
 (E2) Corollary 10.75 (cor:widths78): for every x0 = p/7, p/8 the Case-A sets
      and the vanishing amplitudes listed in its proof, the set S, the values
      of kappa and of ||Phi_+||_2^2 in its two tables, and the decimals there.
 (C)  For every pair with q <= 8: |I(alpha^k)| equals Proposition 10.73(b);
      for every k and every run R_j, j >= 2, the shifted pair lies in the list
      of pairs exactly as Proposition 10.73(c) states; every amplitude with
      z = 0 equals the closed product of Lemma 10.72 (lem:pathfactor), with
      nonzero finite factors; some pair has z = 0; every amplitude is unchanged
      when s_1 and the walls beyond l are reversed (Lemma 10.66(d)); s^F has
      first spin -s_1, walls beta(F, y) on [1, l], the energy of s and q more
      extras (Lemma 10.67(b)).
 (V)  The other values stated in Section 10.13 for q <= 6: the words, images,
      flipped sets and amplitudes of the table of Lemma 10.70, the zero
      amplitudes at 1/5 and 1/6, the factors of the path products in its
      proof and the table of (D_j, N_j); the sets I(alpha^k), the ratios c_B/c_A,
      the integers 915655024 and 868504294, kappa and ||Phi_+||_2^2 of
      Proposition 10.71 (prop:widths56) and the decimals of the widths; kappa
      and int f at 1/3, 1/4, 3/4 (Proposition 10.65, prop:widths); and
      kappa = q - 2 at (q-1)/q for q = 4, 6, 8, 10 (Corollary 10.74,
      cor:widthfamily).
"""
import itertools
import math
import sys
import time
from fractions import Fraction as Fr
from functools import lru_cache

T_START = time.time()
X0 = None                                   # the current ratio x0 = p/q


# ------------------------------------------------------------------ basic objects
def E(s):
    return (-sum(s[i] * s[i + 1] for i in range(len(s) - 1))
            - X0 * sum(s[i] * s[i + 2] for i in range(len(s) - 2)))


def extras(s):                              # P(s), the number of extras
    return sum(1 for i in range(len(s) - 2) if s[i] == s[i + 2])


def flip(s, S):
    return tuple(-v if (i + 1) in S else v for i, v in enumerate(s))


def F_of(mu):
    return frozenset(i + 1 for i, v in enumerate(mu) if v % 2)


def supp(mu):
    return [i + 1 for i, v in enumerate(mu) if v > 0]


def connected(A):                           # bonds of lengths one and two
    A = sorted(A)
    return all(b - a <= 2 for a, b in zip(A, A[1:]))


def config(walls, s1=1):
    s = [s1]
    for b in walls:
        s.append(s[-1] * b)
    return tuple(s)


def walls_of(s):
    return tuple(s[i] * s[i + 1] for i in range(len(s) - 1))


def word(ws):
    return tuple(1 if c == '+' else -1 for c in ws)


def wstr(w):
    return ''.join('+' if b > 0 else '-' for b in w)


def multi(L, d):                            # multi-index from {site: entry}
    mu = [0] * L
    for i, v in d.items():
        mu[i - 1] = v
    return tuple(mu)


# ------------------------------------------------------------------ (R) the recursion
@lru_cache(maxsize=None)
def a(mu, r):
    """a_mu(r), Lemma lem:ampgeneral(a),(b); only multi-indices with mu_1 <= 1 occur"""
    if sum(mu) == 0:
        return Fr(r[0])
    A = supp(mu)
    if 1 not in A or not connected(A):
        return Fr(0)
    assert mu[0] == 1
    D = E(flip(r, F_of(mu))) - E(r)
    assert D != 0, (mu, r)                  # Theorem thm:classical(b)
    return -B(mu, r) / D


def B(mu, r):
    tot = Fr(0)
    for i, v in enumerate(mu):
        if v:
            m = mu[:i] + (v - 1,) + mu[i + 1:]
            tot += a(m, r) - a(m, flip(r, {i + 1}))
    return tot


def amplitude(nu, s):
    """<s^F|[t^nu] Heff|s> = B_nu(s)/(2 s_1), Lemma lem:ampgeneral(c)"""
    assert E(flip(s, F_of(nu))) == E(s)
    return B(nu, s) / (2 * s[0])


def set_ratio(p, q):
    global X0
    X0 = Fr(p, q)
    a.cache_clear()


# ------------------------------------------------------------------ (P) Case-A sets and pairs
def case_A_sets(q):
    """the Case-A sets for denominator q: (F, runs, lens), from the definition"""
    u = 1 - q % 2
    T = (q - 1 + u) // 2                    # right side of eq:caseAruns
    out = []
    for h in range(1, T + 2):
        z = T - (h - 1 + u)
        if z < 0 or z > h - 1:
            continue
        for lens in itertools.product((1, 2, 3), repeat=h - 1):
            if sum(1 for l in lens if l >= 2) != z:
                continue
            runs, pos = [], 1
            for j in range(h):
                ln = 1 if (j == 0 and u == 0) else 2
                runs.append(tuple(range(pos, pos + ln)))
                pos += ln
                if j < h - 1:
                    pos += lens[j]
            F = tuple(i for R in runs for i in R)
            assert max(F) <= 2 * q - 1
            out.append((F, tuple(runs), lens))
    return out


def pairs(p, q):
    """k = (F, y) -> data, for the ratio p/q (set_ratio must have been called)"""
    u = 1 - q % 2
    L = 2 * q + 1
    out = {}
    for F, runs, lens in case_A_sets(q):
        h = len(runs)
        abar = [R[-1] for R in runs]        # abar_j = max R_j
        ell = abar[-1] + 1
        for y in itertools.product((1, -1), repeat=h):
            if y[0] + 2 * sum(y[1:]) != p:
                continue
            if any(lens[g] == 2 and y[g] != y[g + 1] for g in range(h - 1)):
                continue
            al = {}

            def put(i, v):
                assert i not in al and 1 <= i <= ell
                al[i] = v
            for j in range(h):
                put(abar[j], y[j])
            for j in range(1, h):
                put(runs[j][0] - 1, y[j])
                put(runs[j][0], -y[j])
            if u:
                put(1, -y[0])
            for g in range(h - 1):
                if lens[g] >= 2:
                    put(abar[g] + 1, -y[g])
                if lens[g] == 3:
                    put(abar[g] + 2, -y[g + 1])
            put(ell, -y[h - 1])
            assert sorted(al) == list(range(1, ell + 1))      # every position exactly once
            alpha = tuple(al[i] for i in range(1, ell + 1))
            beta = list(alpha)
            for j in range(h):
                beta[abar[j] - 1] *= -1
            for j in range(1, h):
                beta[runs[j][0] - 2] *= -1
            beta = tuple(beta)
            choices = [[None] if l == 1 else ([abar[g] + 1, abar[g] + 2] if l == 2 else [abar[g] + 2])
                       for g, l in enumerate(lens)]
            nus = []
            for ch in itertools.product(*choices):
                nu = [0] * L
                for i in F:
                    nu[i - 1] = 1
                for w in ch:
                    if w:
                        nu[w - 1] = 2
                nus.append(tuple(nu))
            # amplitudes by (R) at s with walls alpha on [1, l]
            s = config(list(alpha) + [1] * (L - 1 - ell))
            s2 = config(list(alpha) + [-1] * (L - 1 - ell), s1=-1)
            t = flip(s, set(F))
            assert t[0] == -s[0] and walls_of(t)[:ell] == beta and walls_of(t)[ell:] == walls_of(s)[ell:]
            assert E(t) == E(s) and extras(t) - extras(s) == q          # Lemma lem:caseA(b)
            cs = []
            for nu in nus:
                c = amplitude(nu, s)
                assert amplitude(nu, s2) == c                          # Lemma lem:ampgeneral(d)
                cs.append(c)
            out[(F, y)] = dict(alpha=alpha, beta=beta, lens=lens, runs=runs, h=h, ell=ell,
                               z=sum(1 for l in lens if l >= 2), nus=nus, cs=cs,
                               gamma=2 * sum(cs))
    return out


# ------------------------------------------------------------------ (K) |I|, S, kappa
def I_set(al):
    l = len(al)
    A = (None,) + tuple(al)                 # 1-based
    return [i for i in range(2, l - 1) if A[i] != A[i + 1] and A[i - 1] == A[i + 2]]


def I_formula(lens, y, u):                  # Proposition prop:widthA(b)
    n = 0
    for g, lam in enumerate(lens):          # g = 0 is the first inner zero run
        if lam != 2 and y[g] == y[g + 1]:
            n += 1 if (g == 0 and (u == 0 or lam == 1)) else 2
    return n


def path_factors(p, q, y):                  # Lemma lem:pathfactor
    x = Fr(p, q)
    u = 1 - q % 2
    h = len(y)
    pr = []
    if u:
        pr.append((-2 * y[0] - 2 * x, -4 * y[0]))
    for m in range(1, h):
        Y = y[0] + 2 * sum(y[1:m])
        pr.append((2 * Y + 2 * x * (y[m - 1] * y[m] - 2 * m + 2 - u), 4 * x * y[m - 1] * y[m]))
        pr.append((2 * Y - 2 * x * (2 * m - 1 + u), -4 * y[m]))
    assert len(pr) == q - 1
    for D, N in pr:
        assert N != 0 and D != 0 and D - N != 0
    return [N / (D * (D - N)) for D, N in pr]


def analyse(p, q):
    """pairs, S, ||Phi_+||^2, kappa at p/q, with the consistency assertions (C)"""
    set_ratio(p, q)
    u = 1 - q % 2
    ks = pairs(p, q)
    assert any(d['z'] == 0 for d in ks.values())                       # Lemma lem:pathfactor
    den = num = Fr(0)
    for (F, y), d in ks.items():
        I = I_set(d['alpha'])
        d['I'] = I
        assert len(I) == I_formula(d['lens'], y, u)                     # Proposition prop:widthA(b)
        if d['z'] == 0:
            assert len(d['nus']) == 1
            prod = Fr(1)
            for f in path_factors(p, q, y):
                prod *= f
            assert d['cs'][0] == prod                                   # Lemma lem:pathfactor
        g2 = d['gamma'] ** 2 / 2 ** d['ell']
        den += g2
        num += len(I) * g2
    S = []
    for (F, y), d in ks.items():
        h, lens, runs = d['h'], d['lens'], d['runs']
        for j in range(2, h + 1):           # the run R_j = {a, a+1}
            a0 = runs[j - 1][0]
            F2 = tuple(sorted((set(F) - {a0}) | {a0 + 2}))
            inK = (F2, y) in ks
            pred = ((j < h and (lens[j - 2], lens[j - 1]) == (1, 2) and y[j - 2] == y[j - 1])
                    or (j < h and (lens[j - 2], lens[j - 1]) == (2, 3) and y[j - 1] == y[j])
                    or (j == h and lens[h - 2] == 2))
            assert inK == pred, (p, q, F, y, j)                          # Proposition prop:widthA(c)
            if inK:
                kind = 'third' if j == h else ('first' if (lens[j - 2], lens[j - 1]) == (1, 2) else 'second')
                S.append(((F, y), (F2, y), kind))
                num += 2 * d['gamma'] * ks[(F2, y)]['gamma'] / 2 ** ks[(F2, y)]['ell']
    assert den > 0                                                     # Proposition prop:widthA(a)
    return ks, S, den, 1 + num / den


def close(v, approx, digits):               # |v - approx| <= half a unit of the last digit
    return abs(Fr(v) - Fr(approx)) <= Fr(1, 2 * 10 ** digits)


def show(p, q, ks, S, n2, kap):
    print('x0 = %d/%d: %d pairs (F, y)' % (p, q, len(ks)))
    for (F, y), d in sorted(ks.items()):
        print('   F=%-24s y=%-13s alpha=%-12s |I|=%d gamma=%s'
              % (','.join(map(str, F)), ''.join('+' if v > 0 else '-' for v in y),
                 wstr(d['alpha']), len(d['I']), d['gamma']))
    for k, k2, kind in S:
        print('   S: %s -> %s, y=%s (%s kind)' % (k[0], k2[0], k[1], kind))
    print('   ||Phi_+||^2 = %s\n   kappa = %s = %.6f, rms width sqrt(kappa)/(2q) = %.6f'
          % (n2, kap, float(kap), math.sqrt(kap) / (2 * q)))


# ------------------------------------------------------------------ (V) q = 5, 6 and (E1)
print('(V) Lemma lem:phiA and Proposition prop:widths56 (q = 5, 6); (E1) at 3/5')
P = lambda *v: tuple(v)
TABLE = {   # (p, q): {(F, y): (alpha, beta, c_k)}   (Lemma lem:phiA)
    (1, 5): {((1, 3, 4, 6, 7), P(1, 1, -1)): ('++-+-+-+', '----++++', Fr(15625, 5419008)),
             ((1, 3, 4, 6, 7), P(1, -1, 1)): ('+-+-+-+-', '-+++----', Fr(-15625, 442368)),
             ((1, 5, 6), P(-1, 1)): ('-+-+-+-', None, Fr(0))},
    (3, 5): {((1, 3, 4, 6, 7), P(-1, 1, 1)): ('-+-++-+-', '+-------', Fr(46875, 16384)),
             ((1, 4, 5), P(1, 1)): ('+-+-+-', '------', Fr(-715625, 50688)),
             ((1, 5, 6), P(1, 1)): ('+--+-+-', '-------', Fr(-15625, 32768))},
    (1, 6): {((1, 2, 4, 5, 7, 8), P(1, 1, -1)): ('-++-+-+-+', '-----++++', Fr(2187, 439040)),
             ((1, 2, 4, 5, 7, 8), P(1, -1, 1)): ('-+-+-+-+-', '--+++----', Fr(-2187, 56000)),
             ((1, 2, 6, 7), P(-1, 1)): ('+-+-+-+-', None, Fr(0))},
    (5, 6): {((1, 2, 4, 5, 7, 8), P(1, 1, 1)): ('-++-++-+-', '---------', Fr(10935, 704))},
}
FACTORS = {  # (p, q, y): the factors of eq:path in the proof of Lemma lem:phiA
    (1, 5, P(1, 1, -1)): [Fr(5, 24), Fr(-25, 56), Fr(-5, 168), Fr(25, 24)],
    (1, 5, P(1, -1, 1)): [Fr(-5, 24), Fr(-25, 24), Fr(-5, 48), Fr(25, 16)],
    (3, 5, P(-1, 1, 1)): [Fr(-15, 16), Fr(25, 16), Fr(-15, 8), Fr(25, 24)],
    (1, 6, P(1, 1, -1)): [Fr(36, 35), Fr(1, 4), Fr(-9, 16), Fr(-3, 112), Fr(9, 7)],
    (1, 6, P(1, -1, 1)): [Fr(36, 35), Fr(-1, 4), Fr(-9, 8), Fr(-3, 40), Fr(9, 5)],
    (5, 6, P(1, 1, 1)): [Fr(36, 11), Fr(-5, 4), Fr(9, 8), Fr(-15, 8), Fr(9, 5)],
}
I_EXP = {(1, 5): {'++-+-+-+': [2], '+-+-+-+-': []},
         (3, 5): {'-+-++-+-': [3, 5], '+-+-+-': [], '+--+-+-': [3]},
         (1, 6): {'-++-+-+-+': [3], '-+-+-+-+-': []},
         (5, 6): {'-++-++-+-': [3, 4, 6]}}
DOMINANT = {(1, 5): ((1, 3, 4, 6, 7), P(1, -1, 1)), (3, 5): ((1, 4, 5), P(1, 1)),
            (1, 6): ((1, 2, 4, 5, 7, 8), P(1, -1, 1))}
WIDTHS56 = {(1, 5): (Fr(2433, 2417), Fr(590087890625, 30070423248961536), '0.10033'),
            (3, 5): (Fr(457827512, 434252147), Fr(4240743623046875, 336759795744768), '0.10268'),
            (1, 6): (Fr(39666, 39041), Fr(186731892729, 15420489728000000), '0.08400'),
            (5, 6): (Fr(4), Fr(119574225, 63438848), None)}

for (p, q), tab in TABLE.items():
    ks, S, n2, kap = analyse(p, q)
    show(p, q, ks, S, n2, kap)
    assert set(ks) == set(tab)
    for k, (al, be, c) in tab.items():
        d = ks[k]
        assert wstr(d['alpha']) == al and d['gamma'] == 2 * c
        if be is not None:
            assert wstr(d['beta']) == be
            assert d['I'] == I_EXP[(p, q)][al]
    for (pp, qq, y), facs in FACTORS.items():
        if (pp, qq) == (p, q):
            assert path_factors(p, q, y) == facs
            prod = Fr(1)
            for f in facs:
                prod *= f
            Fpath = (1, 3, 4, 6, 7) if q == 5 else (1, 2, 4, 5, 7, 8)
            assert prod == tab[(Fpath, y)][2]
    # the table of (D_j, N_j) in the proof of Lemma lem:phiA, for every y
    x = Fr(p, q)
    for y in itertools.product((1, -1), repeat=3):
        if y[0] + 2 * (y[1] + y[2]) != p:
            continue
        y1, y2, y3 = y
        if q == 5:
            DN = [(2*y1 + 2*x*y1*y2, 4*x*y1*y2), (2*y1 - 2*x, -4*y2),
                  (2*(y1 + 2*y2) + 2*x*(y2*y3 - 2), 4*x*y2*y3), (2*(y1 + 2*y2) - 6*x, -4*y3)]
        else:
            DN = [(-2*y1 - 2*x, -4*y1), (2*y1 + 2*x*(y1*y2 - 1), 4*x*y1*y2), (2*y1 - 4*x, -4*y2),
                  (2*(y1 + 2*y2) + 2*x*(y2*y3 - 3), 4*x*y2*y3), (2*(y1 + 2*y2) - 8*x, -4*y3)]
        assert [N / (D * (D - N)) for D, N in DN] == path_factors(p, q, y)
    kap_exp, n2_exp, dec = WIDTHS56[(p, q)]
    assert kap == kap_exp and n2 == n2_exp
    if dec is not None:
        assert close(math.sqrt(kap) / (2 * q), dec, 5)
        assert abs(math.sqrt(kap) - 1) < 0.03                          # within 3% of 1/(2q)
        dom = max(ks, key=lambda k: ks[k]['gamma'] ** 2 / 2 ** ks[k]['ell'])
        assert dom == DOMINANT[(p, q)] and ks[dom]['I'] == []          # the word B dominates
    if (p, q) == (1, 5):
        cA, cB = TABLE[(1, 5)][((1, 3, 4, 6, 7), P(1, 1, -1))][2], TABLE[(1, 5)][((1, 3, 4, 6, 7), P(1, -1, 1))][2]
        assert cB / cA == Fr(-49, 4) and 1 + cA**2 / (cA**2 + cB**2) == Fr(2433, 2417) == 1 + Fr(16, 2417)
        assert S == []
    if (p, q) == (1, 6):
        cA, cB = TABLE[(1, 6)][((1, 2, 4, 5, 7, 8), P(1, 1, -1))][2], TABLE[(1, 6)][((1, 2, 4, 5, 7, 8), P(1, -1, 1))][2]
        assert cB / cA == Fr(-196, 25) and 1 + cA**2 / (cA**2 + cB**2) == Fr(39666, 39041) == 1 + Fr(625, 39041)
        assert S == []
    if (p, q) == (5, 6):
        assert S == []
    if (p, q) == (3, 5):
        cA, cB, cC = [v[2] for v in TABLE[(3, 5)].values()]
        assert (cA, cB, cC) == tuple(Fr(5**5, 2**15 * 99) * v for v in (2970, -14656, -495))
        nI, dI = 3*2970**2 + 4*14656**2 + 4*495**2 + 4*14656*495, 2970**2 + 4*14656**2 + 2*495**2
        assert (nI, dI) == (915655024, 868504294) and Fr(nI, dI) == kap
        assert kap == (3*cA**2 + 4*cB**2 + 4*cC**2 + 4*cB*cC) / (cA**2 + 4*cB**2 + 2*cC**2)
        assert [(k[0], k2[0], kind) for k, k2, kind in S] == [((1, 4, 5), (1, 5, 6), 'third')]
        # (E1): the three amplitudes with a doubly visited site, separately
        L = 11
        E1 = {multi(L, {1: 1, 3: 2, 5: 1, 6: 1}): Fr(-15625, 32768),
              multi(L, {1: 1, 2: 2, 4: 1, 5: 1}): Fr(-78125, 7392),
              multi(L, {1: 1, 3: 2, 4: 1, 5: 1}): Fr(-1259375, 354816)}
        got = {}
        for k, d in ks.items():
            for nu, c in zip(d['nus'], d['cs']):
                if 2 in nu:
                    got[nu] = c
        assert got == E1
        assert E1[multi(L, {1: 1, 2: 2, 4: 1, 5: 1})] + E1[multi(L, {1: 1, 3: 2, 4: 1, 5: 1})] == Fr(-715625, 50688)
        # the bridge recursion of the proof, at s_1 = +1 with walls (+,-,-,+,-,+,-)
        s = config(list(word('+--+-+-')) + [1] * 3)
        th = lambda i, r: flip(r, {i})                              # theta_i
        e1 = multi(L, {1: 1})
        b1, b2 = multi(L, {1: 1, 3: 1, 5: 1}), multi(L, {1: 1, 3: 1, 5: 1, 6: 1})
        c0, c1 = multi(L, {1: 1, 3: 2}), multi(L, {1: 1, 3: 2, 5: 1})
        nuC = multi(L, {1: 1, 3: 2, 5: 1, 6: 1})
        x = Fr(3, 5)
        sigma, tau = s[0] * s[2], s[2] * s[4]
        eta = s[2] * (s[1] + s[3])
        Ll = 2 * s[0] * s[1]                                            # bond {1,2}
        Lr1 = 2 * (s[3] * s[4] + s[4] * s[5]) + 2 * x * s[4] * s[6]      # bonds {4,5},{5,6},{5,7}
        Lr2 = 2 * (s[3] * s[4] + s[5] * s[6]) + 2 * x * (s[3] * s[5] + s[4] * s[6] + s[5] * s[7])
        assert (sigma, tau, eta, Ll, Lr1, Lr2) == (-1, -1, -2, 2, Fr(-6, 5), Fr(2, 5))
        assert a(e1, s) - a(e1, th(3, s)) == Fr(15, 8) * sigma * s[0]
        assert a(b1, s) == Fr(1125, 2048)
        assert a(b1, s) - a(b1, th(3, s)) == Fr(10625, 18432)
        assert a(c0, s) - a(c0, th(5, s)) == Fr(-3125, 1536)
        assert a(c1, s) == Fr(-134375, 147456)
        assert a(c1, th(6, s)) == Fr(59375, 33792)
        assert a(b2, s) == Fr(28125, 16384)
        assert a(b2, s) - a(b2, th(3, s)) == Fr(1390625, 811008)
        assert a(c1, s) - a(c1, th(6, s)) == Fr(-4328125, 1622016)
        assert B(nuC, s) == Fr(-1546875, 1622016) == Fr(-15625, 16384)
        assert amplitude(nuC, s) == Fr(-15625, 32768)
        print('   (E1) the three amplitudes and the intermediate values of the bridge recursion agree')

# ------------------------------------------------------------------ (V) q = 3, 4, Proposition prop:widths
print('(V) Proposition prop:widths at 1/3, 1/4, 3/4')
for p, q, kap_exp, intf in [(1, 3, 1, Fr(243, 32768)), (1, 4, 1, Fr(16, 18225)), (3, 4, 2, Fr(16, 49))]:
    ks, S, n2, kap = analyse(p, q)
    assert len(ks) == 1 and S == [] and kap == kap_exp and n2 / q == intf
    print('   x0 = %d/%d: kappa = %s, int f = %s' % (p, q, kap, n2 / q))
set_ratio(1, 3)
assert [wstr(d['alpha']) for d in pairs(1, 3).values()] == ['-+-+-']
set_ratio(3, 4)
assert [wstr(d['alpha']) for d in pairs(3, 4).values()] == ['-++-+-']

# ------------------------------------------------------------------ (E2) q = 7, 8, Corollary cor:widths78
print('(E2) Corollary cor:widths78')
SETS = {7: {(1, 3, 4, 6, 7, 9, 10), (1, 3, 4, 7, 8), (1, 3, 4, 8, 9), (1, 4, 5, 7, 8), (1, 5, 6, 8, 9)},
        8: {(1, 2, 4, 5, 7, 8, 10, 11), (1, 2, 4, 5, 8, 9), (1, 2, 4, 5, 9, 10), (1, 2, 5, 6, 8, 9),
            (1, 2, 6, 7, 9, 10)}}
ZEROS = {(1, 7): {((1, 3, 4, 8, 9), P(1, -1, 1)), ((1, 3, 4, 8, 9), P(1, 1, -1)), ((1, 5, 6, 8, 9), P(1, -1, 1))},
         (3, 7): {((1, 5, 6, 8, 9), P(-1, 1, 1))},
         (5, 7): set(),
         (1, 8): {((1, 2, 4, 5, 9, 10), P(1, -1, 1)), ((1, 2, 4, 5, 9, 10), P(1, 1, -1)),
                  ((1, 2, 6, 7, 9, 10), P(1, -1, 1))},
         (3, 8): {((1, 2, 6, 7, 9, 10), P(-1, 1, 1))},
         (5, 8): set(), (7, 8): set()}
SPAIRS = {(1, 7): set(),
          (3, 7): {((1, 3, 4, 7, 8), (1, 3, 4, 8, 9), 'third')},
          (5, 7): {((1, 3, 4, 7, 8), (1, 3, 4, 8, 9), 'third'), ((1, 3, 4, 7, 8), (1, 4, 5, 7, 8), 'first')},
          (1, 8): set(),
          (3, 8): {((1, 2, 4, 5, 8, 9), (1, 2, 4, 5, 9, 10), 'third')},
          (5, 8): {((1, 2, 4, 5, 8, 9), (1, 2, 4, 5, 9, 10), 'third'), ((1, 2, 4, 5, 8, 9), (1, 2, 5, 6, 8, 9), 'first')},
          (7, 8): set()}
Q78 = {  # kappa, kappa ~, sqrt(kappa)/(2q) ~, ||Phi_+||_2^2
    (1, 7): (Fr(1281417778494680, 1278661971757451), '1.00216', '0.07151',
             Fr(42493684529404483836445847051, 19187451126978825322857297346560000)),
    (3, 7): (Fr(421021809475757403, 436887262130055881), '0.96369', '0.07012',
             Fr(14519044049111219385903289873481, 51057388331176547233824768000000)),
    (5, 7): (Fr(88308953978952, 30574433810801), '2.88833', '0.12139',
             Fr(1016078036039210949996060401, 116242662239934000345907200)),
    (1, 8): (Fr(73077437643827121651052, 72444646482945479825559), '1.00873', '0.06277',
             Fr(25321239210167013151188451328, 84638104376439483104794929291796875)),
    (3, 8): (Fr(218951531530917, 222365330038439), '0.98465', '0.06202',
             Fr(33309564044340887552, 6579714002257880859375)),
    (5, 8): (Fr(42830797734673153817, 15753353287824722161), '2.71884', '0.10306',
             Fr(16518588177134095864692736, 568994466359415080009025)),
    (7, 8): (Fr(6), None, '0.15309', Fr(2517630976, 922640625)),
}
for q in (7, 8):
    assert set(F for F, runs, lens in case_A_sets(q)) == SETS[q]
    assert all(sum(1 for l in lens if l >= 2) <= 1 for F, runs, lens in case_A_sets(q))   # z <= 1
for (p, q), (kap_exp, kdec, wdec, n2_exp) in Q78.items():
    ks, S, n2, kap = analyse(p, q)
    show(p, q, ks, S, n2, kap)
    zeros = {k for k, d in ks.items() if d['gamma'] == 0}
    assert zeros == ZEROS[(p, q)]
    for (F, y) in zeros:                    # bridges: a zero run of length three with y_g != y_{g+1}
        d = ks[(F, y)]
        g = d['lens'].index(3)
        assert d['z'] == 1 and y[g] != y[g + 1]
    for (F, y), d in ks.items():            # and every such bridge is a zero
        if 3 in d['lens']:
            g = d['lens'].index(3)
            assert (y[g] != y[g + 1]) == ((F, y) in zeros)
    assert {(k[0], k2[0], kind) for k, k2, kind in S} == SPAIRS[(p, q)]
    assert kap == kap_exp and n2 == n2_exp
    if kdec is not None:
        assert close(kap, kdec, 5)
    assert close(math.sqrt(kap) / (2 * q), wdec, 5)
    if p == 3:
        assert kap < 1                      # kappa < 1 at 3/7 and 3/8
        (k, k2, kind), = S
        assert ks[k]['gamma'] * ks[k2]['gamma'] < 0

# ------------------------------------------------------------------ (V) Corollary cor:widthfamily
print('(V) Corollary cor:widthfamily: kappa = q - 2 at (q-1)/q')
for q in (4, 6, 8, 10):
    ks, S, n2, kap = analyse(q - 1, q)
    assert len(ks) == 1 and S == [] and kap == q - 2
    print('   q = %d: kappa = %s' % (q, kap))

print('all checks passed (%.1f s)' % (time.time() - T_START))
sys.exit(0)
