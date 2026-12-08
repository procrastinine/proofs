"""Exact even moments m_{2R} = int omega^{2R} d mu_k(omega), 2R <= DEG (default 8), of the spectral measure of tau_k.

tau_k(u) = (1/4) det[(1/4) e^{uA} + (3/4) e^{uA_c}]_{S^c,S^c}   (manuscript Lemma taueven(a)),
A the real antisymmetric path generator on k+1 sites, A_c the same with the bond (1,2) removed,
S^c = {3,...,k+1}.  By Lemma taueven(b), tau_k(u) = int cos(u omega) d mu_k(omega) with mu_k >= 0, so
m_{2R} = (-1)^R tau_k^{(2R)}(0), and sup_u |tau_k^{(j)}(u)| <= int |omega|^j d mu_k.

Computation: exact rational arithmetic (fractions.Fraction).  X(u) = sum_{p=1}^{DEG} u^p X_p with
X_p = [((1/4)A^p + (3/4)A_c^p)/p!]_{S^c,S^c}; log det(I+X) = sum_{m=1}^{DEG} (-1)^{m+1} tr(X^m)/m mod u^{DEG+1};
tau_k = (1/4) exp(log det) mod u^{DEG+1}.  Usage: python moments_exact.py K [K2 ...]
"""
import sys
from fractions import Fraction as Fr
from math import factorial

DEG = int(__import__('os').environ.get('MOMENT_DEG', '8'))   # even; moments up to m_DEG


def gen(n, cut):
    a = {}
    for i in range(n - 1):
        if cut and i == 0:
            continue
        a[(i + 1, i)] = Fr(1)
        a[(i, i + 1)] = Fr(-1)
    return a


def mul(a, b):
    # sparse matrix product, dict (i,j)->Fraction
    rows = {}
    for (i, j), v in b.items():
        rows.setdefault(i, []).append((j, v))
    out = {}
    for (i, l), v in a.items():
        for (j, w) in rows.get(l, ()):
            out[(i, j)] = out.get((i, j), 0) + v * w
    return {key: val for key, val in out.items() if val != 0}


def moments(k):
    n = k + 1
    A, Ac = gen(n, False), gen(n, True)
    Ap, Acp = {0: {(i, i): Fr(1) for i in range(n)}}, {0: {(i, i): Fr(1) for i in range(n)}}
    for p in range(1, DEG + 1):
        Ap[p] = mul(Ap[p - 1], A)
        Acp[p] = mul(Acp[p - 1], Ac)
    keep = set(range(2, n))     # S^c in 0-based indices
    X = {}
    for p in range(1, DEG + 1):
        m = {}
        for (i, j), v in Ap[p].items():
            if i in keep and j in keep:
                m[(i, j)] = m.get((i, j), 0) + Fr(1, 4) * v / factorial(p)
        for (i, j), v in Acp[p].items():
            if i in keep and j in keep:
                m[(i, j)] = m.get((i, j), 0) + Fr(3, 4) * v / factorial(p)
        X[p] = {key: val for key, val in m.items() if val != 0}
    # polynomial matrices: dict degree -> sparse matrix
    def pmul(P, Q):
        R = {}
        for dp, mp in P.items():
            for dq, mq in Q.items():
                if dp + dq <= DEG:
                    prod = mul(mp, mq)
                    acc = R.setdefault(dp + dq, {})
                    for key, val in prod.items():
                        acc[key] = acc.get(key, 0) + val
        return R
    logdet = [Fr(0)] * (DEG + 1)
    P = dict(X)
    for m in range(1, DEG + 1):
        for d, mat in P.items():
            tr = sum((v for (i, j), v in mat.items() if i == j), Fr(0))
            logdet[d] += Fr((-1) ** (m + 1), m) * tr
        if m < DEG:
            P = pmul(P, X)
    # exp of power series with zero constant term
    ex = [Fr(0)] * (DEG + 1)
    ex[0] = Fr(1)
    term = [Fr(1)] + [Fr(0)] * DEG
    for j in range(1, DEG + 1):
        new = [Fr(0)] * (DEG + 1)
        for a in range(DEG + 1):
            if term[a] == 0:
                continue
            for b in range(1, DEG + 1 - a):
                new[a + b] += term[a] * logdet[b]
        term = [x / j for x in new]
        ex = [x + y for x, y in zip(ex, term)]
    tau = [x / 4 for x in ex]
    assert all(tau[d] == 0 for d in range(1, DEG + 1, 2)), "odd Taylor coefficients must vanish (tau_k even)"
    m = {2 * R: (-1) ** R * factorial(2 * R) * tau[2 * R] for R in range(0, DEG // 2 + 1)}
    return m


if __name__ == "__main__":
    ks = [int(x) for x in sys.argv[1:]] or [12, 20]
    for k in ks:
        m = moments(k)
        print("k=%d  " % k + "  ".join("m%d=%s" % (r, m[r]) for r in sorted(m)))
        assert m[0] == Fr(1, 4) and m[2] == Fr(1, 4) and m[4] == Fr(9, 16)
