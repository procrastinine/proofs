"""Exact moments mu_{2k} = ||ad_R^k Z_1||_2^2, k = 1..8, of Lemma 6.12 of the
manuscript "Which couplings let the first Ising spin flip resonantly?"
(problems/edge-spin-resonances/manuscript).  This program accompanies the paper as an
ancillary file.

Dependencies: Python 3 and numpy.  Run:  python3 -I edge_moments.py
(about 15 s, almost all in the dense cross-check; peak memory about 0.7 GB,
set by the dense check at L = 12).  It must end with "all eight moments
agree with Lemma 6.12" and exit with status 0.

All arithmetic is on integers: numpy int64 arrays, with an overflow assert
before every step and every sum of squares, and Python integers and
fractions.Fraction for the totals.  No floating point is used except in the
timing and memory report.

DEFINITIONS (Section 6, J_2 = J).  On the open chain {1,...,L} the zero-cost
flips are R = sum_j R_j, R_j = X_j a_j, where a_j(s) = 1 if flipping s_j does
not change the classical energy of h_*, i.e. if sum_{k in N(j)} s_k = 0 with
N(j) = {k in [1,L]: 1 <= |k-j| <= 2}, and a_j(s) = 0 otherwise.  An operator
T is stored by its flip-mask entries T_A(s) = <s^A|T|s>, and
||T||_2^2 = 2^{-L} sum_{A,s} |T_A(s)|^2 (eq. (hsmask) of the manuscript).

THE RECURSION (proof of Lemma 6.12).
f^(0)_{empty}(s) = s_1, and for k >= 1, summed over masks A and sites j,
    f^(k)_{A xor {j}}(s) += a_j(s^A) f^(k-1)_A(s) - a_j(s) f^(k-1)_A(s^j),
which is [R_j, T]_{A xor {j}}(s) by eq. (ops).  By induction f^(k) = ad_R^k Z_1
has masks in [1, 2k-1] and depends only on the spins in [1, 2k+1], and only
j <= 2k-1 contribute to the step k-1 -> k: for j >= 2k, R_j commutes with
f^(k-1), since f^(k-1) does not depend on s_j and its masks [1, 2k-3] miss
N(j).  For every L >= 2k+1 the a_j with j <= 2k-1 have their interior form
(N(j) has four elements for 3 <= j <= 2k-1 <= L-2; N(1) = {2,3}; R_2 = 0 since
|N(2)| = 3), so the recursion and the normalized sum are the same for all
L >= 2k+1.  The program therefore runs step k on n = 2k+1 spins with these
a_j and returns mu_{2k} = 2^{-n} sum_{A,s} f^(k)_A(s)^2, which is the moment
of every chain with L >= 2k+1, hence also of the infinite chain.

STREAMING.  f^(1), ..., f^(7) are stored (f^(7) has 140 masks on 15 spins).  For
k = 8 (17 spins) f^(8) is never stored: each target mask B is assembled from
the terms with A = B xor {j}, its sum of squares is added to the total, and
the array is discarded.

DENSE CROSS-CHECK (k <= 5).  Independently of the a_j formula, the program
builds R on the finite chains L = 11 and L = 12 directly from its definition
R = P V: <s^i|R|s> = 1 exactly when E_*(s^i) = E_*(s), with
E_*(s) = -sum_i s_i s_{i+1} - sum_i s_i s_{i+2} computed on all 2^L
configurations, boundary sites included.  It applies ad_R five times to the
full 2^L x 2^L integer matrix of Z_1 and evaluates 2^{-L} tr(T^T T).  Both
lengths satisfy L >= 2k+1 = 11 for k <= 5, so by the support argument above
these finite-chain values equal the L-independent moments; agreement at
L = 11 and L = 12 also checks that independence.
"""
import resource
import sys
import time
from fractions import Fraction

import numpy as np

EXPECTED = [Fraction(2), Fraction(19, 2), Fraction(491, 8), Fraction(16363, 32),
            Fraction(701775, 128), Fraction(39186671, 512),
            Fraction(2855415547, 2048), Fraction(267787956563, 8192)]
KMAX = 8
LIMIT = 2**62          # bound on |entries| that keeps int64 sums exact


def spins(n):
    """sigma[i] = s_{i+1} as an int64 array of shape (2,)*n (index 0 -> +1)."""
    out = []
    for i in range(n):
        shape = [1] * n
        shape[i] = 2
        out.append(np.array([1, -1], dtype=np.int64).reshape(shape))
    return out


def zero_cost(n):
    """a_j (j = 1..n-2) on n spins, interior form, shape (2,)*n."""
    sig = spins(n)
    full = (2,) * n
    a = {}
    for j in range(1, n - 1):
        nb = [k for k in (j - 2, j - 1, j + 1, j + 2) if 1 <= k]
        total = sum(sig[k - 1] for k in nb)
        a[j] = np.broadcast_to((total == 0).astype(np.int64), full)
    return a


def axes_of(mask):
    return tuple(i for i in range(mask.bit_length()) if mask >> i & 1)


def sum_squares(x):
    """Exact sum of x**2 for an int64 array with |x| < 2^31."""
    m = int(np.abs(x).max()) if x.size else 0
    assert m < 2**31
    sq = x * x                                   # each < 2^62
    hi, lo = sq >> 31, sq & (2**31 - 1)          # each < 2^31; sums < 2^48
    return (int(hi.sum()) << 31) + int(lo.sum())


def step_targets(prev, k):
    """The sites j and the target masks B = A xor {j} of step k."""
    sites = [j for j in range(1, 2 * k) if j != 2]
    targets = set()
    for A in prev:
        for j in sites:
            targets.add(A ^ (1 << (j - 1)))
    return sites, sorted(targets)


def step(prev, k, store):
    """Apply ad_R to f^(k-1) (dict mask -> array on 2k-1 spins).

    Returns (f^(k) as a dict on 2k+1 spins, or None if store is False,
    sum over masks and configurations of the squared entries, max |entry|).
    """
    n = 2 * k + 1
    a = zero_cost(n)
    mprev = max(int(np.abs(v).max()) for v in prev.values())
    assert 2 * (2 * k - 1) * mprev < LIMIT       # no int64 overflow below
    sites, targets = step_targets(prev, k)
    pad = (1, 1)                                  # broadcast 2k-1 -> 2k+1 spins
    out, total, mmax = {}, 0, 0
    for B in targets:
        acc = None
        for j in sites:
            A = B ^ (1 << (j - 1))
            F = prev.get(A)
            if F is None:
                continue
            F = F.reshape(F.shape + pad)
            aj = a[j]
            flipped = np.flip(aj, axis=axes_of(A)) if A else aj
            term = flipped * F - aj * np.flip(F, axis=j - 1)
            acc = term if acc is None else acc + term
        if acc is None or not acc.any():
            continue
        mmax = max(mmax, int(np.abs(acc).max()))
        total += sum_squares(acc)
        if store:
            out[B] = acc
    return (out if store else None), total, mmax


def recursion_moments():
    f = {0: spins(1)[0]}                          # f^(0) = Z_1 on one spin
    moments = []
    for k in range(1, KMAX + 1):
        store = k < KMAX
        f_new, total, mmax = step(f, k, store)
        mu = Fraction(total, 2**(2 * k + 1))
        count = len(f_new) if store else "streamed"
        print(f"k={k}: masks {count}, max|entry| {mmax}, mu_{2*k} = {mu}")
        moments.append(mu)
        if store:
            f = f_new
    return moments


def dense_moments(L, kmax):
    """mu_2..mu_{2 kmax} on the finite chain of length L, from R = P V."""
    N = 2**L
    idx = np.arange(N, dtype=np.int64)
    s = 1 - 2 * ((idx[:, None] >> np.arange(L)) & 1)        # s[c, i] = s_{i+1}
    E = -(s[:, :-1] * s[:, 1:]).sum(1) - (s[:, :-2] * s[:, 2:]).sum(1)
    flips = []
    for i in range(L):
        perm = idx ^ (1 << i)
        c = (E[perm] == E).astype(np.int64)                  # <s^i|R|s> = c(s)
        flips.append((perm, c))
    T = np.diag(s[:, 0]).astype(np.int64)                    # Z_1
    out = []
    for k in range(1, kmax + 1):
        m = int(np.abs(T).max())
        assert 2 * L * m < LIMIT
        new = np.zeros_like(T)
        for perm, c in flips:
            # (R_i T)[r, col] = c(r^i) T[r^i, col]; (T R_i)[r, col] = T[r, col^i] c(col)
            new += c[perm][:, None] * T[perm, :]
            new -= T[:, perm] * c[None, :]
        T = new
        out.append(Fraction(sum_squares(T), N))
    return out


def main():
    t0 = time.perf_counter()
    moments = recursion_moments()
    t1 = time.perf_counter()
    for mu, ex in zip(moments, EXPECTED):
        assert mu == ex, (mu, ex)
    print("recursion: mu_2, ..., mu_16 equal the values of Lemma 6.12")
    for L in (11, 12):
        dense = dense_moments(L, 5)
        print(f"dense, L={L}:", ", ".join(str(m) for m in dense))
        assert dense == moments[:5] == EXPECTED[:5]
    print("dense cross-check (k <= 5, L = 11, 12) agrees")
    t2 = time.perf_counter()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mb = rss / 2**20 if sys.platform == "darwin" else rss / 2**10
    print(f"time: recursion {t1 - t0:.1f} s, dense check {t2 - t1:.1f} s; "
          f"peak memory {rss_mb:.0f} MB")
    print("all eight moments agree with Lemma 6.12")


if __name__ == "__main__":
    main()
