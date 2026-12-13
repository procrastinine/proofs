"""Exact trace algebra for the mixed Taylor coefficients of the Brownian covariance.

A word is a tuple of positive indices labeling the coefficients V_j of
the based unitary loop V(x) = 1 + V_1 x + ... . Index -1 denotes one
occurrence of a Lie algebra basis vector. Products of traces use tr(1)=1.
D = 1/d^2 is an indeterminate throughout. No sampling or floating point.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

E = -1
Z = 1
T = 2
half = Fraction(1, 2)


@lru_cache(maxsize=65536)
def cyclic(w):
    return min(w[j:] + w[:j] for j in range(len(w))) if w else ()


def put(out, coef, power, word, traces):
    """Canonicalize scalar trace factors, dropping tr(V_1) = tr(E) = 0."""
    if (Z,) in traces or (E,) in traces or not coef:
        return
    loops = tuple(sorted(cyclic(t) for t in traces if t))
    out[power, word, loops] += coef


def contract(out, coef, power, word, traces):
    """Contract a pair of E's in the basis orthonormal for -d Tr(XY)."""
    rest = tuple(t for t in traces if E not in t)
    if rest != traces:
        marked = [t for t in traces if E in t]
        t = marked[0]
        i = t.index(E)
        t = t[i+1:] + t[:i]
        if E in t:  # tr(E A E B)
            j = t.index(E)
            put(out, -coef, power, word, rest+(t[:j], t[j+1:]))
            put(out, coef, power+1, word, rest+(t[:j]+t[j+1:],))
        elif E in word:  # A E B tr(E C)
            j = word.index(E)
            put(out, -coef, power+1, word[:j]+t+word[j+1:], rest)
            put(out, coef, power+1, word[:j]+word[j+1:], rest+(t,))
        else:  # tr(E A) tr(E B)
            u = marked[1]
            j = u.index(E)
            u = u[j+1:] + u[:j]
            put(out, -coef, power+1, word, rest+(t+u,))
            put(out, coef, power+1, word, rest+(t, u))
    else:
        i = word.index(E)
        j = word.index(E, i+1)
        put(out, -coef, power, word[:i]+word[j+1:], rest+(word[i+1:j],))
        put(out, coef, power+1, word[:i]+word[i+1:j]+word[j+1:], rest)


@lru_cache(None)
def noise(j, up):
    if up:
        return ((1, (E, j+1)), (-1, (j+1, E)), (-1, (j, E, Z)), (1, (j, Z, E)))
    return ((1, (E, j-1) if j > 1 else (E,)),)


def drift(j, up):
    # Drift terms of homogeneous degree 2 higher/lower.
    # Format (coefficient, power of D, replacement, appended traces).
    if up:
        yield 1, 0, (Z, j+1), ()
        yield -1, 0, (j+1, Z), ()
        yield 1, 0, (Z,), ((j+1,),)
        yield -1, 0, (), ((j+1, Z),)
        yield -1, 0, (j+2,), ()
        yield 1, 0, (), ((j+2,),)
        yield 1, 0, (j, T), ()
        yield 1, 0, (j,), ((T,),)
    elif j >= 2:
        repl = (j-2,) if j > 2 else ()
        yield -half, 0, repl, ()
        yield half, 1, repl, ()


def action(p, up, max_degree=None):
    """Apply L+1 (up) or H+1 (down) to an equivariant matrix polynomial."""
    out = defaultdict(int)
    for (power, w, loops), coef in p.items():
        if not coef:
            continue
        words = (w,)+loops
        degree = sum(map(sum, words))
        if up and max_degree is not None and degree+1 > max_degree:
            continue
        two = (not up or max_degree is None or degree+2 <= max_degree)
        sites = [(i, j, m) for i, t in enumerate(words) for j, m in enumerate(t)]
        if up:
            put(out, coef, power, (Z,)+w, loops)
            put(out, -coef, power, w+(Z,), loops)
        for pos, (i, j, m) in enumerate(sites):
            t = words[i]
            if two:
                for c, a, repl, added in drift(m, up):
                    z = t[:j]+repl+t[j+1:]
                    ww = words[:i]+(z,)+words[i+1:]
                    put(out, c*coef, power+a, ww[0], ww[1:]+added)
            for c, repl in noise(m, up):
                z = t[:j]+repl+t[j+1:]
                ww = words[:i]+(z,)+words[i+1:]
                contract(out, c*coef, power, (E,)+ww[0], ww[1:])
                contract(out, -c*coef, power, ww[0]+(E,), ww[1:])
                if two:
                    for l, k, n in sites[:pos]:
                        for cc, r in noise(n, up):
                            z2 = ww[l][:k]+r+ww[l][k+1:]
                            w2 = ww[:l]+(z2,)+ww[l+1:]
                            contract(out, c*cc*coef, power, w2[0], w2[1:])
    return {k: v for k, v in out.items() if v}



def row(n):
    p = {(0, (Z,), ()): 1}
    for k in range(n):
        p = action(p, True)
    answer = []
    for m in range(2*n+1):
        coefficient = {a: c for (a, w, loops), c in p.items() if w == (Z,) and not loops}
        answer.append(coefficient)
        p = action(p, False)
    assert not p
    return answer


def table(order):
    """Return the polynomials a[m,n] indexed by n, m and the power of D."""
    results = []
    for n in range(order+1):
        line = row(n)
        for m in range(n):
            assert line[m] == (results[m][n] if n <= 2*m else {}), (n, m, line[m], results[m])
        results.append(line)
        print("n =", n, flush=True)
        for m, values in enumerate(line):
            terms = [str(c) + (" D" if p else "") + ("^" + str(p) if p > 1 else "")
                     for p, c in sorted(values.items())]
            polynomial = " + ".join(terms).replace("+ -", "- ") if terms else "0"
            print(f"  a[{m},{n}] = {polynomial}", flush=True)
    return results


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 2:
        raise SystemExit("usage: python jet_algebra.py [order]")
    print("D = 1/d^2")
    values = table(int(sys.argv[1]) if len(sys.argv) > 1 else 2)
    reference = [
        [{0: 1}],
        [{}, {0: -1}, {0: 2}],
        [{}, {0: 2}, {0: 11}, {0: -18, 1: -24}, {0: 6, 1: 24}],
    ]
    for got, expected in zip(values, reference):
        assert got == expected

