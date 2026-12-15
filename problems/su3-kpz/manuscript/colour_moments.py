"""Exact inequalities for the spin moment ratios, using only the standard library.

Compile tagged_trace.cpp, then run
    ./tagged_trace 10 > moments.txt
    python3 colour_moments.py moments.txt

The input contains derivatives of the spin correlations before division by
the factorial. A univariate polynomial is a tuple of integers in ascending
powers of z = 1/d^2. A pencil is a list of such polynomials in ascending
powers of s. For two colour numbers, a dictionary maps exponents of z and
w = 1/e^2 to coefficients. All the sign tests apply on the whole interval
or square, without substituting any particular colour numbers.
"""
import argparse
import math
from collections import defaultdict
from functools import lru_cache


def poly(values):
    v = list(values)
    while len(v) > 1 and not v[-1]:
        v.pop()
    return tuple(v) or (0,)


def add(a, b):
    v = list(a) + [0] * max(0, len(b) - len(a))
    for i, c in enumerate(b):
        v[i] += c
    return poly(v)


def scale(n, a):
    return poly(n * x for x in a)


def product(*args):
    a = (1,)
    for b in args:
        v = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                v[i + j] += x * y
        a = poly(v)
    return a


def derivative(a):
    return poly(i * a[i] for i in range(1, len(a)))


def det(rows):
    """Laplace expansion in the last row, reusing minors."""
    @lru_cache(None)
    def top(cols):
        if not cols:
            return (1,)
        i = len(cols) - 1
        result = (0,)
        for j, k in enumerate(cols):
            term = product(rows[i][k], top(cols[:j] + cols[j + 1:]))
            result = add(result, scale((-1)**(i + j), term))
        return result
    return top(tuple(range(len(rows))))


def positive(a):
    """Test every coefficient of (4+4y)^k a(y/(4+4y)), k = deg a."""
    k = len(a) - 1
    return all(sum(a[i] * 4**(k-i) * math.comb(k-i, j-i) for i in range(j+1)) > 0
               for j in range(k+1))


def read_derivatives(path):
    data = {}
    with open(path) as stream:
        for line in stream:
            order, x, *v = map(int, line.split())
            if order < 2 or order % 2 or len(v) != 1 + order//2 or not 0 <= x <= order:
                raise ValueError("invalid row")
            group = data.setdefault(order//2 - 1, {})
            if x in group:
                raise ValueError("duplicate row")
            group[x] = poly(v)
    if not data or set(data) != set(range(len(data))):
        raise ValueError("derivative orders must be consecutive starting at two")
    for j, rows in data.items():
        if set(rows) != set(range(2*j + 3)):
            raise ValueError("incomplete list of displacements")
        mass = rows[0]
        for x in range(1, len(rows)):
            mass = add(mass, scale(2, rows[x]))
        if mass != (0,):
            raise ValueError("total charge was not conserved")
    return data


def moments(data, order):
    result = []
    for j in range(len(data)):
        v = (0,)
        for x, row in data[j].items():
            v = add(v, scale(x**order, row))
        # Reflection doubles the positive part. Divide the derivative by 4.
        if any(t % 2 for t in v):
            raise ValueError("nonintegral moment")
        result.append(poly((-1)**j * (t//2) for t in v))
    return result


def resolvent(u, n, s):
    """Numerator and denominator of v^T (G+sH)^(-1) v at integer s."""
    g = [[add(u[i+j+1], scale(s, u[i+j])) for j in range(n)] for i in range(n)]
    bordered = [[(0,)] + u[:n]] + [[u[i]] + row for i, row in enumerate(g)]
    return scale(-1, det(bordered)), det(g)


def forms(u, n):
    h = [[u[i+j] for j in range(n)] for i in range(n)]
    # M = m/h0 and L = l/g0 by the adjugate and the Schur complement.
    m, h0 = det([row[1:] for row in h[1:]]), det(h)
    l, g0 = resolvent(u, n, 0)
    if not all(positive(v) for v in (m, h0, l, g0)):
        raise ArithmeticError("positive determinant test inconclusive")
    return m, h0, l, g0


def ratio(local, total, n):
    m1, h1, l1, g1 = forms(local, n)
    m2, h2, l2, g2 = forms(total, n)
    return (product(l2, m1, m1, h2, h2, g1, g1, g1, g1),
            product(g2, h1, h1, m2, m2, l1, l1, l1, l1))


def log_slope(a, b):
    return (add(product(derivative(a), b), scale(-1, product(a, derivative(b)))),
            product(a, b))


def pencil(u, n):
    """Interpolate at s=0,...,n, multiplying both determinants by n!."""
    def interpolate(values, degree):
        result = [(0,)] * (n+1)
        for i, value in enumerate(values):
            basis = product(*[(-k, 1) for k in range(n+1) if k != i])
            for j, t in enumerate(basis):
                factor = t * (-1)**(n-i) * math.comb(n, i)
                result[j] = add(result[j], scale(factor, value))
        if any(v != (0,) for v in result[degree+1:]):
            raise ArithmeticError("unexpected determinant degree")
        if not all(positive(v) for v in result[:degree+1]):
            raise ArithmeticError("determinant coefficient sign inconclusive")
        return result[:degree+1]

    num, den = zip(*(resolvent(u, n, i) for i in range(n+1)))
    return interpolate(num, n-1), interpolate(den, n)


def multiply_pencils(*args):
    result = [(1,)]
    for b in args:
        out = [(0,)] * (len(result) + len(b) - 1)
        for i, p in enumerate(result):
            for j, q in enumerate(b):
                out[i+j] = add(out[i+j], product(p, q))
        result = out
    return result


def pair_coefficients(local, total, n):
    """Coefficients of P(z,w;s) with one common positive scaling."""
    n1, d1 = pencil(local, n)
    n2, d2 = pencil(total, n)
    left = multiply_pencils(n2, d1, d1)
    right = multiply_pencils(d2, n1, n1)
    result = [defaultdict(int) for _ in range(len(left) + len(right) - 1)]
    for i, p in enumerate(left):
        for j, q in enumerate(right):
            for a, x in enumerate(p):
                for b, y in enumerate(q):
                    result[i+j][a, b] += x * y
    return [{k: v for k, v in row.items() if v} for row in result]


def minor(p, q):
    """Divide p(z,w) q(w,z) - p(w,z) q(z,w) by z-w exactly."""
    raw = defaultdict(int)
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            raw[i+l, j+k] += a*b
            raw[j+k, i+l] -= a*b
    out = defaultdict(int)
    for (i, j), v in raw.items():
        if i > j and v:
            for h in range(i-j):
                out[i-1-h, j+h] += v
    return {k: v for k, v in out.items() if v}


def positive_square(p):
    """Apply the interval test in each variable, including the boundary."""
    if not p:
        return False
    degree = max(max(k) for k in p)

    def transform(a):
        out = defaultdict(int)
        for (i, j), v in a.items():
            for k in range(i, degree+1):
                out[j, k] += v * math.comb(degree-i, k-i) * 4**(degree-i)
        return out

    q = transform(transform(p))
    return all(q[i, j] > 0 for i in range(degree+1) for j in range(degree+1))


def check_order(local, total, n):
    rows = pair_coefficients(local, total, n)
    degree = 6*n - 3
    if len(rows) != degree + 1:
        raise ArithmeticError("unexpected product degree")
    for k, (a, b) in enumerate(zip(rows, rows[1:])):
        p = minor(a, b)
        if k <= degree - 5:
            if not positive_square(p):
                raise ArithmeticError(f"n={n}, k={k}: minor sign inconclusive")
        elif p:
            raise ArithmeticError(f"n={n}, k={k}: expected zero minor")
    print(f"n={n}: strict coefficient comparisons k=0,...,{degree-5}, then four equalities")


def check_eighteen(local, total):
    """Only the M factors change in passing from order 16 to order 18."""
    def growth(u):
        a, b, _, _ = forms(u, 5)
        c, d, _, _ = forms(u, 4)
        return product(a, d), product(b, c)

    a, b = growth(local)
    c, d = growth(total)
    u, v = log_slope(product(a, a, d, d), product(b, b, c, c))
    if not (positive(add(scale(1000, u), scale(5, v))) and
            positive(add(scale(-3, v), scale(-1000, u)))):
        raise ArithmeticError("order 18 sign inconclusive")
    print("order 16 to 18: -5/1000 < change of log slope < -3/1000")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file")
    args = parser.parse_args()
    data = read_derivatives(args.file)
    if len(data) < 6:
        parser.error("at least twelve time derivatives are needed")
    local, total = (moments(data, order) for order in (1, 2))
    print("Moments for spatial order 1", local)
    print("Moments for spatial order 2", total)
    bounds = {3: (4, 6), 4: (10, 11), 5: (13, 14)}
    for n in range(3, min(5, len(data)//2) + 1):
        a, b = ratio(local, total, n)
        u, v = log_slope(a, b)
        lower, upper = bounds[n]
        if not (positive(add(scale(100, u), scale(-lower, v))) and
                positive(add(scale(upper, v), scale(-100, u)))):
            raise ArithmeticError(f"n={n}: logarithmic derivative test inconclusive")
        print(f"n={n}: {lower}/100 < d(log R)/dz < {upper}/100 on [0,1/4]")
        check_order(local, total, n)
    if len(data) >= 10:
        check_eighteen(local, total)


if __name__ == "__main__":
    main()
