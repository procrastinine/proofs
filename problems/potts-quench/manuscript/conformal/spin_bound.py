"""Check the spin-chain energy bound in exact arithmetic.

Run with Python 3. The basis of one site consists of the degree m
monomials divided by sqrt(m!), ordered by increasing first exponent.
All three-site operators commute with total spin. Each multiplet has
a vector at the smallest nonnegative magnetic weight.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb, lcm, prod


def add_column(result, key, value):
    if value:
        result[key] = result.get(key, 0) + value


def casimir(m, state):
    """Give the two-site total Casimir on one pair of monomials."""
    a, b = state
    diagonal = Q(m * (m + 2) + (2 * a - m) * (2 * b - m), 2)
    column = {(a, b): diagonal}
    add_column(column, (a + 1, b - 1), (m - a) * b)
    add_column(column, (a - 1, b + 1), a * (m - b))
    return column


def bond(m):
    """Interpolate h on total spin 0,...,m by spectral projection."""
    pairs = list(product(range(m + 1), repeat=2))
    spectrum = [j * (j + 1) for j in range(m + 1)]
    columns = {}
    for pair in pairs:
        result = {}
        for j in range(m):
            energy = -2 * sum(Q(1, k) for k in range(j + 1, m + 1))
            state = {pair: energy}
            for x in spectrum:
                if x == spectrum[j]:
                    continue
                tmp = {}
                for key, value in state.items():
                    factor = value / (spectrum[j] - x)
                    add_column(tmp, key, -x * factor)
                    for p, c in casimir(m, key).items():
                        add_column(tmp, p, c * factor)
                state = tmp
            for dest, value in state.items():
                add_column(result, dest, value)
        columns[pair] = result
    return columns


def positive_definite(matrix):
    """Sylvester's criterion with fraction-free symmetric elimination."""
    n = len(matrix)
    if any(matrix[i][j] != matrix[j][i] for i in range(n) for j in range(i)):
        raise ArithmeticError("The Gram form is not symmetric")
    denominator = lcm(*(x.denominator for row in matrix for x in row))
    a = [[int(x * denominator) for x in row] for row in matrix]
    previous = 1
    for k in range(n):
        pivot = a[k][k]
        if pivot <= 0:
            raise ArithmeticError(f"Minor {k + 1} is nonpositive")
        for i in range(k + 1, n):
            for j in range(i, n):
                numerator = pivot * a[i][j] - a[k][i] * a[k][j]
                a[i][j], remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError("Inexact division")
        previous = pivot
    return n


def check(m, length, cutoff):
    """Test cutoff I minus the mean of the translated double commutators."""
    h = bond(m)
    basis = [w for w in product(range(m + 1), repeat=length)
             if sum(w) == (m * length + 1) // 2]
    index = {w: i for i, w in enumerate(basis)}
    gram = [Q(1, prod(comb(m, j) for j in w)) for w in basis]

    def apply(site, vector):
        result = {}
        for word, coefficient in vector.items():
            for pair, x in h[word[site:site + 2]].items():
                new = word[:site] + pair + word[site + 2:]
                add_column(result, new, coefficient * x)
        return result

    def difference(x, y):
        z = x.copy()
        for key, value in y.items():
            add_column(z, key, -value)
        return z

    matrix = [[Q(0) for _ in basis] for _ in basis]
    for j, word in enumerate(basis):
        matrix[j][j] = gram[j] * cutoff
        for i in range(length - 2):
            def comm(v):
                return difference(apply(i, apply(i + 1, v)),
                                  apply(i + 1, apply(i, v)))

            def delta(v):
                return difference(apply(i + 1, v), apply(i, v))

            v = {word: Q(1)}
            a = difference(delta(comm(v)), comm(delta(v)))
            for key, value in a.items():
                row = index[key]
                matrix[row][j] -= gram[row] * value / (2 * (length - 2))

    size = positive_definite(matrix)
    print(f"m={m}, length={length}, upper bound {cutoff}, "
          f"all {size} leading minors positive")


if __name__ == "__main__":
    check(1, 3, Q(13, 4))
    check(2, 3, Q(49, 10))
    check(3, 5, Q(28, 5))
