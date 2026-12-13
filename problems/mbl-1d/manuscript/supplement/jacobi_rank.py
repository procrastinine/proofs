"""Exact rank lower bounds for the two finite tridiagonal recurrences.

Run with Python 3. All rows are evaluations of integer polynomial columns,
reduced modulo P. A unit pivot modulo P gives the corresponding lower
bound in characteristic zero.
"""

P = 65521
FIELDS = (0, 7, 10, 17, 11, 14, 17, 4, 1, 15, 8, 4, 16, 11, 8, 13, 0, 17, 4, 3)


def solution(size, origin, z, q0, q1):
    """The two initial values are at origin and origin + 1."""
    q = [0] * size
    q[origin], q[origin + 1] = q0, q1
    for i in range(origin + 1, size - 1):
        q[i + 1] = ((z - FIELDS[i]) * q[i] - q[i - 1]) % P
    for i in range(origin, 0, -1):
        q[i - 1] = ((z - FIELDS[i]) * q[i] - q[i + 1]) % P
    return q


def ordinary_rows():
    n, m = 14, 6
    for z in range(1, 151):
        f = solution(n, m, z, 1, pow(z, 101, P))
        r = solution(n, m, z, 0, 1)
        top = [0] * n
        bottom = [x * x for x in f]
        for i in range(n):
            for j in range(i, n):
                top.append((f[i] * f[j]) ** 2)
                delta = f[i] * r[j] - r[i] * f[j]
                bottom.append(delta * f[i] * f[j])
        yield top
        yield bottom


def interface_rows():
    n, m = 20, 9
    for z in range(1, 301):
        f = solution(n, m, z, 1, pow(z, 101, P))
        g = solution(n, m, z, 1, pow(z, 401, P))
        w = f[m + 1] - g[m + 1]
        diagonal = [f[i] * (f[i] if i < m else g[i]) for i in range(n)]
        row = [w * w] + [w * x for x in diagonal]
        for i in range(n):
            for j in range(i, n):
                term = 2 * diagonal[i] * diagonal[j] + (f[i] * g[j]) ** 2
                if j < m:
                    term -= (f[i] * (g[j] - f[j])) ** 2
                row.append(term)
        yield row


def rank(rows):
    basis = {}
    for row in rows:
        row = [x % P for x in row]
        for i in range(len(row)):
            if row[i] == 0:
                continue
            if i not in basis:
                inv = pow(row[i], -1, P)
                basis[i] = [(x * inv) % P for x in row]
                break
            row = [(x - row[i] * y) % P for x, y in zip(row, basis[i])]
    return len(basis)


if __name__ == "__main__":
    ranks = rank(ordinary_rows()), rank(interface_rows())
    print(*ranks)
    if ranks != (115, 208):
        raise ArithmeticError("Unexpected ranks")

