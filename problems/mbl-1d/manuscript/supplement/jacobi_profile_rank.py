"""An integer minor for the recurrence on a patch with variable hoppings.

Run with Python 3. The rows, columns and deleted indices are numbered from
zero. No numerical linear algebra or external libraries are used.
"""

P = 65521


def coefficient_matrix():
    # A and B stand for the two mixed arrays, C for the bond-bond array.
    def a(i, j):
        return ("A", i, j)

    def b(i, j):
        if i == j:
            return a(i, i)
        if i == j + 1:
            return a(j, i)
        return ("B", i, j)

    def c(i, j):
        return ("C", i, j)

    columns = [a(0, j) for j in range(2, 13)]
    columns += [a(i, j) for i in range(1, 12) for j in range(i, 13)]
    columns += [b(i, j) for i in range(1, 12) for j in range(i + 1, 13)]
    columns += [c(0, j) for j in range(1, 13)]
    columns += [c(i, j) for i in range(1, 12) for j in range(i, 13)]
    index = {symbol: i for i, symbol in enumerate(columns)}
    rows = []

    def add(*terms):
        row = [0] * len(columns)
        for coefficient, symbol in terms:
            row[index[symbol]] += coefficient
        rows.append(row)

    for i in range(1, 12):
        for j in range(i + 1, 13):
            d = i**3 - j**3
            add((1, a(i, j)), (1, a(i - 1, j)),
                (-1, b(i, j)), (-1, b(i, j - 1)))
            add((d, a(i, j)), (-d, a(i - 1, j)),
                (-1, c(i, j)), (-1, c(i, j - 1)),
                (1, c(i - 1, j)), (1, c(i - 1, j - 1)))
            add((d, b(i, j)), (-d, b(i, j - 1)),
                (1, c(i, j)), (-1, c(i, j - 1)),
                (1, c(i - 1, j)), (-1, c(i - 1, j - 1)))
            if 2 <= i < j <= 11:
                add((d, c(i, j)), (-d, c(i - 1, j)),
                    (-d, c(i, j - 1)), (d, c(i - 1, j - 1)),
                    (P, b(i + 1, j)), (-P, b(i + 1, j - 1)),
                    (-P, b(i - 1, j)), (P, b(i - 1, j - 1)),
                    (-P, a(i, j + 1)), (P, a(i - 1, j + 1)),
                    (P, a(i, j - 1)), (-P, a(i - 1, j - 1)))
    if len(index) != 243 or len(rows) != 243:
        raise ArithmeticError("Unexpected system size")
    return rows


def determinant(matrix):
    """Fraction-free elimination with row swaps."""
    n = len(matrix)
    previous, sign = 1, 1
    for k in range(n - 1):
        p = next((i for i in range(k, n) if matrix[i][k]), None)
        if p is None:
            return 0
        if p != k:
            matrix[p], matrix[k] = matrix[k], matrix[p]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k + 1, n):
            row = matrix[i]
            factor = row[k]
            for j in range(k + 1, n):
                number = pivot * row[j] - factor * matrix[k][j]
                row[j], remainder = divmod(number, previous)
                if remainder:
                    raise ArithmeticError("Inexact division")
            row[k] = 0
        previous = pivot
    return sign * matrix[-1][-1]


if __name__ == "__main__":
    minor = [[x for j, x in enumerate(row) if j not in (153, 166, 241, 242)]
             for i, row in enumerate(coefficient_matrix())
             if i not in (176, 180, 184, 203)]
    quotient, remainder = divmod(determinant(minor), P**16)
    print(len(minor), remainder, quotient % P)
    if remainder or not quotient % P:
        raise ArithmeticError("Unexpected divisibility")

