"""Four-site sign certificate using orbit enumeration and polynomial eigenvectors.

Certifies the numerical facts in the proof of Proposition prop:four-site
(potts-quench manuscript): orbit reduction, characteristic polynomial, root
enclosures, selection rule, isolation of e_5-e_3, e_1-e_0 and e_2-e_0, the
enclosure of the cubic coefficient c, and the first-order weights
D_0i^2/(4(e_i-e_0)) > 0 for i = 1, 2.

Run with `python3 independent_four.py` (Python 3.9 or later, standard library
only; about 0.1 s). All assertions use exact integers or rational intervals.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod

N = 4
states = list(product(range(3), repeat=N))


def representative(s):
    return min(tuple(p[s[(a + b*j) % N]] for j in range(N))
               for p in permutations(range(3)) for a in range(N) for b in (-1, 1))


labels = {s: representative(s) for s in states}
reps = sorted(set(labels.values()))
sizes = [list(labels.values()).count(s) for s in reps]
num = len(reps)
assert num == 6 and sum(sizes) == 81


def operators(s):
    flips = [0]*num
    for j in range(N):
        for step in (-1, 1):
            dest = list(s)
            dest[j] = (dest[j] + step) % 3
            flips[reps.index(labels[tuple(dest)])] += 1
    bonds = sum(3*int(s[j] == s[(j+1) % N]) - 1 for j in range(N))
    row = [bonds*int(r == labels[s]) for r in reps]
    return ([-x-y for x, y in zip(row, flips)], [x-y for x, y in zip(row, flips)])


H, D = map(list, zip(*(operators(s) for s in reps)))
for s in states:
    i = reps.index(labels[s])
    assert operators(s) == (H[i], D[i])
for m in (H, D):
    assert all(sizes[i]*m[i][j] == sizes[j]*m[j][i]
               for i in range(num) for j in range(num))

eye = [[int(i == j) for j in range(num)] for i in range(num)]


def mv(m, v):
    return [sum(x*y for x, y in zip(row, v)) for row in m]


def mm(a, b):
    return list(map(list, zip(*(mv(a, col) for col in zip(*b)))))


def poly(cs, x):
    value = 0
    for c in cs:
        value = value*x + c
    return value


# Faddeev-LeVerrier: columns of adj(zI-H), and the characteristic polynomial.
adj_term = eye
coeff = [1]
columns = []
for k in range(1, num+1):
    columns.append([row[0] for row in adj_term])
    m = mm(H, adj_term)
    tr = sum(m[i][i] for i in range(num))
    assert tr % k == 0
    coeff.append(-tr//k)
    adj_term = [[m[i][j] + coeff[-1]*eye[i][j] for j in range(num)] for i in range(num)]
assert all(x == 0 for row in adj_term for x in row)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(hi) if hi is not None else self.lo
        assert self.lo <= self.hi

    @staticmethod
    def wrap(x):
        return x if isinstance(x, Interval) else Interval(x)

    def __add__(self, other):
        y = self.wrap(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.wrap(other))

    def __mul__(self, other):
        y = self.wrap(other)
        corners = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = self.wrap(other)
        assert y.lo*y.hi > 0
        return self*Interval(1/y.hi, 1/y.lo)


def isolate(a, b):
    a, b = F(a), F(b)
    assert poly(coeff, a)*poly(coeff, b) < 0
    for _ in range(85):
        mid = (a+b)/2
        val = poly(coeff, mid)
        assert val != 0
        if val*poly(coeff, a) < 0:
            b = mid
        else:
            a = mid
    return Interval(a, b)


def grid_enclosure(x, places):
    scale = 10**places
    a = (x.lo*scale).__floor__()
    b = (x.hi*scale).__ceil__()
    return a, b


roots = [isolate(a, a+1) for a in (-11, -7, -1, 0, 3, 7)]
gap = roots[5] - roots[3]
separations = []
for j in range(num):
    for i in range(j):
        if (i, j) != (3, 5):
            diff = (roots[j] - roots[i]) - gap
            assert diff.lo*diff.hi > 0
            separations.append(min(abs(diff.lo), abs(diff.hi)))
print("orbit sizes", sizes, "characteristic coefficients", coeff)
print("roots times 10^9 within", [grid_enclosure(x, 9) for x in roots])
print("gap times 10^9 within", grid_enclosure(gap, 9))
print("gap isolation exceeds", int(min(separations)*10**6), "/ 10^6")

# The polynomial bivariate numerator of v(x)^T W D v(y) vanishes
# when x,y are both roots of the SAME cubic A - sign*sqrt(3)*C.
# Reduce the numerator in each variable over Q[sqrt(3)] using
# pairs of integers a,b for a + b sqrt(3).
def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def mult(x, y):
    return x[0]*y[0]+3*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def residues(sign):
    # z^3 = (-3 + 2*s sqrt(3))z^2 + (42+4*s sqrt(3))z + (8+8*s sqrt(3)).
    repl = [(8, 8*sign), (42, 4*sign), (-3, 2*sign)]
    powers = [[(1, 0), (0, 0), (0, 0)]]
    for _ in range(1, num):
        a, b, c = powers[-1]
        powers.append([add(q, mult(c, r)) for q, r in zip([(0, 0), a, b], repl)])
    return powers[::-1]


def inner(v, w):
    return sum(s*a*b for s, a, b in zip(sizes, v, w))


for sign in (-1, 1):
    powers = residues(sign)
    residual = [[(0, 0) for _ in range(3)] for _ in range(3)]
    for i, v in enumerate(columns):
        for j, w in enumerate(columns):
            scalar = inner(v, mv(D, w))
            for a, b in product(range(3), repeat=2):
                term = mult((scalar, 0), mult(powers[i][a], powers[j][b]))
                residual[a][b] = add(residual[a][b], term)
    assert all(x == (0, 0) for row in residual for x in row)

# Seven exact evaluations identify the two monic degree-six expressions.
for z in range(7):
    assert poly(coeff, z) == poly([1, 3, -42, -8], z)**2 - 3*poly([2, 4, 8], z)**2

branch_values = [poly([1, 3, -42, -8], e) for e in roots]
assert all(v.lo*v.hi > 0 for v in branch_values)
assert [v.lo > 0 for v in branch_values] == [False, True, True, False, False, True]

vs = [[poly(cs, e) for cs in zip(*columns)] for e in roots]
norms = [inner(v, v) for v in vs]
assert all(x.lo > 0 for x in norms)
mat = [[inner(v, mv(D, w)) for w in vs] for v in vs]
gaps = [e - roots[0] for e in roots]
paths = sum(mat[3][k]*mat[k][0]/(norms[k]*gaps[k]) for k in (1, 2, 5))
cubic = mat[0][5]*mat[5][3]*paths/(4*prod(norms[i] for i in (0, 3, 5))*gaps[3]*gaps[5])
assert F('-0.0000092') < cubic.lo <= cubic.hi < F('-0.0000090')
print("cubic coefficient times 10^14 within", grid_enclosure(cubic, 14))


# First-order weights at e_1 - e_0 and e_2 - e_0: the frequency e_i - e_0 is
# isolated from every other difference e_k - e_l (all ordered pairs, k = l
# included), D_{0i} != 0, and b_i = D_{0i}^2/(4(e_i - e_0)) is bounded below.
def isolation(i, j):
    target = roots[i] - roots[j]
    assert target.lo > 0
    distances = []
    for k in range(num):
        for m in range(num):
            if (k, m) != (i, j):
                diff = (roots[k] - roots[m]) - target
                assert diff.lo*diff.hi > 0
                distances.append(min(abs(diff.lo), abs(diff.hi)))
    return min(distances)


lam = F(5, 10**13)
assert 16*32**4*lam < -cubic.hi
first = {}
for i in (1, 2):
    assert mat[0][i].lo*mat[0][i].hi > 0
    first[i] = mat[0][i]*mat[0][i]/(4*norms[0]*norms[i]*gaps[i])
    assert first[i].lo > 0 and 16*32**2*lam < first[i].lo
    print(f"e_{i}-e_0 isolation exceeds", int(isolation(i, 0)*10**6), "/ 10^6;",
          f"D_0{i}^2/(4(e_{i}-e_0)) times 10^9 within", grid_enclosure(first[i], 9))
assert first[1].lo > 3 and first[2].lo > F(15, 100)
