"""Check the explicit rates in the Quantum Sun patch estimates.

Two further examples illustrate the polynomial and Cauchy bounds.
The examples require NumPy and play no part in the proofs.
"""
import math
import numpy as np

a = 400.0
# Smallness conditions (gap:lem:Hsmall): tau >= 2a for theta >= 2/3
for theta in (2 / 3, 0.8, 0.95):
    lna = (a + math.log(4)) / (1 - theta)
    assert theta * lna - math.log(2) >= 2 * a
# Discriminant estimate (gap:prop:R), part (v): eps <= 0.9435/((n-1)a) and (a - ln2) >= (a-1)(1+eps) for n >= 5
eps = (math.log(4) + 0.5) / (4 * 2 * a)
assert eps <= 0.9435 / (4 * a) + 1e-12 and (a - math.log(2)) >= (a - 1) * (1 + eps)
# Splitting bound (gap:prop:E), Step 2
expo = 18 * math.log(2) - ((a - 1) / 4) * math.log(1.5)
assert expo <= -27.9, expo
assert all(math.log(n1) - 27.9 * n1 <= -26 * n1 for n1 in (1, 2, 10, 1000))
# Splitting bound (gap:prop:E), tail of Step 1 and the sum over stages
x = 2 * math.exp(-(a - 1) / 2)
for ell in (1, 7):
    assert math.log(8) + (ell + 1) * math.log(x) - math.log(1 - x) <= -26 * ell
    assert sum(math.exp(-26 * ell * (2 ** (m - 1) - 1)) for m in range(1, 40)) <= 2
# Constants in the simultaneous estimate (gap:sec:rate)
gamma = math.log2(1.5)
beta = math.log(4) / (1 - gamma)
assert abs(beta - math.log(4) / math.log2(4 / 3)) < 1e-12 and abs(beta - 3.34016) < 1e-4
assert 81 / (4 * 2 * a) < 1 and 0.75 * 27 <= 21
print("constants ok: gamma=%.5f beta=%.5f 26/beta=%.3f 26/ln4=%.3f" % (gamma, beta, 26 / beta, 26 / math.log(4)))

# Polynomial estimate (gap:lem:P) on one example: P(x,y) = x^2 - y (degree 2) on [-1/2,1/2]^2, x0 = (0,-1/2)
rng = np.random.default_rng(1)
pts = rng.uniform(-0.5, 0.5, size=(400000, 2))
P = pts[:, 0] ** 2 - pts[:, 1]
P0 = 0.5
for e in (1e-1, 1e-2, 1e-3):
    frac = np.mean(np.abs(P) <= e * P0)
    assert frac <= 4 * 2 * e ** 0.5
print("Polynomial example ok")

# Cauchy estimate (gap:prop:R, part (ii)) on one 3x3 example: M(g) = D + sum_j g^j x^j B_j, ||B_j||<=1.
# Check the Cauchy bound |c_j| <= 4^kappa (2x)^j for the Taylor coefficients of the discriminant.
k, xx = 3, 1e-2
D = np.diag([0.0, 2e-3, 2.4e-3])
Bs = []
for _ in range(12):
    B = rng.normal(size=(k, k)); B = (B + B.T) / 2
    Bs.append(B / np.linalg.norm(B, 2))
def disc(z):
    M = D.astype(complex) + sum((z * xx) ** (j + 1) * Bs[j] for j in range(len(Bs)))
    ev = np.linalg.eigvals(M)
    return np.prod([(ev[i] - ev[j]) ** 2 for i in range(k) for j in range(i + 1, k)])
R = 1 / (2 * xx)
m = 256
zs = R * np.exp(2j * np.pi * np.arange(m) / m)
vals = np.array([disc(z) for z in zs])
assert np.max(np.abs(vals)) <= 4 ** (k * (k - 1))
coef = np.fft.fft(vals) / m          # c_j R^j
for j in range(0, 40):
    assert abs(coef[j]) <= 4 ** (k * (k - 1)) * (1 + 1e-9)
print("Cauchy-bound example ok, disc(0)=%.3e" % abs(disc(0)))
