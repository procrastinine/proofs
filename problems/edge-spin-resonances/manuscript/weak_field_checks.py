"""Exact rational checks for Sections 6.5-6.6 of the manuscript
"Which couplings let the first Ising spin flip resonantly?"
(problems/edge-spin-resonances/manuscript).  This program accompanies the paper as an
ancillary file.  Run: python3 -I weak_field_checks.py (standard library only,
under one second); every assert must pass.

Input: the moments mu_2, ..., mu_16 of Lemma 6.12, computed by
edge_moments.py (same folder).  Checks:
 (1) Lemma 6.14(b): f increasing (discriminant of f'), f(36/25) < 0.
 (2) Lemma 6.14(c): C^R_L(4/5) >= cos(4 sqrt2/5) > 0.4253 > 1/e.
 (3) Lemma 6.14(c): C^R_L(27/25) < 0.3200 < 1/e (with pi < 3.1416, enclosed
     by Machin's formula with alternating-series bounds).
 (4) Lemma 6.14: m' = 10341/62500 > 0.165.
 (5) Proof of Theorem E(a): P_14(u_-) > 0.36787947 > 1/e + 2e-8 and
     P_16(u_+) < 0.36787943 < 1/e - 1e-8, u_-+ = 0.9465285, 0.9465293.
 (6) Proposition 6.15(c): (C^R_inf)'(u) <= u_- f(u_+^2) < -0.869 on
     [u_-, u_+] (the weaker bound m(L>=5) > 0.55, from mu_2 and mu_4 alone,
     is not checked here and is not used).
 (7) Proposition 6.16(b): eps_L(27/25)/m' < 1e-9 for L >= 337, and
     Proposition 6.15(a): eps_L(6/5) < 1e-6 for L >= 345, with
     e < 2.7183 (so e^{18u} <= 2.7183^ceil(18u)).
"""
from fractions import Fraction as F
from math import factorial

# 1/e brackets from alternating series
def inv_e(N): return sum(F((-1)**k, factorial(k)) for k in range(N+1))
e_lo, e_hi = inv_e(21), inv_e(20)          # e_lo < 1/e < e_hi
assert e_lo < e_hi
print("1/e in", float(e_lo), float(e_hi))

mu = [F(1), F(2), F(19,2), F(491,8), F(16363,32), F(701775,128), F(39186671,512),
      F(2855415547,2048), F(267787956563,8192)]   # mu_0..mu_16 (lem:muR)

# (1) slope polynomial from sin y >= y - y^3/6 + y^5/120 - y^7/5040:
# C'(u) <= u f(u^2), f(w) = -mu2 + mu4 w/6 - mu6 w^2/120 + mu8 w^3/5040
c = [-mu[1], mu[2]/6, -mu[3]/120, mu[4]/5040]
assert c == [F(-2), F(19,12), F(-491,960), F(16363,161280)]
f  = lambda w: sum(c[k]*w**k for k in range(4))
d1 = [c[1], 2*c[2], 3*c[3]]                 # f'(w) coefficients
disc = d1[1]**2 - 4*d1[2]*d1[0]
print("disc f' =", disc, float(disc)); assert disc < 0 and d1[2] > 0   # f increasing on R
print("f(36/25) =", f(F(36,25)), float(f(F(36,25)))); assert f(F(36,25)) < 0

# (2) C^R_L(4/5) >= cos(sqrt2*4/5) >= 1 - y2/2 + y2^2/24 - y2^3/720, y2 = 32/25
y2 = F(32,25)
lowcos = 1 - y2/2 + y2**2/24 - y2**3/720
print("cos(sqrt2*0.8) >=", float(lowcos)); assert lowcos > F(4253,10**4) > e_hi

# (3) C^R_L(27/25) <= 1 - 8 s + 19 s^2, s = u^2/pi^2, decreasing for s < 4/19; pi < 3.1416
# pi < 3.1416 from Machin's formula pi = 16 atan(1/5) - 4 atan(1/239), with
# alternating-series bounds (partial sums ending on a + term are upper bounds)
def atan_bounds(x, n):                     # 0 < x < 1, n even
    assert n % 2 == 0
    terms = [F((-1)**k) * x**(2*k+1) / (2*k+1) for k in range(n+1)]
    return sum(terms[:n]), sum(terms)       # S_{n-1} ends on a - term (lower), S_n on a + term (upper)
a5, b5 = atan_bounds(F(1,5), 20); a239, b239 = atan_bounds(F(1,239), 20)
assert a5 < b5 and a239 < b239
pi_hi = 16*b5 - 4*a239
assert pi_hi < F(31416,10000)
u = F(27,25); s_min = u**2/F(31416,10000)**2
assert s_min < F(4,19)
up = 1 - 8*s_min + 19*s_min**2
print("C^R(1.08) <=", float(up)); assert up < F(32,100) < e_lo

# (4) slope on [4/5, 27/25] from mu2, mu4: 2u - 19u^3/12 concave, min at endpoints
g = lambda u: 2*u - F(19,12)*u**3
mprime = min(g(F(4,5)), g(F(27,25)))
print("m' =", mprime, float(mprime)); assert mprime == F(10341,62500) and mprime > F(165,1000)

# (5) brackets (manuscript proof of thm:constant), re-checked
def P(m, u): return sum((-1)**k*mu[k]*u**(2*k)/factorial(2*k) for k in range(m+1))
um, up_ = F(9465285,10**7), F(9465293,10**7)
print("P14(u-) - 1/e >", float(P(7,um)-e_hi), " 1/e - P16(u+) >", float(e_lo-P(8,up_)))
assert P(7,um) > F(36787947,10**8) > e_hi + F(2,10**8)
assert P(8,up_) < F(36787943,10**8) < e_lo - F(1,10**8)

# (6) slope on [u-,u+] (L>=9): -C' >= u_- * (-f(u_+^2)); and mu2,mu4 only: g(u_+)
m9 = um*(-f(up_**2)); m5 = min(g(um), g(up_))
print("m(L>=9) >=", float(m9), "  m(L>=5) >=", float(m5)); assert m9 > F(869,1000) and m5 > F(55,100)

# (7) eps_L(u) = (4/3) e^{18u} (18u)^{n+1}/(n+1)!, n = ceil((L-4)/4); e^{18u} <= 2.7183^{ceil(18u)}
def eps_ub(L, u):
    n = -(-(L-4)//4); z = 18*u
    import math
    return F(4,3)*F(27183,10000)**math.ceil(z)*z**(n+1)/factorial(n+1)
assert 1/e_lo < F(27183,10000)              # e < 2.7183
# eps_ub decreases in L once n+1 > 18u, so the first L found is a threshold.
for target in (F(1,10**6), F(1,10**9)):
    L = 5
    while eps_ub(L, F(27,25))/mprime > target: L += 1
    print("eps_L(1.08)/m' <=", float(target), "for L >=", L)
assert L <= 337                                 # Proposition 6.16(b)
L = 5
while eps_ub(L, F(6,5)) > F(1,10**6): L += 1
print("eps_L(6/5) <= 1e-6 for L >=", L)
assert L <= 345                                 # Proposition 6.15(a)
