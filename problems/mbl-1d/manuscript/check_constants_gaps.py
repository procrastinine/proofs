"""Arithmetic checks for Proposition 5.1 (prop:C), Steps 2 and 4, of the manuscript (appendix
"Numerical checks", first script). Standard library only."""
import math

a = 400.0

# Step 2: exponent per unit n' after the union over 2^{2n'} lineages
expo = 34 * math.log(2) - (a / 4) * math.log(1.5)
assert expo < -16, expo

# Step 2: with b = a n'/4 and n' < j <= 2n':
#   a j/2 - b >= a j/4,  32 b/(a j/2 - b) <= 32 n'/j,  sum 1/j <= ln 2
for n1 in (10, 37):
    b = a * n1 / 4
    for j in range(n1 + 1, 2 * n1 + 1):
        assert a * j / 2 - b >= a * j / 4 - 1e-9
        assert 32 * b / (a * j / 2 - b) <= 32 * n1 / j + 1e-9
    assert sum(1 / j for j in range(n1 + 1, 2 * n1 + 1)) <= math.log(2)

# Step 4: sum_{j>ell} 16 (2 e^{-a/2})^j <= e^{-16 ell}  (in logs),
#         sum_{m>=1} e^{-16 ell 2^{m-1}} <= 2 e^{-16 ell}
x = 2 * math.exp(-a / 2)
for ell in (1, 5, 50):
    log_jump = math.log(16) + (ell + 1) * math.log(x) - math.log(1 - x)
    assert log_jump <= -16 * ell
    stage = sum(math.exp(-16 * ell * (2 ** (m - 1) - 1)) for m in range(1, 40))
    assert stage <= 2

print("constants ok; stage exponent per unit n' =", expo)
