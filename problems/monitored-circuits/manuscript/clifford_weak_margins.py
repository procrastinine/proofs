"""Exact check of the decimal inequalities of sec:ac:clifford-weak.

Ancillary program for the monitored-circuits manuscript (subsection "Clifford
memory at weak monitoring": lem:ac:band-norm, prop:ac:light-words,
thm:ac:clifford-weak, cor:ac:clifford-weak-ring).  Every inequality is checked
in exact rational arithmetic (fractions.Fraction); each logarithm is replaced
by a rational enclosure from the series ln r = 2 atanh((r-1)/(r+1)) with an
explicit bound on the remainder.  Requires only Python 3 (standard library).
Run:  python3 -I clifford_weak_margins.py   (well under a second).
"""
from fractions import Fraction as F

TERMS = 60


def _ln_r(r):
    """Enclosure of ln r for rational 1 <= r < 2."""
    y = (r - 1) / (r + 1)                      # 0 <= y < 1/3
    s, p = F(0), y
    for k in range(TERMS):
        s += p / (2 * k + 1)
        p *= y * y
    # remainder: 2 sum_{k>=TERMS} y^(2k+1)/(2k+1) <= 2 p / ((2 TERMS+1)(1-y^2))
    rem = 2 * p / ((2 * TERMS + 1) * (1 - y * y))
    return 2 * s, 2 * s + rem


def ln(x):
    """Rational enclosure (lo, hi) of ln x for rational x > 0."""
    x = F(x)
    assert x > 0
    if x < 1:
        lo, hi = ln(1 / x)
        return -hi, -lo
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    lo, hi = _ln_r(x)
    l2lo, l2hi = LN2
    return lo + k * l2lo, hi + k * l2hi


# ln 2 = 2 atanh(1/3): use the series directly with r = 2 (y = 1/3)
def _ln2():
    y = F(1, 3)
    s, p = F(0), y
    for k in range(TERMS):
        s += p / (2 * k + 1)
        p *= y * y
    rem = 2 * p / ((2 * TERMS + 1) * (1 - y * y))
    return 2 * s, 2 * s + rem


LN2 = _ln2()


def up(x):
    return x[1]


def lo(x):
    return x[0]


checks = []


def check(label, ok):
    checks.append((label, ok))
    print(('ok    ' if ok else 'FAIL  ') + label)


def main():
    # ------------------------------------------------ lem:ac:band-norm
    a, b, rho = F(1, 250), F(73, 100), F(23, 25)
    c3 = 3 + 1 / rho
    check('3 + 1/rho = 94/23', c3 == F(94, 23))
    check('[a,b] inside [0, 69/94]', 0 <= a and b <= F(69, 94) and 3 / c3 == F(69, 94))

    def phi(xi):
        return xi * (3 - c3 * xi)
    check('phi(a) = 4289/359375', phi(a) == F(4289, 359375))
    check('phi(b) = 1387/115000', phi(b) == F(1387, 115000))
    check('min(phi(a), phi(b)) > 0.01193', min(phi(a), phi(b)) > F(1193, 10 ** 5))
    check('(1 - rho)(2/5) = 4/125', (1 - rho) * F(2, 5) == F(4, 125))
    check('(4/125) * 0.01193 >= 3.8e-4', F(4, 125) * F(1193, 10 ** 5) >= F(38, 10 ** 5))

    # ------------------------------------------------ prop:ac:light-words
    c, C0, kappa0 = F(1, 10 ** 7), F(10 ** 4), F(38, 10 ** 5)
    Da = F(3049, 10 ** 5)                       # the bound D(a) < 0.03049
    check('a (1 + ln(3/a)) < 0.03049', a * (1 + up(ln(3 / a))) < Da)
    check('D\'(a) = ln(3(1-a)/a) = ln 747 < 6.62',
          3 * (1 - a) / a == 747 and up(ln(747)) < F(662, 100))
    # A = ceil(L/250) <= L/250 + 1 < 73L/100 - 1 <= B = floor(73L/100) for L >= 4:
    # true at L = 4 and the difference grows with L
    check('A < B for L >= 4: 4/250 + 1 < 73*4/100 - 1 and 73/100 > 1/250',
          F(4, 250) + 1 < F(73 * 4, 100) - 1 and F(73, 100) > F(1, 250))
    check('number of terms: (N+1)^2 - (N(N+1)/2 + N + 1) = N(N+1)/2 >= 0 (N = 1..10^4)',
          all((n + 1) ** 2 - (n * (n + 1) // 2 + n + 1) == n * (n + 1) // 2 for n in range(1, 10 ** 4)))
    check('kappa0 - c ln 2 > 0', kappa0 - c * up(LN2) > 0)
    check('(2+c) ln 2 - C0 (kappa0 - c ln 2) <= -2.4',
          (2 + c) * up(LN2) - C0 * (kappa0 - c * up(LN2)) <= F(-24, 10))
    check('c (1 + C0) = 0.0010001', c * (1 + C0) == F(10001, 10 ** 7))
    s_rate = F(10001, 10 ** 7)
    check('p_low: D(a) - ln 2 <= -0.6626 (with D(a) < 0.03049)',
          Da - lo(LN2) <= F(-6626, 10 ** 4))
    check('p_init short: 0.0010001 ln 2 + D(a) - ln 2 <= -0.66',
          s_rate * up(LN2) + Da - lo(LN2) <= F(-66, 100))
    expo = up(LN2) + s_rate * up(ln(6)) + Da - F(73, 100) * lo(ln(3))
    check('ln 2 + 0.0010001 ln 6 + 0.03049 - 0.73 ln 3 < -0.07655',
          expo < F(-7655, 10 ** 5))
    check('-0.07655 <= -0.0765', F(-7655, 10 ** 5) <= F(-765, 10 ** 4))
    check('6.62 + ln 3 <= 7.72', F(662, 100) + up(ln(3)) <= F(772, 100))
    # ln L <= 1.1 + 0.58 L for L >= 1: the minimum of 1.1 + 0.58 L - ln L is at
    # L = 1/0.58 = 50/29 and equals 2.1 - ln(50/29)
    check('ln L <= 1.1 + 0.58 L for all L > 0 (2.1 - ln(50/29) > 0)',
          F(21, 10) - up(ln(F(50, 29))) > 0)
    check('p_low: 6.62 + 1.1 = 7.72 and -0.6626 + 0.58 <= -0.0765',
          F(662, 100) + F(11, 10) == F(772, 100) and F(-6626, 10 ** 4) + F(58, 100) <= F(-765, 10 ** 4))
    check('p_init short: 6.62 <= 7.72 and -0.66 <= -0.0765',
          F(662, 100) <= F(772, 100) and F(-66, 100) <= F(-765, 10 ** 4))
    check('long stretches: -2.4 <= -0.0765 (and 0 <= 7.72)', F(-24, 10) <= F(-765, 10 ** 4))

    # ------------------------------------------------ thm:ac:clifford-weak
    check('ln2/40 + 1/100 - 0.0765 < -0.04917',
          up(LN2) / 40 + F(1, 100) - F(765, 10 ** 4) < F(-4917, 10 ** 5))
    check('0.04917 - 1/30 >= 0.0158', F(4917, 10 ** 5) - F(1, 30) >= F(158, 10 ** 4))
    check('ln 27 + 7.72 + 2 ln 2000 <= 0.0158 * 2000',
          up(ln(27)) + F(772, 100) + 2 * up(ln(2000)) <= F(158, 10 ** 4) * 2000)
    check('0.0158 L - 2 ln L increasing for L >= 2000 (0.0158 >= 2/2000)',
          F(158, 10 ** 4) >= F(2, 2000))
    check('L >= 10^7 >= 2000', 10 ** 7 >= 2000)

    # ------------------------------------------------ cor:ac:clifford-weak-ring
    check('ln(25/2) < 2.53', up(ln(F(25, 2))) < F(253, 100))
    check('2.53 + 2 < 6', F(253, 100) + 2 < 6)

    # ------------------------------------------------ prop:ac:clifford-upper
    # (2 lam/5)^(L-1) e^(-2L) (2/5)^(L-1) 2 lam/(15 L^2)
    #   = (4 lam/(25 e^2))^L * (25/(4 lam)) * (2 lam/15) / L^2 = (5/6)(...)^L / L^2
    check('prop:ac:clifford-upper: (25/4)(2/15) = 5/6 >= 1/2',
          F(25, 4) * F(2, 15) == F(5, 6) and F(5, 6) >= F(1, 2))
    check('prop:ac:clifford-upper: (25/2)/15 = 5/6 >= 1/2', F(25, 2) / 15 == F(5, 6))

    nfail = sum(1 for _, ok in checks if not ok)
    print(f'{len(checks)} checks, {nfail} failures')
    print('ln 2 enclosure width:', float(LN2[1] - LN2[0]))
    assert nfail == 0


if __name__ == '__main__':
    main()
