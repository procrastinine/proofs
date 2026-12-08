"""Exact check of the rational bounds in the proof of cor:rz:toric-compare(b).

Ancillary program for the monitored-circuits manuscript.  With p = 0.1,
g = 1e-4, q = 1 - 1e-6 and t = 30,
    eps_{N,30} = (1 - p_N)^30 + 2 sqrt(30 g) + 2 (1 - q^30)^(1/4),
and the proof bounds each term by a rational number.  Every step is checked
in exact rational arithmetic (fractions.Fraction); square and fourth roots are
compared through powers.  The program also prints a rational enclosure of
lim_N eps_{N,30}, which is quoted in rem:rz:numerics and used in no proof.
Requires only Python 3 (standard library).  Run:  python3 -I toric_margins.py
"""
from fractions import Fraction as F

checks = []


def check(label, ok):
    checks.append(ok)
    print(('ok    ' if ok else 'FAIL  ') + label)


def root_enclosure(x, k, digits=12):
    """Rational lo < x^(1/k) < hi with hi - lo = 10^-digits (bisection on powers)."""
    lo, hi = F(0), max(F(1), x)
    step = F(1, 10 ** digits)
    while hi - lo > step:
        mid = (lo + hi) / 2
        if mid ** k < x:
            lo = mid
        else:
            hi = mid
    return lo, hi


def main():
    p, g, q, t = F(1, 10), F(1, 10 ** 4), 1 - F(1, 10 ** 6), 30
    # 1 - q^t <= t (1 - q)
    check('1 - q^30 <= 30 (1 - q) = 3e-5', 1 - q ** t <= t * (1 - q) == F(3, 10 ** 5))
    # (1 - p_N) <= 0.9 + 1/N since m = floor(0.1 N) >= 0.1 N - 1; at N >= 100 this is <= 0.91
    check('0.9 + 1/N <= 0.91 for N >= 100 (d >= 8 gives N = 2 d^2 >= 128)',
          F(9, 10) + F(1, 100) == F(91, 100) and 2 * 8 ** 2 == 128)
    # 0.91^30 < 0.0592 via 0.91^5 < 0.6241, 0.6241^2 < 0.38951, 0.38951^3 < 0.0592
    check('0.91^5 < 0.6241', F(91, 100) ** 5 < F(6241, 10 ** 4))
    check('0.6241^2 < 0.38951', F(6241, 10 ** 4) ** 2 < F(38951, 10 ** 5))
    check('0.38951^3 < 0.0592', F(38951, 10 ** 5) ** 3 < F(592, 10 ** 4))
    check('hence 0.91^30 < 0.0592 (direct)', F(91, 100) ** 30 < F(592, 10 ** 4))
    # 2 sqrt(30 g) = sqrt(0.012) < 0.10955 since 0.10955^2 > 0.012
    check('30 g = 0.003 and 0.10955^2 > 4 * 0.003', 30 * g == F(3, 1000)
          and F(10955, 10 ** 5) ** 2 > 4 * F(3, 1000))
    # 2 (3e-5)^(1/4) < 0.14802 since 0.14802^4 > 16 * 3e-5
    check('0.14802^4 > 16 * 3e-5', F(14802, 10 ** 5) ** 4 > 16 * F(3, 10 ** 5))
    total = F(592, 10 ** 4) + F(10955, 10 ** 5) + F(14802, 10 ** 5)
    check('0.0592 + 0.10955 + 0.14802 = 0.31677 < 0.317',
          total == F(31677, 10 ** 5) and total < F(317, 1000))
    check('3 * 0.317 = 0.951', 3 * F(317, 1000) == F(951, 1000))
    # limit: 0.9^30 < 0.0424 via 0.9^10 < 0.34868 and 0.34868^3 < 0.0424
    check('0.9^10 < 0.34868', F(9, 10) ** 10 < F(34868, 10 ** 5))
    check('0.34868^3 < 0.0424', F(34868, 10 ** 5) ** 3 < F(424, 10 ** 4))
    lim_total = F(424, 10 ** 4) + F(10955, 10 ** 5) + F(14802, 10 ** 5)
    check('0.0424 + 0.10955 + 0.14802 = 0.29997 < 0.3 < 1/3',
          lim_total == F(29997, 10 ** 5) and lim_total < F(3, 10) < F(1, 3))
    # part (a): a = p + 2 sqrt(g) = 0.12, lambda_q = a (3 + 5q)/(1 - q) at q = 0.1
    a = p + 2 * F(1, 100)
    check('sqrt(g) = 1/100, a = 0.12, 3a = 0.36', F(1, 100) ** 2 == g and a == F(12, 100)
          and 3 * a == F(36, 100))
    check('lambda_{0.1} = 0.12 * 3.5 / 0.9 = 7/15', a * (3 + 5 * F(1, 10)) / (1 - F(1, 10)) == F(7, 15))
    # values quoted in rem:rz:numerics and app:numerics (information only)
    s_lo, s_hi = root_enclosure(F(12, 1000), 2)
    r_lo, r_hi = root_enclosure(1 - q ** t, 4)
    e_lo = F(9, 10) ** 30 + s_lo + 2 * r_lo
    e_hi = F(9, 10) ** 30 + s_hi + 2 * r_hi
    print('lim eps_{N,30} in [%.12f, %.12f]' % (e_lo, e_hi))
    check('0.2999516941 < lim eps_{N,30} < 0.2999516942',
          F(2999516941, 10 ** 10) < e_lo and e_hi < F(2999516942, 10 ** 10))
    r3_lo, r3_hi = root_enclosure(F(3, 10 ** 5), 4)
    n100 = F(91, 100) ** 30 + s_hi + 2 * r3_hi
    print('upper bound for eps_{N,30}, N >= 100: %.8f' % n100)
    check('eps_{N,30} <= 0.91^30 + sqrt(0.012) + 2 (3e-5)^(1/4) <= 0.3167 for N >= 100',
          n100 <= F(3167, 10 ** 4))
    print(f'{len(checks)} checks, {checks.count(False)} failures')
    assert all(checks)


if __name__ == '__main__':
    main()
