"""Certificate for Proposition 10.39 (prop:certificate) and for the numerical
inequalities in the proof of Corollary 10.40 (cor:halfcheck) of the manuscript
"Which couplings let the first Ising spin flip resonantly?"
(problems/edge-spin-resonances/manuscript).  This program accompanies the paper as
an ancillary file. It is the independent check in exact integer arithmetic of
Section 10.8.6 (sec:ll-cert); the proof of Proposition 10.42 (prop:halfprofile), and
so of Theorem I(c), uses certify_edge_half.py instead.

Run with Python 3.8 or later and its standard library only:
    python3 -I certify_f0_half.py
Every arithmetic operation in the certified path is on Python integers or
fractions.Fraction, so it is exact; floats appear only in print().  Runtime
about 10 s.  It must print "doubled integer sum 842254551" and exit with
status 0 (every assert passes).

WHAT IS COMPUTED (notation of Section 10.8 (sec:ll-half) of the manuscript, density 3/4).

tau_k(u) = (1/4) det[(1/4) U'_k(u)^* + (3/4) U^c_k(u)^*]_{S^c,S^c}
(Lemma 10.20, lem:det).  By Lemma 10.21(a) (lem:taueven) it equals
(1/4) det[(1/4) e^{u A} + (3/4) e^{u A_c}]_{S^c,S^c}, with A the real
antisymmetric (k+1)x(k+1) path matrix and A_c the same matrix with the
entries coupling sites 1 and 2 removed; tau_k is even in u.  The program
uses calA = -A and calA_c = -A_c as in the proof of Proposition 10.39: row i
of calA M is (row i-1 of M) - (row i+1 of M).  Here k = 111, the matrices
have size D = k+1 = 112 (SITES), S^c = {3,...,112} and m = |S^c| = 110.

With Q = 2^44 a real number x is represented by an integer close to Q x, and
floor() is the floor function, also for negative arguments (Python // and >>).
1. advance(): one step exp(calA/4) M by the order-16 Taylor recursion
   T_j = floor(calA T_{j-1} / (4j)) (entrywise), M <- T_0 + ... + T_16, for
   the full and for the cut generator.  After i steps this approximates
   e^{(i/4) calA}.
2. At u = i/4, i = 0..128, the S^c compression of floor((W + 3C)/4)
   approximates [(1/4) e^{u calA} + (3/4) e^{u calA_c}]_{S^c,S^c}.
3. determinant(): fixed-point Gaussian elimination with partial pivoting.
   Tie rule: among the rows l..m whose entry in column l has maximal modulus,
   the FIRST (smallest index) is swapped into position l.  The error
   analysis holds for any tie rule; this rule is needed only to reproduce
   the integer 842254551.  Multiplier floor(b Q / pivot), update
   a - floor(l a' / Q), zero pivots skipped, |pivot| <= 8Q checked.  Returns
   floor(10^8 * sign * prod(pivots) / Q^m), an approximation of 10^8 det.
4. The integer trapezoid sum g_0 + 2 g_1 + ... + 2 g_127 + g_128 equals
   8 * 10^8 * (computed trapezoid sum of det[.] with mesh 1/4); with the
   prefactor 1/4, T = doubled_sum / (32 * 10^8) (Proposition 10.39).

ERROR ANALYSIS (proof of Proposition 10.39; all terms are exact Fractions,
and the asserts check the constants stated in the manuscript).
- Taylor step: the computed term T_j differs from the exact j-th Taylor term
  of the current data by at most 2D/Q in operator norm (floor errors D/Q per
  term, earlier errors multiplied by ||calA||/(4j) <= 1/2); the omitted tail
  is <= 4/(2^17 17!) when the data have norm <= 2.  Per step
  s = 32 D/Q + 4/(2^17 17!) <= 3585/2^44.
- Propagation: exp(calA/4) is orthogonal, so after i <= 128 steps the error
  is <= e_p = 128 s <= 458880/2^44 < 2.61e-8, which keeps the norm <= 2.
- Compression floor m/Q; fixed-point elimination: backward error (m+8)/Q per
  entry, m(m+8)/Q in norm.  Total Delta_* = e_p + m(m+9)/Q
  <= 471970/2^44 < 2.683e-8.
- Determinant: the exact compression has norm <= 1, so by multilinearity
  and Hadamard |det(B+F) - det B| <= (1+Delta_*)^m - 1 <= 2 m Delta_* when
  m Delta_* <= 1/2 (here m Delta_* < 3e-6); plus 10^-8 for the final floor:
  delta = 2 m Delta_* + 10^-8 < 5.9124e-6.
- The trapezoid weights sum to 256 and the prefactor is 1/32: roundoff
  8 delta < 4.73e-5.
- Quadrature (Lemma 10.21(b)): |tau_111''| <= 1/4, so the trapezoid error on
  [0,32] with mesh 1/4 is <= 32 (1/4)^2 (1/4)/12 = 1/24.  First term of the
  proof of Corollary 10.40(a): T - 4.73e-5 - 1/24 > 0.22149.
- Spatial (Lemmas 10.17, 10.18: lem:local, lem:tauinf): |tau_infty(u) - tau_111(u)| <= eta_111(u)
  = (3/2) exp(2|u| sinh 1 - 110); over [0,32] at most
  32 eta_111(32) <= 48 e^{64*1.1753 - 110} < 4e-14.
- Time tail (Lemma 10.24, lem:tautail): |tau_infty(u)| <= exp(7/128 - 43u/320) for
  u >= 1; over [32, infinity) at most (320/43) e^{7/128 - 43/10} < 0.10666.
- Hence int_0^infty tau_infty > 0.22149 - 0.10666 - 4e-14 > 0.1148 and
  pi f_0(0) >= (64/9) 0.1148 > 32/45 (Corollary 10.40(a)).
- Second moment (Corollary 10.40(b)): |tau_infty| <= 1/4 on [0,11] and the
  tail bound on [11, infinity) give int_0^infty u^2 |tau_infty| < 820 < 900,
  hence pi f_lambda(0) >= (64/9)(1/10 - 7200 lambda^2) >= 32/225 for
  |lambda| <= 1/300.
"""
from fractions import Fraction
from math import factorial, prod


SITES = 112            # D = k+1, with k = 111
STEPS = 128            # time steps of 1/4, up to u = 32
DEGREE = 16            # Taylor order per step
BITS = 44
Q = 1 << BITS
OUTPUT_SCALE = 10**8
EXPECTED_DOUBLED_SUM = 842254551


def advance(matrix, cut):
    """One step exp(A/4) M of the real antisymmetric path generator A.

    Row i of A M is (row i-1 of M) - (row i+1 of M); with cut=True the
    entries coupling rows 0 and 1 (sites 1 and 2) are removed.
    """
    n = len(matrix)
    zero = [0] * n
    term = matrix
    total = [row.copy() for row in matrix]
    for k in range(1, DEGREE + 1):
        denominator = 4 * k
        next_term = []
        for i in range(n):
            left = term[i - 1] if i > 0 and not (cut and i == 1) else zero
            right = term[i + 1] if i + 1 < n and not (cut and i == 0) else zero
            row = [(a - b) // denominator for a, b in zip(left, right)]
            next_term.append(row)
            total[i] = [a + b for a, b in zip(total[i], row)]
        term = next_term
    return total


def determinant(matrix):
    """floor(OUTPUT_SCALE * sign * prod(pivots) / Q^m) for fixed-point LU.

    Partial pivoting with the tie rule of Proposition 10.39: max() returns the
    first index of maximal modulus, i.e. the smallest row index among ties.
    """
    n = len(matrix)
    pivots = []
    sign = 1
    for k in range(n):
        j = max(range(k, n), key=lambda i: abs(matrix[i][k]))
        if j != k:
            matrix[j], matrix[k] = matrix[k], matrix[j]
            sign = -sign
        pivot = matrix[k][k]
        assert abs(pivot) <= 8 * Q          # pivot bound used in the analysis
        pivots.append(pivot)
        if not pivot:
            continue
        upper = matrix[k][k + 1:]
        for row in matrix[k + 1:]:
            lower = (row[k] * Q) // pivot   # multiplier, |lower| <= Q
            assert abs(lower) <= Q
            if lower:
                row[k + 1:] = [a - ((lower * b) >> BITS)
                               for a, b in zip(row[k + 1:], upper)]
    return (OUTPUT_SCALE * sign * prod(pivots)) // Q**n


def partial_exp_sum(x, terms):
    """sum_{k<=terms} x^k/k! for a Fraction x >= 0 (a lower bound for e^x)."""
    total, term = Fraction(0), Fraction(1)
    for k in range(terms + 1):
        total += term
        term = term * x / (k + 1)
    return total


def exp_upper(x, terms=150):
    """A rational upper bound for e^x, x a Fraction with |x| < terms + 2."""
    x = Fraction(x)
    if x <= 0:
        return 1 / partial_exp_sum(-x, terms)
    assert x < terms + 2
    tail = x**(terms + 1) / factorial(terms + 1) / (1 - x / (terms + 2))
    return partial_exp_sum(x, terms) + tail


def exp_lower(x, terms=150):
    """A rational lower bound for e^x."""
    x = Fraction(x)
    if x >= 0:
        return partial_exp_sum(x, terms)
    return 1 / exp_upper(-x, terms)


def trapezoid_integer_sum():
    n = SITES
    whole = [[Q if i == j else 0 for j in range(n)] for i in range(n)]
    cut = [row.copy() for row in whole]
    values = []
    for j in range(STEPS + 1):
        compressed = [[(a + 3 * b) // 4 for a, b in zip(row[2:], cut_row[2:])]
                      for row, cut_row in zip(whole[2:], cut[2:])]
        values.append(determinant(compressed))
        if j < STEPS:
            whole = advance(whole, cut=False)
            cut = advance(cut, cut=True)
    return values


def verify():
    values = trapezoid_integer_sum()
    doubled_sum = values[0] + 2 * sum(values[1:-1]) + values[-1]
    print("integer values at u = 0, 1/4, 1/2:", values[:3])
    print("doubled integer sum", doubled_sum)
    assert values[0] == OUTPUT_SCALE          # tau_n(0) = (1-rho) det(1) = 1/4
    assert doubled_sum == EXPECTED_DOUBLED_SUM
    trapezoid = Fraction(doubled_sum, 32 * OUTPUT_SCALE)

    # Arithmetic error of the computed trapezoid sum.
    n_new = SITES
    m = SITES - 2
    step_error = Fraction(2 * DEGREE * n_new, Q) + Fraction(
        4, 2**(DEGREE + 1) * factorial(DEGREE + 1))
    propagation_error = STEPS * step_error
    assert step_error <= Fraction(3585, Q)
    assert propagation_error <= Fraction(458880, Q)
    assert propagation_error < Fraction(261, 10**10)        # 2.61e-8
    matrix_error = propagation_error + Fraction(m * (m + 9), Q)
    assert matrix_error <= Fraction(471970, Q)
    assert matrix_error < Fraction(2683, 10**11)            # 2.683e-8
    assert m * matrix_error < Fraction(3, 10**6)
    assert m * matrix_error <= Fraction(1, 2)
    determinant_error = 2 * m * matrix_error + Fraction(1, OUTPUT_SCALE)
    assert determinant_error < Fraction(59124, 10**10)      # 5.9124e-6
    roundoff = 8 * determinant_error
    assert roundoff < Fraction(473, 10**7)                  # 4.73e-5

    # Quadrature error (|tau_n''| <= 1/4, mesh 1/4, length 32).
    quadrature = Fraction(32, 1) * Fraction(1, 16) * Fraction(1, 4) / 12
    assert quadrature == Fraction(1, 24)
    # First term of the proof of Corollary 10.40(a), with the stated bounds.
    first_term = trapezoid - Fraction(473, 10**7) - quadrature
    assert first_term > Fraction(22149, 10**5)              # 0.22149

    # Spatial error (Lemmas 10.17, 10.18): eta_111(u) <= c_kappa exp(2|u| sinh 1 - 110).
    e_up, e_low = exp_upper(1, 40), exp_lower(1, 40)
    sinh_up = Fraction(11753, 10000)          # sinh 1 = 1.17520...
    sinh_low = Fraction(11752, 10000)
    assert (e_up - 1 / e_up) / 2 <= sinh_up   # (x - 1/x)/2 is increasing
    assert (e_low - 1 / e_low) / 2 >= sinh_low
    e_low_r = Fraction(2718, 1000)
    assert e_low >= e_low_r
    pi_up = Fraction(22, 7)
    c_kappa = (1 + 1 / e_low_r) / (2 * sinh_low) + 3 * pi_up / (8 * sinh_low**2)
    assert c_kappa <= Fraction(3, 2)
    n_old = SITES - 1
    eps_max = Fraction(3, 2) * exp_upper(64 * sinh_up - (n_old - 1))
    spatial = 32 * eps_max
    assert spatial < Fraction(4, 10**14)                    # 4e-14

    # Time tail beyond u = 32.
    a, c = Fraction(43, 320), Fraction(7, 128)
    tail = exp_upper(c - 32 * a) / a
    assert tail < Fraction(10666, 10**5)                    # 0.10666

    lower = trapezoid - roundoff - quadrature - spatial - tail
    print("trapezoid            ", float(trapezoid))
    print("roundoff     <=      ", float(roundoff))
    print("quadrature   <=      ", float(quadrature))
    print("spatial      <=      ", float(spatial))
    print("time tail    <=      ", float(tail))
    print("int_0^oo tau_infty >=", float(lower))
    assert lower > Fraction(1148, 10**4)                    # 0.1148
    # The chain of stated constants in Corollary 10.40(a).
    assert (Fraction(22149, 10**5) - Fraction(10666, 10**5) - Fraction(4, 10**14)
            > Fraction(1148, 10**4))
    assert Fraction(64, 9) * Fraction(1148, 10**4) > Fraction(32, 45)
    print("certified: int_0^infty tau_infty > 0.1148 > 1/10")
    pi_f0 = Fraction(64, 9) * lower
    assert pi_f0 > Fraction(32, 45)
    print("certified: pi f_0(0) >=", float(pi_f0), "> 32/45")

    # Second moment, for the detuning bound of Corollary 10.40(b).
    U = Fraction(11)
    moment = U**3 / 12 + exp_upper(c - a * U) * (U**2 / a + 2 * U / a**2 + 2 / a**3)
    print("int u^2 |tau_infty| <=", float(moment))
    assert moment < 820 < 900
    lam = Fraction(1, 300)
    bound = Fraction(64, 9) * (Fraction(1, 10) - 8 * 900 * lam**2)
    assert bound == Fraction(32, 225) and bound > 0
    print("certified: pi f_lambda(0) >= (64/9)(1/10 - 7200 lambda^2) >= 32/225 for |lambda| <= 1/300")


if __name__ == "__main__":
    verify()
