"""Independent cross-check of certify_f0_half.py in ball arithmetic (Arb).

Not needed for the proof; it checks the integer computation by a different
method.  Requires python-flint (e.g. `uv run --with python-flint python
crosscheck_arb.py`).  Arb returns balls guaranteed to contain the exact values.

For u = j/4, j = 0..128, it encloses
    Phi_111(u) = (1/4) det[(1/4) e^{uA} + (3/4) e^{uA_c}]_{S^c,S^c}
on 112 sites (same A, A_c, S^c as certify_f0_half.py), with e^{uA} obtained
from one enclosure of e^{A/4} by repeated multiplication, and then encloses
the exact trapezoid sum T = (1/4) sum'' Phi_111(j/4).  The integer certificate
asserts T >= 842254551/(32*10^8) - roundoff with roundoff < 4.8e-5.
"""
from flint import arb, arb_mat, ctx

ctx.prec = 256
SITES, STEPS = 112, 128


def generator(cut):
    n = SITES
    a = arb_mat(n, n)
    for i in range(n - 1):
        if cut and i == 0:
            continue
        a[i + 1, i] = 1      # row i+1 receives row i
        a[i, i + 1] = -1     # row i receives minus row i+1
    return a


def compress(w, c):
    m = SITES - 2
    out = arb_mat(m, m)
    for i in range(m):
        for j in range(m):
            out[i, j] = (w[i + 2, j + 2] + 3 * c[i + 2, j + 2]) / 4
    return out


def main():
    step_full = (generator(False) / 4).exp()
    step_cut = (generator(True) / 4).exp()
    w = arb_mat(SITES, SITES)
    c = arb_mat(SITES, SITES)
    for i in range(SITES):
        w[i, i] = 1
        c[i, i] = 1
    total = arb(0)
    for j in range(STEPS + 1):
        phi = compress(w, c).det() / 4
        weight = arb(1) / 2 if j in (0, STEPS) else arb(1)
        total += weight * phi
        if j in (0, 1, 4, 40, 128):
            print("Phi_111(%g) in" % (j / 4), phi)
        if j < STEPS:
            w = step_full * w
            c = step_cut * c
    trapezoid = total / 4
    print("exact trapezoid sum T in", trapezoid)
    integer_value = arb(842254551) / (32 * 10**8)
    print("integer certificate value", integer_value)
    gap = trapezoid - integer_value
    print("T - integer value in", gap)
    assert gap > -arb(48) / 10**6, "inconsistent with the integer certificate"
    print("cross-check passed: T >= integer value - 4.8e-5")


if __name__ == "__main__":
    main()
