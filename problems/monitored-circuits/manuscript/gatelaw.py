"""Verify the single-gate law h(a,b,c) by exhaustive enumeration of Sp(4,F2).

Choi state of a 2-qubit Clifford U with symplectic matrix S (acting on column
vectors (x1,x2,z1,z2)): qubits (o1,o2,i1,i2). Unsigned stabilizer group:
{ (S v, v~) : v in F2^4 } where v~ is the transpose image (X->X, Z->Z, Y->Y up to sign).
We represent 4-qubit Paulis as vectors in F2^8 ordered (x_o1,x_o2,x_i1,x_i2,z_o1,...).
Pinning qubit j in axis P: G <- (G cap P^perp) + <P_j>.
Target pure iff G contains a nonzero element supported on the target qubit only.

Ancillary program for lem:ac:gate-law of the monitored-circuits manuscript
(a confirmation; the lemma is proved by hand).  Requires Python 3 and numpy;
all arithmetic is over F2 (uint8) and the probabilities are exact Fractions.
Run:  python3 -I gatelaw.py   (about 2 s).  It prints 5*h(a,b,c) and asserts
h = (2a+3b+3c-ab-ac-bc)/5 for every case.
"""
import itertools
from fractions import Fraction
import numpy as np


def h_formula(a, b, c):
    return Fraction(2 * a + 3 * b + 3 * c - a * b - a * c - b * c, 5)

def sp4():
    # generators acting on (x1,x2,z1,z2)
    I = np.eye(4, dtype=np.uint8)
    def H(q):
        M = I.copy(); M[[q, q+2]] = M[[q+2, q]]; return M
    def S(q):
        M = I.copy(); M[q+2, q] ^= 1; return M   # z_q += x_q
    CN = I.copy(); CN[1, 0] ^= 1; CN[2, 3] ^= 1   # x2+=x1, z1+=z2
    gens = [H(0), H(1), S(0), S(1), CN]
    seen = {I.tobytes(): I}
    frontier = [I]
    while frontier:
        nf = []
        for A in frontier:
            for g in gens:
                B = (g @ A) % 2
                k = B.astype(np.uint8).tobytes()
                if k not in seen:
                    seen[k] = B.astype(np.uint8); nf.append(B.astype(np.uint8))
        frontier = nf
    return list(seen.values())

def symp(u, v, n):
    return (u[:n] @ v[n:] + u[n:] @ v[:n]) % 2

def rank2(M):
    M = M.copy() % 2
    r = 0
    rows, cols = M.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c]:
                piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] ^= M[r]
        r += 1
    return r

def span_rows(M):
    M = M % 2
    rows = []
    for v in M:
        rows.append(v)
    return np.array(rows, dtype=np.uint8)

def choi_group(Smat):
    # qubit order o1,o2,i1,i2 ; vector (x_o1,x_o2,x_i1,x_i2,z_o1,z_o2,z_i1,z_i2)
    gens = []
    for k in range(4):
        v = np.zeros(4, dtype=np.uint8); v[k] = 1   # (x1,x2,z1,z2)
        w = (Smat @ v) % 2
        g = np.zeros(8, dtype=np.uint8)
        g[0], g[1], g[4], g[5] = w[0], w[1], w[2], w[3]
        g[2], g[3], g[6], g[7] = v[0], v[1], v[2], v[3]
        gens.append(g)
    return np.array(gens)

def pauli_vec(q, axis):
    g = np.zeros(8, dtype=np.uint8)
    if axis in ('X', 'Y'): g[q] = 1
    if axis in ('Z', 'Y'): g[q+4] = 1
    return g

def project(G, P):
    # G: generator rows of an isotropic subspace (Lagrangian here). return gens of (G cap P^perp)+<P>
    anti = [i for i in range(len(G)) if symp(G[i], P, 4)]
    G = G.copy()
    if anti:
        r = anti[0]
        for i in anti[1:]:
            G[i] ^= G[r]
        G = np.delete(G, r, axis=0)
    G = np.vstack([G, P[None, :]])
    return G

def target_pure(G, t):
    # is there a nonzero element of span(G) supported only on qubit t?
    # elements supported on t: X_t, Z_t, Y_t. check membership.
    r0 = rank2(G)
    for ax in 'XYZ':
        P = pauli_vec(t, ax)
        if rank2(np.vstack([G, P[None, :]])) == r0:
            return True
    return False

def main():
    group = sp4()
    assert len(group) == 720
    print('|Sp(4,F2)| =', len(group))
    legs = {'o1': 0, 'o2': 1, 'i1': 2, 'i2': 3}
    # target o1: sibling o2, opposite i1,i2
    for axes in [('Z', 'Z', 'Z'), ('X', 'Z', 'Y'), ('Y', 'X', 'X')]:
        res = {}
        for a, b, c in itertools.product([0, 1], repeat=3):
            cnt = 0
            for S in group:
                G = choi_group(S)
                for (leg, ind, ax) in [(1, a, axes[0]), (2, b, axes[1]), (3, c, axes[2])]:
                    if ind == 0:
                        G = project(G, pauli_vec(leg, ax))
                if not target_pure(G, 0):
                    cnt += 1
            res[(a, b, c)] = Fraction(cnt, len(group))
            assert res[(a, b, c)] == h_formula(a, b, c)
        print(axes, {k: str(5 * v) for k, v in res.items()})
    # target i1 (input) with sibling i2, opposite o1,o2
    res = {}
    for a, b, c in itertools.product([0, 1], repeat=3):
        cnt = 0
        for S in group:
            G = choi_group(S)
            for (leg, ind, ax) in [(3, a, 'X'), (0, b, 'Z'), (1, c, 'Y')]:
                if ind == 0:
                    G = project(G, pauli_vec(leg, ax))
            if not target_pure(G, 2):
                cnt += 1
        res[(a, b, c)] = Fraction(cnt, len(group))
        assert res[(a, b, c)] == h_formula(a, b, c)
    print('target i1', {k: str(5 * v) for k, v in res.items()})
    print('all cases agree with h(a,b,c) = (2a+3b+3c-ab-ac-bc)/5')

if __name__ == '__main__':
    main()
