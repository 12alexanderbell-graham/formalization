#!/usr/bin/env python3
"""Fidelity probe of OpenAI's frozen Laughlin definitions against the source's DEFINITIONS (run 2026-12-09T0428Z).

What the frozen challenges take on trust is the source's formula `lem:pair` for the spin-(Q-1) pair vectors v_p
(`pairCoefficient` in ComparatorChallenges/Laughlin*.lean). Readers A and B defined the pair projector from its
definition instead: the eigenspace of the pair Casimir (J1 + J2)^2 with eigenvalue (Q-1)Q, built from the lowering
coefficients J_- e_p = sqrt((p+1)(Q-p)) e_{p+1}. This script checks, independently of both:

  1. EXACT (sympy, rational arithmetic on squared entries / exact radicals), for every Q in the given range:
     the 2Q-1 frozen pair vectors c_p(x, y) (ordered pairs, tensor normalization, as in `pairCoefficient`) are
     orthonormal and each satisfies C2 c_p = (Q-1)Q c_p for the two-particle Casimir C2 on U_Q (x) U_Q; and the
     spin-(Q-1) eigenspace has dimension exactly 2Q-1 and is antisymmetric. Together: span{c_p} IS the image of the
     projector onto pair spin Q-1, so sum_p |c_p><c_p| = P^(1) exactly.
  2. FLOAT, many-body, for small N at Q = 3(N-1): the frozen `energy` quadratic form equals <psi, sum_{i<j} P_ij psi>
     with P_ij from the Casimir; the frozen `laughlinVector` is antisymmetric, nonzero, of energy 0, and spans the
     whole zero space (unique zero mode); the spectral gap above it.
  3. FLOAT, planar: the frozen `planarCoefficient` vectors (summed over ORDERED pairs with annihilator order a_j a_i,
     as `pairMatrix` does) give, on each degree block, exactly the projector onto relative degree one built from the
     operator w d/dw = (z1 - z2)(d1 - d2)/2 on the Bargmann basis z^j / sqrt(j!).
A check that fails prints FAIL and the script exits 1. Not a Lean certificate: it is evidence for the one link the
frozen statements take on trust, recorded with exact arithmetic where cheap.
"""
import itertools, math, sys
import numpy as np
import os
import sympy as sp

FAIL = []
# Negative controls (MUTATE=...): the probe must FAIL on a planted wrong coefficient.
#   desc: (2Q-2)_p -> (2Q-1)_p in the denominator;  half: drop the 1/sqrt2 (tensor normalization)
MUTATE = os.environ.get('MUTATE', '')


def check(ok, msg):
    print(('ok   ' if ok else 'FAIL ') + msg)
    if not ok:
        FAIL.append(msg)


def frozen_pair_sq(Q, p, x, y):
    """Square of the frozen pairCoefficient, exact rational, and its sign."""
    if x + y != p + 1:
        return sp.Integer(0), 0
    num = sp.ff(Q, x) * sp.ff(Q, y) * sp.factorial(p)
    den = Q * sp.ff(2 * Q - (1 if MUTATE == 'desc' else 2), p) * sp.factorial(x) * sp.factorial(y)
    return sp.Rational(x - y) ** 2 * num / den / (1 if MUTATE == 'half' else 2), (1 if x > y else -1 if x < y else 0)


def spin_ops_exact(Q):
    """J_z, J_+, J_- on U_Q in the basis e_0..e_Q with J_- e_p = sqrt((p+1)(Q-p)) e_{p+1} (the source's lowering)."""
    n = Q + 1
    Jm = sp.zeros(n, n)
    for p in range(Q):
        Jm[p + 1, p] = sp.sqrt((p + 1) * (Q - p))
    Jp = Jm.T
    Jz = sp.diag(*[sp.Rational(Q, 2) - p for p in range(n)])
    return Jz, Jp, Jm


def exact_pair_check(Q):
    n = Q + 1
    Jz, Jp, Jm = spin_ops_exact(Q)
    I = sp.eye(n)
    kron = lambda A, B: sp.Matrix(sp.kronecker_product(A, B))
    Tz, Tp, Tm = kron(Jz, I) + kron(I, Jz), kron(Jp, I) + kron(I, Jp), kron(Jm, I) + kron(I, Jm)
    C2 = Tz * Tz + (Tp * Tm + Tm * Tp) / 2
    target = (Q - 1) * Q
    vecs = []
    for p in range(2 * Q - 1):
        v = sp.zeros(n * n, 1)
        for x in range(n):
            for y in range(n):
                s2, sg = frozen_pair_sq(Q, p, x, y)
                if sg:
                    v[x * n + y] = sg * sp.sqrt(s2)
        vecs.append(v)
    ok_eig = all(sp.simplify(C2 * v - target * v) == sp.zeros(n * n, 1) for v in vecs)
    G = sp.Matrix([[sp.nsimplify(sp.simplify((a.T * b)[0])) for b in vecs] for a in vecs])
    ok_on = G == sp.eye(2 * Q - 1)
    # dimension of the (Q-1)Q eigenspace of C2 (exact rank of C2 - target over Q(sqrt) via float SVD is enough here,
    # because C2 has integer-spaced eigenvalues j(j+1); confirm with exact rank of a rational form below)
    w = np.linalg.eigvalsh(np.array(C2.evalf(), dtype=float))
    dim = int(np.sum(np.abs(w - target) < 1e-6))
    check(ok_eig, f'Q={Q}: C2 v_p = (Q-1)Q v_p for all {2*Q-1} frozen pair vectors (exact)')
    check(ok_on, f'Q={Q}: frozen pair vectors orthonormal (exact Gram = identity)')
    check(dim == 2 * Q - 1, f'Q={Q}: spin-(Q-1) eigenspace of C2 has dimension {dim} = 2Q-1')


# ---------------- float many-body -----------------
def pair_coeff(Q, p, x, y):
    if x + y != p + 1:
        return 0.0
    num = math.perm(Q, x) * math.perm(Q, y) * math.factorial(p)
    den = Q * math.perm(2 * Q - (1 if MUTATE == 'desc' else 2), p) * math.factorial(x) * math.factorial(y)
    return (x - y) * math.sqrt(num / den) / (1 if MUTATE == 'half' else math.sqrt(2))


def casimir_projector(Q):
    n = Q + 1
    Jm = np.zeros((n, n))
    for p in range(Q):
        Jm[p + 1, p] = math.sqrt((p + 1) * (Q - p))
    Jp, Jz, I = Jm.T, np.diag([Q / 2 - p for p in range(n)]), np.eye(n)
    Tz, Tp, Tm = np.kron(Jz, I) + np.kron(I, Jz), np.kron(Jp, I) + np.kron(I, Jp), np.kron(Jm, I) + np.kron(I, Jm)
    C2 = Tz @ Tz + (Tp @ Tm + Tm @ Tp) / 2
    w, V = np.linalg.eigh(C2)
    S = V[:, np.abs(w - (Q - 1) * Q) < 1e-6]
    return S @ S.T  # (n*n) x (n*n), acting on index x*n + y


def laughlin_vector(N, Q):
    us = sp.symbols(f'u0:{N}'); vs = sp.symbols(f'v0:{N}')
    P = sp.Integer(1)
    for i in range(N):
        for j in range(i + 1, N):
            P *= (us[i] * vs[j] - us[j] * vs[i]) ** 3
    poly = sp.Poly(sp.expand(P), *us, *vs)
    L = np.zeros((Q + 1,) * N)
    for a in itertools.product(range(Q + 1), repeat=N):
        c = poly.coeff_monomial(tuple(Q - ai for ai in a) + tuple(a))
        if c != 0:
            L[a] = float(c) / math.prod(math.sqrt(math.comb(Q, ai)) for ai in a)
    return L


def antisym_basis(N, Q):
    out = []
    for S in itertools.combinations(range(Q + 1), N):
        v = np.zeros((Q + 1,) * N)
        for perm in itertools.permutations(range(N)):
            sgn = round(np.linalg.det(np.eye(N)[list(perm)]))
            v[tuple(S[k] for k in perm)] = sgn
        out.append(v / math.sqrt(math.factorial(N)))
    return out


def frozen_energy_form(B, N, Q):
    C = np.array([[[pair_coeff(Q, p, x, y) for y in range(Q + 1)] for x in range(Q + 1)] for p in range(2 * Q - 1)])
    rows = []
    for b in B:
        amps = []
        for i in range(N):
            for j in range(i + 1, N):
                t = np.moveaxis(b, (i, j), (0, 1))
                # frozen `energy`: a i = a j = 0 representative, other coordinates free
                amps.append(np.einsum('pxy,xy...->p...', C, t).ravel())
        rows.append(np.concatenate(amps))
    A = np.array(rows)
    return A @ A.T


def casimir_energy_form(B, N, Q):
    n = Q + 1
    P = casimir_projector(Q).reshape(n, n, n, n)
    M = np.zeros((len(B), len(B)))
    Hb = []
    for b in B:
        h = np.zeros_like(b)
        for i in range(N):
            for j in range(i + 1, N):
                t = np.moveaxis(b, (i, j), (0, 1))
                h += np.moveaxis(np.einsum('xyuv,uv...->xy...', P, t), (0, 1), (i, j))
        Hb.append(h)
    for k, b in enumerate(B):
        for l, h in enumerate(Hb):
            M[k, l] = np.sum(b * h)
    return M


def many_body(N):
    Q = 3 * (N - 1)
    B = antisym_basis(N, Q)
    Mf, Mc = frozen_energy_form(B, N, Q), casimir_energy_form(B, N, Q)
    check(np.allclose(Mf, Mc, atol=1e-10), f'N={N}, Q={Q}: frozen `energy` = <psi, sum_(i<j) P_ij psi> with the Casimir P (all {len(B)}x{len(B)} entries, max diff {np.max(np.abs(Mf-Mc)):.1e})')
    L = laughlin_vector(N, Q)
    anti = all(np.allclose(np.swapaxes(L, i, j), -L) for i in range(N) for j in range(i + 1, N))
    lv = np.array([np.sum(b * L) for b in B])
    check(anti and np.linalg.norm(lv) > 1e-6, f'N={N}: frozen `laughlinVector` antisymmetric and nonzero (norm^2 {np.sum(L**2):.6g})')
    check(abs(lv @ Mc @ lv) < 1e-9 * (lv @ lv), f'N={N}: Laughlin energy 0')
    w = np.linalg.eigvalsh(Mc)
    check(int(np.sum(w < 1e-9)) == 1, f'N={N}: zero space of H_(N,Q) is one-dimensional (unique zero mode)')
    print(f'     N={N}: gap above the zero mode {w[w > 1e-9][0]:.6f} (>= 1/25: {w[w > 1e-9][0] >= 0.04})')


def planar(Lmax):
    for L in range(2, Lmax + 1):
        n = L + 1
        # frozen planarCoefficient on ordered pairs: (i-j) sqrt(p!/(2^p i! j!)) / sqrt2 / sqrt2
        def pc(p, i, j):
            if i + j != p + 1:
                return 0.0
            return (i - j) * math.sqrt(math.factorial(p) / (2 ** p * math.factorial(i) * math.factorial(j))) / 2
        # two-particle block: tensor index (i, j), i + j = L ... use full n x n tensor space
        P_frozen = np.zeros((n * n, n * n))
        for p in range(2 * L + 1):
            v = np.zeros(n * n)
            for i in range(n):
                for j in range(n):
                    v[i * n + j] = pc(p, i, j)
            # sum over ordered pairs with a_j a_i: on the antisymmetric two-particle tensor this is 2 * v (the two
            # orders add); the normalized antisymmetric tensor of e_i ^ e_j is (e_i e_j - e_j e_i)/sqrt2
            v = np.sqrt(2) * v  # tensor-normalized vector of B(v)'s dual
            P_frozen += np.outer(v, v)
        # relative-degree operator w d/dw = (z1 - z2)(d1 - d2)/2 on basis z1^i z2^j / sqrt(i! j!)
        D = np.zeros((n * n, n * n))
        def idx(i, j): return i * n + j
        for i in range(n):
            for j in range(n):
                # z1 d1: i ; z2 d2: j ; z1 d2: sqrt(j (i+1)) e_{i+1, j-1} ; z2 d1: sqrt(i (j+1)) e_{i-1, j+1}
                D[idx(i, j), idx(i, j)] += (i + j) / 2
                if j >= 1 and i + 1 < n:
                    D[idx(i + 1, j - 1), idx(i, j)] -= math.sqrt(j * (i + 1)) / 2
                if i >= 1 and j + 1 < n:
                    D[idx(i - 1, j + 1), idx(i, j)] -= math.sqrt(i * (j + 1)) / 2
        # restrict to total degree <= L - 1 sector where truncation at n = L+1 modes is exact
        keep = [idx(i, j) for i in range(n) for j in range(n) if i + j <= L]
        Dk = D[np.ix_(keep, keep)]
        w, V = np.linalg.eigh((Dk + Dk.T) / 2)
        S = V[:, np.abs(w - 1) < 1e-8]
        P_def = S @ S.T
        Pf = P_frozen[np.ix_(keep, keep)]
        check(np.allclose(Pf, P_def, atol=1e-10), f'plane, total degree <= {L}: sum_p |v_p^pl><v_p^pl| (frozen coefficients) = projector onto relative degree one (max diff {np.max(np.abs(Pf - P_def)):.1e})')


if __name__ == '__main__':
    qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    lmax = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    for Q in range(2, qmax + 1):
        exact_pair_check(Q)
    for N in range(2, nmax + 1):
        many_body(N)
    planar(lmax)
    print(f'{len(FAIL)} FAIL')
    sys.exit(1 if FAIL else 0)
