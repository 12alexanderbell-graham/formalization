#!/usr/bin/env python3
"""Spectral test of OpenAI's cor:plane (Laughlin family O156) on the untruncated planar V1 Hamiltonian
(run 2026-12-09T0628Z, auditor under 48.4).

Claim tested (sources/excerpts.tex of runs/2026-12-09T0428Z/O/laughlin, sections/07-plane.tex lines 1-36):
for every N >= 2, (H_N^pl)^2 >= gamma_* H_N^pl on wedge^N B, gamma_* = 4616733319001/10^14,
i.e. every eigenvalue of H_N^pl lies in {0} U [gamma_*, oo).

H_N^pl = sum_{i<j} P^(1)_ij, P^(1) = projector onto relative degree one, w = (z1 - z2)/sqrt2, no restriction on the
degree in Z = (z1 + z2)/sqrt2. Bargmann basis e_j = z^j / sqrt(j!) (orthonormal: ||z^j||^2 = j!).
H commutes with the total degree L, so it is block diagonal; each (N, L) block is finite.

Relative degree one inside two-particle degree K (K >= 1) is the line spanned by f_K = (z1 - z2)(z1 + z2)^(K-1)
(the map (z1, z2) -> (w, Z) is unitary on B (x) B, so w^m Z^(K-m) are orthogonal). In monomials,
f_K = sum_{a+b=K} c(a,b) z1^a z2^b with c(a,b) = C(K-1, a-1) - C(K-1, a).

Two computations per block:
  float: eigenvalues of the symmetric matrix of H in the orthonormal Slater basis (numpy eigvalsh);
  exact (--exact): Sylvester inertia, in rational arithmetic, of A - gamma_* G and of A, where A is the matrix of the
         quadratic form <psi, H psi> in the MONOMIAL Slater basis (rational entries) and G its diagonal Gram matrix
         (prod a_i!). #negative eigenvalues of A - gamma_* G = #eigenvalues of H below gamma_*; nullity of A = dim ker H.
         The block satisfies the claim exactly iff the two counts are equal.
Negative control (--gamma X): the exact test must FAIL when X is above the block's smallest positive eigenvalue
(N = 3: 9/16 passes exactly and is attained; 9/16 + 1/1000 must fail from L = 6 on).
"""
import argparse, itertools, math, sys
from fractions import Fraction
import numpy as np

GSTAR = Fraction(4616733319001, 10**14)


def slater_basis(N, L):
    """Strictly increasing N-tuples of nonnegative integers with sum L."""
    out = []
    def rec(prefix, start, left, k):
        if k == 0:
            if left == 0:
                out.append(tuple(prefix))
            return
        # minimal sum of k increasing numbers >= start: k*start + k(k-1)/2
        j = start
        while k * j + k * (k - 1) // 2 <= left:
            rec(prefix + [j], j + 1, left - j, k - 1)
            j += 1
    rec([], 0, L, N)
    return out


def c_coef(K, a):
    """Coefficient of z1^a z2^(K-a) in (z1 - z2)(z1 + z2)^(K-1)."""
    b1 = math.comb(K - 1, a - 1) if a >= 1 else 0
    b2 = math.comb(K - 1, a) if a <= K - 1 else 0
    return b1 - b2


def annihilate(S, a):
    """c_a |S>, S increasing tuple; returns (sign, S') or None."""
    if a not in S:
        return None
    k = S.index(a)
    return (-1) ** k, S[:k] + S[k + 1:]


def pair_terms(S):
    """All (K, a, b, sign, S'') with a < b in S, K = a + b, c_b c_a |S> = sign |S''>."""
    out = []
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            a, b = S[i], S[j]
            s1, S1 = annihilate(S, a)
            s2, S2 = annihilate(S1, b)
            out.append((a + b, a, b, s1 * s2, S2))
    return out


def block_float(N, L):
    basis = slater_basis(N, L)
    idx = {S: i for i, S in enumerate(basis)}
    # pair state w_K(a,b), a<b, normalized wedge vector (||e_a ^ e_b|| = 1):
    # tensor coefficient t(a,b) = c(a,b) sqrt(a! b!); ||f_K||^2 = sum_{ordered} c^2 a! b!; w = sqrt2 t / ||f_K||
    wcache = {}
    def w(K, a, b):
        if K not in wcache:
            nrm2 = sum(c_coef(K, x) ** 2 * math.factorial(x) * math.factorial(K - x) for x in range(K + 1))
            wcache[K] = math.sqrt(nrm2)
        return math.sqrt(2) * c_coef(K, a) * math.sqrt(math.factorial(a) * math.factorial(b)) / wcache[K]
    # B_K : block (N, L) -> block (N-2, L-K);  (B_K psi)[S''] = sum w(a,b) sign psi[S]
    rows = {}
    for S in basis:
        for (K, a, b, sg, S2) in pair_terms(S):
            val = w(K, a, b) * sg
            if val != 0:
                rows.setdefault((K, S2), []).append((idx[S], val))
    n = len(basis)
    # H = sum_K B_K^T B_K, assembled as one sparse product (row = (K, S''), column = S)
    import scipy.sparse as sps
    r, c, d = [], [], []
    for k, (key, lst) in enumerate(rows.items()):
        for col, val in lst:
            r.append(k); c.append(col); d.append(val)
    B = sps.csr_matrix((d, (r, c)), shape=(len(rows), n))
    H = (B.T @ B).toarray()
    return basis, H


def block_exact(N, L):
    """Rational A (quadratic form of H in the monomial Slater basis) and diagonal Gram G.
    Monomial Slater state m_S = sum_sigma sgn z^{S_sigma} (antisymmetrised monomials, unnormalised in wedge sense):
    we use orthonormal-basis matrix H_on and the relation m_S = sqrt(G_S) |S>_on, so A_ST = sqrt(G_S G_T) H_on[S,T].
    H_on[S,T] = sum_{K,S''} w_K(S->S'') w_K(T->S''), w_K(a,b) = sqrt2 c(a,b) sqrt(a! b!) / ||f_K||.
    So A_ST = sum 2 c c' sqrt(a!b!a'!b'!) sqrt(G_S G_T) / ||f_K||^2, and G_S = prod_{s in S} s!, G_S = a! b! G_S''.
    Hence sqrt(G_S a! b!) = a! b! sqrt(G_S''), the same for T, and A_ST = sum 2 c c' a!b! a'!b'! G_S'' / ||f_K||^2:
    rational."""
    basis = slater_basis(N, L)
    idx = {S: i for i, S in enumerate(basis)}
    nrm2 = {}
    rows = {}
    for S in basis:
        for (K, a, b, sg, S2) in pair_terms(S):
            c = c_coef(K, a)
            if c == 0:
                continue
            if K not in nrm2:
                nrm2[K] = sum(c_coef(K, x) ** 2 * math.factorial(x) * math.factorial(K - x) for x in range(K + 1))
            rows.setdefault((K, S2), []).append((idx[S], sg * c * math.factorial(a) * math.factorial(b)))
    n = len(basis)
    A = [[Fraction(0)] * n for _ in range(n)]
    for (K, S2), lst in rows.items():
        g2 = math.prod(math.factorial(s) for s in S2)
        f = Fraction(2 * g2, nrm2[K])
        for i, x in lst:
            for j, y in lst:
                A[i][j] += f * x * y
    G = [math.prod(math.factorial(s) for s in S) for S in basis]
    return basis, A, G


def inertia_neg_zero(M):
    """(#negative, #zero) eigenvalues of a rational symmetric matrix, by symmetric Gaussian elimination with
    diagonal / 2x2 pivoting (Bunch-Kaufman-free variant: congruence by elementary operations, exact)."""
    M = [row[:] for row in M]
    n = len(M)
    neg = zero = pos = 0
    active = list(range(n))
    while active:
        # pick a nonzero diagonal pivot
        p = next((i for i in active if M[i][i] != 0), None)
        if p is not None:
            d = M[p][p]
            if d < 0: neg += 1
            else: pos += 1
            rest = [i for i in active if i != p]
            for i in rest:
                if M[i][p] != 0:
                    f = M[i][p] / d
                    Mi, Mp = M[i], M[p]
                    for j in rest:
                        if Mp[j] != 0:
                            Mi[j] -= f * Mp[j]
            active = rest
            continue
        # all diagonal entries zero: find an off-diagonal nonzero; a 2x2 block [[0,x],[x,0]] has one + and one -
        pair = next(((i, j) for i in active for j in active if i < j and M[i][j] != 0), None)
        if pair is None:
            zero += len(active)
            break
        i, j = pair
        # replace row/col i by row i + row j (congruence): new diagonal 2*M[i][j] != 0
        for k in active:
            M[i][k] += M[j][k]
        for k in active:
            M[k][i] += M[k][j]
        # M[i][i] is now 2 M[i][j] (+ M[j][j] = 0); loop continues with a nonzero diagonal
    return neg, zero


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--N', type=int, nargs='+', default=[2, 3, 4, 5])
    ap.add_argument('--Lmax', type=int, default=30)
    ap.add_argument('--Lmin', type=int, default=0)
    ap.add_argument('--exact', action='store_true')
    ap.add_argument('--exact-dim-max', type=int, default=120)
    ap.add_argument('--gamma', type=str, default=None, help='test against this rational instead of gamma_*')
    args = ap.parse_args()
    gam = Fraction(args.gamma) if args.gamma else GSTAR
    fails = 0
    for N in args.N:
        Lmin = max(N * (N - 1) // 2, args.Lmin)
        best = (math.inf, None)
        for L in range(Lmin, args.Lmax + 1):
            basis, H = block_float(N, L)
            ev = np.linalg.eigvalsh(H)
            asym = np.max(np.abs(H - H.T)) if len(basis) else 0
            ker = int(np.sum(np.abs(ev) < 1e-9))
            pos = ev[ev > 1e-9]
            mpos = float(pos.min()) if len(pos) else math.inf
            if mpos < best[0]:
                best = (mpos, L)
            line = f'N={N} L={L} dim={len(basis)} ker={ker} min_pos={mpos:.12f} max={ev.max() if len(ev) else 0:.6f}'
            if mpos < float(gam) - 1e-9:
                line += '  BELOW gamma'
                fails += 1
            if args.exact and len(basis) <= args.exact_dim_max:
                _, A, G = block_exact(N, L)
                negA, zeroA = inertia_neg_zero(A)
                M = [[A[i][j] - (gam * G[i] if i == j else 0) for j in range(len(G))] for i in range(len(G))]
                negM, zeroM = inertia_neg_zero(M)
                ok = (negA == 0 and negM == zeroA)  # eigenvalues equal to gamma are allowed (H^2 - gamma H >= 0)
                line += f'  exact: ker={zeroA} neg(A)={negA} #below_gamma={negM} at_gamma={zeroM} -> {"ok" if ok else "FAIL"}'
                if not ok:
                    fails += 1
                if zeroA != ker:
                    line += '  KER MISMATCH float/exact'
                    fails += 1
            print(line, flush=True)
        print(f'N={N}: smallest positive eigenvalue over L <= {args.Lmax}: {best[0]:.12f} at L={best[1]}', flush=True)
    print(f'{fails} FAIL / BELOW (gamma = {gam} = {float(gam):.14f})')
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
