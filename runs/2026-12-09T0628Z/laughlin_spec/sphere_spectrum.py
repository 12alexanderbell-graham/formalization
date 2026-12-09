#!/usr/bin/env python3
r"""Finite-size spectra of OpenAI's frozen spherical V1 Hamiltonian (Laughlin family O156; run 2026-12-09T0628Z, auditor).

The Hamiltonian is built exactly as `OAI.LaughlinFock.hamiltonian` (ComparatorChallenges/LaughlinFock.lean at openai/math
3344da5): H_Q = sum_{p < 2Q-1} B_p^dagger B_p, B_p = sum_{i<j} v_p(i,j) c_j c_i, with v_p(i,j) = sqrt2 * pairCoefficient
(= lem:pair's coefficient, i+j = p+1) and c_j |B> = (-1)^{#{i in B, i < j}} |B \ j>. Run 0428Z proved in Lean
(closure/PairSpin.lean) that these v_p span pair spin Q-1, so this is the physics V1 Hamiltonian.

H commutes with N and with M = sum of occupied orbitals (L_z = M - N Q / 2), and every SU(2) multiplet with total L
meets the central sector (L_z = 0, or 1/2), so the central sector of each N carries the whole spectrum of H_{N,Q}.

Modes:
  --laughlin N...  : Q = 3(N-1), central sector; lowest eigenvalues (shift-invert eigsh beyond --dense-max);
                     reports the zero-mode count and the gap above it, against thm:main's 1/25.
  --fock Q...      : every N = 2..Q+1 at flux Q, central sector, dense; smallest positive eigenvalue of H_Q on F_Q,
                     against gamma_* (thm:fock is asymptotic in Q: finite Q may lie below gamma_* without contradiction).
"""
import argparse, itertools, math, sys
import numpy as np
import scipy.sparse as sps
import scipy.sparse.linalg as spla

GSTAR = 4616733319001 / 10**14


def descf(n, k):
    return math.prod(range(n - k + 1, n + 1)) if k > 0 else 1


def vcoef(Q, p, i, j):
    """sqrt2 * OAI.Laughlin.pairCoefficient Q p i j  (i < j, i + j = p + 1)."""
    if i + j != p + 1:
        return 0.0
    num = descf(Q, i) * descf(Q, j) * math.factorial(p)
    den = Q * descf(2 * Q - 2, p) * math.factorial(i) * math.factorial(j)
    return (i - j) * math.sqrt(num / den)


def sector(Q, N, M):
    out = []
    def rec(prefix, start, left, k):
        if k == 0:
            if left == 0:
                out.append(tuple(prefix))
            return
        j = start
        while j <= Q and k * j + k * (k - 1) // 2 <= left:
            # the largest k orbitals available sum to at most k*Q - k(k-1)/2
            if left - j <= (k - 1) * Q - (k - 1) * (k - 2) // 2 or k == 1:
                rec(prefix + [j], j + 1, left - j, k - 1)
            j += 1
    rec([], 0, M, N)
    return out


def hamiltonian(Q, N, M):
    basis = sector(Q, N, M)
    n = len(basis)
    rows, cols, vals = [], [], []
    tgt = {}
    for col, S in enumerate(basis):
        for a_i in range(N):
            for b_i in range(a_i + 1, N):
                a, b = S[a_i], S[b_i]
                # c_a first (sign (-1)^{a_i}), then c_b on S \ a (b's index there is b_i - 1)
                sg = (-1) ** a_i * (-1) ** (b_i - 1)
                val = vcoef(Q, a + b - 1, a, b) * sg
                if val == 0.0:
                    continue
                S2 = S[:a_i] + S[a_i + 1:b_i] + S[b_i + 1:]
                key = (a + b, S2)
                r = tgt.setdefault(key, len(tgt))
                rows.append(r); cols.append(col); vals.append(val)
    B = sps.csr_matrix((vals, (rows, cols)), shape=(len(tgt), n))
    return basis, (B.T @ B).tocsr()


def central(Q, N):
    return (N * Q) // 2


def low_eigs(H, k, dense_max):
    n = H.shape[0]
    if n <= dense_max:
        return np.linalg.eigvalsh(H.toarray())[:k]
    w = spla.eigsh(H, k=k, sigma=-0.05, which='LM', return_eigenvectors=False, tol=1e-12)
    return np.sort(w)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--laughlin', type=int, nargs='*', default=[])
    ap.add_argument('--fock', type=int, nargs='*', default=[])
    ap.add_argument('--dense-max', type=int, default=4000)
    ap.add_argument('--k', type=int, default=8)
    a = ap.parse_args()
    for N in a.laughlin:
        Q = 3 * (N - 1)
        basis, H = hamiltonian(Q, N, central(Q, N))
        w = low_eigs(H, a.k, a.dense_max)
        zero = int(np.sum(np.abs(w) < 1e-8))
        pos = w[w > 1e-8]
        gap = pos.min() if len(pos) else float('nan')
        print(f'laughlin N={N} Q={Q} central dim={len(basis)} zero modes={zero} gap={gap:.10f} '
              f'(>= 1/25: {gap >= 0.04}) lowest={np.array2string(w, precision=6)}', flush=True)
    for Q in a.fock:
        worst = (math.inf, None)
        for N in range(2, Q + 2):
            basis, H = hamiltonian(Q, N, central(Q, N))
            if not basis:
                continue
            w = np.linalg.eigvalsh(H.toarray()) if len(basis) <= a.dense_max else low_eigs(H, 60, 0)
            pos = w[w > 1e-8]
            m = pos.min() if len(pos) else math.inf
            if m < worst[0]:
                worst = (m, N)
            print(f'fock Q={Q} N={N} dim={len(basis)} zero={int(np.sum(np.abs(w) < 1e-8))} min_pos={m:.10f}', flush=True)
        print(f'fock Q={Q}: smallest positive eigenvalue of H_Q over all N: {worst[0]:.10f} (N={worst[1]}); '
              f'gamma_* = {GSTAR:.10f}; above: {worst[0] >= GSTAR}', flush=True)


if __name__ == '__main__':
    main()
