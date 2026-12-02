#!/usr/bin/env python3
"""Emulation (not evidence; run 2026-12-02T0228Z) of the planned Lean certificate, scaled steps: on [t0, t0 + h] the
series is in sigma = (t - t0)/h in [0, 1], FluxSeries with w = (D, 2 t0 h, h^2), v = (h^2 v0, h^3 v1, h^4 v2),
D = t0^2 - 1, v0 = 4 t0 - k t0^2 + A, v1 = 4 - 2 k t0, v2 = -k; P(t0 + h) = (t1^2 - 1) L_sigma(1) / h.
Coefficients e_n for data (L, P) = (L0, P0): e0 = L0, e1 = h P0 / D. Tail: GeomBound from index M = N - 4."""
from emul import I, F, frob_start, grid, math
import sys

def coeffs(t0, h, k, A, e0, e1, N):
    D = t0 * t0 - 1
    w0, w1, w2 = D, 2 * t0 * h, h * h
    v0 = h * h * (4 * t0 - k * t0 * t0 + A); v1 = h ** 3 * (4 - 2 * k * t0); v2 = h ** 4 * (-k)
    e = [e0, e1]
    # r0: 2 w0 e2 + w1 e1 + v0 e0 = 0 ; r1: 6 w0 e3 + 4 w1 e2 + (2 w2 + v0) e1 + v1 e0 = 0
    e.append(((I(w1) * e[1] + I(v0) * e[0]) * (F(-1) / (2 * w0))).rnd())
    e.append(((I(4 * w1) * e[2] + I(2 * w2 + v0) * e[1] + I(v1) * e[0]) * (F(-1) / (6 * w0))).rnd())
    for n in range(N - 4):
        num = I(w1 * (n + 3) ** 2) * e[n + 3] + I(w2 * (n + 2) * (n + 3) + v0) * e[n + 2] + I(v1) * e[n + 1] + I(v2) * e[n]
        e.append((num * (F(-1) / (w0 * (n + 3) * (n + 4)))).rnd())
    return e, (w0, w1, w2, v0, v1, v2)

def geom(e, prm, M):
    """q, C with |e_{M+j}| <= C q^j for all j, by geom_bound on the shifted sequence (recurrence for n >= M)."""
    w0, w1, w2, v0, v1, v2 = prm
    den = w0 * (M + 3) * (M + 4)
    al = abs(w1) / w0  # w1 (n+3)^2 / (w0 (n+3)(n+4)) <= w1/w0
    be = (abs(w2) + abs(v0) / ((M + 3) * (M + 4))) / w0
    ga = abs(v1) / den; de = abs(v2) / den
    # smallest q on a grid with al q^3 + be q^2 + ga q + de <= q^4
    lo, hi = F(0), F(1)
    for _ in range(40):
        mid = (lo + hi) / 2
        if al * mid ** 3 + be * mid ** 2 + ga * mid + de <= mid ** 4: hi = mid
        else: lo = mid
    q = F(math.ceil(float(hi) * 2 ** 20), 2 ** 20)
    assert al * q ** 3 + be * q ** 2 + ga * q + de <= q ** 4
    C = max(e[M + j].mag() / q ** j for j in range(4))
    return q, C

def sums(e, M, q, C):
    S = sum(e[:M], I(0)); S1 = sum((n * e[n] for n in range(1, M)), I(0))
    assert q < 1
    tv = C / (1 - q)
    td = C * (M / (1 - q) + q / (1 - q) ** 2)
    return S + I(-tv, tv), S1 + I(-td, td)

def basis(t0, h, k, A, N):
    D = t0 * t0 - 1; t1 = t0 + h; M = N - 4
    cols = []
    for e0, e1 in ((I(1), I(0)), (I(0), I(h / D))):
        e, prm = coeffs(t0, h, k, A, e0, e1, N)
        q, C = geom(e, prm, M)
        Lv, Ls = sums(e, M, q, C)
        cols.append((Lv, (Ls * ((t1 * t1 - 1) / h)).rnd(), float(q)))
    return [[cols[0][0], cols[1][0]], [cols[0][1], cols[1][1]]], max(cols[0][2], cols[1][2])

def seqstep(t0, h, k, A, L0, P0, N):
    D = t0 * t0 - 1; t1 = t0 + h; M = N - 4
    e, prm = coeffs(t0, h, k, A, L0, (P0 * (h / D)).rnd(), N)
    q, C = geom(e, prm, M)
    Lv, Ls = sums(e, M, q, C)
    return Lv, (Ls * ((t1 * t1 - 1) / h)).rnd(), float(q)

def mv(Mx, v): return [(Mx[0][0] * v[0] + Mx[0][1] * v[1]).rnd(), (Mx[1][0] * v[0] + Mx[1][1] * v[1]).rnd()]

if __name__ == '__main__':
    k1 = F(22052684289898, 10 ** 13); k2 = F(22052684289900, 10 ** 13)
    a = F('0.81172958462467962'); b = F('0.81172958462484056')
    X = F(sys.argv[1]); ratio = float(sys.argv[2]); N = int(sys.argv[3]); NF = int(sys.argv[4]); mode = sys.argv[5]
    ts = grid(X, ratio); print(len(ts) - 1, "steps", [str(t) for t in ts])
    for kn, k, A in [('k1,a', k1, a), ('k2,b', k2, b)]:
        L, P = frob_start(k, I(A), NF); P = (P * 3).rnd()
        st = [L, P]
        for i in range(len(ts) - 1):
            t0 = ts[i]; h = ts[i + 1] - t0
            if mode == 'seq':
                L1, P1, q = seqstep(t0, h, k, A, st[0], st[1], N); st = [L1, P1]
            else:
                Mx, q = basis(t0, h, k, A, N); st = mv(Mx, st)
            print(f"   {kn} t={float(ts[i+1]):.4f} q={q:.3f} L={st[0]} P={st[1]}")
