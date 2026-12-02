#!/usr/bin/env python3
"""Emulation (not evidence; run 2026-12-02T0228Z), fundamental-matrix variant: per step the two basis solutions
(data (L, P) = (1, 0) and (0, 1)) with A an interval, then the interval state is mapped by the 2x2 interval matrix."""
from emul import I, F, frob_start, grid, math
import sys

def basis_step(k, AI, t0, h, N):
    t0 = F(t0); h = F(h); D = t0 * t0 - 1; t1 = t0 + h
    v0 = I(4 * t0 - k * t0 * t0 + AI.lo, 4 * t0 - k * t0 * t0 + AI.hi)
    v1 = 4 - 2 * k * t0; v2 = -k
    cols = []
    M0 = N - 4
    for init in ((I(1), I(0)), (I(0), I(1) * (1 / D))):
        d = list(init)
        d.append(((I(2 * t0) * d[1] + v0 * d[0]) * F(-1, 2) * (1 / D)).rnd())
        d.append(((I(8 * t0) * d[2] + (I(2) + v0) * d[1] + I(v1) * d[0]) * F(-1, 6) * (1 / D)).rnd())
        for n in range(N - 4):
            num = I(2 * t0 * (n + 3) ** 2) * d[n + 3] + (I((n + 2) * (n + 3)) + v0) * d[n + 2] + I(v1) * d[n + 1] + I(v2) * d[n]
            d.append((num * F(-1, D * (n + 3) * (n + 4))).rnd())
        V0 = v0.mag(); den = D * (M0 + 3) * (M0 + 4)
        al = 2 * t0 / D; be = (1 + V0 / ((M0 + 3) * (M0 + 4))) / D
        ga = abs(v1) / den; de = abs(v2) / den
        qf = (float(t0) + math.sqrt(2 * float(t0) ** 2 - 1)) / float(D)
        q = F(qf).limit_denominator(10 ** 6) * F(1001, 1000)
        while al * q ** 3 + be * q ** 2 + ga * q + de > q ** 4: q *= F(1001, 1000)
        C = max(d[M0 + j].mag() / q ** j for j in range(4))
        x = q * h; assert x < 1
        Ls = I(0); Ds = I(0); pw = I(1); pwm = I(0)
        for n in range(M0):
            Ls = (Ls + d[n] * pw).rnd()
            if n >= 1: Ds = (Ds + d[n] * (n * pwm)).rnd()
            pwm = pw; pw = (pw * I(h)).rnd()
        tL = C * h ** M0 / (1 - x)
        tD = C * h ** (M0 - 1) * (M0 / (1 - x) + x / (1 - x) ** 2)
        L1 = Ls + I(-tL, tL); P1 = ((Ds + I(-tD, tD)) * (t1 * t1 - 1)).rnd()
        cols.append((L1, P1))
    return [[cols[0][0], cols[1][0]], [cols[0][1], cols[1][1]]], float(x)

def mv(Mx, v): return [(Mx[0][0] * v[0] + Mx[0][1] * v[1]).rnd(), (Mx[1][0] * v[0] + Mx[1][1] * v[1]).rnd()]
def mm(A, B): return [[(A[i][0] * B[0][j] + A[i][1] * B[1][j]).rnd() for j in range(2)] for i in range(2)]

if __name__ == '__main__':
    k1 = F(22052684289898, 10 ** 13); k2 = F(22052684289900, 10 ** 13)
    a = F('0.81172958462467962'); b = F('0.81172958462484056')
    X = F(sys.argv[1]); ratio = float(sys.argv[2]); N = int(sys.argv[3]); pieces = int(sys.argv[4]); mode = sys.argv[5]
    verbose = len(sys.argv) > 6
    ts = grid(X, ratio); print("grid", len(ts) - 1, "steps", [str(t) for t in ts])
    for kn, k, js in [('k1', k1, [0, pieces - 1]), ('k2', k2, [pieces - 1, 0])]:
        for j in js:
            AI = I(a + (b - a) * j / pieces, a + (b - a) * (j + 1) / pieces)
            L, P = frob_start(k, AI, 230); P = (P * 3).rnd()
            st = [L, P]; Phi = [[I(1), I(0)], [I(0), I(1)]]
            for i in range(len(ts) - 1):
                Mx, x = basis_step(k, AI, ts[i], ts[i + 1] - ts[i], N)
                if mode == 'seq': st = mv(Mx, st)
                else: Phi = mm(Mx, Phi)
                if verbose and mode == 'seq': print(f"   t={float(ts[i+1]):.4f} qh={x:.3f} L={st[0]} P={st[1]}")
            if mode != 'seq': st = mv(Phi, st)
            print(f"{kn} piece {j}/{pieces}: X={float(ts[-1])}: L={st[0]} P={st[1]}")
