#!/usr/bin/env python3
"""Emulation (not evidence; run 2026-12-02T0228Z), point A: under at (k1, a), over at (k2, b), both variants."""
from emul import I, F, frob_start, grid, step
from emul2 import basis_step, mv
import sys
k1 = F(22052684289898, 10 ** 13); k2 = F(22052684289900, 10 ** 13)
a = F('0.81172958462467962'); b = F('0.81172958462484056')
X = F(sys.argv[1]); ratio = float(sys.argv[2]); N = int(sys.argv[3]); NF = int(sys.argv[4]); mode = sys.argv[5]
ts = grid(X, ratio); print(len(ts) - 1, "steps", [str(t) for t in ts])
for kn, k, A in [('k1,a', k1, a), ('k2,b', k2, b)]:
    AI = I(A)
    L, P = frob_start(k, AI, NF); P = (P * 3).rnd()
    print(f"{kn}: start L={L} P={P}")
    st = [L, P]
    for i in range(len(ts) - 1):
        if mode == 'seq':
            L1, P1, x, tl = step(k, AI, ts[i], ts[i + 1] - ts[i], st[0], st[1], N); st = [L1, P1]
        else:
            Mx, x = basis_step(k, AI, ts[i], ts[i + 1] - ts[i], N); st = mv(Mx, st)
        print(f"   t={float(ts[i+1]):.4f} qh={x:.3f} L={st[0]} P={st[1]}")
