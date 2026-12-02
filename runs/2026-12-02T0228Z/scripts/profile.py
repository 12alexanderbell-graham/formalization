#!/usr/bin/env python3
"""Float plan (not evidence; run 2026-12-02T0228Z): profile of the radial solution from xi = 2 at the worst corners
of the bracket, to choose where the under/over events are certified and how small a step must be."""
import sys, mpmath as mp
sys.path.insert(0, '../../2026-11-26T1628Z/scripts')
import h2p_float as H
mp.mp.dps = 60
k1 = mp.mpf(22052684289898) / 10**13; k2 = mp.mpf(22052684289900) / 10**13
a = mp.mpf('0.81172958462467962'); b = mp.mpf('0.81172958462484056')
def prof(k, A, X=24, ratio=mp.mpf('0.25')):
    x = mp.mpf(2); L, dL = H.xi_frob(k, A, x - 1); out = [(x, L, dL)]
    while x < X:
        h = min(ratio * (x - 1), X - x); L, dL = H.xi_step(k, A, x, L, dL, h); x += h; out.append((x, L, dL))
    return out
for kn, k, A in [('k1,b', k1, b), ('k1,a', k1, a), ('k2,a', k2, a), ('k2,b', k2, b)]:
    print(kn)
    for x, L, dL in prof(k, A):
        print(f"  x={mp.nstr(x,6):>8} L={mp.nstr(L,8):>16} P={mp.nstr((x*x-1)*dL,8):>16}")
