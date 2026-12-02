#!/usr/bin/env python3
"""Exact-rational emulation (not evidence; run 2026-12-02T0228Z) of the planned Lean certificate of H2+ step 4 (iii):
interval state (L, P), P = (xi^2 - 1) L', carried from xi = 2 by Taylor steps at regular points; coefficients by the
FluxSeries recurrence w = (t0^2 - 1, 2 t0, 1), v = (4 t0 - k t0^2 + A, 4 - 2 k t0, -k); tail by GeomBound from index M.
Start: Frobenius partial sums at u = 1 with the uniform tail of fc_geom (CF (2/3)^n)."""
from fractions import Fraction as F
import sys, math
PREC = 200
SC = 2 ** PREC
def rdn(x): return F(math.floor(x * SC), SC)
def rup(x): return F(-math.floor(-x * SC), SC)
class I:
    __slots__ = ('lo', 'hi')
    def __init__(s, lo, hi=None): s.lo = F(lo); s.hi = F(lo if hi is None else hi)
    def __add__(s, o): o = o if isinstance(o, I) else I(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-(o if isinstance(o, I) else I(o)))
    def __mul__(s, o):
        o = o if isinstance(o, I) else I(o)
        p = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi); return I(min(p), max(p))
    __rmul__ = __mul__
    def rnd(s): return I(rdn(s.lo), rup(s.hi))
    def mag(s): return max(abs(s.lo), abs(s.hi))
    def w(s): return s.hi - s.lo
    def __repr__(s): return f"[{float(s.lo):.10e}, {float(s.hi):.10e}] w={float(s.w()):.2e}"

def frob_start(k, AI, N):
    """RL(1) and RLd(1) partial sums, tails CF (2/3)^N * 3 and CF * sum_{n>=N} n (2/3)^(n-1)."""
    V0 = I(4 - k + AI.lo, 4 - k + AI.hi)
    c = [I(1), I(F(-1, 2)) * V0]
    c.append((-(I(2) + V0) * c[1] + I(-(4 - 2 * k))) * F(1, 8))
    for n in range(N):
        t = I(-((n + 2) * (n + 3) + (4 - k + AI.hi)), -((n + 2) * (n + 3) + (4 - k + AI.lo)))
        num = t * c[n + 2] + I(-(4 - 2 * k)) * c[n + 1] + I(k) * c[n]
        c.append((num * F(1, 2 * (n + 3) ** 2)).rnd())
    S = sum(c[:N], I(0)); D = sum((j * c[j] for j in range(1, N)), I(0))
    CF = F(12) ** 19
    q = F(2, 3)
    tv = 3 * CF * q ** N
    # sum_{n>=N} n q^n = q^N (N (1-q) + q)/(1-q)^2 ; derivative tail sum n c_n with |c_n|<=CF q^n
    td = CF * q ** N * (N * (1 - q) + q) / (1 - q) ** 2
    return S + I(-tv, tv), D + I(-td, td)

def step(k, AI, t0, h, L0, P0, N, M=None):
    """State at t0 + h from interval state (L0, P0) at t0."""
    t0 = F(t0); h = F(h)
    D = t0 * t0 - 1
    v0 = I(4 * t0 - k * t0 * t0 + AI.lo, 4 * t0 - k * t0 * t0 + AI.hi)
    v1 = 4 - 2 * k * t0; v2 = -k
    d = [L0, (P0 * (1 / D)).rnd()]
    # Rec.r0: 2 D b2 + w1 b1 + v0 b0 = 0 ; r1: 6 D b3 + 4 w1 b2 + (2 + v0) b1 + v1 b0 = 0
    d.append(((I(2 * t0) * d[1] + v0 * d[0]) * F(-1, 2) * (1 / D)).rnd())
    d.append(((I(8 * t0) * d[2] + (I(2) + v0) * d[1] + I(v1) * d[0]) * F(-1, 6) * (1 / D)).rnd())
    for n in range(N - 4):
        num = I(2 * t0 * (n + 3) ** 2) * d[n + 3] + (I((n + 2) * (n + 3)) + v0) * d[n + 2] + I(v1) * d[n + 1] + I(v2) * d[n]
        d.append((num * F(-1, D * (n + 3) * (n + 4))).rnd())
    # d has N entries d_0..d_{N-1}
    # geometric bound for n >= M0 = N - 4: |d_{M0 + j}| <= C q^j ; recurrence for index >= M0 + 4 uses n >= M0
    M0 = N - 4
    V0 = v0.mag(); den = D * (M0 + 3) * (M0 + 4)
    al = 2 * t0 / D; be = (1 + V0 / ((M0 + 3) * (M0 + 4))) / D
    ga = abs(v1) / den; de = abs(v2) / den
    qf = (float(t0) + math.sqrt(2 * float(t0) ** 2 - 1)) / float(D)
    q = F(qf).limit_denominator(10 ** 6) * F(1001, 1000)
    while al * q ** 3 + be * q ** 2 + ga * q + de > q ** 4: q *= F(1001, 1000)
    C = max(d[M0 + j].mag() / q ** j for j in range(4))
    assert q * h < 1, (float(q * h))
    x = q * h
    # values: L = sum d_n h^n ; L' = sum n d_n h^(n-1)
    Ls = I(0); Ds = I(0); pw = I(1)
    for n in range(N):
        if n < M0:
            Ls = (Ls + d[n] * pw).rnd()
        if 1 <= n < M0:
            Ds = (Ds + d[n] * (n * (pw * (1 / h)))).rnd()
        pw = (pw * I(h)).rnd()
    # tail from index M0: |sum_{j>=0} d_{M0+j} h^{M0+j}| <= C h^M0 / (1 - x)
    tL = C * h ** M0 / (1 - x)
    # derivative tail: sum_{j>=0} (M0+j) C q^j h^(M0+j-1) = C h^(M0-1) (M0/(1-x) + x/(1-x)^2)
    tD = C * h ** (M0 - 1) * (M0 / (1 - x) + x / (1 - x) ** 2)
    L1 = Ls + I(-tL, tL); dL1 = Ds + I(-tD, tD)
    t1 = t0 + h
    P1 = (dL1 * (t1 * t1 - 1)).rnd()
    return L1, P1, float(x), float(max(tL, tD))

def grid(X, ratio):
    ts = [F(2)]
    while ts[-1] < X:
        t = ts[-1]; h = F(ratio * t).limit_denominator(16); h = min(h, X - t); ts.append(t + h)
    return ts

if __name__ == '__main__':
    k1 = F(22052684289898, 10 ** 13); k2 = F(22052684289900, 10 ** 13)
    a = F('0.81172958462467962'); b = F('0.81172958462484056')
    X = F(sys.argv[1]) if len(sys.argv) > 1 else F(31, 2)
    ratio = float(sys.argv[2]) if len(sys.argv) > 2 else 0.25
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 120
    pieces = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    NF = int(sys.argv[5]) if len(sys.argv) > 5 else 230
    ts = grid(X, ratio); print("grid", [str(t) for t in ts])
    for kn, k, worst in [('k1', k1, 0), ('k2', k2, pieces - 1)]:
        for j in [worst, pieces - 1 - worst]:
            AI = I(a + (b - a) * j / pieces, a + (b - a) * (j + 1) / pieces)
            L, P = frob_start(k, AI, NF); P = (P * 3).rnd()
            print(f"{kn} piece {j}: start L={L} P={P}")
            for i in range(len(ts) - 1):
                L, P, x, tl = step(k, AI, ts[i], ts[i + 1] - ts[i], L, P, N)
            print(f"   X={float(ts[-1])}: L={L} P={P} (last qh={x:.3f})")
