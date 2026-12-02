#!/usr/bin/env python3
"""Generator (run 2026-12-02T0228Z): exact emulation of `Work/Quantum/RadialSteps.lean` (boxStep, colV, colW, cof,
frobBox; outward rounding to 2^-200, Fractions) and emission of `Work/Quantum/RadialCert.lean`: the stated boxes
B_1 ... B_10 (each the emulated box rounded outward to 2^-130), the q of each step (smallest 2^-20 multiple passing
the GeomBound inequality), and the final sign checks. The kernel recomputes every box; this script only proposes."""
from fractions import Fraction as F
import math, sys

RD = 2 ** 200
def rdn(x): return F(math.floor(x * RD), RD)
def rup(x): return F(math.ceil(x * RD), RD)
class Iv:
    __slots__ = ('lo', 'hi')
    def __init__(s, lo, hi): s.lo = F(lo); s.hi = F(hi)
def pt(c): return Iv(c, c)
def iadd(a, b): return Iv(a.lo + b.lo, a.hi + b.hi)
def ineg(a): return Iv(-a.hi, -a.lo)
def ismul(c, a): return Iv(c * a.lo, c * a.hi)
def imul(a, b):
    p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    return Iv(min(min(p[0], p[1]), min(p[2], p[3])), max(max(p[0], p[1]), max(p[2], p[3])))
def rnd(a): return Iv(rdn(a.lo), rup(a.hi))

def prm(k, A, t0, h):
    return (t0 ** 2 - 1, 2 * t0 * h, h ** 2, h ** 2 * (4 * t0 - k * t0 ** 2 + A), h ** 3 * (4 - 2 * k * t0), -(h ** 4 * k))

def trun(p, X, Y, M):
    w0, w1, w2, v0, v1, v2 = p
    E2 = rnd(imul(pt(F(-1) / (2 * w0)), iadd(imul(pt(w1), Y), imul(pt(v0), X))))
    E3 = rnd(imul(pt(F(-1) / (6 * w0)), iadd(iadd(imul(pt(4 * w1), E2), imul(pt(2 * w2 + v0), Y)), imul(pt(v1), X))))
    st = [X, Y, E2, E3, pt(0), pt(0)]
    for n in range(M):
        e0, e1, e2, e3, s0, s1 = st
        num = iadd(iadd(iadd(imul(pt(w1 * (n + 3) ** 2), e3), imul(pt(w2 * (n + 2) * (n + 3) + v0), e2)),
                        imul(pt(v1), e1)), imul(pt(v2), e0))
        st = [e1, e2, e3, rnd(imul(pt(F(-1) / (w0 * (n + 3) * (n + 4))), num)), rnd(iadd(s0, e0)),
              rnd(iadd(s1, imul(pt(F(n + 1)), e1)))]
    return st

def mag(I): return max(abs(I.lo), abs(I.hi))
def cof(st, q): return max(max(mag(st[0]), mag(st[1]) / q), max(mag(st[2]) / q ** 2, mag(st[3]) / q ** 3))
def colV(p, X, Y, M, q):
    st = trun(p, X, Y, M); t = cof(st, q) / (1 - q); return iadd(st[4], Iv(-t, t))
def colW(p, X, Y, M, q):
    st = trun(p, X, Y, M); C = cof(st, q); t = C * (q * M / (1 - q) + q / (1 - q) ** 2); return iadd(st[5], Iv(-t, t))

def char(p, M, q):
    w0, w1, w2, v0, v1, v2 = p
    ga = w1 / w0; gb = (w2 + abs(v0) / ((M + 3) * (M + 4))) / w0
    gc = abs(v1) / (w0 * (M + 3) * (M + 4)); gd = abs(v2) / (w0 * (M + 3) * (M + 4))
    return ga * q ** 3 + gb * q ** 2 + gc * q + gd <= q ** 4

def choose_q(p, M):
    lo, hi = F(0), F(1)
    for _ in range(40):
        mid = (lo + hi) / 2
        if char(p, M, mid): hi = mid
        else: lo = mid
    q = F(math.ceil(hi * 2 ** 20), 2 ** 20)
    while not char(p, M, q): q += F(1, 2 ** 20)
    assert 0 < q < 1
    return q

def boxStep(k, A, t0, h, M, q, B):
    p = prm(k, A, t0, h)
    Y = imul(pt(h / (t0 ** 2 - 1)), B[1])
    L = rnd(iadd(imul(B[0], colV(p, pt(1), pt(0), M, q)), imul(Y, colV(p, pt(0), pt(1), M, q))))
    P = rnd(imul(pt(((t0 + h) ** 2 - 1) / h), iadd(imul(B[0], colW(p, pt(1), pt(0), M, q)), imul(Y, colW(p, pt(0), pt(1), M, q)))))
    return (L, P)

def frobBox(k, A, N):
    V0 = pt(4 - k + A)
    c1 = imul(pt(F(-1, 2)), V0)
    b2 = ismul(F(1, 8), iadd(imul(ineg(iadd(pt(2), V0)), c1), pt(-(4 - 2 * k))))
    st = [pt(1), c1, b2, pt(0), pt(0)]   # b0 b1 b2 gs ms
    for n in range(N):
        b0, b1, b2, gs, ms = st
        t = Iv(-((n + 2) * (n + 3) + (4 - k + A)), -((n + 2) * (n + 3) + (4 - k + A)))
        num = iadd(iadd(imul(t, b2), imul(pt(-(4 - 2 * k)), b1)), imul(pt(k), b0))
        st = [b1, b2, rnd(ismul(F(1, 2 * (n + 3) ** 2), num)), rnd(iadd(gs, ismul(F(n + 1), b1))), rnd(iadd(ms, b0))]
    C = F(12) ** 19 * F(2, 3) ** N
    return (iadd(st[4], Iv(-3 * C, 3 * C)), ismul(F(3), iadd(st[3], Iv(-(C * (2 * N + 6)), C * (2 * N + 6)))))

G = 2 ** 130
def widen(I): return Iv(F(math.floor(I.lo * G) - 1, G), F(math.ceil(I.hi * G) + 1, G))

def lq(x):
    x = F(x)
    if x.denominator == 1: return f"({x.numerator} : ℚ)"
    return f"({x.numerator} / {x.denominator} : ℚ)"
def liv(I): return f"⟨{lq(I.lo)}, {lq(I.hi)}⟩"

GRID = [F(x) for x in ['2', '5/2', '3', '15/4', '9/2', '11/2', '13/2', '8', '10', '12', '15']]
M = 76; NF = 240
k1 = F(22052684289898, 10 ** 13); k2 = F(22052684289900, 10 ** 13)
aQ = F(81172958462467962, 10 ** 17); bQ = F(81172958462484056, 10 ** 17)

def chain(k, A):
    B = frobBox(k, A, NF)
    out = []
    for i in range(len(GRID) - 1):
        t0 = GRID[i]; h = GRID[i + 1] - t0
        q = choose_q(prm(k, A, t0, h), M)
        R = boxStep(k, A, t0, h, M, q, B)
        Bn = (widen(R[0]), widen(R[1]))
        out.append((t0, h, q, Bn))
        print(f"  t={float(t0 + h):6.3f} q={float(q):.4f} L in [{float(R[0].lo):.6e}, {float(R[0].hi):.6e}] "
              f"P in [{float(R[1].lo):.6e}, {float(R[1].hi):.6e}]", file=sys.stderr)
        B = Bn
    return out

if __name__ == '__main__':
    print("under (k1, a):", file=sys.stderr); U = chain(k1, aQ)
    print("over (k2, b):", file=sys.stderr); O = chain(k2, bQ)
    assert U[-1][3][0].hi < 0
    assert O[-1][3][0].lo > 0 and O[-1][3][1].lo > 0
    with open(sys.argv[1], 'w') as f:
        for name, ch in (('U', U), ('O', O)):
            for i, (t0, h, q, B) in enumerate(ch, 1):
                f.write(f"def {name}{i} : Iv × Iv := ({liv(B[0])},\n  {liv(B[1])})\n")
                f.write(f"def {name}q{i} : ℚ := {lq(q)}\n")
        f.write("-- grid " + " ".join(str(t) for t in GRID) + "\n")
