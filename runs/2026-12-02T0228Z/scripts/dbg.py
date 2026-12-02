from emul import *
k1 = F(22052684289898, 10 ** 13); a = F('0.81172958462467962'); b = F('0.81172958462484056')
import sys
ratio=float(sys.argv[1]); N=int(sys.argv[2]); X=F(sys.argv[3])
AI = I(a, a + (b - a) / 8)
L, P = frob_start(k1, AI, 230); P = (P * 3).rnd()
ts = grid(X, ratio)
for i in range(len(ts) - 1):
    L, P, x, tl = step(k1, AI, ts[i], ts[i + 1] - ts[i], L, P, N)
    print(f"t={float(ts[i+1]):8.4f} qh={x:.3f} tail={tl:.1e} L={L} P={P}")
