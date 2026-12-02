from emul import *
k = F(22052684289898, 10 ** 13); A = F('0.81172958462467962')
t0 = F(479,40); h = F(3); D = t0*t0-1
v0 = I(4 * t0 - k * t0 * t0 + A); v1 = 4 - 2 * k * t0; v2 = -k
d = [I(1), I(0)]
d.append(((I(2 * t0) * d[1] + v0 * d[0]) * F(-1, 2) * (1 / D)).rnd())
d.append(((I(8 * t0) * d[2] + (I(2) + v0) * d[1] + I(v1) * d[0]) * F(-1, 6) * (1 / D)).rnd())
for n in range(116):
    num = I(2 * t0 * (n + 3) ** 2) * d[n + 3] + (I((n + 2) * (n + 3)) + v0) * d[n + 2] + I(v1) * d[n + 1] + I(v2) * d[n]
    d.append((num * F(-1, D * (n + 3) * (n + 4))).rnd())
for n in [0,2,4,8,16,32,64,100,116,119]:
    print(n, float(d[n].lo), float(d[n].w()), float(d[n].mag()*h**n))
