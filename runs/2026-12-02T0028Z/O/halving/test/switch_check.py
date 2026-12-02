#!/usr/bin/env python3
"""O74, Theorem 1.2 link (run 2026-12-02T0028Z): OpenAI's switchCount vs the text's switches, exact rationals.

Text (excerpt, introduction): for a generic configuration and rank k, for a slope s that is not a determined slope,
mark the k points with smallest y - s x; as s increases the marked set changes by exchanging one point for another;
each change is a switch; S_k(P) = number of switches as s ranges over the reals.
OpenAI (ComparatorChallenges/HalvingLines.lean): switchCount P k = #{(i, j) : i < j, 0 < k < n, belowCount P i j = k - 1},
belowCount P i j = #{l : y_l - s x_l < y_i - s x_i} with s the slope of (P i, P j).
This script computes both on random generic configurations with integer coordinates (exact Fractions) and compares
them for every rank k. Agreement on many cases is evidence for the definitional link, not a proof.
"""
import random, sys
from fractions import Fraction as F
from itertools import combinations

def generic(P):
    n = len(P)
    if len({p[0] for p in P}) < n: return False
    for a, b, c in combinations(P, 3):
        if (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0]) == 0: return False
    slopes = [F(q[1]-p[1], q[0]-p[0]) for p, q in combinations(P, 2)]
    if len(set(slopes)) < len(slopes): return False
    return True  # the segment-intersection condition does not affect either count

def openai(P, k):
    n = len(P)
    if not (0 < k < n): return 0
    c = 0
    for i, j in combinations(range(n), 2):
        s = F(P[j][1]-P[i][1], P[j][0]-P[i][0])
        vi = P[i][1] - s*P[i][0]
        below = sum(1 for l in range(n) if P[l][1] - s*P[l][0] < vi)
        if below == k - 1: c += 1
    return c

def text(P, k):
    n = len(P)
    slopes = sorted({F(q[1]-p[1], q[0]-p[0]) for p, q in combinations(P, 2)})
    probes = [slopes[0] - 1] + [(a + b) / 2 for a, b in zip(slopes, slopes[1:])] + [slopes[-1] + 1]
    def marked(s):
        vals = sorted(range(n), key=lambda l: P[l][1] - s*P[l][0])
        return frozenset(vals[:k])
    ms = [marked(s) for s in probes]
    changes = 0
    for a, b in zip(ms, ms[1:]):
        if a != b:
            assert len(a - b) == 1, "a change exchanges more than one point"
            changes += 1
    return changes

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
cases = mism = 0
for trial in range(400):
    n = random.randint(2, 11)
    while True:
        P = [(random.randint(-40, 40), random.randint(-40, 40)) for _ in range(n)]
        if generic(P): break
    for k in range(0, n + 1):
        a, b = openai(P, k), text(P, k)
        cases += 1
        if a != b:
            mism += 1
            if mism <= 5: print('MISMATCH', n, k, a, b, P)
print(f'configurations 400, (configuration, rank) cases {cases}, mismatches {mism}')
