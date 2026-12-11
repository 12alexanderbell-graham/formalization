# Referee report: are reader B's Theorem 1.2 / 1.3 hypotheses vacuous?

**Verdict: NOT vacuous. The hypotheses are jointly satisfiable, kernel-checked in Lean,
with no `sorry`, no new axioms, no `native_decide`.**

File: `NonVacB.lean` (module `Machine4.NonVacB`, imports `Readings.Lat4B`).

Compile line:

```
/home/claude/formalization/runs/2026-12-11T0828Z/A/lat4/machineB/compileB.sh Machine4.NonVacB \
  /home/claude/formalization/runs/2026-12-11T0828Z/A/lat4/machineB/referee/NonVacB.lean
```

Result: `exit 0 Machine4.NonVacB; olean: yes; axioms lines: 1, non-standard: 0`

```
'Machine4.NonVacB.hyps_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What is proved

`Machine4.NonVacB.hyps_satisfiable` : the conjunction of *all* hypotheses of
`ReaderLat4B.reading_thm_1_2` (verbatim; they are identical to those of `reading_thm_1_3`),
including `1 ≤ c`, holds for an explicit witness.

## The witness

| parameter | value |
|---|---|
| `c` | `9` (so `n^c = 3^9 = 19683`) |
| `n, k, m, q` | `3, 1, 1, 8` (so `n' = k*n = 3`) |
| `α2` | `1/4`, hence `α = √α2 = 1/2` and the Gaussian width is `s = α q = 4` |
| `p` | `8192` |
| `B, d` | identity matrix (`det = 1 ≠ 0`), `d = 1` |
| `O` | `acc w = if w = tgtW then 1 else 0`, `tgtW = encSamples 1 3 0 0 = [0,sep,0,sep,0,sep,0,sep]` |

Checks: `2^(n/2) = 2^{3/2} ≤ 2^2 = 4 = √α2 · q`; `k, m, p, 1/√α2 = 2` all `≤ 3^9`.

## The crux: the LWE advantage

For this oracle the two expectations are computed exactly (Lean lemmas `lwe_val`, `uni_val`):

* `uniExp 3 1 8 acc0 = 1/4096` (only the all-zero sample word is accepted),
* `lweExp 3 1 8 4 acc0 = errWeight 8 4 0 / 512` (the `a`-vector must be `0`, whence
  `b = e mod 8`, so only the zero-error term survives; the secret sum contributes a factor
  `8^3` that cancels).

Hence `lweAdvantage = |errWeight 8 4 0 / 512 − 1/4096|`. The certified bound
(`errWeight_lb`) is

```
errWeight 8 4 0  ≥  gaussRound 4 0 = ∫_{-1/2}^{1/2} exp(-π x²/16)/4 dx  ≥  3/16 = 0.1875
```

(using `exp(-y) ≥ 1 - y`, `π ≤ 4`, so the integrand is `≥ (1-1/16)/4 ≥ 3/16` on the interval;
`le_tsum` needs summability of `t ↦ gaussRound 4 (8t)`, proved by the explicit majorant
`gaussRound 4 j ≤ exp(-n)/4` for `|j| ≥ 8n`, summed by `Real.summable_exp_neg_nat`).

Therefore

```
1/p = 1/8192 = 3/8192 − 2/8192 ≤ errWeight 8 4 0 / 512 − 1/4096 ≤ lweAdvantage.
```

Numerically `errWeight 8 4 0 ≈ 0.2459`, so the true advantage is
`≈ 0.2459/512 − 1/4096 ≈ 2.36e-4`, comfortably above `1/p = 1.22e-4`; the margin in the
certified chain is a factor `≈ 1.9`, so the bound is not borderline.

## Remarks (not Lean-checked)

* The witness instance is also *promise-satisfying*: for `B = I₃`, `λ₁ = 1 ≤ d = 1`, so the
  promise disjunct `lam1 B ≤ d` of the conclusion holds and the conclusion of 1.2 really
  demands `pCorrect ≥ 2/3`; likewise `ndmin B = 1 ≤ d` for 1.3. (Only the *hypotheses* were
  required to be settled here, and only those are Lean-checked.)
* The oracle is not required to be efficient by the statement, and this one is not an
  LWE distinguisher of any cryptographic interest — it just has nonzero advantage, which is
  all the hypothesis asks for. That the hypothesis is satisfiable by such a trivial oracle is
  a property of the statement as read, not a defect introduced by the reading: the paper's
  hypothesis is likewise "some oracle with advantage ≥ 1/p".

## Remaining gaps

None. No `sorry` lemmas remain; the file ends with `#print axioms` showing only the three
standard axioms.
