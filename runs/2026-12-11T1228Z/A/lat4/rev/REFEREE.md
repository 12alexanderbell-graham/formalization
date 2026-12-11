# Referee report: `Rev4.advA_ppt_const` (run 2026-12-11T1228Z, lat4 rev)

Claim: every polynomial-time reader-A adversary is a frozen PPT adversary.
Overall: **the claim holds as stated.** No defect found. One small risk (Q2): `regev_A` and `noiseRate_A` were used
as hypotheses with their exact statements, not imported, because `Bridge4Regev` is not built in `lat-work`.

Witness file: `referee/RefWitness.lean` (module `Rev4.RefWitness`). It compiles with exit 0, and its axioms are only
`propext`, `Classical.choice` and `Quot.sound`.

Setup checks:
- The rev `.lean` files match their compiled copies in `/home/claude/lat-work/Rev4`.
- `Readings/Lat4A.lean` matches reader A's `reading.lean` byte for byte.
- `Closure/Bridge4Defs.lean` matches run 0228Z.
- The frozen tree used by the build (`/home/claude/zeta/lattices`, which `outside/z23` links to) is at 6bb031d with a clean `PaperDefs`.
- `advA_ppt_const`, `advA_ppt`, `coin_law` and `strFP_const` print only the standard axioms.
- The rev files contain no `sorry`, `axiom`, `native_decide` or `implemented_by`. `RevIface` is the stub and is not imported by `RevFinal`.

## 1. Family matches the frozen adversary type: OK
In the witness, the frozen first conjunct of `EncryptionFromGapSVP c (fun _ => k) F` accepts
`advA_ppt_const k Adv hAdv` with the adversary argument left as `_`. So the family is exactly the frozen
`∀ n, View n → PMF Bool`:
- dimension `k*n`, sample count `sampleCount k n`, modulus `2^n`, output type `Bool`;
- the same `Enc` instances, up to defeq.

The same works through `Corollary_1_4a c hc k hk` itself. `PPTInParameter`'s index `Σ n, X n` and input
`(unary n, v)` are the ones `QL.ppt_iff_turing.2` took in `advA_ppt`, so there is no index or `unary` mismatch.
`k` is arbitrary, which includes the frozen `k ≥ 1`.

## 2. Acceptance function and `regev_A`: OK (small RISK)
`indcpaAdvantage` uses `fun x => outProb Adv noOracle x true`, the same function given to `advA`.

`regev_A` needs two things, and both are met:
- `0 ≤ outProb ≤ 1`: proved for every machine and every oracle (`outProb_bounds`, a bounded `iSup`).
- `α > 0`: `noiseRate_pos`, proved for `n ≥ 2`.

Given `regev_A` and `noiseRate_A` as hypotheses with their exact statements, the witness proves, for `n ≥ 2`:
frozen `n^(-c) ≤ cpaAdvantage (noiseRate k n) (advA …)` ↔ reader A's
`indcpaAdvantage (k*n) (cor14m k n) (2^n) (cor14alpha k n) Adv ≥ n^(-c)`.

`sampleCount = cor14m` holds by `rfl`. The risk is only that the two bridge theorems were taken as hypotheses
here; run 0228Z reports them proved (`Bridge4Final`).

## 3. `detRun`, `simOut` and `coin_law` are faithful: OK
`detRun` matches reader A's `haltProb` clause by clause, including halting states at fuel 0:
- flip: reads the head coin; `coins (L+1) = fair.bind …` makes the two branches weigh 1/2 each;
- query: answer `false`, because `noOracle.prob = 0` gives the `true` branch weight 0 (the proof uses this, via `rfl`);
- accept and reject: stop with the right bit.

`outProb_eq` identifies `outProb` with `haltProb` at `N` (eventually constant, bounded).

Non-vacuity, tested in the witness:
- One-flip machine (flip, accept on `true`): `outProb = 1/2`, `(coins 1).map detAcc true = 1/2`, and `coin_law` gives Bernoulli(1/2) = one fair coin.
- With acceptance value 1 instead, the equation is refuted.
- One-query machine: `outProb noOracle = 0` and `detAcc = false`.

A wrong model could not produce a wrong final claim anyway. `advA_ppt_const` states only frozen notions applied to
reader A's `outProb`; `detRun` and `simOut` are internal to the proof.

## 4. Junk values and unsatisfiable hypotheses: OK
- `clampP` is the identity on `[0,1]`.
- The `iSup` in `outProb` is bounded, so it gives no junk value.
- `StrFP` and `StrCoinsFP` are discharged for constant `k` by real `Poly` proofs, not assumed.
- `coin_law`'s hypotheses are supplied: `haltsWithin` comes from `PolyTime`, and `N ≤ L` comes from `poly_le_pow` and `readerStr_bound`.
- `tau` and `simOut` values on malformed input are never constrained, because `ppt_iff_turing` only requires the prefix on the real encoded inputs.
- `Classical.choice` appears only through Mathlib and reals.

## 5. What remains to close `reading_cor_1_4a` from `QL.P04.Corollary_1_4a`
a. **Forward compiler (the main gap).** The frozen output is a `PolyOracleProgram` with `PolynomialOnBases` and
   `SolvesGapSVP algorithm n γ (Query := Empty) nofun`. It must become a reader-A `POTM` `M` with `PolyTime M` and
   `ReaderLat4A.SolvesGapSVP M noOracle n γ'`. That needs:
   1. A polynomial-time translation of reader A's `gapInput B d = encNat n ++ encBasis B ++ encRat d` (basis as rows) into Anthropic's words for `(Bᵀ, d)` (basis as columns).
   2. A POTM simulating Anthropic's word program run (`runsWith … (P.time κ u)`), with coins as `flip`s.
   3. Clocking, so the machine halts on every input string and every path: reader A's `PolyTime` covers malformed inputs, dependent rows and `d ≤ 0`, while `PolynomialOnBases` only covers independent bases with `d > 0`.
   4. Laws: frozen `output.prob {some true/false} ≥ 2/3` must become reader A's `correctProb` via `outProb … noOracle`, with `none` (no output in time) counting as neither answer.
b. **Promise and λ₁.** `lambda1_A` (`successiveMinimum (latticeOf B) 1 = lambda1 Bᵀ`) and
   `HasIndependentColumns B ↔ LinearIndependent ℚ (rows of Bᵀ)`; the `yes`/`no` promise matches reader A's
   disjunction.
c. **Constants.** The frozen `C : ℕ` is cast to reader A's real `C`, with
   `↑C * (n^(1+1/k) * log n^(1+2/k)) = C * n^(1+1/k) * log n^(1+2/k)` (`mul_assoc`). `C` is chosen before `Adv` in
   both statements.
d. **Advantage.** Use the iff of Q2 (`regev_A`, `noiseRate_A`, `sampleCount_A`, `outProb_bounds`, `noiseRate_pos`
   for `n ≥ 2`). Then the frozen `∀ᶠ n, Wins → Solves` makes `{n | 4 ≤ n ∧ adv ≥ n^(-c) ∧ ¬Solves}` finite, by a
   bound from `eventually_atTop`. The `Set.Infinite` hypothesis is not needed. `n ≥ 4` only has to imply `n ≥ 2`.
   The decryption conjunct and the reduction conjunct of the frozen corollary are unused.
