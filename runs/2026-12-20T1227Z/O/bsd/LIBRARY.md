# O176 BSD: what OpenAI's library states (run 2026-12-20T1227Z)

Source: the O-bsd replay build (ext-build-O-bsd, run 50586816780, 14,695 modules), read one module at a time with
`ReadOlean.lean` (`readModuleData`, no import of the closure; about 30 s per query on 2 cores, where importing the
closure had not finished in 30 minutes). Module and declaration names first located from the build's `.ilean` files
(`WeakBSD.ilean` lists every constant the solution module references). Output: `library_statements.txt`
(queries: `queries.txt`, runner: `run_queries.sh`). The kinds printed as `axiom` there are theorems: a `module`
file's public `.olean` stores theorem statements only; `#olean_kinds` on `RADCOM.olean.private` prints `theorem` for
`RADCOM.main`, `.independent`, `.lower`. The replay's axiom walk (full environment) remains the axiom evidence.

What the solution module `OAI.NumberTheory.BSD.WeakBSD` rests on:

- `OAI.NumberTheory.BSD.RADCOM.main : OAI.NumberTheory.BSD.MainStatement`, where `MainStatement` says: for every
  `E : WeierstrassCurve ℚ` with `E.IsElliptic`, (i) there is exactly one `L : ℂ → ℂ` with
  `EllipticRank.IsLFunction E L`, and (ii) for every such `L`, `analyticOrderAt L 1 = a` and
  `EllipticRank.pointRank E = a` for some `a : ℕ`.
- `EllipticRank.IsLFunction E L := Differentiable ℂ L ∧ ∀ s, 3/2 < s.re → HasProd (localFactor E s) (L s)`:
  an ENTIRE function equal on Re s > 3/2 to the Euler product over ALL primes (`Nat.Primes`, unconditional
  `HasProd`, no `tprod` junk) of `localFactor E s p = (eval₂ (p^{-s}) (localPolynomial ℤ_[p] (E.baseChange ℚ_[p])))⁻¹`
  (Mathlib's local polynomial of a minimal model at p).
- `EllipticRank.pointRank E := Module.rank ℤ E.toAffine.Point` (a CARDINAL: no junk 0 for a group of infinite rank).

So the library states the rank part of BSD in the readers' own form (entire continuation, every continuation,
cardinal rank), not only the frozen form (some meromorphic L agreeing with Mathlib's tsum `LSeries` on
Re s > 3/2, `finrank`). The two gaps of `FROZEN_AUDIT.md` (Hasse's bound for reading ⇒ frozen; modularity for
frozen ⇒ reading) are therefore not needed for closures reading ⇐ library: what is left is (1) the good-prime
factors: for an integral model W and a prime p ∤ 2Δ_W, `localPolynomial ℤ_[p] (W_ℚ.baseChange ℚ_[p]) =
1 - a_p X + p X²` with `a_p = p - N_p` (the readers' affine count); (2) the finitely many omitted primes:
their factors are entire in s, nonzero on Re s > 3/2 (|a| ≤ p, `closure/PointCount.lean`) and at s = 1
(#W(F_p) ≥ 1), so the reader's incomplete product is `L · c` with `c` entire, `c 1 ≠ 0`; (3) identity theorem and
`analyticOrderAt_mul`. Tools for (1) in the library: `Modularity.EC.localPolynomial_eq` (local polynomial =
`1 - C (localPair).1 X + C (localPair).2 X²`), `IsModel.localPair_eq` (for ANY model M of E: localPair = `redPair` of
M mod p), `IsModel.mk` (M is a model if `v • E = M_K` for some v and M is `Economical`: every integral N
isomorphic to M over K has `u⁻¹` integral; for Δ_M a unit this is `Δ_N = u^{-12} Δ_M`), and `redPair W =
(#k + 1 - #W(k), #k)` when `W.Δ ≠ 0`.

Also in the library: `RADCOM.lower` (order ≥ m ⇒ rank ≥ m), `RADCOM.independent` (order ≥ m ⇒ m independent
points), `EllipticRank.Upper` (a definition: uniqueness, nonvanishing on Re s > 3/2, rank ≤ order), and
`RankCircuits.LT.modularity : RankCircuits.XL.Modularity` (not yet printed).
