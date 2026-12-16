# Writer W5: reader B claim 5 (projective subspace) from the frozen statement (run 2026-12-16T1627Z). Read WRITER_COMMON.md.

File: `runs/2026-12-16T1627Z/O/curveperiods/closure/ProjB.lean` (namespace `TargetO.CurveProjB`; imports `Mathlib`,
`Readings.CurveB`, `Closure.CurveAssemblyBSub` (gives `TargetO.CurveAssemblyBSub.F_le : ReaderCurveB.F ≤ curvePeriodField`
against `ComparatorChallenges.CurvePeriodSubspace`), and `Closure.CurveAbvEmbed` (gives
`TargetO.CurveAbvEmbed.abv_eq_norm_embedding`: an absolute value on ℚ̄ extending |·|_p on ℚ is ‖ι(·)‖ for a ring hom
ι : ℚ̄ → `PadicAlgCl p`)). Fixed statement:

```lean
theorem proj_closes_B (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace) :
    type_of% @ReaderCurveB.reading_subspace_projective
```
Reader B: `runs/2026-12-16T1227Z/O/curveperiods/B/reading.lean` (section Projective). Frozen:
`/home/claude/ext/oai/lean/ComparatorChallenges/CurvePeriodSubspace.lean` (`FinitePrime`, `primeBelow`, `localDegree`,
`finiteAbs`, `logHeight`, `projective_subspace`). Pattern: `runs/2026-12-16T1627Z/O/curveperiods/closure/SubspaceB2.lean`.

Plan (check each step against the definitions; if a step is false, stop and report it):
1. Index change: B's `Sf : Finset (FinitePlace K)` ↔ frozen `S : Finset (FinitePrime K)` through
   `NumberField.FinitePlace.equivHeightOneSpectrum`. Infinite places: σ v := v.embedding (`hσ` from Mathlib's
   `InfinitePlace.norm_embedding_eq`), A as given (rows independent: B's `hAli`).
2. Finite places: for w ∈ Sf with prime v and p := primeBelow v, B's `abv w` restricted to ℚ is |·|_p^{localDegree v/[K:ℚ]}
   (from `habv` at a = q : ℚ, and w(q) = |q|_p^{localDegree v}: find or prove this normalization; Mathlib's
   `FinitePlace` value is the absolute norm to the −valuation). abv w is non-archimedean (an absolute value on an
   algebraic extension of ℚ that is bounded on ℕ), so abv w ^ ([K:ℚ]/localDegree v) is an absolute value extending |·|_p;
   `abv_eq_norm_embedding` gives ι_w : ℚ̄ → PadicAlgCl p with ‖ι_w y‖ = abv w y ^ ([K:ℚ]/localDegree v).
   τ v := ι_w ∘ ι, B' v := ι_w applied to B w; `hτ`: ‖τ v x‖ = finiteAbs v x (both sides are w(x)^{1/localDegree});
   hb: linear independence transported (`li_map` in SubspaceB2.lean); hB: algebraic since ι_w is a ℚ-algebra map.
3. The inequality: B's finite factor abv w (L x)/ (sup w)^{1/[K:ℚ]} = (‖L'(τ x)‖ / sup finiteAbs)^{localDegree/[K:ℚ]};
   B's infinite factor equals the frozen one (rpow of a quotient); the frozen RHS exp(−(n+ε)·logHeight x) equals
   B's absHeight^{−(n+ε)} (finite support of the finite-place product for x ≠ 0: Mathlib has finiteness of
   {w | w a ≠ 1} for a ≠ 0, e.g. `FinitePlace.mulSupport_finite`; log of a finprod; the sup over coordinates is
   positive for x ≠ 0).
Prove B's reading from h; then the solutions lie in the frozen U. Time box: stop at 18:05Z whatever the state; leave
the file compiling, with `sorry` only in named lemmas you believe true, and report them.
