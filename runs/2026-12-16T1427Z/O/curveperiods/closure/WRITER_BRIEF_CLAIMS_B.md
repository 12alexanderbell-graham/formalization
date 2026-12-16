# Writer brief W6-W8: reader B's claims from the frozen statements (run 2026-12-16T1427Z)

`TargetO.CurveAssemblyB.F_le : ReaderCurveB.F ≤ OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField` is proved
(module `Closure.CurveAssemblyB`). Close reader B's claims (`runs/2026-12-16T1227Z/O/curveperiods/B/reading.lean`) from
OpenAI's frozen statements (`/home/claude/ext/oai/lean/ComparatorChallenges/CurvePeriodApproximation.lean`,
`.../CurvePeriodSubspace.lean`), in the form the coverage gate reads (same as reader A's closures in
`runs/2026-12-16T1227Z/O/curveperiods/closure/ApproxA.lean` and `SubspaceA.lean`; read them, reuse their ideas, copy
helper lemmas — do not import those files):

```lean
theorem irr_closes_B (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent) :
    type_of% @ReaderCurveB.reading_irrationality_exponent
theorem poly_closes_B (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation) :
    type_of% @ReaderCurveB.reading_polynomial_approximation
theorem sim_closes_B (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation) :
    type_of% @ReaderCurveB.reading_simultaneous_approximation
theorem subint_closes_B (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace) :
    type_of% @ReaderCurveB.reading_subspace_integer
```
Imports: `Mathlib`, `Readings.CurveB`, and either (approximation claims) `Closure.CurveAssemblyB` (gives
`TargetO.CurveAssemblyB.F_le` against `ComparatorChallenges.CurvePeriodApproximation`) or (subspace claim)
`Closure.CurveAssemblyBSub` (gives `TargetO.CurveAssemblyBSub.F_le` against `ComparatorChallenges.CurvePeriodSubspace`,
which redeclares `curvePeriodField`; never import both challenges in one file).
Files: `closure/ApproxB.lean` (namespace `TargetO.CurveApproxB`: irr, poly, sim) and `closure/SubspaceB.lean`
(namespace `TargetO.CurveSubspaceB`: subint), both in `runs/2026-12-16T1427Z/O/curveperiods/`.
Check with `/home/claude/w1/check.sh <abs path>`. Standard axioms, no `sorry`/`axiom`/`native_decide` in final files.

Reader B's definitions differ from A's (B: `irrationalityExponent` an EReal `sSup` over μ with infinitely many reduced
rationals r, `|x − r| < 1/den(r)^μ`; `minPolyValue` an `sInf` over integer polynomials with |coeff| ≤ H; `simErr` an
`sInf` over 1 ≤ q ≤ H of `⨆ i, infDist (q x^(i+1)) ℤ`). Prove the reading from the frozen statement; if some reading is
NOT implied (e.g. a junk value, a strict vs non-strict inequality that matters, a quantifier over more objects than the
frozen statement covers), stop on it and report exactly the gap with a Lean counterexample or the missing fact.
