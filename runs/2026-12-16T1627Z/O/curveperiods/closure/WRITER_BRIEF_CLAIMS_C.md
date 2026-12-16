# Writer W3: reader C's claims 1-4 from the frozen statements (run 2026-12-16T1627Z). Read WRITER_COMMON.md first.

Close reader C's claims (`runs/2026-12-16T1227Z/O/curveperiods/C/reading.lean`) from OpenAI's frozen statements
(`/home/claude/ext/oai/lean/ComparatorChallenges/CurvePeriodApproximation.lean`, `.../CurvePeriodSubspace.lean`),
in the form the coverage gate reads (as reader B's closures `runs/2026-12-16T1427Z/O/curveperiods/closure/ApproxB.lean`
and reader A's `runs/2026-12-16T1227Z/O/curveperiods/closure/ApproxA.lean`, `SubspaceA.lean`: read them, reuse ideas,
copy helper lemmas; do not import them):

```lean
theorem irr_closes_C (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent) :
    type_of% @ReaderCurveC.reading_irrationality_exponent
theorem poly_closes_C (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation) :
    type_of% @ReaderCurveC.reading_polynomial_approximation
theorem sim_closes_C (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation) :
    type_of% @ReaderCurveC.reading_simultaneous_approximation
theorem subint_closes_C (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace) :
    type_of% @ReaderCurveC.reading_subspace_integer
```
Files: `runs/2026-12-16T1627Z/O/curveperiods/closure/ApproxC.lean` (namespace `TargetO.CurveApproxC`; imports `Mathlib`,
`Readings.CurveC`, `Closure.CurveCBridge`, which gives `TargetO.CurveCBridge.fieldF_le : ReaderCurveC.fieldF ≤
curvePeriodField.toSubfield` against `ComparatorChallenges.CurvePeriodApproximation`) and
`runs/2026-12-16T1627Z/O/curveperiods/closure/SubspaceC.lean` (namespace `TargetO.CurveSubspaceC`; imports `Mathlib`,
`Readings.CurveC`, `Closure.CurveCBridgeSub`: `TargetO.CurveCBridgeSub.fieldF_le`, same statement against
`ComparatorChallenges.CurvePeriodSubspace`). Both bridge proofs are still `sorry` (other writers): use the statements.

Reader C's definitions differ from A's and B's: `irrationalityExponent` is an EReal `sSup` over real μ with infinitely
many coprime pairs (p, q), q ≥ 1, |x − p/q| < q^(−μ); `polyMinVal` an `sInf` over nonzero integer polynomials of
degree ≤ d with every |coeff| ≤ H (real H); `leastSimErr` an `sInf` over 1 ≤ q ≤ H (q : ℕ) of
`⨆ j : Fin d, |q x^(j+1) − round(q x^(j+1))|`; claim 4 quantifies over B p for every prime with det ≠ 0 and algebraic
entries for p ∈ T, real-sup norm of x, strict `<` (the frozen has `≤`, rows linearly independent, `S : Finset Nat.Primes`).
Prove each reading from the frozen statement; if a reading is NOT implied (a junk value, a strict vs non-strict
inequality that matters, a quantifier over more objects than the frozen statement covers), stop on it and report the
gap exactly, with a Lean counterexample or the missing fact.
