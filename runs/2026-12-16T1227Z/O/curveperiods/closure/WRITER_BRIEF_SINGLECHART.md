# Writer brief: single-chart periods of reader B lie in the frozen field (run 2026-12-16T1227Z)

Context: `PLAN_BC.md` (same folder). The chart lemma is proved in `closure/Chart.lean` (module `Closure.CurveChart`
once copied to `/home/claude/w9/Closure/CurveChart.lean` and compiled; you may instead paste its content into your
file). Reader B: `/home/claude/w9/Readings/CurveB.lean` (`ReaderCurveB`). Frozen: `/home/claude/w9/ComparatorChallenges/CurvePeriodApproximation.lean`.
Check with `/home/claude/w9/check.sh <abs path>`.

File: `runs/2026-12-16T1227Z/O/curveperiods/closure/SingleChartB.lean`, `import Mathlib`, `import Readings.CurveB`,
`import ComparatorChallenges.CurvePeriodApproximation` (and the chart content), `namespace TargetO.CurveSingleChartB`.

Target (adjust binder shapes if needed, keep the content):

    theorem period_mem_of_chart {N m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ) (hf : ReaderCurveB.IsSmoothAffineCurveEqs f)
      (γ : ℝ → Fin N → ℂ) (hγ : ReaderCurveB.IsPiecewiseC1Path (ReaderCurveB.zeroSet f) γ)
      (h0 : ∀ j, IsAlgebraic ℚ (γ 0 j)) (h1 : ∀ j, IsAlgebraic ℚ (γ 1 j))
      (ws : List (Fin N → MvPolynomial (Fin N) ℂ)) (hws : ∀ ω ∈ ws, ReaderCurveB.IsAlgForm ω)
      -- one chart along the whole path: N = n + 1 coordinates, an injection e : Fin n → Fin m of equations,
      -- a free coordinate k, and the minor of (f ∘ e) in the coordinates ≠ k is nonzero at γ t for t ∈ [0,1]
      (hchart : ∃ chart data, ∀ t ∈ Set.Icc (0:ℝ) 1, minor ≠ 0 at γ t) :
      ReaderCurveB.iterInt γ ws 1 ∈ OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField

Plan:
1. Coefficients: a polynomial over ℂ with algebraic coefficients is the image (`MvPolynomial.map (algebraMap ℚ̄ ℂ)`)
   of one over ℚ̄ = `algebraicClosure ℚ ℂ` (choose coefficients with `mem_algebraicClosure_iff`; e.g.
   `MvPolynomial.mem_map_range`-style lemma or build it via `Finsupp.mapRange`/`Classical.choose` per coefficient).
2. Witness: `A := Chart n f'` over K = ℚ̄ with variables renamed (solved coordinates = the coordinates ≠ k, t =
   coordinate k, y), f' the ℚ̄-lifts of `f ∘ e`; `c s := ` the ℚ̄-algebra map A → ℂ induced by evaluation at
   `(γ s, 1 / minor(γ s))` (`Ideal.Quotient.liftₐ`; it kills the ideal because f(γ s) = 0 on the curve and
   y·minor = 1). Outside [0,1] the minor may vanish: define c s with s clamped to [0,1] (`Set.projIcc`), which does
   not change the integrals over [0,1] (they only see s ∈ [0,1]; check how `deriv` behaves at the ends: the frozen
   integrand uses `deriv` of `fun u => c u g`; clamping makes it constant outside, so `deriv` at 0 and 1 may differ,
   measure zero; or keep γ itself outside and argue a.e. on (0,1) via `intervalIntegral.integral_congr_ae`).
3. Smoothness and rank from `chart_smooth`, `chart_rank`. Continuity and piecewise C¹ of `fun s => c s a` for every
   a ∈ A: a is the class of a polynomial in x and y; x along γ is piecewise C¹; y = 1/minor(γ s) is C¹ where the
   minor ≠ 0 (`ContDiffOn.inv`, polynomial evaluation is smooth: `MvPolynomial.continuous_eval`, `contDiff` of
   polynomial maps). Use the reader's subdivision (`hγ.pieces`, a Finset; sort it into `t : ℕ → ℝ`).
4. Endpoints: c 0 a, c 1 a ∈ ℚ̄: polynomials with ℚ̄ coefficients at algebraic points, and 1/minor of an algebraic
   number is algebraic.
5. The word: B's letter ω = Σ_j ω_j dx_j becomes the frozen letter `List.ofFn (fun j => (class of ω_j', class of x_j))`;
   both recursions put the first letter outermost. Show by induction on ws that B's `iterInt γ ws s` equals the
   frozen `iteratedIntegral (fun s => c s) l s` for s ∈ [0,1] (a.e. equality of integrands on (0, s): B uses
   `deriv γ s` (vector), the frozen side `deriv (fun u => (γ u) j)`; equal where γ is differentiable, which is all
   but finitely many points of (0,1): the pieces are C¹ on closed intervals, so differentiable on their interiors).
6. `IntermediateField.subset_adjoin`.
If the step "deriv of the vector vs deriv of the coordinate" or any other step is false as stated, stop and report.
Report partial progress precisely if not finished (named lemmas proved, the exact remaining gap).
