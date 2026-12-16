# Writer brief W1: algebraic points are dense on reader B's curve, with a C¹ path to them (run 2026-12-16T1427Z)

Write `runs/2026-12-16T1427Z/O/curveperiods/closure/Local.lean`, namespace `TargetO.CurveLocal`, header
`import Mathlib`, `import Readings.CurveB`, `import Closure.CurveAlgPoint`. Check with
`/home/claude/w1/check.sh <abs path>` (it serialises compiles; read its whole output). Standard axioms only, no `sorry`
in the final file, no `axiom`, no `native_decide`. Do not edit any other file.

Read first: `runs/2026-12-16T1227Z/O/curveperiods/B/reading.lean` (definitions `zeroSet`, `IsSmoothAffineCurveEqs`:
coefficients algebraic, Jacobian rank `N - 1` and `AccPt z (principal (zeroSet f))` at every point of the zero set),
and `runs/2026-12-16T1427Z/O/curveperiods/closure/AlgPoint.lean` (`isAlgebraic_of_jacobian_ne_zero`: a solution of a
square system over a field `K` with nonzero Jacobian determinant has algebraic coordinates). Use
`K = algebraicClosure ℚ ℂ` (ℚ̄ inside ℂ; `mem_algebraicClosure_iff` relates membership to `IsAlgebraic ℚ`), then
`IsAlgebraic ℚ̄ z → IsAlgebraic ℚ z` by transitivity (`IsAlgebraic.restrictScalars`/`Algebra.IsAlgebraic.trans`-type lemmas;
or `mem_algebraicClosure_iff` + `IntermediateField.isAlgebraic_adjoin`-style facts — find the right Mathlib name).

## Target statement (exactly this)

```lean
theorem exists_alg_path {N m n : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hf : ReaderCurveB.IsSmoothAffineCurveEqs f)
    (σ : Fin N ≃ Fin n ⊕ Unit) (e : Fin n → Fin m)
    (p : Fin N → ℂ) (hp : p ∈ ReaderCurveB.zeroSet f)
    (hmin : (Matrix.of fun i j : Fin n =>
          MvPolynomial.eval p (MvPolynomial.pderiv (σ.symm (Sum.inl j)) (f (e i)))).det ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ → Fin N → ℂ, ContDiffOn ℝ 1 δ (Set.Icc 0 1) ∧ δ 0 = p ∧ (∀ j, IsAlgebraic ℚ (δ 1 j)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, δ t ∈ ReaderCurveB.zeroSet f ∧ dist (δ t) p < ε
```

## Mathematical route (plan it in named lemmas; hardest part first)
Write k := σ.symm (Sum.inr ()) (the free coordinate); the other coordinates are σ.symm (Sum.inl j).
1. **Local graph (inverse function theorem over ℂ).** Φ : (Fin N → ℂ) → (Fin N → ℂ), Φ(x) = (eval x (f (e i)) for the
   rows i, x_k for the remaining slot) — index Φ's components by `Fin n ⊕ Unit` through σ, or use `Fin N` via σ.
   Φ is a polynomial map, `ContDiff ℂ ⊤`; its derivative at p is invertible because its determinant is ± the minor
   `hmin` (block structure: the row for x_k is a unit vector). Mathlib: `HasStrictFDerivAt.toOpenPartialHomeomorph` /
   `HasStrictFDerivAt.localInverse`, `ContDiffAt.to_localInverse` (works over `𝕜 = ℂ`). Set φ(w) = Ψ(0, w) where Ψ is
   the local inverse: on a ball around p_k, φ is complex-differentiable, φ(p_k) = p, (φ w)_k = w,
   eval (φ w) (f (e i)) = 0, and (uniqueness) every x close to p with all eval x (f (e i)) = 0 equals φ(x_k).
2. **Identity theorem (this is where `AccPt` is used).** Every other equation g = f l: w ↦ eval (φ w) g is analytic
   near p_k (`DifferentiableOn.analyticAt` for ℂ → ℂ, or `AnalyticAt` composition). Points of zeroSet f accumulate at
   p; those close to p lie on the graph (step 1 uniqueness) with x_k ≠ p_k (a graph point with x_k = p_k is p);
   so g ∘ φ vanishes frequently near p_k, hence near p_k eventually (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`
   or `AnalyticAt.frequently_zero_iff_eventually_zero`). So φ(w) ∈ zeroSet f for w in a ball B(p_k, r).
3. **Algebraic point.** Pick w ∈ ℚ(i) (e.g. `(a : ℚ) + (b : ℚ) * Complex.I`, dense: `Rat` dense in ℝ) with
   |w − p_k| small. q = φ(w) solves the square system {f (e i) = 0 (i : Fin n), x_k − w = 0} in N unknowns with
   coefficients in ℚ̄ (lift each f (e i) to ℚ̄ coefficients: see `exists_lift`/`liftP` in
   `runs/2026-12-16T1227Z/O/curveperiods/closure/SingleChartB.lean`, copy what you need — do not import that file),
   and its Jacobian determinant is ± the minor at q, nonzero for q near p (continuity). Apply
   `TargetO.CurveAlgPoint.isAlgebraic_of_jacobian_ne_zero` (you must re-index the system to `Fin N` equations: use σ, or
   generalise a local copy of the lemma to a `Fintype` index — the proof in AlgPoint.lean does not depend on `Fin`).
4. **The path.** δ(t) = φ(p_k + t (w − p_k)). C¹ on [0,1] (composition of a complex-differentiable map with an affine
   real map: `ContDiffAt.restrictScalars`), stays in zeroSet f and within ε of p for |w − p_k| small enough.

Hard limit about 40 minutes of wall time. If unfinished: keep every proved lemma complete, leave the gaps as named
lemmas with `sorry` and exact statements, and report precisely which are open and why. Report the final
`#print axioms TargetO.CurveLocal.exists_alg_path` output (add it at the end of the file while checking, remove after).
