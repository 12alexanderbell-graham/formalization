# Writer W2: reader C's field inside the frozen field (run 2026-12-16T1627Z). Read WRITER_COMMON.md first.

File: `runs/2026-12-16T1627Z/O/curveperiods/closure/CBridge.lean` (skeleton exists; replace the `sorry`). Fixed:

```lean
theorem TargetO.CurveCBridge.fieldF_le :
    ReaderCurveC.fieldF ≤ (OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField).toSubfield
```

Tools (statements fixed, compiled):
- `TargetO.CurveAssemblyB.period_mem_g` (GenB.lean): for f : Fin m → MvPolynomial (Fin N) ℂ with algebraic
  coefficients (`ReaderCurveB.IsAlgPoly`), Jacobian rank N − 1 on `ReaderCurveB.zeroSet f`, a reader-B path
  (`ReaderCurveB.IsPiecewiseC1Path (zeroSet f) γ`) all of whose points are accumulation points of the zero set,
  algebraic endpoints, and a word `ws` of algebraic reader-B forms (`ReaderCurveB.IsAlgForm`): `ReaderCurveB.iterInt γ ws 1 ∈ curvePeriodField`.
- `TargetO.CurveDichotomy.path_dichotomy` (Dichotomy.lean, proof in progress by another writer; use the statement):
  a continuous path on such a zero set is constant on [0,1] or runs through accumulation points only.

Plan (reader C's definitions: `runs/2026-12-16T1227Z/O/curveperiods/C/reading.lean`; reader B's: `.../B/reading.lean`).
`Subfield.closure_le`: (a) `Qbar ⊆ Fz`: an algebraic z is `algebraMap (algebraicClosure ℚ ℂ) ℂ ⟨z, _⟩`, in every
intermediate field. (b) every element of `curveIteratedIntegrals`: given C (a `SmoothAffineCurve`), γ, word:
1. f := fun i : Fin C.eqs.length => C.eqs.get i. Algebraic coefficients from `C.eqs_qbar` (`List.get_mem`);
   `ReaderCurveB.zeroSet f = C.points` (`List.mem_iff_get`); the rank hypothesis is C's `jacobian_rank`
   (same matrix up to `Matrix.of`).
2. C's `IsAdmissiblePath` ⇒ B's `IsPiecewiseC1Path (zeroSet f) γ`: P := {0, 1} ∪ (S ∩ Ioo 0 1) (finite); between
   consecutive points of P there is no point of S, so C gives `ContDiffOn ℝ 1 γ (Icc a b)`. Continuity on [0,1]
   (C does not state it): [0,1] is the finite union of these closed pieces, each with `ContinuousOn`
   (`ContinuousOn.union_of_isClosed` repeatedly, or a direct ε-argument at each point).
3. Constant case (γ s = γ 0 on [0,1]): C's `iteratedIntegral γ word` is 1 for the empty word (in Fz) and 0
   otherwise: the outermost letter after `reverse` is the last form, its pullback has `deriv (fun s => γ s j) t = 0`
   for t ∈ (0, 1) (γ agrees with a constant near t), so the integrand vanishes a.e. on [0,1] and the integral is 0.
4. Accumulation case: translate a C form ω (list of pairs (f, g), meaning ∑ f dg) to the B form
   `toB ω := fun j => (ω.map fun p => p.1 * MvPolynomial.pderiv j p.2).sum`; algebraic coefficients are preserved
   (polynomials with algebraic coefficients are the image of `MvPolynomial.map (algebraMap ℚ̄ ℂ)`:
   `MvPolynomial.mem_range_map_iff_coeffs_subset`; `TargetO.CurveSingleChartB.exists_lift` is there too).
   Show `ReaderCurveC.iteratedIntegral γ word = ReaderCurveB.iterInt γ ((word.map toB).reverse) 1`: by induction,
   for every list, `iterAux (L.map pull) s = iterInt γ (L.map toB) s` for s ∈ [0,1], where the integrands agree at
   every t ∈ (0,1) where γ is differentiable (componentwise `deriv (fun s => γ s j) t = deriv γ t j` there), i.e.
   off the finite set P: `intervalIntegral.integral_congr_ae` with a finite (countable, measure-zero) exception set.
   γ is differentiable at t ∈ (0,1) \ P because t is interior to a piece where γ is C¹.
   Then `period_mem_g` gives membership.
