# Writer W1: the dichotomy (run 2026-12-16T1627Z). Read WRITER_COMMON.md first.

File: `runs/2026-12-16T1627Z/O/curveperiods/closure/Dichotomy.lean` (exists as a skeleton; replace the `sorry`,
keep imports you need, add lemmas above the theorem). Statement (fixed):

```lean
theorem TargetO.CurveDichotomy.path_dichotomy {N m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hrank : ∀ z ∈ ReaderCurveB.zeroSet f, (ReaderCurveB.jacobian f z).rank = N - 1)
    (γ : ℝ → Fin N → ℂ) (hγc : ContinuousOn γ (Set.Icc 0 1))
    (hγm : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ ReaderCurveB.zeroSet f) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, AccPt (γ s) (Filter.principal (ReaderCurveB.zeroSet f))) ∨
      (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s = γ 0)
```

Plan. Z = zeroSet f, I = Icc 0 1, T = {s ∈ I | AccPt (γ s) (𝓟 Z)}.
1. I \ T is relatively open: if γ s is not an accumulation point, there is U ∈ 𝓝 (γ s) with U ∩ Z ⊆ {γ s}
   (`accPt_iff_nhds`, or `AccPt` = `(𝓝[≠] x ⊓ 𝓟 Z).NeBot`); by continuity within I, γ s' ∈ U for s' ∈ I near s, so
   γ s' = γ s, not an accumulation point either.
2. T is relatively open: let p = γ s be an accumulation point. N ≥ 1 (Fin 0 → ℂ is a subsingleton: no accumulation
   points). `TargetO.CurveCover.exists_minor (ReaderCurveB.jacobian f p) hN (hrank p _)` gives a chart (n, σ, e) with
   nonzero minor (its statement is in `runs/2026-12-16T1427Z/O/curveperiods/closure/Cover.lean`; the minor is
   `TargetO.CurveLocal.minorAt f σ e p`, see `AssemblyB.lean`'s use). `TargetO.CurveLocal.exists_local_param_g`
   (in `GenB.lean`) gives r > 0 and φ, differentiable on the ball B(c, r), c = p (kk σ), φ c = p, and for w in the
   ball, φ w ∈ Z and φ w (kk σ) = w. `TargetO.CurveLocal.exists_local_graph` (Local.lean) gives in addition that
   every x near p satisfying the chart's equations is φ (x (kk σ)) — but it returns its own φ; either re-run its
   proof pattern from `exists_local_param` (Local.lean lines 228-262) to get one φ with both properties, or prove
   the needed facts from `exists_local_graph` alone (its φ is the local graph; the identity-theorem step of
   `exists_local_param` shows its φ maps a ball into Z, given AccPt at p). Then every x ∈ Z near p equals φ w
   for w = x (kk σ) near c, and x is an accumulation point of Z: φ w' → φ w as w' → w (continuity), φ w' ∈ Z,
   φ w' ≠ φ w for w' ≠ w (the kk-coordinates differ). By continuity of γ, γ s' is such an x for s' ∈ I near s.
3. I is preconnected (`isPreconnected_Icc`): T = I or T = ∅. If T = ∅, γ is locally constant on I (step 1), hence
   constant on I (e.g. `IsPreconnected` with the relatively open sets {s | γ s = γ 0} and its complement, both open
   in I by step 1).
