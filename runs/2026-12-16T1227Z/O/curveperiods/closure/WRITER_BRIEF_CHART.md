# Writer brief: the chart lemma for O175 readers B and C (run 2026-12-16T1227Z)

Context: `runs/2026-12-16T1227Z/O/curveperiods/PLAN_BC.md`, section "Chart". Goal: a standalone module
`runs/2026-12-16T1227Z/O/curveperiods/closure/Chart.lean` (`import Mathlib` only, `namespace TargetO.CurveChart`),
standard axioms, no `sorry`, proving:

    variable {K : Type} [Field K] (n : ℕ) (f : Fin n → MvPolynomial (Fin n ⊕ Unit ⊕ Unit) K)
    -- variables: `Sum.inl i` = the n "solved" coordinates, `Sum.inr (Sum.inl ())` = the free coordinate t,
    -- `Sum.inr (Sum.inr ())` = y (the inverse of the minor); f should not involve y (you may assume
    -- `∀ i, (f i).vars ⊆ ...` or build f from polynomials in the first two kinds of variables via `rename`).
    def minor : MvPolynomial _ K := (Matrix.of fun i j => MvPolynomial.pderiv (Sum.inl j) (f i)).det
    def chartIdeal : Ideal _ := Ideal.span (Set.range f ∪ {X (Sum.inr (Sum.inr ())) * minor n f - 1})
    abbrev Chart := MvPolynomial (Fin n ⊕ Unit ⊕ Unit) K ⧸ chartIdeal n f
    theorem chart_smooth : Algebra.Smooth K (Chart n f)
    theorem chart_rank (P : PrimeSpectrum (Chart n f)) :
        Module.rankAtStalk (R := Chart n f) Ω[Chart n f⁄K] P = 1

(Adjust the exact encoding if Mathlib's API makes another one much easier, e.g. relations indexed by
`Fin n ⊕ Unit` and variables `Fin n ⊕ Fin 2`; keep: n relations f plus `y·minor − 1`, n + 2 variables, Jacobian with
respect to the n solved coordinates and y.)

Plan: build an `Algebra.SubmersivePresentation K (Chart n f) ι σ` (Mathlib
`RingTheory/Extension/Presentation/Submersive.lean`, `structure SubmersivePresentation` line 511; look for
constructors from a quotient by a span, e.g. `Algebra.Presentation.naive`, `PreSubmersivePresentation.jacobian`,
`jacobiMatrix`) with relations `f i` and `y·minor − 1`, `map` = the solved coordinates and y. Its Jacobian matrix is
block triangular: `∂f_i/∂x_j` block, zero column for y in the f rows, and `minor` in the y entry of the last row,
so its determinant is `minor * minor`, a unit in the quotient because `y·minor = 1`. Then
`IsStandardSmoothOfRelativeDimension 1` (number of variables minus number of relations: n + 2 − (n + 1) = 1), hence
`Algebra.Smooth` (instance chain `IsStandardSmooth → Smooth`) and Ω free of rank 1
(`IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential` in `RingTheory/Smooth/StandardSmoothCotangent.lean`
line 314 needs `Nontrivial`; handle the trivial ring separately: `PrimeSpectrum` is empty), hence
`rankAtStalk = 1` (`Module.rankAtStalk_eq_finrank_of_free`). Check with
`cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock timeout 1500 lake env lean -DautoImplicit=false <abs path>`.
If a step is false or Mathlib lacks a piece, stop and report exactly which.
