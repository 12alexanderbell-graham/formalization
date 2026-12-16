# Plan for O175 readers B and C: F_B, F_C ≤ the frozen `curvePeriodField` (run 2026-12-16T1227Z, not started)

One inclusion closes ten claims (B and C claims 1-5: every claim assumes membership in the reader's F).

## What the frozen side accepts
Any `A : Type` with `Algebra.Smooth ℚ̄ A` and `Module.rankAtStalk Ω[A⁄ℚ̄] = 1`, any `c : ℝ → A →ₐ[ℚ̄] ℂ` that is
continuous and piecewise C¹ on [0,1] with ℚ̄-valued endpoints. A need NOT be the reader's curve: a chart that contains
the path suffices.

## Chart (one step, Mathlib has the tools)
For n−1 of the reader's equations f_α and the (n−1)-minor m_α of their Jacobian in the variables other than x_k,
`A_α = ℚ̄[x_1..x_n, y] / (f_α, y·m_α − 1)` has a submersive presentation (n+1 variables, n relations, Jacobian
determinant m_α·m_α invertible since y·m_α = 1), so `Algebra.IsStandardSmoothOfRelativeDimension 1` (Mathlib:
`Algebra.SubmersivePresentation`), hence `Algebra.Smooth` and Ω free of rank 1, hence `rankAtStalk = 1`. Its
ℂ-points contain every point of the reader's curve where m_α ≠ 0 (they may contain more: other components of the
complete intersection; the frozen side does not care). The forms f dg of the reader are images of polynomials.

## The obstacle
Along a path the nonvanishing minor changes, so one chart does not contain the whole path, and cutting the path at a
chart change gives pieces whose endpoints are not algebraic.

## Route
1. Compactness: finitely many parameter intervals, each inside one chart (the rank condition is pointwise; the minors
   are continuous along γ).
2. At each cut point p (in two charts) pick an algebraic point q of the reader's curve in the same chart overlap and
   a path δ from p to q inside the overlap: algebraic points of a curve defined over ℚ̄ are dense in its ℂ-points
   (implicit function theorem in the chart: the curve is locally a graph over one coordinate, and that coordinate
   can be taken algebraic, then the others are algebraic as solutions of ℚ̄-equations near a simple root).
3. Replace γ by γ₁ δ δ⁻¹ γ₂ …: equal iterated integrals (homotopy invariance for holomorphic one-forms on a curve,
   or directly: Chen's concatenation formula plus ∫_{δδ⁻¹} w = 0 for nonempty words).
4. Chen's concatenation: the iterated integral of a word along a product of paths is a sum of products of iterated
   integrals along the pieces; each piece has algebraic endpoints and lies in one chart, so each factor is in the
   frozen generating set, and the field is closed under sums and products.
Steps 2-4 are the bulk (density of algebraic points; Chen's formula for the frozen recursion). Reader C also admits
zero-dimensional non-reduced components (x² = 0): paths there are constant and their nonempty-word integrals are 0,
so they need a separate one-line case.

Reader A's claim 5 (projective subspace) is a different gap: its local degree `finrank ℚ_p (adjoin ℚ_p (range σ))`
must equal the frozen e·f for the place σ induces.
