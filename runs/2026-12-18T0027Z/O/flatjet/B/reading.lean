import Mathlib

namespace ReaderB

open scoped ContDiff

/-- The open square (-1,1)^2 in the fixed coordinates (X,Y) = (p.1, p.2). -/
def square : Set (ℝ × ℝ) := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1

/-- Kronecker delta on `Fin 2` (index 0 is X, index 1 is Y). -/
def kd (i j : Fin 2) : ℝ := if i = j then 1 else 0

/-- Partial derivative in X of a function of (X,Y). -/
noncomputable def pdX (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => deriv (fun t => f (t, p.2)) p.1

/-- Partial derivative in Y. -/
noncomputable def pdY (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => deriv (fun t => f (p.1, t)) p.2

/-- `∂^α f` for the multi-index α = (a,b) ∈ ℕ₀²: a-fold X-derivative of the b-fold Y-derivative. -/
noncomputable def pdAlpha (α : ℕ × ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (pdX)^[α.1] ((pdY)^[α.2] f)

/-- A smooth positive definite Riemannian metric on (-1,1)^2: components `g i j` (functions on
ℝ×ℝ, only values on the square matter), smooth on the square, symmetric, positive definite. -/
structure IsSmoothMetric (g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (g i j) square
  symm : ∀ p ∈ square, ∀ i j, g i j p = g j i p
  posdef : ∀ p ∈ square, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, g i j p * v i * v j

/-- `F : (U,g) → ℝ³` smooth isometric immersion: smooth on `U`, and ⟨∂_i F, ∂_j F⟩ = g_ij on `U`. -/
def IsSmoothIsomImmersion (g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ))
    (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiffOn ℝ ∞ F U ∧
  ∀ p ∈ U, ∀ i j : Fin 2,
    inner ℝ (fderiv ℝ F p (if i = 0 then (1, 0) else (0, 1)))
            (fderiv ℝ F p (if j = 0 then (1, 0) else (0, 1))) = g i j p

/-- Theorem A. -/
theorem readingTheoremA :
    ∃ g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, IsSmoothMetric g ∧
      ∀ U : Set (ℝ × ℝ), IsOpen U → (0 : ℝ × ℝ) ∈ U → U ⊆ square →
        ¬ ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsSmoothIsomImmersion g U F := sorry

/-- Corollary `cor:flat-jet`. -/
theorem readingFlatJet :
    ∃ g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, IsSmoothMetric g ∧
      (∀ U : Set (ℝ × ℝ), IsOpen U → (0 : ℝ × ℝ) ∈ U → U ⊆ square →
        ¬ ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsSmoothIsomImmersion g U F) ∧
      ∀ (α : ℕ × ℕ) (i j : Fin 2),
        pdAlpha α (fun p => g i j p - kd i j) (0 : ℝ × ℝ) = 0 := sorry

/-
Ambiguities and choices.
* Coordinates: X = first component, Y = second; index 0 is X, 1 is Y. g_ij are real functions on
  ℝ×ℝ; only values on the open square matter (the rest is junk, never used: smoothness,
  symmetry, positivity are asserted only on the square; U ⊆ square is required).
* Smoothness: ContDiffOn ℝ ∞ on the open square (∞ = C^∞ in this Mathlib; if it meant analytic
  that would be ω, but the text says C^∞).
* Multi-index: α = (a,b), ∂^α = ∂_X^a ∂_Y^b, defined by iterating one-variable `deriv` of slices
  (pdX, pdY). For smooth functions mixed partials commute so the order is immaterial. `deriv` is
  junk (0) only for non-differentiable slices; the statement never relies on it because g is
  asserted C^∞ on the open square, which contains a neighbourhood of 0, so every iterated
  partial at 0 is a genuine derivative (pdX/pdY only look at values near the point). Iterating
  with ℕ iterate counts, no ℕ subtraction. g_ij - δ_ij is also smooth near 0.
* Metric: symmetric positive definite via the quadratic form on all nonzero v ∈ ℝ²; the
  text says "positive definite Riemannian metric" and g_ij = ⟨∂iF,∂jF⟩ is symmetric.
* Immersion: F is C^∞ on U (open, contains 0, inside the square) with ⟨∂_iF,∂_jF⟩ = g_ij on U.
  fderiv is genuine on the open U since F is C^∞ there. I do not add "rank dF = 2" separately:
  the text says it follows from positive definiteness. Image is EuclideanSpace ℝ (Fin 3), with
  its inner product. F is defined on all of ℝ×ℝ but only its values on U matter.
* "No open neighbourhood U of the origin": U ranges over open subsets of the square containing
  0 (metric only lives there). The embedding remark ("in particular") is not stated separately.
* Corollary: "the metric in Theorem A can be chosen so that...": read as one existence
  statement with all Theorem A properties plus the flat jet, for all α and i,j. Hypothesis
  of "g_ij − δ_ij" uses the components as functions, δ as `kd`.
* Abstract's first sentence ("agrees with Euclidean metric to every order at the origin, yet no
  neighbourhood admits a smooth isometric immersion") is the same claim as the corollary
  (agreement to every order = vanishing of all partials of g_ij − δ_ij), so no second theorem.
-/

end ReaderB
