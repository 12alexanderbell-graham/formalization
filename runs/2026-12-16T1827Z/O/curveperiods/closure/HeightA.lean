import Mathlib
import Readings.CurveA
import ComparatorChallenges.CurvePeriodSubspace

/-!
# Reader A's height against the frozen one; points of height one (run 2026-12-16T1827Z, row O175, claim 5)

Reader A's `height K x` (product over infinite places with `mult` and over `HeightOneSpectrum (𝓞 K)` with
`adicAbv`, to the power `1/[K:ℚ]`) is `exp` of the frozen `logHeight` (`height_eq_exp`), is at least one
(`one_le_height`), and the nonzero points of height at most one lie in finitely many proper subspaces
(`height_one_finite`; Northcott for `mulHeight₁`, Mathlib `finite_setOfPred_mulHeight₁_le`). The last is
needed because reader A's subspace inequality is `≤ H^{-n-ε}` where the frozen one is `< H^{-n-ε}`.
-/

namespace TargetO.CurveHeightA

open NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.CurvePeriods (logHeight)

variable {K : Type} [Field K] [NumberField K]

theorem height_eq_exp {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ReaderCurveA.height K x = Real.exp (logHeight x) := by
  sorry

theorem one_le_height {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) : 1 ≤ ReaderCurveA.height K x := by
  sorry

theorem height_one_finite (n : ℕ) (hn : 2 ≤ n) :
    ∃ T₀ : Finset (Submodule K (Fin n → K)), (∀ t ∈ T₀, t ≠ ⊤) ∧
      ∀ x : Fin n → K, x ≠ 0 → ReaderCurveA.height K x ≤ 1 → ∃ t ∈ T₀, x ∈ t := by
  sorry

end TargetO.CurveHeightA

#print axioms TargetO.CurveHeightA.height_eq_exp
#print axioms TargetO.CurveHeightA.one_le_height
#print axioms TargetO.CurveHeightA.height_one_finite
