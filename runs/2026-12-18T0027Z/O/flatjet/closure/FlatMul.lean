import Mathlib

/-! # Flat functions times smooth functions are flat (run 2026-12-18T0027Z, general tool)

Step of the O83 flat-jet closure (`runs/2026-12-18T0027Z/O/flatjet/PLAN.md`): if every iterated derivative of `K`
vanishes at `x` and `f` is smooth near `x`, every iterated derivative of `K * f` vanishes at `x` (the Leibniz bound
`norm_iteratedFDerivWithin_mul_le` on an open neighbourhood). -/

namespace TargetO.FlatJet

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- General tool. -/
theorem flat_mul {K f : E → ℝ} {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (hK : ContDiffOn ℝ ∞ K s) (hf : ContDiffOn ℝ ∞ f s)
    (hflat : ∀ n : ℕ, iteratedFDeriv ℝ n K x = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => K y * f y) x = 0 := by
  have hu : UniqueDiffOn ℝ s := hs.uniqueDiffOn
  have hle := norm_iteratedFDerivWithin_mul_le (N := ∞) (hK.of_le le_rfl) (hf.of_le le_rfl) hu hx
    (n := n) (by exact_mod_cast le_top)
  have hz : ∀ i, iteratedFDerivWithin ℝ i K s x = 0 := fun i => by
    rw [iteratedFDerivWithin_of_isOpen i hs hx]; exact hflat i
  simp only [hz, norm_zero, mul_zero, zero_mul, Finset.sum_const_zero] at hle
  rw [← iteratedFDerivWithin_of_isOpen n hs hx]
  exact norm_le_zero_iff.1 hle

end TargetO.FlatJet

#print axioms TargetO.FlatJet.flat_mul
