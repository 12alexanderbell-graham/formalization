import Mathlib

/-!
# O100 closure round, writer W1: an injective holomorphic function has nonzero derivative

Pure complex analysis, Mathlib only (not in Mathlib at our pin or OpenAI's).
-/

namespace KoebeClosure

/-- A complex-differentiable function that is injective on an open set has nonzero derivative at
every point of it. -/
theorem deriv_ne_zero_of_injOn {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U) {z : ℂ} (hz : z ∈ U) :
    deriv f z ≠ 0 := by
  sorry

end KoebeClosure
