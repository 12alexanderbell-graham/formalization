import Mathlib
import OAI.Probability.SLE.LowerPositivity

/-!
# O117 junk scan: OpenAI's gauge formula is positive near `0` (run 2026-12-18T1827Z)

The frozen `sourceLowerMain_proved` reaches `Real.log` through `hFormula κ r = r ^ (1 + κ/8) * log (log (1/r)) ^ (codim/2)`,
used only in `HasSmallRadiusFormula h (hFormula κ)` (eventual equality as `r → 0⁺`). For `0 < r < exp (-1)`,
`log (1/r) > 1`, so `log (log (1/r)) > 0` and no `rpow` of a negative base or `log` of a nonpositive number is reached:
`hFormula_pos` and `hFormula_eventually_pos`. So the hypothesis `IsGauge h` (`h r > 0` for `r > 0`) is compatible with
the formula near `0`; the junk branches of `log` and `rpow` are never seen there.
-/

namespace SLEJunk

open Filter Topology

theorem hFormula_pos (κ : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < Real.exp (-1)) :
    0 < OAI.SLEExactGauge.hFormula κ r := by
  unfold OAI.SLEExactGauge.hFormula
  have hl : 1 < Real.log (1 / r) := by
    rw [one_div, Real.log_inv]
    have : Real.log r < -1 := by
      rw [Real.log_lt_iff_lt_exp hr]; exact hr1
    linarith
  have hll : 0 < Real.log (Real.log (1 / r)) := Real.log_pos hl
  exact mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hll _)

theorem hFormula_eventually_pos (κ : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < OAI.SLEExactGauge.hFormula κ r := by
  have h : Set.Ioo (0 : ℝ) (Real.exp (-1)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (Real.exp_pos _)
  filter_upwards [h] with r hr
  exact hFormula_pos κ hr.1 hr.2

end SLEJunk

#print axioms SLEJunk.hFormula_eventually_pos
