import Mathlib

/-! # Target O, family O103 (scope document 277): the frozen rate is weaker than the paper's (run 2026-12-02T0828Z)

The paper's Theorem 1.1 (read by all three blind readers as printed) bounds the threshold probability by
`exp(-κ₀ δ⁵ k / (1 + log d))`; the frozen `OAI.ThresholdParallelRepetition.threshold_parallel_repetition` bounds it by
`exp(-κ₀ δ¹³ k / (1 + log d))`. For `0 < δ < 1` the frozen bound is the larger number, and no choice of constants
turns it into the paper's: for every pair of positive constants there is a `δ ∈ (0, 1)` at which, for every `k ≥ 1`
and every `d ≥ 1`, the frozen bound with its constant strictly exceeds the paper's bound with its constant. So the
frozen statement cannot imply the readers' statements by any manipulation of the bound (it could only through
facts about games, which would be a proof of the paper's theorem). The paper itself notes that the δ¹³ rate
"already follows from Theorem 1.1" (`sections/00-introduction.tex`, line 168). Mathlib only. -/

namespace TargetO.Entangled

theorem frozen_rate_weaker (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : 0 < κ') :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (L : ℝ), 1 ≤ L → ∀ k : ℕ, 1 ≤ k →
      Real.exp (-κ' * δ ^ 5 / L * k) < Real.exp (-κ * δ ^ 13 / L * k) := by
  set δ := min (1 / 2 : ℝ) (κ' / (2 * κ)) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ, hδpos, hδ1, fun L hL k hk => ?_⟩
  have hδ8 : δ ^ 8 ≤ δ := pow_le_of_le_one hδpos.le hδ1.le (by norm_num)
  have hκδ : κ * δ < κ' := by
    have : δ ≤ κ' / (2 * κ) := min_le_right _ _
    calc κ * δ ≤ κ * (κ' / (2 * κ)) := mul_le_mul_of_nonneg_left this hκ.le
      _ = κ' / 2 := by field_simp
      _ < κ' := by linarith
  have key : κ * δ ^ 13 < κ' * δ ^ 5 := by
    have h5 : 0 < δ ^ 5 := pow_pos hδpos 5
    calc κ * δ ^ 13 = (κ * δ ^ 8) * δ ^ 5 := by ring
      _ ≤ (κ * δ) * δ ^ 5 := by gcongr
      _ < κ' * δ ^ 5 := by gcongr
  rw [Real.exp_lt_exp]
  have hL0 : 0 < L := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : κ * δ ^ 13 / L * k < κ' * δ ^ 5 / L * k := by gcongr
  linarith [this, show -κ' * δ ^ 5 / L * k = -(κ' * δ ^ 5 / L * k) by ring,
    show -κ * δ ^ 13 / L * k = -(κ * δ ^ 13 / L * k) by ring]

end TargetO.Entangled

#print axioms TargetO.Entangled.frozen_rate_weaker
