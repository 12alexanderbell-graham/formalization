import MainResults

/-!
# Two generic facts for reader C's ETH closure (run 2026-12-10T1628Z, project eth)

* `poly_le_exp`: for `ε > 0`, `(n+1)^d ≤ A·2^{εn}` for all `n`, with some `A > 0`;
* `exists_inTime_lt`: from `ETHIsFalse` (s₃ = 0), every `δ > 0` has some `δ' < δ` with `InTime 3 δ'`.
-/

open scoped NNReal ENNReal

namespace ETHCBounds

theorem poly_le_exp (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ d ≤ A * (2 : ℝ) ^ (ε * n) := by
  have hb : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos one_lt_two)
  have h := (isLittleO_pow_exp_pos_mul_atTop d hb).def one_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  set M : ℝ := max N 1 with hM
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hMd : 0 < M ^ d := pow_pos (lt_of_lt_of_le one_pos hM1) d
  refine ⟨Real.exp (ε * Real.log 2) + M ^ d, by positivity, fun n => ?_⟩
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (ε * n) := Real.one_le_rpow (by norm_num) (by positivity)
  have hexp : Real.exp (ε * Real.log 2 * ((n : ℝ) + 1)) =
      Real.exp (ε * Real.log 2) * (2 : ℝ) ^ (ε * n) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    congr 1; ring
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  by_cases hn : N ≤ (n : ℝ) + 1
  · have := hN _ hn
    simp only [one_mul, norm_pow, Real.norm_eq_abs] at this
    rw [abs_of_nonneg hn0, abs_of_pos (Real.exp_pos _), hexp] at this
    have : 0 ≤ M ^ d * (2 : ℝ) ^ (ε * n) := by positivity
    nlinarith
  · have h3 : ((n : ℝ) + 1) ^ d ≤ M ^ d :=
      pow_le_pow_left₀ hn0 ((le_of_lt (not_le.1 hn)).trans (le_max_left _ _)) d
    have : 0 ≤ Real.exp (ε * Real.log 2) * (2 : ℝ) ^ (ε * n) := by positivity
    nlinarith

theorem exists_inTime_lt (h : MainResults.ETHIsFalse) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' : ℝ≥0, (δ' : ℝ) < δ ∧ MainResults.InTime 3 δ' := by
  have h0 : MainResults.s 3 = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
  have hlt : MainResults.s 3 < ENNReal.ofReal δ := by
    rw [h0]; exact ENNReal.ofReal_pos.2 hδ
  unfold MainResults.s at hlt
  obtain ⟨δ', hδ'⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hin, hlt'⟩ := iInf_lt_iff.1 hδ'
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hδ] at hlt'
  exact ⟨δ', hlt', hin⟩

end ETHCBounds
