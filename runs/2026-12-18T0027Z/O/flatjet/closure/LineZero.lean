import Mathlib

/-! # Derivatives along a line where a function vanishes (run 2026-12-18T0027Z, general tool)

Step (iii), cases a ∈ {0, 1}, of the O83 flat-jet route (`runs/2026-12-18T0027Z/O/flatjet/PLAN.md`): if `g` is smooth
on an open `s ∋ 0` and `g (t • v) = 0` for `t` near `0`, then `Dⁿ g(0)(v, …, v) = 0` for every `n`. -/

namespace TargetO.FlatJet

open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- General tool. -/
theorem line_zero {g : E → ℝ} {s : Set E} (hs : IsOpen s) (h0 : (0 : E) ∈ s) (hg : ContDiffOn ℝ ∞ g s)
    {v : E} (hline : ∀ᶠ t in 𝓝 (0 : ℝ), g (t • v) = 0) (n : ℕ) :
    iteratedFDeriv ℝ n g 0 (fun _ => v) = 0 := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hL : ∀ t, L t = t • v := fun t => by simp [L]
  have hpre : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have h0' : L 0 ∈ s := by simpa [hL] using h0
  have key := L.iteratedFDerivWithin_comp_right hg hs.uniqueDiffOn hpre.uniqueDiffOn h0'
    (i := n) (by exact_mod_cast le_top)
  have hz : (g ∘ L) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hline] with t ht
    simp [hL, ht]
  have hLHS : iteratedFDerivWithin ℝ n (g ∘ L) (L ⁻¹' s) 0 = 0 := by
    have h0pre : (0 : ℝ) ∈ L ⁻¹' s := h0'
    rw [iteratedFDerivWithin_of_isOpen n hpre h0pre, (hz.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
    simp
  rw [hLHS] at key
  have := congrArg (fun M => M (fun _ => (1 : ℝ))) key
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at this
  have h1 : L 1 = v := by rw [hL, one_smul]
  have hL0 : L 0 = 0 := map_zero L
  simp only [h1, hL0, ContinuousMultilinearMap.zero_apply] at this
  rw [iteratedFDerivWithin_of_isOpen n hs h0] at this
  exact this.symm

end TargetO.FlatJet

#print axioms TargetO.FlatJet.line_zero
