import Closure.DiskmaxEndpoint

/-!
# Bridge: `NormInvSqDiverges` (family `diskmax`)

Proves the named missing fact of `Closure.Diskmax`: `x ↦ (‖x‖ + 2)⁻²` has infinite lower integral
on the plane. Route: by `lintegral_ofReal_ne_top_iff_integrable` a finite lower integral would make
the function integrable; Mathlib's polar-coordinate criterion `integrable_fun_norm_addHaar` turns
that into integrability of `y ↦ y / (y + 2)²` on `(0, ∞)`; on `(1, ∞)` this dominates `y⁻¹ / 9`,
contradicting `not_integrableOn_Ioi_inv`. Consequently reader B's remark
`ReaderB.readingNotGloballyIntegrable` closes outright.
-/

namespace DiskmaxClosure

open MeasureTheory Set
open scoped ENNReal

theorem normInvSqDiverges : NormInvSqDiverges := by
  unfold NormInvSqDiverges
  by_contra h
  have hint : Integrable (fun x : P2 => 1 / (‖x‖ + 2) ^ 2) := by
    refine (lintegral_ofReal_ne_top_iff_integrable ?_ ?_).1 h
    · exact (Continuous.aestronglyMeasurable (by
        exact continuous_const.div ((continuous_norm.add continuous_const).pow 2)
          (fun x => by positivity)))
    · exact ae_of_all _ (fun x => by positivity)
  have h2 := (integrable_fun_norm_addHaar (volume : Measure P2)
    (f := fun y : ℝ => 1 / (y + 2) ^ 2)).1 hint
  have h3 : IntegrableOn (fun y : ℝ => 9 * (y ^ (Module.finrank ℝ P2 - 1) • (1 / (y + 2) ^ 2)))
      (Ioi 1) := (h2.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 9
  apply not_integrableOn_Ioi_inv (a := (1 : ℝ))
  refine h3.mono' measurable_inv.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
  have hy1 : (1 : ℝ) < y := hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hd : Module.finrank ℝ P2 - 1 = 1 := by simp
  rw [hd, pow_one, smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy0),
    show 9 * (y * (1 / (y + 2) ^ 2)) = 9 * y / (y + 2) ^ 2 by ring, inv_eq_one_div,
    div_le_div_iff₀ hy0 (by positivity)]
  nlinarith

theorem closure_B_readingNotGloballyIntegrable_outright :
    type_of% @ReaderB.readingNotGloballyIntegrable :=
  closure_B_readingNotGloballyIntegrable_of normInvSqDiverges

end DiskmaxClosure

#print axioms DiskmaxClosure.normInvSqDiverges
#print axioms DiskmaxClosure.closure_B_readingNotGloballyIntegrable_outright
