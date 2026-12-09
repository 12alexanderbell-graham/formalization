import ComparatorChallenges.BoltzmannNonuniqueness

/-! Referee check: in the frozen statement the zero datum admits only the zero solution (up to
null sets at each time), so the trivial "two solutions of the vacuum" route is closed, and the
frozen distinctness is a.e. on the uncurried phase space. -/

open MeasureTheory Set Filter

namespace BRef3
open OAI.BoltzmannNonuniqueness

lemma ae_snd_ne : ∀ᵐ z : Phase, z.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (by simp [ae_iff, measure_singleton] : ∀ᵐ v : Velocity, v ≠ 0)

theorem zero_datum_forces_zero (F : Evolution) (h : AdmissibleGlobal (fun _ => 0) F)
    (t : ℝ) (ht : 0 ≤ t) : F t =ᵐ[volume] fun _ => 0 := by
  obtain ⟨hnn, hmeas, hmom⟩ := h.finite_each_time t ht
  have he := h.energy_inequality t ht
  have h0 : energy (fun _ : Phase => (0 : ℝ)) = 0 := by simp [energy]
  rw [h0] at he
  set g : Phase → ℝ := fun z => ‖z.2‖ ^ 2 * F t z with hg
  have gmeas : AEStronglyMeasurable g volume :=
    ((continuous_snd.norm.pow 2).aestronglyMeasurable).mul hmeas
  have gint : Integrable g := by
    refine Integrable.mono' hmom.norm gmeas ?_
    filter_upwards [hnn] with z hz
    simp only [hg, entropyMoment, norm_mul, Real.norm_eq_abs, abs_of_nonneg hz]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖z.2‖ ^ 2 + |Real.log (F t z)|),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖z.2‖ ^ 2)]
    nlinarith [abs_nonneg (Real.log (F t z)), sq_nonneg ‖z.2‖]
  have gnn : 0 ≤ᵐ[volume] g := by
    filter_upwards [hnn] with z hz
    exact mul_nonneg (by positivity) hz
  have hint0 : ∫ z, g z = 0 := le_antisymm he (integral_nonneg_of_ae gnn)
  have gz := (integral_eq_zero_iff_of_nonneg_ae gnn gint).1 hint0
  filter_upwards [gz, ae_snd_ne] with z hz hv
  have : ‖z.2‖ ^ 2 ≠ 0 := by positivity
  simpa [hg, this] using hz

/-- Hence no frozen witness can use the zero datum. -/
theorem no_zero_datum_witness (F G : Evolution) (T : ℝ)
    (hF : AdmissibleGlobal (fun _ => 0) F) (hG : AdmissibleGlobal (fun _ => 0) G) :
    ¬ ∃ t ∈ Icc 0 T, ¬ (F t =ᵐ[volume] G t) := by
  rintro ⟨t, ht, hne⟩
  exact hne ((zero_datum_forces_zero F hF t ht.1).trans (zero_datum_forces_zero G hG t ht.1).symm)

#print axioms no_zero_datum_witness

end BRef3
