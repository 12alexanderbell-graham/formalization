import Mathlib

/-!
# Lemma S6 (good representative), general form

`F : ℝ → E → ℝ` with integrable slices for `t ≥ 0` and weakly continuous on `[0,∞)` (tested
against indicators of closed balls, hence in particular against all bounded measurable `ψ`)
has a jointly Borel representative `G` with `G t =ᵐ[μ] F t` for EVERY `t ≥ 0`; nonnegative if
`F` is. Construction: `G t z = lim_n ⨍_{closedBall z (1/(n+1))} F (max t 0)` (`limUnder`),
measurable by `StronglyMeasurable.limUnder`, equal to `F t` a.e. by Lebesgue differentiation.
-/

open MeasureTheory Set Filter Metric Topology

namespace ClosureBz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The radii `1/(n+1)`. -/
noncomputable def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad; positivity

/-- Ball average of the slice at time `max t 0`, with the (center-independent) Haar volume of
the ball written at the origin. -/
noncomputable def avg (μ : Measure E) (F : ℝ → E → ℝ) (n : ℕ) (t : ℝ) (z : E) : ℝ :=
  (μ.real (closedBall (0 : E) (rad n)))⁻¹ * ∫ y in closedBall z (rad n), F (max t 0) y ∂μ

omit [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
lemma measurable_setIntegral_closedBall [SecondCountableTopology E] [SFinite μ]
    (f : E → ℝ) (hf : AEStronglyMeasurable f μ) (r : ℝ) :
    Measurable (fun z => ∫ y in closedBall z r, f y ∂μ) := by
  have h1 : (fun z => ∫ y in closedBall z r, f y ∂μ) =
      fun z => ∫ y, (closedBall z r).indicator (hf.mk f) y ∂μ := by
    funext z
    rw [integral_indicator measurableSet_closedBall]
    exact integral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)
  rw [h1]
  have hS : MeasurableSet {p : E × E | p.2 ∈ closedBall p.1 r} := by
    have : IsClosed {p : E × E | p.2 ∈ closedBall p.1 r} :=
      isClosed_le (continuous_snd.dist continuous_fst) continuous_const
    exact this.measurableSet
  have h2 : StronglyMeasurable
      (fun p : E × E => (closedBall p.1 r).indicator (hf.mk f) p.2) := by
    have : (fun p : E × E => (closedBall p.1 r).indicator (hf.mk f) p.2) =
        {p : E × E | p.2 ∈ closedBall p.1 r}.indicator (fun p => hf.mk f p.2) := by
      funext p
      by_cases h : p.2 ∈ closedBall p.1 r
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (s := {p : E × E | p.2 ∈ closedBall p.1 r})
          (show p.2 ∈ closedBall p.1 r from h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
          (s := {p : E × E | p.2 ∈ closedBall p.1 r}) (show p.2 ∉ closedBall p.1 r from h)]
    rw [this]
    exact (hf.stronglyMeasurable_mk.comp_measurable measurable_snd).indicator hS
  exact (h2.integral_prod_right' (ν := μ)).measurable

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma continuous_avg (F : ℝ → E → ℝ)
    (hc : ∀ z r, ContinuousOn (fun t => ∫ y in closedBall z r, F t y ∂μ) (Ici 0))
    (n : ℕ) (z : E) : Continuous (fun t => avg μ F n t z) := by
  unfold avg
  refine continuous_const.mul ?_
  exact (hc z (rad n)).comp_continuous (continuous_id.max continuous_const)
    (fun t => le_max_right t 0)

lemma measurable_avg (F : ℝ → E → ℝ) (hi : ∀ t ≥ 0, Integrable (F t) μ)
    (hc : ∀ z r, ContinuousOn (fun t => ∫ y in closedBall z r, F t y ∂μ) (Ici 0)) (n : ℕ) :
    Measurable (Function.uncurry (avg μ F n)) := by
  apply measurable_uncurry_of_continuous_of_measurable (fun z => continuous_avg F hc n z)
  intro t
  exact measurable_const.mul (measurable_setIntegral_closedBall _
    (hi _ (le_max_right t 0)).aestronglyMeasurable _)

lemma tendsto_avg (F : ℝ → E → ℝ) (hi : ∀ t ≥ 0, Integrable (F t) μ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ z ∂μ, Tendsto (fun n => avg μ F n t z) atTop (𝓝 (F t z)) := by
  have hrad : Tendsto rad atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => rad_pos n⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := μ)
    (hi t ht).locallyIntegrable 1] with z hz
  have := hz (fun _ => z) rad hrad
    (Eventually.of_forall fun n => mem_closedBall_self (by simpa using (rad_pos n).le))
  refine this.congr (fun n => ?_)
  simp only [avg, max_eq_left ht]
  rw [setAverage_eq, smul_eq_mul, measureReal_def, measureReal_def,
    Measure.addHaar_closedBall_center μ z]

/-- **S6, ball-tested form.** -/
theorem exists_measurable_rep_of_balls (F : ℝ → E → ℝ) (hi : ∀ t ≥ 0, Integrable (F t) μ)
    (hc : ∀ z r, ContinuousOn (fun t => ∫ y in closedBall z r, F t y ∂μ) (Ici 0)) :
    ∃ G : ℝ → E → ℝ, Measurable (Function.uncurry G) ∧ ∀ t ≥ 0, G t =ᵐ[μ] F t := by
  refine ⟨fun t z => limUnder atTop (fun n => avg μ F n t z), ?_, ?_⟩
  · have := StronglyMeasurable.limUnder (l := atTop)
      (f := fun n (p : ℝ × E) => avg μ F n p.1 p.2)
      (fun n => (measurable_avg F hi hc n).stronglyMeasurable)
    exact this.measurable
  · intro t ht
    filter_upwards [tendsto_avg F hi t ht] with z hz
    exact hz.limUnder_eq

/-- **S6, ball-tested form, nonnegative version.** -/
theorem exists_measurable_rep_nonneg_of_balls (F : ℝ → E → ℝ)
    (hi : ∀ t ≥ 0, Integrable (F t) μ)
    (hc : ∀ z r, ContinuousOn (fun t => ∫ y in closedBall z r, F t y ∂μ) (Ici 0))
    (hpos : ∀ t ≥ 0, 0 ≤ᵐ[μ] F t) :
    ∃ G : ℝ → E → ℝ, Measurable (Function.uncurry G) ∧ (∀ t ≥ 0, G t =ᵐ[μ] F t) ∧
      ∀ t z, 0 ≤ G t z := by
  obtain ⟨G, hGm, hG⟩ := exists_measurable_rep_of_balls F hi hc
  refine ⟨fun t z => max (G t z) 0, hGm.max measurable_const, fun t ht => ?_,
    fun t z => le_max_right _ _⟩
  filter_upwards [hG t ht, hpos t ht] with z h1 h2
  simp only [Pi.zero_apply] at h2
  simp [h1, max_eq_left h2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Weak continuity against bounded measurable tests gives weak continuity against
indicators of closed balls. -/
lemma balls_of_weak (F : ℝ → E → ℝ)
    (hw : ∀ ψ : E → ℝ, Measurable ψ → (∃ C, ∀ z, |ψ z| ≤ C) →
      ContinuousOn (fun t => ∫ z, F t z * ψ z ∂μ) (Ici 0))
    [OpensMeasurableSpace E] (c : E) (r : ℝ) :
    ContinuousOn (fun t => ∫ y in closedBall c r, F t y ∂μ) (Ici 0) := by
  have h := hw ((closedBall c r).indicator 1)
    (measurable_const.indicator measurableSet_closedBall)
    ⟨1, fun z => by by_cases h : z ∈ closedBall c r <;> simp [h]⟩
  refine h.congr (fun t _ => ?_)
  simp only
  rw [← integral_indicator measurableSet_closedBall]
  congr 1
  funext y
  by_cases h : y ∈ closedBall c r <;> simp [h]

/-- **S6.** Integrable slices for `t ≥ 0` and weak continuity on `[0,∞)` against bounded
measurable tests give a jointly Borel `G` with `G t =ᵐ[μ] F t` for every `t ≥ 0`. -/
theorem exists_measurable_rep (F : ℝ → E → ℝ) (hi : ∀ t ≥ 0, Integrable (F t) μ)
    (hw : ∀ ψ : E → ℝ, Measurable ψ → (∃ C, ∀ z, |ψ z| ≤ C) →
      ContinuousOn (fun t => ∫ z, F t z * ψ z ∂μ) (Ici 0)) :
    ∃ G : ℝ → E → ℝ, Measurable (Function.uncurry G) ∧ ∀ t ≥ 0, G t =ᵐ[μ] F t :=
  exists_measurable_rep_of_balls F hi (balls_of_weak F hw)

/-- **S6, nonnegative version.** If moreover every slice `t ≥ 0` is a.e. nonnegative, `G` can be
taken nonnegative everywhere. -/
theorem exists_measurable_rep_nonneg (F : ℝ → E → ℝ) (hi : ∀ t ≥ 0, Integrable (F t) μ)
    (hw : ∀ ψ : E → ℝ, Measurable ψ → (∃ C, ∀ z, |ψ z| ≤ C) →
      ContinuousOn (fun t => ∫ z, F t z * ψ z ∂μ) (Ici 0))
    (hpos : ∀ t ≥ 0, 0 ≤ᵐ[μ] F t) :
    ∃ G : ℝ → E → ℝ, Measurable (Function.uncurry G) ∧ (∀ t ≥ 0, G t =ᵐ[μ] F t) ∧
      ∀ t z, 0 ≤ G t z :=
  exists_measurable_rep_nonneg_of_balls F hi (balls_of_weak F hw) hpos

/-- Sanity instance: the general statement applies to `volume` on `EuclideanSpace ℝ (Fin 3)`
and on products of such (phase space `x, v`). -/
example (F : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (hi : ∀ t ≥ 0, Integrable (F t))
    (hw : ∀ ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ, Measurable ψ →
      (∃ C, ∀ z, |ψ z| ≤ C) → ContinuousOn (fun t => ∫ z, F t z * ψ z) (Ici 0))
    (hpos : ∀ t ≥ 0, 0 ≤ᵐ[volume] F t) :
    ∃ G : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ,
      Measurable (Function.uncurry G) ∧ (∀ t ≥ 0, G t =ᵐ[volume] F t) ∧ ∀ t z, 0 ≤ G t z := by
  have : (volume : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact exists_measurable_rep_nonneg F hi hw hpos

end ClosureBz

#print axioms ClosureBz.exists_measurable_rep_of_balls
#print axioms ClosureBz.exists_measurable_rep_nonneg_of_balls
#print axioms ClosureBz.exists_measurable_rep
#print axioms ClosureBz.exists_measurable_rep_nonneg
