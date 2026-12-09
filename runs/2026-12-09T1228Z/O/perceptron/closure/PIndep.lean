import Mathlib
import ComparatorChallenges.PerceptronFreeEnergy

/-!
# Closure P-indep: Brownian increments are independent of the frozen filtration

REFEREE.md lemma L4 (instantiation bridge) needs: in OpenAI's frozen setup (`brownianEval` on
`C(ℝ≥0, ℝ)` under `P` with `IsBrownianReal brownianEval P`), the increment `B_t - B_s` is independent
of the filtration at `s`, both for the natural filtration and for the frozen `usualBrownianSigma`.

1. `indep_increment_natSigma`: for `s ≤ t`, `B_t - B_s` is independent of
   `⨆ r ≤ s, comap (brownianEval r)` (from Mathlib's `IsPreBrownianReal.indepFun_shift`).
2. `indep_sup_nullSigma`: `Indep m m' P → Indep m (m' ⊔ nullSigma P) P`. Every set of
   `m' ⊔ nullSigma P` is `P`-a.e. equal to a set of `m'` (`exists_ae_eq_of_measurableSet_sup_nullSigma`);
   `Indep` is the outer-measure identity `P (t₁ ∩ t₂) = P t₁ * P t₂`, so the non-Borel sets of
   `nullSigma P` cause no difficulty (`measure_congr` holds for arbitrary sets).
3. `indep_increment_rightAugSigma` (index `ℝ≥0`, σ-algebra `⨅ u > s, natSigma u ⊔ nullSigma P`) and
   `indep_increment_usualBrownianSigma` (the frozen `usualBrownianSigma P s`, `s : Time`, definitionally
   the same σ-algebra). Route: with `u_n ↓ s`, `u_n > s`, the increment `B_{max t u_n} - B_{u_n}` is
   independent of `natSigma u_n ⊔ nullSigma P`, which contains the right limit; it converges to
   `B_t - B_s` at every path (paths are continuous); independence of a fixed Borel representative of the
   event passes to the limit by dominated convergence against bounded continuous test functions
   (`map_restrict_eq_of_tendsto`, `ext_of_forall_integral_eq_of_IsFiniteMeasure`).
-/

namespace ClosureP

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open OAI.SphericalPerceptronFreeEnergy

noncomputable section

/-- The natural filtration of the coordinate process at time `u`. -/
@[instance_reducible] def natSigma (u : ℝ≥0) : MeasurableSpace BrownianPath :=
  ⨆ r : {r : ℝ≥0 // r ≤ u}, MeasurableSpace.comap (brownianEval r.val) (borel ℝ)

/-- Right limit of the natural filtration at `s`, joined with `nullSigma P` (the ℝ≥0-indexed form of
`usualBrownianSigma`). -/
@[instance_reducible] def rightAugSigma (P : Measure BrownianPath) (s : ℝ≥0) :
    MeasurableSpace BrownianPath :=
  ⨅ u : {u : ℝ≥0 // (s : ℝ) < u}, natSigma u.val ⊔ nullSigma P

theorem usualBrownianSigma_eq (P : Measure BrownianPath) (s : Time) :
    usualBrownianSigma P s = rightAugSigma P ⟨s, s.2.1⟩ := rfl

theorem measurable_brownianEval (r : ℝ≥0) : Measurable (brownianEval r) :=
  (continuous_eval_const r : Continuous fun ω : BrownianPath => ω r).measurable

theorem natSigma_le (u : ℝ≥0) : natSigma u ≤ (inferInstance : MeasurableSpace BrownianPath) := by
  refine iSup_le fun r => ?_
  have h := (measurable_brownianEval r.val).comap_le
  rwa [BorelSpace.measurable_eq (α := ℝ)] at h

/-! ### Item 1: natural filtration -/

theorem indep_increment_natSigma (P : Measure BrownianPath)
    (hB : IsBrownianReal brownianEval P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => brownianEval t ω - brownianEval s ω) (borel ℝ))
      (⨆ r : {r : ℝ≥0 // r ≤ s}, MeasurableSpace.comap (brownianEval r.val) (borel ℝ)) P := by
  have h := hB.toIsPreBrownianReal.indepFun_shift s
  rw [IndepFun_iff_Indep] at h
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
  · rw [← BorelSpace.measurable_eq (α := ℝ)]
    have hm : Measurable[MeasurableSpace.comap
        (fun ω (u : ℝ≥0) => brownianEval (s + u) ω - brownianEval s ω) MeasurableSpace.pi]
        (fun ω => brownianEval t ω - brownianEval s ω) := by
      have := (measurable_pi_apply (t - s)).comp (comap_measurable
        (fun ω (u : ℝ≥0) => brownianEval (s + u) ω - brownianEval s ω))
      simpa [Function.comp_def, add_tsub_cancel_of_le hst] using this
    exact hm.comap_le
  · refine iSup_le fun r => ?_
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    have hm : Measurable[MeasurableSpace.comap
        (fun ω (u : Set.Iic s) => brownianEval u ω) MeasurableSpace.pi]
        ((fun f : Set.Iic s → ℝ => f ⟨r.val, r.2⟩) ∘ (fun ω (u : Set.Iic s) => brownianEval u ω)) :=
      (measurable_pi_apply (⟨r.val, r.2⟩ : Set.Iic s)).comp (comap_measurable _)
    exact hm.comap_le

/-! ### Null sets -/

/-- Every set of `m' ⊔ nullSigma P` is `P`-a.e. equal to a set of `m'` (no measurability needed;
`P` is used as an outer measure). -/
theorem exists_ae_eq_of_measurableSet_sup_nullSigma (P : Measure BrownianPath)
    {m' : MeasurableSpace BrownianPath} {B : Set BrownianPath}
    (hB : MeasurableSet[m' ⊔ nullSigma P] B) :
    ∃ B', MeasurableSet[m'] B' ∧ B =ᵐ[P] B' := by
  let M : MeasurableSpace BrownianPath :=
    { MeasurableSet' := fun B => ∃ B', MeasurableSet[m'] B' ∧ B =ᵐ[P] B'
      measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m', EventuallyEqSet.rfl⟩
      measurableSet_compl := fun B ⟨B', hB', h⟩ => ⟨B'ᶜ, hB'.compl, h.compl⟩
      measurableSet_iUnion := fun f hf => by
        choose g hg hfg using hf
        exact ⟨⋃ i, g i, MeasurableSet.iUnion hg, EventuallyEqSet.countable_iUnion hfg⟩ }
  have hle : m' ⊔ nullSigma P ≤ M := by
    refine sup_le (fun B hB => ⟨B, hB, EventuallyEqSet.rfl⟩) ?_
    refine MeasurableSpace.generateFrom_le fun B hB => ?_
    exact ⟨∅, @MeasurableSet.empty _ m', ae_eq_empty.mpr hB⟩
  exact hle B hB

/-- Joining null sets preserves independence. -/
theorem indep_sup_nullSigma (P : Measure BrownianPath) {m m' : MeasurableSpace BrownianPath}
    (h : Indep m m' P) : Indep m (m' ⊔ nullSigma P) P := by
  rw [Indep_iff] at h ⊢
  intro t1 t2 ht1 ht2
  obtain ⟨B', hB', hae⟩ := exists_ae_eq_of_measurableSet_sup_nullSigma P ht2
  rw [measure_congr (EventuallyEqSet.rfl.inter hae), measure_congr hae]
  exact h t1 B' ht1 hB'

/-! ### Passing independence of an event to a pointwise limit -/

theorem map_restrict_eq_of_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hY : Measurable Y) (hlim : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    {A : Set Ω} (h : ∀ n, (P.restrict A).map (X n) = P A • P.map (X n)) :
    (P.restrict A).map Y = P A • P.map Y := by
  have : IsFiniteMeasure (P A • P.map Y) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hY.aemeasurable f.continuous.aestronglyMeasurable, integral_smul_measure,
    integral_map hY.aemeasurable f.continuous.aestronglyMeasurable]
  have hn : ∀ n, ∫ ω, f (X n ω) ∂(P.restrict A) = (P A).toReal • ∫ ω, f (X n ω) ∂P := by
    intro n
    have := congrArg (fun μ : Measure ℝ => ∫ x, f x ∂μ) (h n)
    rwa [integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable, integral_smul_measure,
      integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable] at this
  have hb : ∀ n, ∀ᵐ ω ∂P, ‖f (X n ω)‖ ≤ ‖f‖ := fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _
  have hb' : ∀ n, ∀ᵐ ω ∂(P.restrict A), ‖f (X n ω)‖ ≤ ‖f‖ :=
    fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _
  have hlimf : ∀ ω, Tendsto (fun n => f (X n ω)) atTop (𝓝 (f (Y ω))) :=
    fun ω => (f.continuous.tendsto _).comp (hlim ω)
  have h1 : Tendsto (fun n => ∫ ω, f (X n ω) ∂(P.restrict A)) atTop
      (𝓝 (∫ ω, f (Y ω) ∂(P.restrict A))) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hX n)).aestronglyMeasurable)
      (integrable_const _) hb' (ae_of_all _ hlimf)
  have h2 : Tendsto (fun n => (P A).toReal • ∫ ω, f (X n ω) ∂P) atTop
      (𝓝 ((P A).toReal • ∫ ω, f (Y ω) ∂P)) :=
    (tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hX n)).aestronglyMeasurable)
      (integrable_const _) hb (ae_of_all _ hlimf)).const_smul _
  simp_rw [hn] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### Item 2: right-continuous usual augmentation -/

theorem exists_seq_gt_tendsto (s : ℝ≥0) :
    ∃ u : ℕ → ℝ≥0, (∀ n, s < u n) ∧ Tendsto u atTop (𝓝 s) := by
  refine ⟨fun n => s + 1 / ((n : ℝ≥0) + 1), fun n => lt_add_of_pos_right s (by positivity), ?_⟩
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add s

theorem indep_increment_rightAugSigma (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (hB : IsBrownianReal brownianEval P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => brownianEval t ω - brownianEval s ω) (borel ℝ))
      (rightAugSigma P s) P := by
  rw [Indep_iff]
  rintro _ A ⟨I, hI, rfl⟩ hA
  rw [← BorelSpace.measurable_eq (α := ℝ)] at hI
  obtain ⟨u, hus', hulim⟩ := exists_seq_gt_tendsto s
  have hus : ∀ n, (s : ℝ) < u n := fun n => by exact_mod_cast hus' n
  let X : ℕ → BrownianPath → ℝ :=
    fun n ω => brownianEval (max t (u n)) ω - brownianEval (u n) ω
  have hAn : ∀ n, MeasurableSet[natSigma (u n) ⊔ nullSigma P] A := fun n =>
    MeasurableSpace.measurableSet_iInf.mp hA ⟨u n, hus n⟩
  -- a Borel representative of `A`
  obtain ⟨A', hA', hAA'⟩ := exists_ae_eq_of_measurableSet_sup_nullSigma P (hAn 0)
  have hA'm : MeasurableSet A' := natSigma_le _ _ hA'
  have hXm : ∀ n, Measurable (X n) := fun n =>
    (measurable_brownianEval _).sub (measurable_brownianEval _)
  have hYm : Measurable (fun ω => brownianEval t ω - brownianEval s ω) :=
    (measurable_brownianEval _).sub (measurable_brownianEval _)
  have hlim : ∀ ω, Tendsto (fun n => X n ω) atTop
      (𝓝 (brownianEval t ω - brownianEval s ω)) := by
    intro ω
    have h1 : Tendsto (fun n => max t (u n)) atTop (𝓝 (max t s)) :=
      tendsto_const_nhds.max hulim
    rw [max_eq_left hst] at h1
    exact ((ω.continuous.tendsto _).comp h1).sub ((ω.continuous.tendsto _).comp hulim)
  have hn : ∀ n, (P.restrict A').map (X n) = P A' • P.map (X n) := by
    intro n
    have hind := indep_sup_nullSigma P (indep_increment_natSigma P hB (le_max_right t (u n)))
    rw [Indep_iff] at hind
    ext J hJ
    rw [Measure.map_apply (hXm n) hJ, Measure.restrict_apply ((hXm n) hJ), Measure.smul_apply,
      Measure.map_apply (hXm n) hJ, smul_eq_mul, mul_comm]
    have := hind (X n ⁻¹' J) A ⟨J, by rwa [← BorelSpace.measurable_eq (α := ℝ)], rfl⟩ (hAn n)
    rw [measure_congr (EventuallyEqSet.rfl.inter hAA'), measure_congr hAA'] at this
    exact this
  have key := map_restrict_eq_of_tendsto P X _ hXm hYm hlim hn
  have := congrArg (fun μ : Measure ℝ => μ I) key
  rw [Measure.map_apply hYm hI, Measure.restrict_apply (hYm hI), Measure.smul_apply,
    Measure.map_apply hYm hI, smul_eq_mul, mul_comm] at this
  rw [measure_congr (EventuallyEqSet.rfl.inter hAA'), measure_congr hAA']
  exact this

/-- Item 2 in the frozen statement's own σ-algebra `usualBrownianSigma P s` (`s : Time`). -/
theorem indep_increment_usualBrownianSigma (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (hB : IsBrownianReal brownianEval P) (s : Time) (t : ℝ≥0) (hst : (s : ℝ) ≤ t) :
    Indep (MeasurableSpace.comap
        (fun ω => brownianEval t ω - brownianEval ⟨s, s.2.1⟩ ω) (borel ℝ))
      (usualBrownianSigma P s) P :=
  indep_increment_rightAugSigma P hB (s := ⟨s, s.2.1⟩) (by exact_mod_cast hst)

end

end ClosureP

#print axioms ClosureP.indep_increment_natSigma
#print axioms ClosureP.indep_sup_nullSigma
#print axioms ClosureP.indep_increment_rightAugSigma
#print axioms ClosureP.indep_increment_usualBrownianSigma
