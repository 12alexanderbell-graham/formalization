import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedB
import Closure.DJunk

/-!
# Closure.DModelB: reader B's model data and `F_N` versus the frozen statement

Reader B (`ReaderDB`) states the diluted spin glass theorem for a marginal law `μθ` of the
interaction, a field law `μh`, a density `α : ℝ`, integrability of `Bnorm θ` and `|h|`, and an
existential representation `R : Representation p μθ` with `R.Positive`. The frozen statement
(`OAI.DilutedSpinGlass`) packs the joint law of `(θ, a, b, f)` into `Model.disorder`.

* B1 (`modelOfRep`, `admissible_modelOfRep`, `modelOfRep_theta`, `norm_eq_Bnorm`): reader data
  give an admissible frozen model whose θ-marginal is `μθ`.
* B2 (`thetaLaw`, `repOfModel`, `reader_hyps_of_admissible`): an admissible frozen model gives
  reader data satisfying every hypothesis of `ReaderDB.reading_main`.
* B3 (`pressure_eq_Fpress`, `Fpress_eq_pressure_modelOfRep`, `tendsto_pressure_iff`,
  `tendsto_Fpress_iff_modelOfRep`): `pressure M N = Fpress (thetaLaw M) M.field α N` for EVERY
  `N` (both are `0` at `N = 0`), so the convergence statements agree.
* `reader_data_to_frozen`, `frozen_to_reader_data`: the two directions packaged.

What is NOT here: the variational side (`phi M r` versus `ReaderDB.Phi`), referee lemmas L5-L8.
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ## The sup norm is reader B's `Bnorm` -/

theorem norm_eq_Bnorm {p : ℕ} (θ : Interaction p) : ‖θ‖ = ReaderDB.Bnorm θ := by
  unfold ReaderDB.Bnorm
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ?_).2 fun s => ?_
    · exact (abs_nonneg (θ (fun _ => true))).trans
        (Finset.le_sup' (fun s => |θ s|) (Finset.mem_univ _))
    · rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun s => |θ s|) (Finset.mem_univ s)
  · exact Finset.sup'_le _ _ fun s _ => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm θ s

/-! ## Transfer of independence through `Measure.map` -/

section Transfer
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  [IsProbabilityMeasure P] {φ : Ω → X}

theorem iIndepFun_map_iff (hφ : Measurable φ) {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {g : ∀ i, X → β i} (hg : ∀ i, Measurable (g i)) :
    iIndepFun g (P.map φ) ↔ iIndepFun (fun i ω => g i (φ ω)) P := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hg i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => g i (φ ω))
      (fun i => ((hg i).comp hφ).aemeasurable),
    Measure.map_map (Measurable.of_eval (fun i => hg i)) hφ]
  have h : ∀ i, (P.map φ).map (g i) = P.map (g i ∘ φ) := fun i => Measure.map_map (hg i) hφ
  simp only [h]
  exact Iff.rfl

theorem indepFun_map_iff (hφ : Measurable φ) {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {f : X → β} {g : X → γ} (hf : Measurable f) (hg : Measurable g) :
    IndepFun f g (P.map φ) ↔ IndepFun (f ∘ φ) (g ∘ φ) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    indepFun_iff_map_prod_eq_prod_map_map (hf.comp hφ).aemeasurable (hg.comp hφ).aemeasurable,
    Measure.map_map (hf.prodMk hg) hφ, Measure.map_map hf hφ, Measure.map_map hg hφ]
  exact Iff.rfl

end Transfer

/-! ## B1: reader representation ⇒ frozen model -/

section B1
variable {p : ℕ} {μθ : Measure (ReaderDB.Theta p)}

/-- The joint map `ω ↦ (θ, a, b, f)` of a representation. -/
def repMap (R : ReaderDB.Representation p μθ) (ω : R.Ω) : InteractionSample p :=
  (R.θ ω, R.a ω, R.b ω, fun ℓ => R.f ℓ ω)

theorem measurable_repMap (R : ReaderDB.Representation p μθ) : Measurable (repMap R) :=
  R.θ_meas.prodMk (R.a_meas.prodMk (R.b_meas.prodMk (Measurable.of_eval R.f_meas)))

/-- The joint law of `(θ, a, b, f)` under `R.P`. -/
noncomputable def repDisorder (R : ReaderDB.Representation p μθ) :
    ProbabilityMeasure (InteractionSample p) :=
  ⟨R.P.map (repMap R), inferInstance⟩

/-- The frozen model built from reader B's data. -/
noncomputable def modelOfRep (α : ℝ) (R : ReaderDB.Representation p μθ) (μh : Measure ℝ)
    [IsProbabilityMeasure μh] : Model p where
  alpha := Real.toNNReal α
  disorder := repDisorder R
  field := ⟨μh, inferInstance⟩

theorem modelOfRep_disorder (α : ℝ) (R : ReaderDB.Representation p μθ) (μh : Measure ℝ)
    [IsProbabilityMeasure μh] :
    (modelOfRep α R μh).disorder.toMeasure = R.P.map (repMap R) := rfl

theorem modelOfRep_field (α : ℝ) (R : ReaderDB.Representation p μθ) (μh : Measure ℝ)
    [IsProbabilityMeasure μh] : (modelOfRep α R μh).field.toMeasure = μh := rfl

theorem modelOfRep_alpha {α : ℝ} (hα : 0 ≤ α) (R : ReaderDB.Representation p μθ)
    (μh : Measure ℝ) [IsProbabilityMeasure μh] : ((modelOfRep α R μh).alpha : ℝ) = α :=
  Real.coe_toNNReal α hα

/-- The θ-marginal of the frozen disorder is the reader's `μθ`. -/
theorem modelOfRep_theta (α : ℝ) (R : ReaderDB.Representation p μθ) (μh : Measure ℝ)
    [IsProbabilityMeasure μh] :
    (modelOfRep α R μh).disorder.toMeasure.map Prod.fst = μθ := by
  rw [modelOfRep_disorder, Measure.map_map measurable_fst (measurable_repMap R)]
  exact R.law

theorem measurableSet_factorization (p : ℕ) :
    MeasurableSet {z : InteractionSample p | 0 < z.2.1 ∧ ∀ s : Fin p → Spin,
      Real.exp (z.1 s) = z.2.1 * (1 + z.2.2.1 * ∏ l, z.2.2.2 l (s l)) ∧
      |z.2.2.1 * ∏ l, z.2.2.2 l (s l)| < 1} := by
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_lt measurable_const (by fun_prop)).inter
    (MeasurableSet.iInter fun s => ?_)
  rw [Set.ofPred_and]
  exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) measurable_const)

theorem integrable_norm_modelOfRep (α : ℝ) (μh : Measure ℝ)
    [IsProbabilityMeasure μh] (R : ReaderDB.Representation p μθ)
    (hB : Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) μθ) :
    Integrable (fun z : InteractionSample p => ‖z.1‖) (modelOfRep α R μh).disorder.toMeasure := by
  rw [modelOfRep_disorder, integrable_map_measure (g := fun z : InteractionSample p => ‖z.1‖)
    (continuous_norm.measurable.comp measurable_fst).aestronglyMeasurable
    (measurable_repMap R).aemeasurable]
  have h1 : Integrable (fun θ : ReaderDB.Theta p => ‖θ‖) μθ := by
    simpa only [← norm_eq_Bnorm] using hB
  rw [← R.law, integrable_map_measure continuous_norm.aestronglyMeasurable
    R.θ_meas.aemeasurable] at h1
  exact h1

/-- B1: the frozen model built from reader B's data is admissible. -/
theorem admissible_modelOfRep (hp : Even p) (hp2 : 2 ≤ p) {α : ℝ} (hα : 0 < α)
    (μh : Measure ℝ) [IsProbabilityMeasure μh] (R : ReaderDB.Representation p μθ)
    (hpos : R.Positive)
    (hint : Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) μθ ∧
      Integrable (fun h : ℝ => |h|) μh) :
    Admissible (modelOfRep α R μh) where
  arity := hp2
  even := hp
  density := Real.toNNReal_pos.2 hα
  interaction_integrable := integrable_norm_modelOfRep α μh R hint.1
  field_integrable := hint.2
  factorization := by
    rw [modelOfRep_disorder, ae_map_iff (measurable_repMap R).aemeasurable
      (measurableSet_factorization p)]
    filter_upwards [R.a_pos, R.factor, R.bound] with ω h1 h2 h3
    exact ⟨h1, fun s => ⟨h2 s, h3 s⟩⟩
  independent_f := by
    rw [modelOfRep_disorder, iIndepFun_map_iff (measurable_repMap R) (fun l => by fun_prop)]
    exact R.f_indep
  identically_distributed_f := by
    intro l j
    rw [modelOfRep_disorder]
    refine ⟨by fun_prop, by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) (measurable_repMap R),
      Measure.map_map (by fun_prop) (measurable_repMap R)]
    exact (R.f_ident l j).map_eq
  independent_b := by
    rw [modelOfRep_disorder, indepFun_map_iff (measurable_repMap R) (by fun_prop) (by fun_prop)]
    exact R.b_indep
  finite_b_moments := by
    intro n hn
    rw [modelOfRep_disorder, integrable_map_measure
      (Measurable.aestronglyMeasurable (by fun_prop)) (measurable_repMap R).aemeasurable]
    exact (hpos n hn).1
  positivity := by
    intro n hn
    rw [modelOfRep_disorder, integral_map (measurable_repMap R).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    exact (hpos n hn).2

end B1

/-! ## B2: frozen model ⇒ reader representation -/

section B2
variable {p : ℕ}

/-- The θ-marginal of the frozen disorder, reader B's `μθ`. -/
noncomputable abbrev thetaLaw (M : Model p) : Measure (ReaderDB.Theta p) :=
  (M.disorder.toMeasure).map Prod.fst

instance isProbabilityMeasure_thetaLaw (M : Model p) :
    IsProbabilityMeasure ((M.disorder.toMeasure).map (Prod.fst : InteractionSample p → _)) :=
  inferInstance

/-- Reader B's representation on `Ω = InteractionSample p`, by the coordinate projections. -/
noncomputable def repOfModel (M : Model p) (hM : Admissible M) :
    ReaderDB.Representation p (thetaLaw M) where
  Ω := InteractionSample p
  P := M.disorder.toMeasure
  θ := Prod.fst
  a z := z.2.1
  b z := z.2.2.1
  f ℓ z := z.2.2.2 ℓ
  θ_meas := measurable_fst
  a_meas := by fun_prop
  b_meas := by fun_prop
  f_meas := fun ℓ => by fun_prop
  law := rfl
  a_pos := by filter_upwards [hM.factorization] with z hz using hz.1
  factor := by filter_upwards [hM.factorization] with z hz using fun s => (hz.2 s).1
  bound := by filter_upwards [hM.factorization] with z hz using fun s => (hz.2 s).2
  f_indep := hM.independent_f
  f_ident := hM.identically_distributed_f
  b_indep := hM.independent_b

theorem repOfModel_positive (M : Model p) (hM : Admissible M) : (repOfModel M hM).Positive :=
  fun n hn => ⟨hM.finite_b_moments n hn, hM.positivity n hn⟩

theorem repOfModel_integrable (M : Model p) (hM : Admissible M) :
    Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) (thetaLaw M) ∧
      Integrable (fun h : ℝ => |h|) M.field.toMeasure := by
  refine ⟨?_, hM.field_integrable⟩
  simp only [← norm_eq_Bnorm]
  rw [integrable_map_measure continuous_norm.aestronglyMeasurable measurable_fst.aemeasurable]
  exact hM.interaction_integrable

/-- B2: all of reader B's hypotheses hold for the data extracted from an admissible model. -/
theorem reader_hyps_of_admissible (M : Model p) (hM : Admissible M) :
    Even p ∧ 2 ≤ p ∧ 0 < (M.alpha : ℝ) ∧
    (Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) (thetaLaw M) ∧
      Integrable (fun h : ℝ => |h|) M.field.toMeasure) ∧
    ∃ R : ReaderDB.Representation p (thetaLaw M), R.Positive :=
  ⟨hM.even, hM.arity, by exact_mod_cast hM.density, repOfModel_integrable M hM,
    ⟨repOfModel M hM, repOfModel_positive M hM⟩⟩

end B2

section B3
variable {p : ℕ}

theorem logPartition_eq_log_Zfun {N k : ℕ} (theta : Fin k → InteractionSample p)
    (h : Fin N → ℝ) (idx : Fin k → Fin p → Fin N) :
    logPartition theta h idx = Real.log (ReaderDB.Zfun N k (fun j => (theta j).1) idx h) := rfl

theorem measurable_logZ_fixed {N k : ℕ} (idx : Fin k → Fin p → Fin N) :
    Measurable (fun x : (Fin k → ReaderDB.Theta p) × (Fin N → ℝ) =>
      Real.log (ReaderDB.Zfun N k x.1 idx x.2)) := by
  unfold ReaderDB.Zfun ReaderDB.negH
  fun_prop

theorem measurable_of_countable_right {X Y I Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace I] [MeasurableSpace Z] [Countable I]
    [MeasurableSingletonClass I] (F : X → I → Y → Z)
    (hF : ∀ i, Measurable fun x : X × Y => F x.1 i x.2) :
    Measurable (fun ω : X × (I × Y) => F ω.1 ω.2.1 ω.2.2) := by
  have h : Measurable (fun y : (X × Y) × I => F y.1.1 y.2 y.1.2) :=
    measurable_from_prod_countable_left fun i => hF i
  have hg : Measurable (fun ω : X × (I × Y) => ((ω.1, ω.2.2), ω.2.1)) :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  exact h.comp hg

theorem measurable_logZ {N k : ℕ} :
    Measurable (fun ω : (Fin k → ReaderDB.Theta p) × ((Fin k → Fin p → Fin N) × (Fin N → ℝ)) =>
      Real.log (ReaderDB.Zfun N k ω.1 ω.2.1 ω.2.2)) :=
  measurable_of_countable_right (fun θs idx h => Real.log (ReaderDB.Zfun N k θs idx h))
    measurable_logZ_fixed

theorem abs_logZ_le {N k : ℕ} (θs : Fin k → ReaderDB.Theta p) (idx : Fin k → Fin p → Fin N)
    (h : Fin N → ℝ) :
    |Real.log (ReaderDB.Zfun N k θs idx h)| ≤
      N * Real.log 2 + (∑ j, ‖θs j‖ + ∑ i, |h i|) :=
  abs_logPartition_le (fun j => ((θs j : Interaction p), (0 : ℝ), (0 : ℝ),
    (0 : Fin p → Spin → ℝ))) h idx

/-- Reader B's integrand is integrable against `disorderLaw`. -/
theorem integrable_logZ {N k : ℕ} (μθ : Measure (ReaderDB.Theta p)) (μh : Measure ℝ)
    [IsProbabilityMeasure μθ] [IsProbabilityMeasure μh]
    (hθ : Integrable (fun θ : ReaderDB.Theta p => ‖θ‖) μθ)
    (hh : Integrable (fun x : ℝ => |x|) μh) :
    Integrable (fun ω => Real.log (ReaderDB.Zfun N k ω.1 ω.2.1 ω.2.2))
      (ReaderDB.disorderLaw μθ μh N k) := by
  unfold ReaderDB.disorderLaw
  have g1 : Integrable (fun θs : Fin k → ReaderDB.Theta p => ∑ j, ‖θs j‖)
      (Measure.pi fun _ => μθ) := integrable_sum_eval μθ hθ
  have g2 : Integrable (fun h : Fin N → ℝ => ∑ i, |h i|) (Measure.pi fun _ => μh) :=
    integrable_sum_eval μh hh
  have G : Integrable (fun ω : (Fin k → ReaderDB.Theta p) ×
      ((Fin k → Fin p → Fin N) × (Fin N → ℝ)) =>
      (N : ℝ) * Real.log 2 + (∑ j, ‖ω.1 j‖ + ∑ i, |ω.2.2 i|))
      ((Measure.pi fun _ : Fin k => μθ).prod
        ((Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin p => ReaderDB.unif N).prod
          (Measure.pi fun _ : Fin N => μh))) :=
    (integrable_const _).add ((g1.comp_fst _).add ((g2.comp_snd _).comp_snd _))
  refine G.mono' measurable_logZ.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_logZ_le _ _ _

theorem integrable_logZ_section {N k : ℕ} (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (hh : Integrable (fun x : ℝ => |x|) μh) (θs : Fin k → ReaderDB.Theta p) :
    Integrable (fun y : (Fin k → Fin p → Fin N) × (Fin N → ℝ) =>
        Real.log (ReaderDB.Zfun N k θs y.1 y.2))
      ((Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin p => ReaderDB.unif N).prod
          (Measure.pi fun _ : Fin N => μh)) := by
  have g2 : Integrable (fun h : Fin N → ℝ => ∑ i, |h i|) (Measure.pi fun _ => μh) :=
    integrable_sum_eval μh hh
  have G : Integrable (fun y : (Fin k → Fin p → Fin N) × (Fin N → ℝ) =>
      ((N : ℝ) * Real.log 2 + ∑ j, ‖θs j‖) + ∑ i, |y.2 i|)
      ((Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin p => ReaderDB.unif N).prod
          (Measure.pi fun _ : Fin N => μh)) :=
    (integrable_const _).add (g2.comp_snd _)
  refine G.mono' (measurable_logZ.comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_logZ_le θs y.1 y.2).trans_eq (by ring)

/-- The uniform average over the index functions is the integral against the product of
reader B's `unif N`. -/
theorem integral_unif_idx {N k : ℕ} (F : (Fin k → Fin p → Fin N) → ℝ) :
    ∫ idx, F idx ∂(Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin p => ReaderDB.unif N) =
      (∑ idx, F idx) / (Fintype.card (Fin k → Fin p → Fin N) : ℝ) := by
  rw [integral_fintype Integrable.of_finite]
  have hu : ∀ x : Fin N, ReaderDB.unif N {x} = (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro x
    simp [ReaderDB.unif]
  have hs : ∀ idx : Fin k → Fin p → Fin N,
      (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin p => ReaderDB.unif N).real {idx} =
        ((Fintype.card (Fin k → Fin p → Fin N) : ℝ))⁻¹ := by
    intro idx
    rw [Measure.real, Measure.pi_singleton]
    simp only [Measure.pi_singleton, hu, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fun]
    push_cast
    rw [← pow_mul, ← pow_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_natCast, inv_pow, mul_comm]
  simp only [hs, smul_eq_mul, ← Finset.mul_sum]
  rw [inv_mul_eq_div]

/-- Reader B's index average. -/
noncomputable def avgLogZ {N k : ℕ} (θs : Fin k → ReaderDB.Theta p) (h : Fin N → ℝ) : ℝ :=
  (∑ idx : Fin k → Fin p → Fin N, Real.log (ReaderDB.Zfun N k θs idx h)) /
    (Fintype.card (Fin k → Fin p → Fin N) : ℝ)

theorem measurable_avgLogZ {N k : ℕ} :
    Measurable (fun x : (Fin k → ReaderDB.Theta p) × (Fin N → ℝ) => avgLogZ x.1 x.2) :=
  (Finset.measurable_sum _ fun idx _ => measurable_logZ_fixed idx).div_const _

/-- Reader B's conditional expectation, as an iterated integral with the index average. -/
theorem integral_disorderLaw {N k : ℕ} (μθ : Measure (ReaderDB.Theta p))
    (μh : Measure ℝ) [IsProbabilityMeasure μθ] [IsProbabilityMeasure μh]
    (hθ : Integrable (fun θ : ReaderDB.Theta p => ‖θ‖) μθ)
    (hh : Integrable (fun x : ℝ => |x|) μh) :
    ∫ ω, Real.log (ReaderDB.Zfun N k ω.1 ω.2.1 ω.2.2) ∂(ReaderDB.disorderLaw μθ μh N k) =
      ∫ θs, ∫ h, avgLogZ θs h ∂(Measure.pi fun _ : Fin N => μh)
        ∂(Measure.pi fun _ : Fin k => μθ) := by
  have hI := integrable_logZ (N := N) (k := k) μθ μh hθ hh
  unfold ReaderDB.disorderLaw at hI ⊢
  rw [integral_prod _ hI]
  refine integral_congr_ae (Eventually.of_forall fun θs => ?_)
  dsimp only
  rw [integral_prod_symm _ (integrable_logZ_section μh hh θs)]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  exact integral_unif_idx _

/-- The frozen inner integral, rewritten on the θ-marginal. -/
theorem pressure_inner_eq (M : Model p) {N k : ℕ} :
    (∫ theta : Fin k → InteractionSample p,
      ∫ h : Fin N → ℝ,
        ((∑ indices : Fin k → Fin p → Fin N, logPartition theta h indices) /
          (Fintype.card (Fin k → Fin p → Fin N) : ℝ))
      ∂Measure.pi (fun _ : Fin N => M.field.toMeasure)
    ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure)) =
      ∫ θs, ∫ h, avgLogZ θs h ∂(Measure.pi fun _ : Fin N => M.field.toMeasure)
        ∂(Measure.pi fun _ : Fin k => thetaLaw M) := by
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin k => M.disorder.toMeasure)
    (f := fun _ => (Prod.fst : InteractionSample p → ReaderDB.Theta p))
    (fun _ => measurable_fst.aemeasurable)
  unfold thetaLaw
  have hmeas : StronglyMeasurable (fun θs : Fin k → ReaderDB.Theta p =>
      ∫ h, avgLogZ θs h ∂(Measure.pi fun _ : Fin N => M.field.toMeasure)) :=
    measurable_avgLogZ.stronglyMeasurable.integral_prod_right'
  have hφ : Measurable (fun x : Fin k → InteractionSample p => fun i => (x i).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  rw [← hpi, integral_map hφ.aemeasurable hmeas.aestronglyMeasurable]
  rfl

/-- The Poisson weights agree. -/
theorem poissonW_eq (a : ℝ≥0) (N k : ℕ) :
    Real.exp (-((a * N : ℝ≥0) : ℝ)) * ((a * N : ℝ≥0) : ℝ) ^ k / (k.factorial : ℝ) =
      ReaderDB.poissonW ((a : ℝ) * N) k := by
  simp [ReaderDB.poissonW]

/-- B3: the frozen `pressure` is reader B's `Fpress` on the θ-marginal, for every `N`
(both sides are `0` at `N = 0`). -/
theorem pressure_eq_Fpress (M : Model p)
    (hD : Integrable (fun z : InteractionSample p => ‖z.1‖) M.disorder.toMeasure)
    (hF : Integrable (fun h : ℝ => |h|) M.field.toMeasure) (N : ℕ) :
    pressure M N = ReaderDB.Fpress (thetaLaw M) M.field.toMeasure (M.alpha : ℝ) N := by
  have hθ : Integrable (fun θ : ReaderDB.Theta p => ‖θ‖) (thetaLaw M) :=
    (integrable_map_measure continuous_norm.aestronglyMeasurable
      measurable_fst.aemeasurable).2 hD
  unfold pressure ReaderDB.Fpress ReaderDB.ElogZ
  rw [integral_poissonMeasure, div_eq_inv_mul, one_div]
  congr 1
  refine tsum_congr fun k => ?_
  rw [pressure_inner_eq, ← integral_disorderLaw _ _ hθ hF, smul_eq_mul, poissonW_eq]

theorem pressure_eq_Fpress_of_admissible (M : Model p) (hM : Admissible M) (N : ℕ) :
    pressure M N = ReaderDB.Fpress (thetaLaw M) M.field.toMeasure (M.alpha : ℝ) N :=
  pressure_eq_Fpress M hM.interaction_integrable hM.field_integrable N

theorem tendsto_pressure_iff (M : Model p)
    (hD : Integrable (fun z : InteractionSample p => ‖z.1‖) M.disorder.toMeasure)
    (hF : Integrable (fun h : ℝ => |h|) M.field.toMeasure) (L : ℝ) :
    Tendsto (pressure M) atTop (𝓝 L) ↔
      Tendsto (fun N => ReaderDB.Fpress (thetaLaw M) M.field.toMeasure (M.alpha : ℝ) N)
        atTop (𝓝 L) := by
  have : pressure M = fun N => ReaderDB.Fpress (thetaLaw M) M.field.toMeasure (M.alpha : ℝ) N :=
    funext (pressure_eq_Fpress M hD hF)
  rw [this]

theorem Fpress_congr {μ₁ μ₂ : Measure (ReaderDB.Theta p)} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (μh : Measure ℝ) [IsProbabilityMeasure μh] (h : μ₁ = μ₂)
    (α : ℝ) (N : ℕ) : ReaderDB.Fpress μ₁ μh α N = ReaderDB.Fpress μ₂ μh α N := by
  subst h; rfl

/-- B3 from the reader side: reader B's `Fpress` is the frozen `pressure` of `modelOfRep`. -/
theorem Fpress_eq_pressure_modelOfRep {μθ : Measure (ReaderDB.Theta p)}
    [IsProbabilityMeasure μθ] {α : ℝ} (hα : 0 ≤ α) (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (R : ReaderDB.Representation p μθ)
    (hint : Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) μθ ∧
      Integrable (fun h : ℝ => |h|) μh) (N : ℕ) :
    ReaderDB.Fpress μθ μh α N = pressure (modelOfRep α R μh) N := by
  rw [pressure_eq_Fpress _ (integrable_norm_modelOfRep α μh R hint.1) hint.2,
    modelOfRep_alpha hα]
  exact Fpress_congr μh (modelOfRep_theta α R μh).symm α N

theorem tendsto_Fpress_iff_modelOfRep {μθ : Measure (ReaderDB.Theta p)}
    [IsProbabilityMeasure μθ] {α : ℝ} (hα : 0 ≤ α) (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (R : ReaderDB.Representation p μθ)
    (hint : Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) μθ ∧
      Integrable (fun h : ℝ => |h|) μh) (L : ℝ) :
    Tendsto (fun N : ℕ => ReaderDB.Fpress μθ μh α N) atTop (𝓝 L) ↔
      Tendsto (pressure (modelOfRep α R μh)) atTop (𝓝 L) := by
  have : (fun N : ℕ => ReaderDB.Fpress μθ μh α N) = pressure (modelOfRep α R μh) :=
    funext (Fpress_eq_pressure_modelOfRep hα μh R hint)
  rw [this]

end B3

/-! ## Packaged directions -/

section Packaged
variable {p : ℕ}

/-- Reader data ⇒ an admissible frozen model with the same `θ`-law, field law, density and `F_N`. -/
theorem reader_data_to_frozen (hp : Even p) (hp2 : 2 ≤ p) {α : ℝ} (hα : 0 < α)
    {μθ : Measure (ReaderDB.Theta p)} [IsProbabilityMeasure μθ] (μh : Measure ℝ)
    [IsProbabilityMeasure μh]
    (hint : Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) μθ ∧
      Integrable (fun h : ℝ => |h|) μh)
    (hfac : ∃ R : ReaderDB.Representation p μθ, R.Positive) :
    ∃ M : Model p, Admissible M ∧ thetaLaw M = μθ ∧ M.field.toMeasure = μh ∧
      (M.alpha : ℝ) = α ∧ ∀ N, pressure M N = ReaderDB.Fpress μθ μh α N := by
  obtain ⟨R, hR⟩ := hfac
  exact ⟨modelOfRep α R μh, admissible_modelOfRep hp hp2 hα μh R hR hint,
    modelOfRep_theta α R μh, rfl, modelOfRep_alpha hα.le R μh,
    fun N => (Fpress_eq_pressure_modelOfRep hα.le μh R hint N).symm⟩

/-- Frozen model ⇒ reader data satisfying all of `reading_main`'s hypotheses, with the same `F_N`. -/
theorem frozen_to_reader_data (M : Model p) (hM : Admissible M) :
    (Even p ∧ 2 ≤ p ∧ 0 < (M.alpha : ℝ) ∧
      (Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) (thetaLaw M) ∧
        Integrable (fun h : ℝ => |h|) M.field.toMeasure) ∧
      ∃ R : ReaderDB.Representation p (thetaLaw M), R.Positive) ∧
    ∀ N, pressure M N = ReaderDB.Fpress (thetaLaw M) M.field.toMeasure (M.alpha : ℝ) N :=
  ⟨reader_hyps_of_admissible M hM, pressure_eq_Fpress_of_admissible M hM⟩

end Packaged

end ClosureD

#print axioms ClosureD.norm_eq_Bnorm
#print axioms ClosureD.iIndepFun_map_iff
#print axioms ClosureD.indepFun_map_iff
#print axioms ClosureD.modelOfRep_theta
#print axioms ClosureD.modelOfRep_alpha
#print axioms ClosureD.admissible_modelOfRep
#print axioms ClosureD.repOfModel
#print axioms ClosureD.repOfModel_positive
#print axioms ClosureD.repOfModel_integrable
#print axioms ClosureD.reader_hyps_of_admissible
#print axioms ClosureD.integral_unif_idx
#print axioms ClosureD.integral_disorderLaw
#print axioms ClosureD.pressure_inner_eq
#print axioms ClosureD.pressure_eq_Fpress
#print axioms ClosureD.pressure_eq_Fpress_of_admissible
#print axioms ClosureD.tendsto_pressure_iff
#print axioms ClosureD.Fpress_eq_pressure_modelOfRep
#print axioms ClosureD.tendsto_Fpress_iff_modelOfRep
#print axioms ClosureD.reader_data_to_frozen
#print axioms ClosureD.frozen_to_reader_data
