import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC

/-! W1 `BTorus` (run 2026-12-09T1828Z): torus transport between reader C's unit-cube lift
`ReaderBzC.Xs × ReaderBzC.Vel` (measure `ReaderBzC.μΩ`) and the frozen phase space `Phase`. -/

noncomputable section

namespace ClosureBz.Torus

open MeasureTheory Set OAI.BoltzmannNonuniqueness
open scoped ENNReal

def piX (x : ReaderBzC.Xs) : Position := fun i => (x i : AddCircle (1 : ℝ))
def repX (x : Position) : ReaderBzC.Xs := fun i => ((AddCircle.equivIco (1 : ℝ) 0) (x i) : ℝ)
def liftP (p : ReaderBzC.Xs × ReaderBzC.Vel) : Phase := (piX p.1, p.2)
def lowerP (z : Phase) : ReaderBzC.Xs × ReaderBzC.Vel := (repX z.1, z.2)

theorem measurable_piX : Measurable piX :=
  measurable_pi_iff.mpr fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)

theorem measurable_repX : Measurable repX :=
  measurable_pi_iff.mpr fun i =>
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
      (measurable_pi_apply i))

theorem piX_repX (x : Position) : piX (repX x) = x := by
  funext i
  simp [piX, repX]

theorem repX_mem_cube (x : Position) : repX x ∈ ReaderBzC.cube := by
  intro i _
  have h := ((AddCircle.equivIco (1 : ℝ) 0) (x i)).2
  simpa [repX] using h

theorem repX_piX {x : ReaderBzC.Xs} (hx : x ∈ ReaderBzC.cube) : repX (piX x) = x := by
  funext i
  have hi : x i ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hx i (mem_univ i)
  simp only [repX, piX]
  rw [AddCircle.equivIco_coe_eq hi]

theorem repX_piX_sub (x : ReaderBzC.Xs) (i : Fin 3) : ∃ n : ℤ, repX (piX x) i = x i + n := by
  have h : ((repX (piX x) i - x i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub]
    have := congrFun (piX_repX (piX x)) i
    simp only [piX] at this ⊢
    rw [this, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  refine ⟨n, ?_⟩
  simp at hn
  linarith

theorem torusRepresentative_eq (x : Position) : torusRepresentative x = WithLp.toLp 2 (repX x) :=
  rfl

theorem torusProjection_eq (y : Velocity) : torusProjection y = piX (WithLp.ofLp y) :=
  rfl

/-! ### Measure preservation -/

instance sFinite_μΩ : SFinite ReaderBzC.μΩ := by
  unfold ReaderBzC.μΩ
  infer_instance

theorem restrict_Ico_eq : (volume : Measure ℝ).restrict (Ico 0 1) =
    (volume : Measure ℝ).restrict (Ioc 0 (0 + 1)) := by
  rw [zero_add]
  exact Measure.restrict_congr_set Ico_ae_eq_Ioc

theorem restrict_cube_eq : (volume : Measure ReaderBzC.Xs).restrict ReaderBzC.cube =
    Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioc 0 (0 + 1))) := by
  rw [ReaderBzC.cube, volume_pi, Measure.restrict_pi_pi]
  simp_rw [restrict_Ico_eq]

theorem measurePreserving_piX :
    MeasurePreserving piX ((volume : Measure ReaderBzC.Xs).restrict ReaderBzC.cube)
      (volume : Measure Position) := by
  rw [restrict_cube_eq]
  exact measurePreserving_pi _ _ (fun _ => AddCircle.measurePreserving_mk (1 : ℝ) 0)

theorem ae_mem_cube : ∀ᵐ x ∂((volume : Measure ReaderBzC.Xs).restrict ReaderBzC.cube),
    x ∈ ReaderBzC.cube := by
  refine ae_restrict_mem ?_
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem measurePreserving_repX :
    MeasurePreserving repX (volume : Measure Position)
      ((volume : Measure ReaderBzC.Xs).restrict ReaderBzC.cube) := by
  refine ⟨measurable_repX, ?_⟩
  rw [← measurePreserving_piX.map_eq, Measure.map_map measurable_repX measurable_piX]
  conv_rhs => rw [← Measure.map_id (μ := (volume : Measure ReaderBzC.Xs).restrict ReaderBzC.cube)]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_cube] with x hx
  exact repX_piX hx

theorem measurePreserving_liftP : MeasurePreserving liftP ReaderBzC.μΩ (volume : Measure Phase) :=
  measurePreserving_piX.prod (MeasurePreserving.id (volume : Measure ReaderBzC.Vel))

theorem measurePreserving_lowerP : MeasurePreserving lowerP (volume : Measure Phase) ReaderBzC.μΩ :=
  measurePreserving_repX.prod (MeasurePreserving.id (volume : Measure ReaderBzC.Vel))

theorem liftP_lowerP (z : Phase) : liftP (lowerP z) = z := by
  simp [liftP, lowerP, piX_repX]

theorem lowerP_liftP_ae : ∀ᵐ p ∂(ReaderBzC.μΩ), lowerP (liftP p) = p := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ReaderBzC.Xs).restrict
    ReaderBzC.cube) (ν := (volume : Measure ReaderBzC.Vel))).ae ae_mem_cube
  filter_upwards [h] with p hp
  simp [liftP, lowerP, repX_piX hp]

theorem measurable_liftP : Measurable liftP := measurePreserving_liftP.measurable
theorem measurable_lowerP : Measurable lowerP := measurePreserving_lowerP.measurable

theorem range_lowerP : range lowerP = ReaderBzC.cube ×ˢ univ := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨repX_mem_cube _, mem_univ _⟩
  · rintro ⟨hp, -⟩
    exact ⟨liftP p, by simp [liftP, lowerP, repX_piX hp]⟩

theorem measurableEmbedding_lowerP : MeasurableEmbedding lowerP := by
  refine MeasurableEmbedding.of_measurable_inverse measurable_lowerP ?_ measurable_liftP
    liftP_lowerP
  rw [range_lowerP]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).prod MeasurableSet.univ

/-! ### Space-time versions -/

theorem measurePreserving_liftST :
    MeasurePreserving (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => (q.1, liftP q.2))
      ((volume.restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) (volume.restrict nonnegativeTimes) := by
  have h := (MeasurePreserving.id ((volume : Measure ℝ).restrict (Ici (0 : ℝ)))).prod
    measurePreserving_liftP
  have e : (volume : Measure SpaceTimePhase).restrict nonnegativeTimes =
      ((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod (volume : Measure Phase) := by
    rw [nonnegativeTimes, ← Measure.restrict_univ (μ := (volume : Measure Phase)),
      Measure.prod_restrict]
    rfl
  rw [e]
  exact h

theorem measurePreserving_liftST_Icc (T : ℝ) :
    MeasurePreserving (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => (q.1, liftP q.2))
      ((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) (volume.restrict (boundedTimes T)) := by
  have h := (MeasurePreserving.id ((volume : Measure ℝ).restrict (Icc 0 T))).prod
    measurePreserving_liftP
  have e : (volume : Measure SpaceTimePhase).restrict (boundedTimes T) =
      ((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Phase) := by
    rw [boundedTimes, ← Measure.restrict_univ (μ := (volume : Measure Phase)),
      Measure.prod_restrict]
    rfl
  rw [e]
  exact h

/-! ### Consequences -/

theorem integral_liftP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Phase → E) :
    ∫ p, f (liftP p) ∂(ReaderBzC.μΩ) = ∫ z, f z := by
  rw [← measurePreserving_lowerP.integral_comp measurableEmbedding_lowerP]
  simp only [liftP_lowerP]

theorem lintegral_liftP (f : Phase → ℝ≥0∞) : ∫⁻ p, f (liftP p) ∂(ReaderBzC.μΩ) = ∫⁻ z, f z := by
  rw [← measurePreserving_lowerP.lintegral_comp_emb measurableEmbedding_lowerP]
  simp only [liftP_lowerP]

theorem integrable_liftP_iff {E : Type*} [NormedAddCommGroup E] (f : Phase → E) :
    Integrable (fun p => f (liftP p)) ReaderBzC.μΩ ↔ Integrable f := by
  rw [← measurePreserving_lowerP.integrable_comp_emb measurableEmbedding_lowerP]
  have : ((fun p => f (liftP p)) ∘ lowerP) = f := by
    funext z
    simp [liftP_lowerP]
  rw [this]

theorem ae_eq_liftP_iff (f g : Phase → ℝ) :
    ((fun p => f (liftP p)) =ᵐ[ReaderBzC.μΩ] fun p => g (liftP p)) ↔ f =ᵐ[volume] g := by
  rw [Filter.EventuallyEq, ← measurePreserving_lowerP.map_eq,
    measurableEmbedding_lowerP.ae_map_iff]
  simp only [liftP_lowerP]
  rfl

end ClosureBz.Torus

#print axioms ClosureBz.Torus.measurable_piX
#print axioms ClosureBz.Torus.measurable_repX
#print axioms ClosureBz.Torus.piX_repX
#print axioms ClosureBz.Torus.repX_mem_cube
#print axioms ClosureBz.Torus.repX_piX
#print axioms ClosureBz.Torus.repX_piX_sub
#print axioms ClosureBz.Torus.torusRepresentative_eq
#print axioms ClosureBz.Torus.torusProjection_eq
#print axioms ClosureBz.Torus.measurePreserving_liftP
#print axioms ClosureBz.Torus.measurePreserving_lowerP
#print axioms ClosureBz.Torus.liftP_lowerP
#print axioms ClosureBz.Torus.lowerP_liftP_ae
#print axioms ClosureBz.Torus.measurePreserving_liftST
#print axioms ClosureBz.Torus.measurePreserving_liftST_Icc
#print axioms ClosureBz.Torus.integral_liftP
#print axioms ClosureBz.Torus.lintegral_liftP
#print axioms ClosureBz.Torus.integrable_liftP_iff
#print axioms ClosureBz.Torus.ae_eq_liftP_iff
