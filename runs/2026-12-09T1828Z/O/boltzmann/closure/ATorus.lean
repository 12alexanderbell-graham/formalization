import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.BTorus

/-! W8 `ATorus` (run 2026-12-09T1828Z): torus transport between reader A's periodic lift
`ReaderBzA.E × ReaderBzA.E` (measure `ReaderBzA.μΩ`) and the frozen phase space `Phase`.
Everything is moved through `ClosureBz.Torus` (BTorus, for `ReaderBzC.Xs = Fin 3 → ℝ`) along
`WithLp.ofLp` / `WithLp.toLp`. -/

noncomputable section

namespace ClosureBz.ATorus

open MeasureTheory Set OAI.BoltzmannNonuniqueness ClosureBz.Torus
open scoped ENNReal

def liftA (p : ReaderBzA.E × ReaderBzA.E) : Phase := (torusProjection p.1, p.2)
def lowerA (z : Phase) : ReaderBzA.E × ReaderBzA.E := (torusRepresentative z.1, z.2)

/-! ### Reader A's cube versus reader C's cube -/

theorem cube_eq_preimage :
    ReaderBzA.cube = (WithLp.ofLp : ReaderBzA.E → ReaderBzC.Xs) ⁻¹' ReaderBzC.cube := by
  ext x
  simp [ReaderBzA.cube, ReaderBzC.cube]

theorem cubeC_eq_preimage :
    ReaderBzC.cube = (WithLp.toLp 2 : ReaderBzC.Xs → ReaderBzA.E) ⁻¹' ReaderBzA.cube := by
  ext x
  simp [ReaderBzA.cube, ReaderBzC.cube]

theorem measurableSet_cubeC : MeasurableSet ReaderBzC.cube :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem measurableSet_cubeA : MeasurableSet ReaderBzA.cube := by
  rw [cube_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin 3)).measurable measurableSet_cubeC

theorem measurePreserving_ofLpT :
    MeasurePreserving (WithLp.ofLp : ReaderBzA.E → ReaderBzC.Xs) ReaderBzA.μT
      ((volume : Measure ReaderBzC.Xs).restrict ReaderBzC.cube) := by
  rw [ReaderBzA.μT, cube_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage measurableSet_cubeC

theorem measurePreserving_toLpT :
    MeasurePreserving (WithLp.toLp 2 : ReaderBzC.Xs → ReaderBzA.E)
      ((volume : Measure ReaderBzC.Xs).restrict ReaderBzC.cube) ReaderBzA.μT := by
  rw [ReaderBzA.μT, cubeC_eq_preimage]
  exact (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage measurableSet_cubeA

/-! ### The torus measure alone -/

theorem measurePreserving_projA :
    MeasurePreserving torusProjection ReaderBzA.μT (volume : Measure Position) :=
  measurePreserving_piX.comp measurePreserving_ofLpT

theorem measurePreserving_reprA :
    MeasurePreserving torusRepresentative (volume : Measure Position) ReaderBzA.μT :=
  measurePreserving_toLpT.comp measurePreserving_repX

theorem proj_repr (x : Position) : torusProjection (torusRepresentative x) = x :=
  piX_repX x

theorem repr_mem_cube (x : Position) : torusRepresentative x ∈ ReaderBzA.cube := by
  rw [cube_eq_preimage]
  exact repX_mem_cube x

theorem repr_proj {x : ReaderBzA.E} (hx : x ∈ ReaderBzA.cube) :
    torusRepresentative (torusProjection x) = x := by
  rw [cube_eq_preimage] at hx
  rw [torusRepresentative_eq, torusProjection_eq, repX_piX hx]

theorem ae_mem_cubeA : ∀ᵐ x ∂(ReaderBzA.μT), x ∈ ReaderBzA.cube :=
  ae_restrict_mem measurableSet_cubeA

theorem measurable_projA : Measurable torusProjection := measurePreserving_projA.measurable
theorem measurable_reprA : Measurable torusRepresentative := measurePreserving_reprA.measurable

theorem measurableEmbedding_reprA : MeasurableEmbedding torusRepresentative := by
  refine MeasurableEmbedding.of_measurable_inverse measurable_reprA ?_ measurable_projA
    proj_repr
  have : range torusRepresentative = ReaderBzA.cube := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact repr_mem_cube z
    · intro hx
      exact ⟨torusProjection x, repr_proj hx⟩
  rw [this]
  exact measurableSet_cubeA

theorem integral_projA {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : Position → E') :
    ∫ x, f (torusProjection x) ∂(ReaderBzA.μT) = ∫ y, f y := by
  rw [← measurePreserving_reprA.integral_comp measurableEmbedding_reprA]
  simp only [proj_repr]

/-! ### Phase space -/

instance sFinite_μTA : SFinite ReaderBzA.μT := by
  unfold ReaderBzA.μT
  infer_instance

instance sFinite_μΩA : SFinite ReaderBzA.μΩ := by
  unfold ReaderBzA.μΩ ReaderBzA.μT
  infer_instance

theorem measurePreserving_liftA :
    MeasurePreserving liftA ReaderBzA.μΩ (volume : Measure Phase) :=
  measurePreserving_projA.prod (MeasurePreserving.id (volume : Measure ReaderBzA.E))

theorem measurePreserving_lowerA :
    MeasurePreserving lowerA (volume : Measure Phase) ReaderBzA.μΩ :=
  measurePreserving_reprA.prod (MeasurePreserving.id (volume : Measure Velocity))

theorem liftA_lowerA (z : Phase) : liftA (lowerA z) = z := by
  simp [liftA, lowerA, proj_repr]

theorem lowerA_liftA_ae : ∀ᵐ p ∂(ReaderBzA.μΩ), lowerA (liftA p) = p := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := ReaderBzA.μT)
    (ν := (volume : Measure ReaderBzA.E))).ae ae_mem_cubeA
  filter_upwards [h] with p hp
  simp [liftA, lowerA, repr_proj hp]

theorem measurable_liftA : Measurable liftA := measurePreserving_liftA.measurable
theorem measurable_lowerA : Measurable lowerA := measurePreserving_lowerA.measurable

theorem range_lowerA : range lowerA = ReaderBzA.cube ×ˢ univ := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨repr_mem_cube _, mem_univ _⟩
  · rintro ⟨hp, -⟩
    exact ⟨liftA p, by simp [liftA, lowerA, repr_proj hp]⟩

theorem measurableEmbedding_lowerA : MeasurableEmbedding lowerA := by
  refine MeasurableEmbedding.of_measurable_inverse measurable_lowerA ?_ measurable_liftA
    liftA_lowerA
  rw [range_lowerA]
  exact measurableSet_cubeA.prod MeasurableSet.univ

theorem measurePreserving_liftAST (I : Set ℝ) :
    MeasurePreserving (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => (q.1, liftA q.2))
      (ReaderBzA.μST I) ((volume.restrict I).prod (volume : Measure Phase)) := by
  unfold ReaderBzA.μST
  exact (MeasurePreserving.id ((volume : Measure ℝ).restrict I)).prod measurePreserving_liftA

/-! ### Consequences -/

theorem integral_liftA {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : Phase → E') :
    ∫ p, f (liftA p) ∂(ReaderBzA.μΩ) = ∫ z, f z := by
  rw [← measurePreserving_lowerA.integral_comp measurableEmbedding_lowerA]
  simp only [liftA_lowerA]

theorem lintegral_liftA (f : Phase → ℝ≥0∞) :
    ∫⁻ p, f (liftA p) ∂(ReaderBzA.μΩ) = ∫⁻ z, f z := by
  rw [← measurePreserving_lowerA.lintegral_comp_emb measurableEmbedding_lowerA]
  simp only [liftA_lowerA]

theorem integrable_liftA_iff {E' : Type*} [NormedAddCommGroup E'] (f : Phase → E') :
    Integrable (fun p => f (liftA p)) ReaderBzA.μΩ ↔ Integrable f := by
  rw [← measurePreserving_lowerA.integrable_comp_emb measurableEmbedding_lowerA]
  have : ((fun p => f (liftA p)) ∘ lowerA) = f := by
    funext z
    simp [liftA_lowerA]
  rw [this]

theorem ae_eq_liftA_iff (f g : Phase → ℝ) :
    ((fun p => f (liftA p)) =ᵐ[ReaderBzA.μΩ] fun p => g (liftA p)) ↔ f =ᵐ[volume] g := by
  rw [Filter.EventuallyEq, ← measurePreserving_lowerA.map_eq,
    measurableEmbedding_lowerA.ae_map_iff]
  simp only [liftA_lowerA]
  rfl

/-! ### Periodicity -/

theorem torusProjection_add_lat (k : Fin 3 → ℤ) (x : ReaderBzA.E) :
    torusProjection (x + ReaderBzA.lat k) = torusProjection x := by
  funext i
  simp only [torusProjection, ReaderBzA.lat, PiLp.add_apply, AddCircle.coe_add]
  have h : (((k i : ℝ)) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k i, by simp⟩
  simp [h]

theorem isPeriodic_lift {α : Type*} (h : Position → α) :
    ReaderBzA.IsPeriodic (fun x => h (torusProjection x)) := by
  intro k x
  simp only [torusProjection_add_lat]

end ClosureBz.ATorus

#print axioms ClosureBz.ATorus.measurePreserving_liftA
#print axioms ClosureBz.ATorus.measurePreserving_lowerA
#print axioms ClosureBz.ATorus.liftA_lowerA
#print axioms ClosureBz.ATorus.lowerA_liftA_ae
#print axioms ClosureBz.ATorus.measurePreserving_liftAST
#print axioms ClosureBz.ATorus.integral_liftA
#print axioms ClosureBz.ATorus.lintegral_liftA
#print axioms ClosureBz.ATorus.integrable_liftA_iff
#print axioms ClosureBz.ATorus.ae_eq_liftA_iff
#print axioms ClosureBz.ATorus.isPeriodic_lift
#print axioms ClosureBz.ATorus.measurePreserving_projA
#print axioms ClosureBz.ATorus.integral_projA
#print axioms ClosureBz.ATorus.measurePreserving_reprA
#print axioms ClosureBz.ATorus.measurableEmbedding_lowerA
#print axioms ClosureBz.ATorus.measurableEmbedding_reprA
#print axioms ClosureBz.ATorus.repr_proj
#print axioms ClosureBz.ATorus.proj_repr
