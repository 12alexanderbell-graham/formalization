import Mathlib
import OAI.Dynamics.SmoothObstruction.Main
import Closure.SmoothModelLib
import Closure.SmoothZero

/-!
# O128, reader C: the model bridge for Hausdorff models, and reader C's reading with Hausdorff models

`ModelBridgeC` (run 2026-12-03T0028Z) had two parts:

(i) reader C's chartwise density `ν (e.symm '' A) = ofReal (∫ x in I '' A, f x)` (a Bochner integral, the junk
value `0` off integrability) gives the frozen `Measure.map (extChartAt I x) (ν.restrict source) =
(volume.withDensity f).restrict target`. Proved here for every model (`densityC_bridge`): on the sets
`s ∩ target ∩ {f ≤ m} ∩ closedBall 0 m` the density is bounded on a set of finite volume, so the Bochner integral
is the lintegral; these sets exhaust `s ∩ target`, and both measures are carried by the target.

(ii) reader C does not ask `T2Space M`. The paper's Theorem 1.1 says "compact finite-dimensional manifold", whose
standard meaning is Hausdorff (and second countable); readers A and B both ask `T2Space M`; the frozen
`HasModelWith` asks `T2Space M` and `SecondCountableTopology M`. For a Hausdorff compact model second countability
follows (`ChartedSpace.secondCountable_of_sigmaCompact`), and with (i) reader C's Hausdorff models are frozen
models (`modelC_T2_to_oai`). So reader C's reading with Hausdorff models (`ReaderCT2.reading_thm_1_1`, reader C's
text with `T2Space M` added to its model class and nothing else changed) is CLOSED OUTRIGHT
(`closure_CT2_reading_thm_1_1`), from the frozen theorem and the zero-entropy derivation of `Closure.SmoothZero`.

What stays open of reader C's original text is only its no-model clause for NON-Hausdorff compact charted spaces,
which neither the paper's convention nor the frozen statement covers, and which OpenAI's proof cannot reach as it
stands: `no_euclidean_model` and `no_halfspace_model` use the Hausdorff hypothesis to metrize `M`
(`TopologicalSpace.metrizableSpaceMetric M`, read from the printed proof terms, run 2026-12-19T1427Z) and argue
with that metric. A reader-side extension (XL: Translation), not a gap of the release.

Standard axioms only.
-/

open MeasureTheory Filter Topology Manifold Set
open OAI.SmoothObstruction
open scoped ENNReal

noncomputable section

namespace ReaderCT2

/-- Reader C's model class (`ReaderC.HasSmoothPosVolModel`, verbatim) with `T2Space M` added. -/
def HasSmoothPosVolModel {n : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    (X : Type) [MeasurableSpace X] (μ : Measure X) (T : X ≃ᵐ X) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ChartedSpace H M)
    (_ : IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : CompactSpace M)
    (_ : MeasurableSpace M) (_ : BorelSpace M) (ν : Measure M) (_ : IsProbabilityMeasure ν)
    (S : M ≃ₘ^((⊤ : ℕ∞) : WithTop ℕ∞)⟮I, I⟯ M),
    ReaderC.SmoothPosDensity I ν ∧ MeasurePreserving (⇑S) ν ν ∧
    ∃ (X0 : Set X) (M0 : Set M),
      MeasurableSet X0 ∧ μ X0ᶜ = 0 ∧ (⇑T) ⁻¹' X0 = X0 ∧
      MeasurableSet M0 ∧ ν M0ᶜ = 0 ∧ (⇑S) ⁻¹' M0 = M0 ∧
      ∃ (F : X → M) (G : M → X), Measurable F ∧ Measurable G ∧
        (∀ x ∈ X0, F x ∈ M0) ∧ (∀ y ∈ M0, G y ∈ X0) ∧
        (∀ x ∈ X0, G (F x) = x) ∧ (∀ y ∈ M0, F (G y) = y) ∧
        (μ.restrict X0).map F = ν.restrict M0 ∧
        ∀ x ∈ X0, F ((⇑T) x) = (⇑S) (F x)

/-- Reader C's Theorem 1.1 (`ReaderC.reading_thm_1_1`, verbatim) with the Hausdorff model class. -/
def reading_thm_1_1 : Prop :=
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X ≃ᵐ X),
      ReaderC.IsStdNonatomic X μ ∧ MeasurePreserving (⇑T) μ μ ∧ Ergodic (⇑T) μ ∧
      ReaderC.KSEntropy μ (⇑T) = 0 ∧
      (∀ n : ℕ, ¬ HasSmoothPosVolModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) X μ T) ∧
      (∀ n : ℕ, ¬ HasSmoothPosVolModel (modelWithCornersEuclideanHalfSpace (n + 1)) X μ T)

/-- Reader C's model class contains the Hausdorff one (so the corrected no-model clause is the weaker). -/
theorem toC {n : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    (X : Type) [MeasurableSpace X] (μ : Measure X) (T : X ≃ᵐ X)
    (h : HasSmoothPosVolModel I X μ T) : ReaderC.HasSmoothPosVolModel I X μ T := by
  obtain ⟨M, tM, -, cM, mM, kM, msM, bM, ν, hp, S, rest⟩ := h
  exact ⟨M, tM, cM, mM, kM, msM, bM, ν, hp, S, rest⟩

end ReaderCT2

namespace SmoothBridgeC

variable {n : ℕ} {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]

/-- The extended chart's target is measurable. -/
lemma measurableSet_extChartAt_target (x : M) : MeasurableSet (extChartAt I x).target := by
  rw [extChartAt_target]
  exact (((chartAt H x).open_target.preimage I.continuous_symm).measurableSet).inter
    I.isClosed_range.measurableSet

/-- **Part (i) of `ModelBridgeC`**, for every model: reader C's chartwise density (a Bochner integral over
`I '' A`) gives the frozen `Measure.map` form of the density in the chart at `x`. -/
theorem densityC_bridge (ν : Measure M) [IsFiniteMeasure ν] (x : M)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (I '' (chartAt H x).target))
    (hpos : ∀ y ∈ I '' (chartAt H x).target, 0 < f y)
    (hd : ∀ A : Set H, A ⊆ (chartAt H x).target → MeasurableSet (I '' A) →
      ν ((chartAt H x).symm '' A) = ENNReal.ofReal (∫ y in I '' A, f y)) :
    Measure.map (extChartAt I x) (ν.restrict (extChartAt I x).source) =
      (volume.withDensity (fun y => ENNReal.ofReal (f y))).restrict (extChartAt I x).target := by
  classical
  set φ := extChartAt I x with hφ
  set e := chartAt H x with he
  have htgt : φ.target = I '' e.target := by
    rw [hφ, extChartAt, OpenPartialHomeomorph.extend_target']
  have hsrc : MeasurableSet φ.source := (isOpen_extChartAt_source x).measurableSet
  have htm : MeasurableSet φ.target := measurableSet_extChartAt_target I x
  have hφm : AEMeasurable φ (ν.restrict φ.source) := (continuousOn_extChartAt x).aemeasurable hsrc
  rw [← htgt] at hf hpos
  have hfc : ContinuousOn f φ.target := hf.continuousOn
  -- a measurable function agreeing with `f` on the target
  set g : EuclideanSpace ℝ (Fin n) → ℝ := φ.target.piecewise f 0 with hg
  have hgm : Measurable g := hfc.measurable_piecewise continuous_const.continuousOn htm
  have hgf : ∀ y ∈ φ.target, g y = f y := fun y hy => Set.piecewise_eq_of_mem _ _ _ hy
  -- the exhausting sets
  let C : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m =>
    φ.target ∩ g ⁻¹' Iic (m : ℝ) ∩ Metric.closedBall 0 m
  have hCm : ∀ m, MeasurableSet (C m) := fun m =>
    (htm.inter (hgm measurableSet_Iic)).inter Metric.isClosed_closedBall.measurableSet
  have hCmono : Monotone C := by
    intro a b hab y ⟨⟨h1, h2⟩, h3⟩
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    exact ⟨⟨h1, le_trans h2 hab'⟩, Metric.closedBall_subset_closedBall hab' h3⟩
  have hCU : ⋃ m, C m = φ.target := by
    apply subset_antisymm
    · exact iUnion_subset fun m => fun y hy => hy.1.1
    · intro y hy
      obtain ⟨m, hm⟩ := exists_nat_ge (max (g y) ‖y‖)
      exact mem_iUnion.2 ⟨m, ⟨hy, (le_max_left _ _).trans hm⟩,
        mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hm)⟩
  -- the two measures
  set μ1 := Measure.map φ (ν.restrict φ.source) with hμ1
  set μ2 := (volume.withDensity (fun y => ENNReal.ofReal (f y))).restrict φ.target with hμ2
  have h1 : ∀ s, MeasurableSet s → μ1 s = ν (φ ⁻¹' s ∩ φ.source) := by
    intro s hs
    rw [hμ1, Measure.map_apply_of_aemeasurable hφm hs, Measure.restrict_apply' hsrc]
  -- agreement on `s ∩ C m`
  have hagree : ∀ s, MeasurableSet s → ∀ m, μ1 (s ∩ C m) = μ2 (s ∩ C m) := by
    intro s hs m
    have hsm : MeasurableSet (s ∩ C m) := hs.inter (hCm m)
    have hsub : s ∩ C m ⊆ φ.target := fun y hy => hy.2.1.1
    rw [h1 _ hsm, hμ2, Measure.restrict_apply hsm, inter_eq_left.2 hsub, withDensity_apply _ hsm]
    -- the set of the chart and its image
    set A : Set H := e.target ∩ I ⁻¹' (s ∩ C m) with hA
    have hAt : A ⊆ e.target := inter_subset_left
    have hIA : I '' A = s ∩ C m := by
      apply subset_antisymm
      · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩; exact hz
      · intro y hy
        have hyt : y ∈ I '' e.target := htgt ▸ hsub hy
        obtain ⟨z, hz, rfl⟩ := hyt
        exact ⟨z, ⟨hz, hy⟩, rfl⟩
    have hsymm : e.symm '' A = φ ⁻¹' (s ∩ C m) ∩ φ.source := by
      apply subset_antisymm
      · rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · show I (e (e.symm z)) ∈ s ∩ C m
          rw [e.right_inv hz]; exact hzs
        · rw [hφ, extChartAt_source]; exact e.map_target hz
      · rintro w ⟨hws, hwsrc⟩
        have hwsrc' : w ∈ e.source := by simpa [hφ, he, extChartAt_source] using hwsrc
        refine ⟨e w, ⟨e.map_source hwsrc', hws⟩, e.left_inv hwsrc'⟩
    have hd' := hd A hAt (hIA ▸ hsm)
    rw [hsymm, hIA] at hd'
    rw [hd']
    -- the Bochner integral is the lintegral on `s ∩ C m`
    have hint : IntegrableOn f (s ∩ C m) := by
      have hfin : volume (s ∩ C m) ≠ ∞ :=
        ((measure_mono (fun y hy => hy.2.2)).trans_lt measure_closedBall_lt_top).ne
      have hgi : IntegrableOn g (s ∩ C m) := by
        refine Measure.integrableOn_of_bounded (M := (m : ℝ)) hfin hgm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hsm] with y hy
        have hy0 : 0 < g y := hgf y (hsub hy) ▸ hpos y (hsub hy)
        rw [Real.norm_eq_abs, abs_of_pos hy0]
        exact hy.2.1.2
      exact hgi.congr_fun (fun y hy => hgf y (hsub hy)) hsm
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem hsm] with y hy using (hpos y (hsub hy)).le
  -- both measures are carried by the target
  have hμ1c : μ1 φ.targetᶜ = 0 := by
    rw [h1 _ htm.compl]
    have : φ ⁻¹' φ.targetᶜ ∩ φ.source = ∅ := by
      ext w; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro h hw; exact h (φ.map_source hw)
    rw [this, measure_empty]
  have hμ2c : μ2 φ.targetᶜ = 0 := by
    rw [hμ2, Measure.restrict_apply htm.compl, compl_inter_self, measure_empty]
  ext s hs
  have key : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin n))), ρ φ.targetᶜ = 0 →
      ρ s = ⨆ m, ρ (s ∩ C m) := by
    intro ρ hρ
    have hs' : ρ s = ρ (s ∩ φ.target) := by
      rw [← measure_inter_conull (s := s) (t := φ.target) (by simpa using hρ)]
    rw [hs', ← hCU, inter_iUnion]
    exact (Monotone.measure_iUnion fun a b hab => inter_subset_inter_right _ (hCmono hab))
  rw [key μ1 hμ1c, key μ2 hμ2c]
  exact iSup_congr fun m => hagree s hs m

/-- **Reader C's Hausdorff models are frozen models** (both parts of `ModelBridgeC`, under `T2Space M`). -/
theorem modelC_T2_to_oai [SecondCountableTopology H]
    {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (h : ReaderCT2.HasSmoothPosVolModel I X μ T) : HasModelWith μ T I := by
  obtain ⟨M, tM, t2M, cM, mM, kM, msM, bM, ν, hprob, S, hdens, hSmp, X0, M0, hX0, hXc, hT, hM0, hMc, hS,
    F, G, hF, hG, hmF, hmG, hl, hr, hmap, hc⟩ := h
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hμ : μ.restrict X0 = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (by exact hXc))
  have hν : ν.restrict M0 = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (by exact hMc))
  rw [hμ, hν] at hmap
  refine ⟨M, tM, msM, bM, t2M, inferInstance, kM, cM, mM, ν, hprob, S, fun x => ?_, hSmp,
    SmoothmodelClosure.conj_of_data hX0 hM0 hXc hMc hT hS hF hG hmF hmG (fun x hx => hl x hx)
      (fun y hy => hr y hy) hmap hc⟩
  obtain ⟨f, hf1, hf2, hf3⟩ := hdens (chartAt H x) (chart_mem_atlas H x)
  exact ⟨f, (by rw [extChartAt, OpenPartialHomeomorph.extend_target']; exact hf1),
    (by rw [extChartAt, OpenPartialHomeomorph.extend_target']; exact hf2),
    densityC_bridge I ν x f hf1 hf2 hf3⟩

end SmoothBridgeC

open SmoothBridgeC in
/-- **Reader C's Theorem 1.1 with Hausdorff models, CLOSED OUTRIGHT** (frozen theorem + zero entropy derived from
OpenAI's library + the model bridge above). -/
theorem closure_CT2_reading_thm_1_1 : ReaderCT2.reading_thm_1_1 := by
  obtain ⟨X, mX, μ, hμ, T, hsb, hstd, herg, hz, hno⟩ := SmoothZero.zeroEntropyStrengtheningStd
  exact ⟨X, mX, μ, T, ⟨hsb, hμ, SmoothmodelClosure.noAtoms_of_oai hstd⟩, herg.toMeasurePreserving, herg,
    SmoothmodelClosure.zeroC hz,
    fun n h => hno (Or.inl ⟨n, modelC_T2_to_oai _ h⟩),
    fun n h => hno (Or.inr ⟨n + 1, inferInstance, modelC_T2_to_oai _ h⟩)⟩

#print axioms SmoothBridgeC.densityC_bridge
#print axioms SmoothBridgeC.modelC_T2_to_oai
#print axioms ReaderCT2.toC
#print axioms closure_CT2_reading_thm_1_1
