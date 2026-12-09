import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC
import Closure.BRep
import Closure.BTorus
import Closure.BPieces

/-! W5 `BGood` (run 2026-12-09T1828Z): the good representative of a frozen solution
(Lemma S6 run on the unit-cube lift `ReaderBzC.Xs × ReaderBzC.Vel`), and the slice tool
`ae_eq_of_ae_slices`. -/

noncomputable section

namespace ClosureBz.Good

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness ClosureBz.Torus

/-- Two a.e.-measurable functions on a product whose slices agree a.e. for a.e. first
coordinate are a.e. equal. -/
theorem ae_eq_of_ae_slices {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f g : α × β → ℝ}
    (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a, b) = g (a, b)) : f =ᵐ[μ.prod ν] g := by
  have hf' := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have hg' := Measure.ae_ae_of_ae_prod hg.ae_eq_mk
  have hS : MeasurableSet {p : α × β | hf.mk f p = hg.mk g p} :=
    measurableSet_eq_fun hf.measurable_mk hg.measurable_mk
  have hmk : hf.mk f =ᵐ[μ.prod ν] hg.mk g := by
    refine (Measure.ae_prod_iff_ae_ae hS).2 ?_
    filter_upwards [h, hf', hg'] with a h1 h2 h3
    filter_upwards [h1, h2, h3] with b e1 e2 e3
    rw [← e2, ← e3, e1]
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

/-- The cube-times-velocity set `cube ×ˢ univ`. -/
abbrev S : Set (ReaderBzC.Xs × ReaderBzC.Vel) := ReaderBzC.cube ×ˢ univ

lemma measurableSet_S : MeasurableSet S :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).prod MeasurableSet.univ

lemma μΩ_eq : ReaderBzC.μΩ = (volume : Measure (ReaderBzC.Xs × ReaderBzC.Vel)).restrict S := by
  rw [ReaderBzC.μΩ, ← Measure.restrict_univ (μ := (volume : Measure ReaderBzC.Vel)),
    Measure.prod_restrict]
  rfl

lemma lowerP_mem_S (z : Phase) : lowerP z ∈ S := ⟨repX_mem_cube _, mem_univ _⟩

/-- The extension by zero of the lift of `F t` to the cube. -/
def H (F : Evolution) (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) : ℝ :=
  S.indicator (fun p => F t (liftP p)) p

lemma integral_H_mul (F : Evolution) (t : ℝ) (ψ : ReaderBzC.Xs × ReaderBzC.Vel → ℝ) :
    ∫ p, H F t p * ψ p = ∫ z, F t z * ψ (lowerP z) := by
  have e1 : (fun p => H F t p * ψ p) = S.indicator (fun p => F t (liftP p) * ψ p) := by
    funext p
    by_cases hp : p ∈ S <;> simp [H, hp]
  rw [e1, integral_indicator measurableSet_S, ← μΩ_eq]
  have e2 : ∫ p, F t (liftP p) * ψ p ∂(ReaderBzC.μΩ) =
      ∫ p, (fun z => F t z * ψ (lowerP z)) (liftP p) ∂(ReaderBzC.μΩ) := by
    refine integral_congr_ae ?_
    filter_upwards [lowerP_liftP_ae] with p hp
    simp [hp]
  rw [e2]
  exact integral_liftP (fun z => F t z * ψ (lowerP z))

theorem good_rep {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F) :
    ∃ Ft : Evolution, Measurable (Function.uncurry Ft) ∧ (∀ t z, 0 ≤ Ft t z) ∧
      ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t := by
  have : (volume : Measure (ReaderBzC.Xs × ReaderBzC.Vel)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hi : ∀ t ≥ 0, Integrable (H F t) := by
    intro t ht
    have h1 : Integrable (F t) := Pieces.integrable_of_datum (hA.finite_each_time t ht)
    rw [← integrable_liftP_iff, μΩ_eq] at h1
    exact (integrable_indicator_iff measurableSet_S).2 h1
  have hw : ∀ ψ : ReaderBzC.Xs × ReaderBzC.Vel → ℝ, Measurable ψ → (∃ C, ∀ z, |ψ z| ≤ C) →
      ContinuousOn (fun t => ∫ z, H F t z * ψ z) (Ici 0) := by
    intro ψ hψ ⟨C, hC⟩
    have := hA.weak_continuity (fun z => ψ (lowerP z)) (hψ.comp measurable_lowerP)
      ⟨C, fun z => hC _⟩
    refine this.congr (fun t _ => ?_)
    exact integral_H_mul F t ψ
  have hpos : ∀ t ≥ 0, 0 ≤ᵐ[volume] H F t := by
    intro t ht
    have h0 : ∀ᵐ z ∂(volume : Measure Phase), 0 ≤ F t z := (hA.finite_each_time t ht).1
    have h1 : ∀ᵐ p ∂(ReaderBzC.μΩ), 0 ≤ F t (liftP p) :=
      measurePreserving_liftP.quasiMeasurePreserving.ae h0
    rw [μΩ_eq, ae_restrict_iff' measurableSet_S] at h1
    filter_upwards [h1] with p hp
    by_cases hS : p ∈ S
    · simpa [H, hS] using hp hS
    · simp [H, hS]
  obtain ⟨G, hGm, hGe, hG0⟩ := ClosureBz.exists_measurable_rep_nonneg (H F) hi hw hpos
  refine ⟨fun t z => G t (lowerP z), ?_, fun t z => hG0 t _, fun t ht => ?_⟩
  · exact hGm.comp (measurable_fst.prodMk (measurable_lowerP.comp measurable_snd))
  · have h1 : G t =ᵐ[ReaderBzC.μΩ] H F t := by
      rw [μΩ_eq]
      exact ae_restrict_of_ae (hGe t ht)
    have h2 := measurePreserving_lowerP.quasiMeasurePreserving.ae_eq h1
    filter_upwards [h2] with z hz
    simp only [Function.comp_apply] at hz
    rw [hz, H, Set.indicator_of_mem (lowerP_mem_S z), liftP_lowerP]

end ClosureBz.Good

#print axioms ClosureBz.Good.ae_eq_of_ae_slices
#print axioms ClosureBz.Good.good_rep
