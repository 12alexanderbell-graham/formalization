import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC
import Closure.BTorus
import Closure.BPieces

/-! W6a `BClauseA` (run 2026-12-09T1828Z, wave 2): the plain clauses of reader C's `IsAdmissible`
(conjuncts 1-6) and of `reading_main` (datum clauses, distinctness, strong continuity), for the
reader objects `Fl := fun t p => Ft t (liftP p)` and `F0l := fun p => g₀ (liftP p)`, where `Ft` is a
good representative of a frozen solution (taken as hypotheses `hFm`, `hF0`, `hFe`) and `g₀` a
good representative of the frozen datum. -/

noncomputable section

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness
open scoped ENNReal

namespace ClosureBz.ClauseA

open ClosureBz.Torus ClosureBz.Pieces

/-- Reader C's solution built from a representative `Ft`; unfolds to the brief's lambda by `rfl`. -/
abbrev Fl (Ft : Evolution) : ℝ → ReaderBzC.Xs × ReaderBzC.Vel → ℝ :=
  fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)

/-- Reader C's datum built from a representative `g₀`; unfolds to the brief's lambda by `rfl`. -/
abbrev F0l (g₀ : Density) : ReaderBzC.Xs × ReaderBzC.Vel → ℝ :=
  fun p => g₀ (ClosureBz.Torus.liftP p)

example (Ft : Evolution) : Fl Ft = fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) =>
    Ft t (ClosureBz.Torus.liftP p) := rfl
example (g₀ : Density) : F0l g₀ = fun p => g₀ (ClosureBz.Torus.liftP p) := rfl

lemma measurable_slice {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (t : ℝ) :
    Measurable (Ft t) :=
  hFm.comp measurable_prodMk_left

/-! ### `IsAdmissible`, conjuncts 1-6 -/

/-- Conjunct 1: joint measurability. -/
theorem clause_measurable {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => Fl Ft q.1 q.2) :=
  hFm.comp (measurable_fst.prodMk (measurable_liftP.comp measurable_snd))

/-- Conjunct 2: nonnegativity for `t ≥ 0`. -/
theorem clause_nonneg {Ft : Evolution} (hF0 : ∀ t z, 0 ≤ Ft t z) :
    ∀ t, 0 ≤ t → ∀ p, 0 ≤ Fl Ft t p :=
  fun t _ _ => hF0 t _

/-- Conjunct 3: integrable slices. -/
theorem clause_integrable {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) :
    ∀ t, 0 ≤ t → Integrable (Fl Ft t) ReaderBzC.μΩ := by
  intro t ht
  exact (integrable_liftP_iff (Ft t)).2
    ((integrable_of_datum (hA.finite_each_time t ht)).congr (hFe t ht).symm)

/-- Conjunct 4: weak continuity against bounded measurable functions. -/
theorem clause_weak {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) :
    ∀ g : ReaderBzC.Xs × ReaderBzC.Vel → ℝ, Measurable g → (∃ C : ℝ, ∀ p, |g p| ≤ C) →
      ContinuousOn (fun t => ∫ p, Fl Ft t p * g p ∂(ReaderBzC.μΩ)) (Ici 0) := by
  intro g hg hC
  obtain ⟨C, hC⟩ := hC
  have hcont := hA.weak_continuity (fun z => g (lowerP z)) (hg.comp measurable_lowerP)
    ⟨C, fun z => hC _⟩
  refine hcont.congr fun t ht => ?_
  have ht' : 0 ≤ t := ht
  calc (∫ p, Fl Ft t p * g p ∂(ReaderBzC.μΩ))
      = ∫ p, Ft t (liftP p) * g (lowerP (liftP p)) ∂(ReaderBzC.μΩ) := by
        refine integral_congr_ae ?_
        filter_upwards [lowerP_liftP_ae] with p hp
        rw [hp]
    _ = ∫ z, Ft t z * g (lowerP z) := integral_liftP (fun z => Ft t z * g (lowerP z))
    _ = ∫ z, F t z * g (lowerP z) := by
        refine integral_congr_ae ?_
        filter_upwards [hFe t ht'] with z hz
        rw [hz]

/-- Conjunct 5: the initial condition. -/
theorem clause_initial {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    {g₀ : Density} (hgf : g₀ =ᵐ[volume] f₀) :
    Fl Ft 0 =ᵐ[ReaderBzC.μΩ] F0l g₀ :=
  (ae_eq_liftP_iff (Ft 0) g₀).2 ((hFe 0 le_rfl).trans (hA.initial.trans hgf.symm))

/-- Conjunct 6: the moment bound on bounded intervals. -/
theorem clause_moment {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) :
    ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      (∫⁻ p, ENNReal.ofReal (Fl Ft t p) *
          ENNReal.ofReal (1 + ‖p.2‖ ^ 2 + |Real.log (Fl Ft t p)|) ∂(ReaderBzC.μΩ)) ≤
        ENNReal.ofReal C := by
  intro T hT
  obtain ⟨C, hC⟩ := hA.uniform_moment T hT
  refine ⟨C, fun t ht => ?_⟩
  calc (∫⁻ p, ENNReal.ofReal (Fl Ft t p) *
          ENNReal.ofReal (1 + ‖p.2‖ ^ 2 + |Real.log (Fl Ft t p)|) ∂(ReaderBzC.μΩ))
      = ∫⁻ z, ENNReal.ofReal (Ft t z) *
          ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (Ft t z)|) :=
        lintegral_liftP (fun z => ENNReal.ofReal (Ft t z) *
          ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (Ft t z)|))
    _ = ∫⁻ z, ENNReal.ofReal (F t z) *
          ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (F t z)|) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hFe t ht.1] with z hz
        rw [hz]
    _ = ENNReal.ofReal (∫ z, entropyMoment (F t) z) :=
        (ofReal_moment (hA.finite_each_time t ht.1)).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC t ht)

/-! ### The clauses of `reading_main` -/

/-- The datum clauses of `reading_main`. -/
theorem datum_clauses {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {g₀ : Density} (hgm : Measurable g₀) (hg0 : ∀ z, 0 ≤ g₀ z)
    (hgR : ∃ R, ∀ z : Phase, R < ‖z.2‖ → g₀ z = 0) (hgf : g₀ =ᵐ[volume] f₀) :
    Measurable (F0l g₀) ∧ (∀ p, 0 ≤ F0l g₀ p) ∧
      (∃ R : ℝ, ∀ p : ReaderBzC.Xs × ReaderBzC.Vel, R < ‖p.2‖ → F0l g₀ p = 0) ∧
      (∫⁻ p, ENNReal.ofReal (F0l g₀ p) *
          ENNReal.ofReal (1 + ‖p.2‖ ^ 2 + |Real.log (F0l g₀ p)|) ∂(ReaderBzC.μΩ) < ⊤) := by
  refine ⟨hgm.comp measurable_liftP, fun p => hg0 _, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hgR
    exact ⟨R, fun p hp => hR (liftP p) hp⟩
  · calc (∫⁻ p, ENNReal.ofReal (F0l g₀ p) *
            ENNReal.ofReal (1 + ‖p.2‖ ^ 2 + |Real.log (F0l g₀ p)|) ∂(ReaderBzC.μΩ))
        = ∫⁻ z, ENNReal.ofReal (g₀ z) *
            ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (g₀ z)|) :=
          lintegral_liftP (fun z => ENNReal.ofReal (g₀ z) *
            ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (g₀ z)|))
      _ = ∫⁻ z, ENNReal.ofReal (f₀ z) *
            ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f₀ z)|) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hgf] with z hz
          rw [hz]
      _ < ⊤ := lintegral_moment_lt_top hA.datum

/-- Distinctness: two frozen solutions distinct at some time of `[0,T]` give reader-C solutions
distinct at some time `t ≥ 0`. -/
theorem distinct {F G Ft Gt : Evolution}
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hGe : ∀ t, 0 ≤ t → Gt t =ᵐ[volume] G t)
    (T : ℝ) (h : ∃ t ∈ Icc 0 T, ¬ (F t =ᵐ[volume] G t)) :
    ∃ t : ℝ, 0 ≤ t ∧ ¬ (Fl Ft t =ᵐ[ReaderBzC.μΩ] Fl Gt t) := by
  obtain ⟨t, ht, hne⟩ := h
  refine ⟨t, ht.1, fun he => hne ?_⟩
  have h' : Ft t =ᵐ[volume] Gt t := (ae_eq_liftP_iff (Ft t) (Gt t)).1 he
  exact (hFe t ht.1).symm.trans (h'.trans (hGe t ht.1))

/-- Strong `L¹` continuity on the early interval. -/
theorem strong {F Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (T : ℝ) (hS : StrongEarly T F) : ∀ s ∈ Icc 0 T,
    Tendsto (fun t => ∫⁻ p, ENNReal.ofReal |Fl Ft t p - Fl Ft s p| ∂(ReaderBzC.μΩ))
      (𝓝[Icc 0 T] s) (𝓝 0) := by
  intro s hs
  have key : ∀ t, 0 ≤ t →
      eLpNorm (fun z => F t z - F s z) 1 volume =
        ∫⁻ p, ENNReal.ofReal |Fl Ft t p - Fl Ft s p| ∂(ReaderBzC.μΩ) := by
    intro t ht
    have hae : (fun z => Ft t z - Ft s z) =ᵐ[volume] (fun z => F t z - F s z) := by
      filter_upwards [hFe t ht, hFe s hs.1] with z h1 h2
      rw [h1, h2]
    have hm : Measurable (fun z => Ft t z - Ft s z) :=
      (measurable_slice hFm t).sub (measurable_slice hFm s)
    rw [← eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
    simp only [Real.enorm_eq_ofReal_abs]
    exact (lintegral_liftP (fun z => ENNReal.ofReal |Ft t z - Ft s z|)).symm
  refine (hS.strong_continuity s hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact key t ht.1

end ClosureBz.ClauseA

#print axioms ClosureBz.ClauseA.clause_measurable
#print axioms ClosureBz.ClauseA.clause_nonneg
#print axioms ClosureBz.ClauseA.clause_integrable
#print axioms ClosureBz.ClauseA.clause_weak
#print axioms ClosureBz.ClauseA.clause_initial
#print axioms ClosureBz.ClauseA.clause_moment
#print axioms ClosureBz.ClauseA.datum_clauses
#print axioms ClosureBz.ClauseA.distinct
#print axioms ClosureBz.ClauseA.strong
