import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.BPieces
import Closure.ATorus

/-! W9 `AClauseA` (run 2026-12-09T1828Z, wave 3): for reader A (`Readings.BoltzmannA`), the first
three conjuncts of `ReaderBzA.Admissible F0A FA` (joint measurability, nonnegativity for `t ≥ 0`,
periodicity), `ReaderBzA.ClauseI F0A FA`, the datum clauses of `reading_main`
(`AdmissibleDatum F0A` and bounded velocity support), distinctness, and
`ReaderBzA.StronglyContL1On FA T`, for `FA := fun t x v => Ft t (torusProjection x, v)` and
`F0A := fun x v => g₀ (torusProjection x, v)`, where `Ft` is a good representative of a frozen
solution (hypotheses `hFm`, `hF0`, `hFe`) and `g₀` a good representative of the frozen datum
(`hgm`, `hg0`, `hgR`, `hgf`). Proofs follow `Closure.BClauseA` with `Closure.ATorus` in place of
`Closure.BTorus`. -/

noncomputable section

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness
open scoped ENNReal

namespace ClosureBz.AClauseA

open ClosureBz.ATorus ClosureBz.Pieces

/-- Reader A's solution built from a representative `Ft`; unfolds to the brief's lambda by `rfl`. -/
abbrev FA (Ft : Evolution) : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ :=
  fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v)

/-- Reader A's datum built from a representative `g₀`; unfolds to the brief's lambda by `rfl`. -/
abbrev F0A (g₀ : Density) : ReaderBzA.E → ReaderBzA.E → ℝ :=
  fun (x v : ReaderBzA.E) => g₀ (torusProjection x, v)

example (Ft : Evolution) : FA Ft = fun (t : ℝ) (x v : ReaderBzA.E) => Ft t (torusProjection x, v) :=
  rfl
example (g₀ : Density) : F0A g₀ = fun (x v : ReaderBzA.E) => g₀ (torusProjection x, v) := rfl

lemma measurable_liftA' : Measurable liftA := measurePreserving_liftA.measurable
lemma measurable_lowerA' : Measurable lowerA := measurePreserving_lowerA.measurable

lemma measurable_slice {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (t : ℝ) :
    Measurable (Ft t) :=
  hFm.comp measurable_prodMk_left

/-! ### `Admissible`, conjuncts 1-3 -/

/-- The first three conjuncts of `ReaderBzA.Admissible F0A FA`: joint measurability,
nonnegativity for `t ≥ 0`, periodicity in `x`. -/
theorem admissible_head {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) :
    Measurable (fun p : ℝ × (ReaderBzA.E × ReaderBzA.E) => FA Ft p.1 p.2.1 p.2.2) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x v, 0 ≤ FA Ft t x v) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v, ReaderBzA.IsPeriodic (fun x => FA Ft t x v)) := by
  refine ⟨?_, fun t _ x v => hF0 t _, fun t _ v => isPeriodic_lift (fun y => Ft t (y, v))⟩
  exact hFm.comp (measurable_fst.prodMk (measurable_liftA'.comp measurable_snd))

/-! ### `ClauseI` -/

lemma massEnergyEntropy_eq {f : Density} (hf0 : ∀ z, 0 ≤ f z) :
    ReaderBzA.massEnergyEntropy (fun (x v : ReaderBzA.E) => f (torusProjection x, v)) =
      ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f z)|) := by
  unfold ReaderBzA.massEnergyEntropy
  rw [← lintegral_liftA (fun z => ENNReal.ofReal (f z) *
    ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f z)|))]
  exact lintegral_congr fun p => ENNReal.ofReal_mul (hf0 _)

/-- Reader A's clause (i). -/
theorem clauseI {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hF0 : ∀ t z, 0 ≤ Ft t z) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    {g₀ : Density} (hgf : g₀ =ᵐ[volume] f₀) :
    ReaderBzA.ClauseI (F0A g₀) (FA Ft) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hψ hB
    obtain ⟨B, hB⟩ := hB
    have hcont := hA.weak_continuity (fun z => ψ (lowerA z)) (hψ.comp measurable_lowerA')
      ⟨B, fun z => hB _⟩
    refine hcont.congr fun t ht => ?_
    have ht' : 0 ≤ t := ht
    calc (∫ p : ReaderBzA.E × ReaderBzA.E, FA Ft t p.1 p.2 * ψ p ∂(ReaderBzA.μΩ))
        = ∫ p, Ft t (liftA p) * ψ (lowerA (liftA p)) ∂(ReaderBzA.μΩ) := by
          refine integral_congr_ae ?_
          filter_upwards [lowerA_liftA_ae] with p hp
          rw [hp]
          rfl
      _ = ∫ z, Ft t z * ψ (lowerA z) := integral_liftA (fun z => Ft t z * ψ (lowerA z))
      _ = ∫ z, F t z * ψ (lowerA z) := by
          refine integral_congr_ae ?_
          filter_upwards [hFe t ht'] with z hz
          rw [hz]
  · exact (ae_eq_liftA_iff (Ft 0) g₀).2 ((hFe 0 le_rfl).trans (hA.initial.trans hgf.symm))
  · intro T
    rcases lt_or_ge T 0 with hT | hT
    · refine ⟨0, ENNReal.zero_lt_top, fun t ht => ?_⟩
      exact absurd (ht.1.trans ht.2) (not_le.2 hT)
    obtain ⟨C, hC⟩ := hA.uniform_moment T hT
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun t ht => ?_⟩
    calc ReaderBzA.massEnergyEntropy (FA Ft t)
        = ∫⁻ z, ENNReal.ofReal (Ft t z) *
            ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (Ft t z)|) :=
          massEnergyEntropy_eq (hF0 t)
      _ = ∫⁻ z, ENNReal.ofReal (F t z) *
            ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (F t z)|) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hFe t ht.1] with z hz
          rw [hz]
      _ = ENNReal.ofReal (∫ z, entropyMoment (F t) z) :=
          (ofReal_moment (hA.finite_each_time t ht.1)).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC t ht)

/-! ### The datum clauses of `reading_main` -/

/-- `ReaderBzA.AdmissibleDatum F0A` and the bounded velocity support of `F0A`. -/
theorem datum_clauses {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {g₀ : Density} (hgm : Measurable g₀) (hg0 : ∀ z, 0 ≤ g₀ z)
    (hgR : ∃ R, ∀ z : Phase, R < ‖z.2‖ → g₀ z = 0) (hgf : g₀ =ᵐ[volume] f₀) :
    ReaderBzA.AdmissibleDatum (F0A g₀) ∧
      ∃ R : ℝ, ∀ x v, R < ‖v‖ → F0A g₀ x v = 0 := by
  refine ⟨⟨hgm.comp measurable_liftA', fun x v => hg0 _,
    fun v => isPeriodic_lift (fun y => g₀ (y, v)), ?_⟩, ?_⟩
  · calc ReaderBzA.massEnergyEntropy (F0A g₀)
        = ∫⁻ z, ENNReal.ofReal (g₀ z) *
            ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (g₀ z)|) := massEnergyEntropy_eq hg0
      _ = ∫⁻ z, ENNReal.ofReal (f₀ z) *
            ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f₀ z)|) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hgf] with z hz
          rw [hz]
      _ < ⊤ := lintegral_moment_lt_top hA.datum
  · obtain ⟨R, hR⟩ := hgR
    exact ⟨R, fun x v hv => hR (torusProjection x, v) hv⟩

/-! ### Distinctness -/

/-- Two frozen solutions distinct at some time of `[0,T]` give reader-A solutions distinct at
some time `t ≥ 0`. -/
theorem distinct {F G Ft Gt : Evolution}
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hGe : ∀ t, 0 ≤ t → Gt t =ᵐ[volume] G t)
    (T : ℝ) (h : ∃ t ∈ Icc 0 T, ¬ (F t =ᵐ[volume] G t)) :
    ∃ t : ℝ, 0 ≤ t ∧
      ¬ ((fun p : ReaderBzA.E × ReaderBzA.E => FA Ft t p.1 p.2) =ᵐ[ReaderBzA.μΩ]
          fun p => FA Gt t p.1 p.2) := by
  obtain ⟨t, ht, hne⟩ := h
  refine ⟨t, ht.1, fun he => hne ?_⟩
  have h' : Ft t =ᵐ[volume] Gt t := (ae_eq_liftA_iff (Ft t) (Gt t)).1 he
  exact (hFe t ht.1).symm.trans (h'.trans (hGe t ht.1))

/-! ### Strong `L¹` continuity -/

/-- `StrongEarly T F` gives reader A's strong `L¹` continuity on `[0,T]`. -/
theorem strong {F Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (T : ℝ) (hS : StrongEarly T F) : ReaderBzA.StronglyContL1On (FA Ft) T := by
  intro s hs
  have key : ∀ t, 0 ≤ t →
      eLpNorm (fun z => F t z - F s z) 1 volume =
        ∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal |FA Ft t p.1 p.2 - FA Ft s p.1 p.2|
          ∂(ReaderBzA.μΩ) := by
    intro t ht
    have hae : (fun z => Ft t z - Ft s z) =ᵐ[volume] (fun z => F t z - F s z) := by
      filter_upwards [hFe t ht, hFe s hs.1] with z h1 h2
      rw [h1, h2]
    have hm : Measurable (fun z => Ft t z - Ft s z) :=
      (measurable_slice hFm t).sub (measurable_slice hFm s)
    rw [← eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
    simp only [Real.enorm_eq_ofReal_abs]
    exact (lintegral_liftA (fun z => ENNReal.ofReal |Ft t z - Ft s z|)).symm
  refine (hS.strong_continuity s hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact key t ht.1

end ClosureBz.AClauseA

#print axioms ClosureBz.AClauseA.admissible_head
#print axioms ClosureBz.AClauseA.clauseI
#print axioms ClosureBz.AClauseA.datum_clauses
#print axioms ClosureBz.AClauseA.distinct
#print axioms ClosureBz.AClauseA.strong
