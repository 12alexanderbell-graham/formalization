import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.BClosureC
import Closure.BClosureA
import Closure.DBasic
import Closure.DCons
import Closure.DColl
import Closure.DRenorm
import Closure.DMass

/-!
# O160: blind reader A's reading implies frozen′ (run 2026-12-09T1828Z)

`FrozenPrime` is OpenAI's frozen statement with its last clause `∃ t ∈ Icc 0 T, ¬ F t =ᵐ G t`
replaced by `∃ t, 0 ≤ t ∧ ¬ F t =ᵐ G t` (reader A's distinctness). With `readerA_of_frozen` and the
one-line `frozen → frozen′`, reader A's reading is EQUIVALENT to frozen′: the frozen statement is
exactly reader A's reading plus "the two solutions already differ inside the common early interval".
Reader A's objects descend to the torus by `torusRepresentative` (`Fd`, `f0d`).
-/

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness

namespace ClosureBz.ClosureA2

/-- The frozen statement with reader A's distinctness. -/
def FrozenPrime : Prop :=
  ∃ f₀ : Density, BoundedVelocitySupport f₀ ∧
    ∃ (F G : Evolution) (T : ℝ), AdmissibleGlobal f₀ F ∧ AdmissibleGlobal f₀ G ∧
      StrongEarly T F ∧ StrongEarly T G ∧
      ∃ t : ℝ, 0 ≤ t ∧ ¬(F t =ᵐ[MeasureTheory.volume] G t)

theorem frozenPrime_of_frozen : ClosureC.FrozenStmt → FrozenPrime := by
  rintro ⟨f₀, hb, F, G, T, h1, h2, h3, h4, t, ht, hne⟩
  exact ⟨f₀, hb, F, G, T, h1, h2, h3, h4, t, ht.1, hne⟩

theorem admissibleGlobal_of {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ}
    {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ} (hD : ReaderBzA.AdmissibleDatum F₀)
    (hAd : ReaderBzA.Admissible F₀ FA) :
    AdmissibleGlobal (fun z : Phase => F₀ (torusRepresentative z.1) z.2)
      (fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2) where
  datum := DBasic.datum hD
  spacetime_measurable := DBasic.spacetime_measurable hAd
  finite_each_time := DBasic.finite_each_time hAd
  initial := DBasic.initial hAd
  weak_continuity := DBasic.weak_continuity hAd
  uniform_moment := DBasic.uniform_moment hAd
  collision_fibers := DColl.collision_fibers hAd
  gain_integrable := DColl.gain_integrable hAd
  loss_integrable := DColl.loss_integrable hAd
  renormalized_integrable := DRenorm.renormalized_integrable hAd
  renormalized_equation := DRenorm.renormalized_equation hD hAd
  local_mass_integrable := DMass.local_mass_integrable hAd
  local_mass := DMass.local_mass hD hAd
  momentum_conservation := DCons.momentum_conservation hAd
  energy_inequality := DCons.energy_inequality hD hAd
  entropy_inequality := DCons.entropy_inequality hD hAd

theorem strongEarly_of {F₀ : ReaderBzA.E → ReaderBzA.E → ℝ}
    {FA : ℝ → ReaderBzA.E → ReaderBzA.E → ℝ} (hAd : ReaderBzA.Admissible F₀ FA) {T : ℝ}
    (hT : 0 < T) (hS : ReaderBzA.StronglyContL1On FA T) (hGL : ReaderBzA.GainLossIntegrable FA T) :
    StrongEarly T (fun (t : ℝ) (z : Phase) => FA t (torusRepresentative z.1) z.2) where
  positive_time := hT
  strong_continuity := DCons.strong_cont hAd T hT hS
  gain_integrable := DColl.early_gain_integrable hAd hGL
  loss_integrable := DColl.early_loss_integrable hAd hGL

/-- **O160, reader A ⇒ frozen′.** -/
theorem frozenPrime_of_readerA : ClosureA.ReaderAStmt → FrozenPrime := by
  rintro ⟨F₀, hD, hR, F₁, F₂, h1, h2, hd, T, hT, hs1, hs2, hg1, hg2⟩
  exact ⟨_, (DBasic.datum_clauses hD hR).2, _, _, T, admissibleGlobal_of hD h1,
    admissibleGlobal_of hD h2, strongEarly_of h1 hT hs1 hg1, strongEarly_of h2 hT hs2 hg2,
    DCons.distinct' hd⟩

/-- **O160, frozen′ ⇒ reader A** (the proof of `readerA_of_frozen` uses distinctness only at t ≥ 0). -/
theorem readerA_of_frozenPrime : FrozenPrime → ClosureA.ReaderAStmt := by
  rintro ⟨f₀, hb, F, G, T, hAF, hAG, hSF, hSG, t, ht, hne⟩
  obtain ⟨g₀, hgm, hg0, hgR, hgf⟩ := Pieces.datum_rep hAF.datum hb
  obtain ⟨Ft, hFm, hF0, hFe⟩ := Good.good_rep hAF
  obtain ⟨Gt, hGm, hG0, hGe⟩ := Good.good_rep hAG
  obtain ⟨d1, d2⟩ := AClauseA.datum_clauses hAF hgm hg0 hgR hgf
  exact ⟨_, d1, d2, _, _, ClosureA.admissibleA_of hAF hFm hF0 hFe hgm hg0 hgf,
    ClosureA.admissibleA_of hAG hGm hG0 hGe hgm hg0 hgf,
    AClauseA.distinct hFe hGe t ⟨t, ⟨ht, le_rfl⟩, hne⟩, T,
    hSF.positive_time, AClauseA.strong hFm hFe T hSF, AClauseA.strong hGm hGe T hSG,
    ACollA.gainLossIntegrable hAF hFm hF0 hFe T hSF,
    ACollA.gainLossIntegrable hAG hGm hG0 hGe T hSG⟩

/-- **O160: reader A's reading is equivalent to frozen′**, and the frozen statement implies it. -/
theorem readerA_iff_frozenPrime : ClosureA.ReaderAStmt ↔ FrozenPrime :=
  ⟨frozenPrime_of_readerA, readerA_of_frozenPrime⟩

theorem frozen_imp_frozenPrime : ClosureC.FrozenStmt → FrozenPrime := frozenPrime_of_frozen

end ClosureBz.ClosureA2

#print axioms ClosureBz.ClosureA2.frozenPrime_of_readerA
#print axioms ClosureBz.ClosureA2.readerA_of_frozenPrime
#print axioms ClosureBz.ClosureA2.readerA_iff_frozenPrime
