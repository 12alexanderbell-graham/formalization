import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC
import Closure.BTorus
import Closure.BPieces
import Closure.BGood
import Closure.BClauseA
import Closure.BClauseB
import Closure.BCollA
import Closure.BRenorm

/-!
# O160: OpenAI's frozen statement implies blind reader C's reading (run 2026-12-09T1828Z)

From a frozen witness `(f₀, F, G, T)` the reader's objects are: the datum `g₀ ∘ liftP`, with
`g₀` a Borel, nonnegative, velocity-truncated version of `f₀` (`Pieces.datum_rep`); and the solutions
`Ft ∘ liftP`, `Gt ∘ liftP`, with `Ft`, `Gt` jointly Borel, nonnegative versions equal to `F t`, `G t`
a.e. for EVERY `t ≥ 0` (`Good.good_rep`). Every clause of reader C's `IsAdmissible` and of its
`reading_main` is a theorem of the wave-2 modules. Reader C's distinctness is weaker than the
frozen one (`t ≥ 0` instead of `t ∈ [0,T]`), so only this direction is claimed here.
-/

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness
open scoped ENNReal

namespace ClosureBz.ClosureC

/-- The frozen statement's body, as a proposition (its `sorry` proof is not used). -/
def FrozenStmt : Prop :=
  ∃ f₀ : Density, BoundedVelocitySupport f₀ ∧
    ∃ (F G : Evolution) (T : ℝ), AdmissibleGlobal f₀ F ∧ AdmissibleGlobal f₀ G ∧
      StrongEarly T F ∧ StrongEarly T G ∧
      ∃ t ∈ Set.Icc 0 T, ¬(F t =ᵐ[MeasureTheory.volume] G t)

/-- Reader C's statement, as a proposition. -/
def ReaderCStmt : Prop :=
  ∃ (F0 : ReaderBzC.Xs × ReaderBzC.Vel → ℝ) (F1 F2 : ℝ → ReaderBzC.Xs × ReaderBzC.Vel → ℝ),
    Measurable F0 ∧
    (∀ p, 0 ≤ F0 p) ∧
    (∃ R : ℝ, ∀ p : ReaderBzC.Xs × ReaderBzC.Vel, R < ‖p.2‖ → F0 p = 0) ∧
    (∫⁻ p, ENNReal.ofReal (F0 p) * ENNReal.ofReal (1 + ‖p.2‖ ^ 2 + |Real.log (F0 p)|)
      ∂(ReaderBzC.μΩ) < ⊤) ∧
    ReaderBzC.IsAdmissible F0 F1 ∧
    ReaderBzC.IsAdmissible F0 F2 ∧
    (∃ t : ℝ, 0 ≤ t ∧ ¬ (F1 t =ᵐ[ReaderBzC.μΩ] F2 t)) ∧
    (∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T,
        Tendsto (fun t => ∫⁻ p, ENNReal.ofReal |F1 t p - F1 s p| ∂(ReaderBzC.μΩ)) (𝓝[Icc 0 T] s) (𝓝 0) ∧
        Tendsto (fun t => ∫⁻ p, ENNReal.ofReal |F2 t p - F2 s p| ∂(ReaderBzC.μΩ)) (𝓝[Icc 0 T] s) (𝓝 0)) ∧
      (∫⁻ q, ReaderBzC.gainQ (F1 q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤) ∧
      (∫⁻ q, ReaderBzC.lossQ (F1 q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤) ∧
      (∫⁻ q, ReaderBzC.gainQ (F2 q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤) ∧
      (∫⁻ q, ReaderBzC.lossQ (F2 q.1) q.2 ∂((volume.restrict (Icc 0 T)).prod ReaderBzC.μΩ) < ⊤))

/-- The frozen statement's proposition is the type of OpenAI's theorem. -/
example : FrozenStmt = type_of% @OAI.BoltzmannNonuniqueness.nonuniqueness := rfl

/-- Reader C's proposition is the type of reader C's theorem. -/
example : ReaderCStmt = type_of% @ReaderBzC.reading_main := rfl

/-- A frozen solution gives an admissible solution for reader C. -/
theorem admissible_of {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) {g₀ : Density} (hgf : g₀ =ᵐ[volume] f₀) :
    ReaderBzC.IsAdmissible (fun p => g₀ (ClosureBz.Torus.liftP p))
      (fun t p => Ft t (ClosureBz.Torus.liftP p)) :=
  ⟨ClauseA.clause_measurable hFm, ClauseA.clause_nonneg hF0, ClauseA.clause_integrable hA hFe,
    ClauseA.clause_weak hA hFe, ClauseA.clause_initial hA hFe hgf, ClauseA.clause_moment hA hFe,
    CollA.collision_integrable hA hFm hF0 hFe, Renorm.renorm_clause hA hFm hF0 hFe hgf,
    ClauseB.clauseB hA hF0 hFe hgf⟩

/-- **O160, frozen ⇒ reader C.** -/
theorem readerC_of_frozen : FrozenStmt → ReaderCStmt := by
  rintro ⟨f₀, hb, F, G, T, hAF, hAG, hSF, hSG, hd⟩
  obtain ⟨g₀, hgm, hg0, hgR, hgf⟩ := Pieces.datum_rep hAF.datum hb
  obtain ⟨Ft, hFm, hF0, hFe⟩ := Good.good_rep hAF
  obtain ⟨Gt, hGm, hG0, hGe⟩ := Good.good_rep hAG
  obtain ⟨d1, d2, d3, d4⟩ := ClauseA.datum_clauses hAF hgm hg0 hgR hgf
  obtain ⟨eF1, eF2⟩ := CollA.early hAF hFm hF0 hFe T hSF
  obtain ⟨eG1, eG2⟩ := CollA.early hAG hGm hG0 hGe T hSG
  refine ⟨fun p => g₀ (ClosureBz.Torus.liftP p), fun t p => Ft t (ClosureBz.Torus.liftP p),
    fun t p => Gt t (ClosureBz.Torus.liftP p), d1, d2, d3, d4,
    admissible_of hAF hFm hF0 hFe hgf, admissible_of hAG hGm hG0 hGe hgf,
    ClauseA.distinct hFe hGe T hd, T, hSF.positive_time, fun s hs => ⟨?_, ?_⟩,
    eF1, eF2, eG1, eG2⟩
  · exact ClauseA.strong hFm hFe T hSF s hs
  · exact ClauseA.strong hGm hGe T hSG s hs

end ClosureBz.ClosureC

#print axioms ClosureBz.ClosureC.admissible_of
#print axioms ClosureBz.ClosureC.readerC_of_frozen
