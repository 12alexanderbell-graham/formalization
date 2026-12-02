import Readings.immersion
import ComparatorChallenges.SurfaceImmersion

/-! # Target O, family O69 (scope document 333): smooth isometric immersions of closed surfaces into
four-space. Closures of the three blind readings against the frozen comparator statement
`OAI.ClosedSurfaceR4.FiniteOrderSmoothing.smooth_isometric_immersion` (run 2026-12-02T0028Z).

Each closure takes the frozen statement as a hypothesis `hF` (its type taken with `type_of%`, never retyped)
and proves the reader's theorem. The only difference between the frozen hypotheses and the readers' is the
frozen `SecondCountableTopology M`, which the readers do not assume; it follows from compactness of a
manifold modelled on a second-countable space (`ChartedSpace.secondCountable_of_sigmaCompact`), so the
frozen statement is not weaker than the readings. Universe: the frozen statement is universe-polymorphic,
the readings are stated for `M : Type`. -/

open scoped Manifold ContDiff

namespace TargetO.Immersion

theorem closure_A
    (hF : type_of% @OAI.ClosedSurfaceR4.FiniteOrderSmoothing.smooth_isometric_immersion.{0}) :
    type_of% @ReaderA.reading_theorem_1_1 := by
  intro M _ _ _ _ _ g
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  exact hF g

theorem closure_B
    (hF : type_of% @OAI.ClosedSurfaceR4.FiniteOrderSmoothing.smooth_isometric_immersion.{0}) :
    type_of% @ReaderB.readingImmersion := by
  intro M _ _ _ _ _ g
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  exact hF g

theorem closure_C
    (hF : type_of% @OAI.ClosedSurfaceR4.FiniteOrderSmoothing.smooth_isometric_immersion.{0}) :
    type_of% @ReaderC.reading_thm_1_1 := by
  intro M _ _ _ _ _ g
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  exact hF g

/-- Reader A's second theorem (the text's remark that the differential of an isometric immersion is
injective) is a consequence of the definitions, proved here outright (no frozen statement needed). -/
theorem closure_A_injective : type_of% @ReaderA.reading_injective_differential := by
  intro M _ _ _ _ _ g F hF p v w hvw
  have h := hF.2 p (v - w) (v - w)
  have h0 : (mfderiv (𝓡 2) 𝓘(ℝ, ReaderA.E4) F p (v - w) : ReaderA.E4) = 0 := by
    rw [map_sub, hvw, sub_self]
  rw [h0] at h
  have h2 : g.inner p (v - w) (v - w) = 0 := by rw [← h]; exact inner_zero_left (𝕜 := ℝ) (E := ReaderA.E4) _
  by_contra hne
  have hpos := g.pos p (v - w) (sub_ne_zero.mpr hne)
  rw [h2] at hpos
  exact lt_irrefl _ hpos

end TargetO.Immersion

#print axioms TargetO.Immersion.closure_A
#print axioms TargetO.Immersion.closure_B
#print axioms TargetO.Immersion.closure_C
#print axioms TargetO.Immersion.closure_A_injective
