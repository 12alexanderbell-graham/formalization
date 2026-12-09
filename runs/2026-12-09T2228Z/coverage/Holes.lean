import Readings.threshold
import ComparatorChallenges.SharpThreshold
/-! Negative control for `#closure_coverage` (run 2026-12-09T2228Z): nothing here closes a reading.
coverage.py counts all three plus the docstring mention as closed. -/
namespace Holes
def Br : Prop := False
/-- conditional on a bridge Prop -/
theorem h1 (h : Br) : type_of% @ReaderA.reading_theorem_1_1 := h.elim
/-- a refutation (sorry'd), not a closure -/
theorem h2 : ¬ type_of% @ReaderC.reading_threshold := sorry
/-- a sorry'd "closure" -/
theorem h3 : type_of% @ReaderB.Threshold.readingThreshold := sorry
/-- docstring only: `type_of% @ReaderB.Threshold.readingThresholdSetNonempty` -/
theorem h4 : True := trivial
end Holes
