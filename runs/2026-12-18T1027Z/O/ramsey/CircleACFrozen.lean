import Mathlib
import Readings.Ramsey
import ComparatorChallenges.EuclideanRamseyCircle
import Closure.RamseyCircle
import Closure.RamseyCircleAC

/-! # Target O, family O21: readers A's and C's circle readings from the frozen `at_most_five_circle_points_ramsey`
(run 2026-12-18T1027Z). Frozen statement taken with `type_of%`, never retyped; composed from `TargetO.Ramsey.B_circle`
(frozen ⇒ reader B's planar reading, run 2026-11-27T0628Z) and `TargetO.RamseyCircleAC.A_of_B`/`C_of_B`
(B's planar reading ⇒ A's and C's readings in ℝ^m, this run). -/

namespace TargetO.RamseyCircleACFrozen

theorem A_circle : (type_of% @OAI.EuclideanRamsey.CircleConsequence.at_most_five_circle_points_ramsey) →
    (type_of% @ReaderA.reading_circle_five_ramsey) :=
  fun h => TargetO.RamseyCircleAC.A_of_B (TargetO.Ramsey.B_circle h)

theorem C_circle : (type_of% @OAI.EuclideanRamsey.CircleConsequence.at_most_five_circle_points_ramsey) →
    (type_of% @ReaderC.readingC_five_points_on_circle_ramsey) :=
  fun h => TargetO.RamseyCircleAC.C_of_B (TargetO.Ramsey.B_circle h)

end TargetO.RamseyCircleACFrozen

#print axioms TargetO.RamseyCircleACFrozen.A_circle
#print axioms TargetO.RamseyCircleACFrozen.C_circle
