import Mathlib
import Readings.Ramsey
import ComparatorChallenges.EuclideanRamsey
import Closure.RamseyClass
import Closure.RamseyClassAB
import Closure.RamseyClassC

/-! # Target O, family O21: readers A's and C's Classification readings from the frozen `EuclideanRamsey.classification`
(run 2026-12-18T1027Z). Frozen statement taken with `type_of%`, never retyped; composed from
`TargetO.Ramsey.B_classification` (frozen ⇒ reader B, run 2026-11-27T0628Z) and `TargetO.RamseyClassAB.A_of_B`,
`TargetO.RamseyClassC.C_of_B` (B ⇒ A, B ⇒ C, this run). -/

namespace TargetO.RamseyClassFrozen

theorem A_classification : (type_of% @OAI.EuclideanRamsey.classification) →
    (type_of% @ReaderA.reading_classification) :=
  fun h => TargetO.RamseyClassAB.A_of_B (TargetO.Ramsey.B_classification h)

theorem C_classification : (type_of% @OAI.EuclideanRamsey.classification) →
    (type_of% @ReaderC.readingC_classification) :=
  fun h => TargetO.RamseyClassC.C_of_B (TargetO.Ramsey.B_classification h)

end TargetO.RamseyClassFrozen

#print axioms TargetO.RamseyClassFrozen.A_classification
#print axioms TargetO.RamseyClassFrozen.C_classification
