import Mathlib
import Closure.PPT
import ComparatorChallenges.DimensionTenPair

/-! # Target O, family `ppt` (O113): the closures of `Closure.PPT` instantiated with the frozen theorem
`OAI.DimensionTen.main_pair` of the challenge `DimensionTenPair` (run 2026-12-02T1628Z). Main pair, conjecture negations, main state. A separate module, so that the replay of the
family's other challenge never sees this challenge's placeholder proof. -/

namespace TargetO.PPT

theorem reading_A_main_pair : type_of% @ReaderA.reading_main_pair :=
  closure_A_main_pair OAI.DimensionTen.main_pair
theorem reading_A_not_conjecture : type_of% @ReaderA.reading_not_conjecture :=
  closure_A_not_conjecture OAI.DimensionTen.main_pair
theorem reading_A_not_conjecture_square : type_of% @ReaderA.reading_not_conjecture_square :=
  closure_A_not_conjecture_square OAI.DimensionTen.main_pair
theorem reading_A_main_state : type_of% @ReaderA.reading_main_state :=
  closure_A_main_state OAI.DimensionTen.main_pair
theorem reading_B_main_pair : type_of% @ReaderB.readingMainPair :=
  closure_B_main_pair OAI.DimensionTen.main_pair
theorem reading_B_conjecture_false : type_of% @ReaderB.readingConjectureFalse :=
  closure_B_conjecture_false OAI.DimensionTen.main_pair
theorem reading_B_main_state : type_of% @ReaderB.readingMainState :=
  closure_B_main_state OAI.DimensionTen.main_pair
theorem reading_C_main_pair : type_of% @ReaderC.reading_main_pair :=
  closure_C_main_pair OAI.DimensionTen.main_pair
theorem reading_C_negation_of_conjecture : type_of% @ReaderC.reading_negation_of_conjecture :=
  closure_C_negation_of_conjecture OAI.DimensionTen.main_pair
theorem reading_C_main_state : type_of% @ReaderC.reading_main_state :=
  closure_C_main_state OAI.DimensionTen.main_pair

end TargetO.PPT

#print axioms TargetO.PPT.reading_A_main_pair
#print axioms TargetO.PPT.reading_A_not_conjecture
#print axioms TargetO.PPT.reading_A_not_conjecture_square
#print axioms TargetO.PPT.reading_A_main_state
#print axioms TargetO.PPT.reading_B_main_pair
#print axioms TargetO.PPT.reading_B_conjecture_false
#print axioms TargetO.PPT.reading_B_main_state
#print axioms TargetO.PPT.reading_C_main_pair
#print axioms TargetO.PPT.reading_C_negation_of_conjecture
#print axioms TargetO.PPT.reading_C_main_state
