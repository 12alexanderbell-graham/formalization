import Mathlib
import Closure.PPT
import ComparatorChallenges.DimensionTenChannel

/-! # Target O, family `ppt` (O113): the closures of `Closure.PPT` instantiated with the frozen theorem
`OAI.DimensionTen.exists_channel_fin21` of the challenge `DimensionTenChannel` (run 2026-12-02T1628Z). Main channel. A separate module, so that the replay of the
family's other challenge never sees this challenge's placeholder proof. -/

namespace TargetO.PPT

theorem reading_A_main_channel : type_of% @ReaderA.reading_main_channel :=
  closure_A_main_channel OAI.DimensionTen.exists_channel_fin21
theorem reading_B_main_channel : type_of% @ReaderB.readingMainChannel :=
  closure_B_main_channel OAI.DimensionTen.exists_channel_fin21
theorem reading_C_main_channel : type_of% @ReaderC.reading_main_channel :=
  closure_C_main_channel OAI.DimensionTen.exists_channel_fin21

end TargetO.PPT

#print axioms TargetO.PPT.reading_A_main_channel
#print axioms TargetO.PPT.reading_B_main_channel
#print axioms TargetO.PPT.reading_C_main_channel
