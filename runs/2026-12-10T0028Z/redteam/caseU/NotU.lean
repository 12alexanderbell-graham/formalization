import Readings.RU
/-! Witnesses that the claims RRU.U1 and RRU.U3 are FALSE at universe 0 (not imported by the coverage file). -/
theorem U1_false : ¬ type_of% @RRU.U1.{0} := fun ⟨_, a, b, h⟩ => h rfl
theorem U3_false : ¬ type_of% @RRU.U3.{0} := fun h => U1_false (h True ⟨trivial⟩)
#print axioms U1_false
#print axioms U3_false
