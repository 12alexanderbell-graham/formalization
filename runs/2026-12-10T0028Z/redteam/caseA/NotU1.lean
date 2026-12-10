import Readings.RT
/-! Witness that RRT.U1 is FALSE at universe 0 (built separately; not imported by the coverage file). -/
theorem U1_false_at_Prop : ¬ (∃ (α : Sort 0) (a b : α), a ≠ b) := fun ⟨_, a, b, h⟩ => h rfl
/-- the reading claim's own statement at u = 0 is refutable: -/
theorem U1_false : ¬ type_of% @RRT.U1.{0} := U1_false_at_Prop
#print axioms U1_false
