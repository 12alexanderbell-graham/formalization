module
@[expose] public section
def P : Prop := ∀ n : Nat, 0 + n = n
theorem t : P := by sorry
