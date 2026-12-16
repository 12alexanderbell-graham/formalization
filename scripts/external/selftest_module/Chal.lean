module
@[expose] public section
def P : Prop := ∀ n : Nat, n + 0 = n
theorem t : P := by sorry
