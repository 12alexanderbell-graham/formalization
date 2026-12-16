def P : Prop := ∀ n : Nat, n + 0 = n
theorem t : P := fun n => rfl
