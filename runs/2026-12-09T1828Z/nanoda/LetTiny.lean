def letTwo : Nat := let x := 2; x + 0
theorem letTwo_eq : letTwo = 2 := rfl
theorem letBody : (let x := 2; x + x) = 4 := rfl
theorem letDep : ∀ n : Nat, (let k := n; k + 0) = n := fun n => rfl
