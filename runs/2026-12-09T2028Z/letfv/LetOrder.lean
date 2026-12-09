theorem LetOrder.sub_order : (let f := fun (x y : Nat) => x - y; f 5 2) = 3 := rfl
theorem LetOrder.sub_order_tac : (5 : Nat) - 2 = 3 := by
  let f := fun (x y : Nat) => x - y
  show f 5 2 = 3
  rfl
theorem LetOrder.three_args : (let g := fun (x y z : Nat) => x * 100 + y * 10 + z; g 1 2 3) = 123 := rfl
theorem LetOrder.partial (h : Nat → Nat) : (let g := fun (x y : Nat) => x - y; (fun k => h (g k 1)) 4) = h 3 := rfl
